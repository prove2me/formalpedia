-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065054
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:13.251948+00:00
-- url     : https://prove2.me/submissions/ac62ab6c-bb9b-4d95-a565-42c4818f4c2f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065054. Every even n in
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
  0x807d1d0003b4803008078e500035480262efea0000a0801ec1002db4800c080094900bd548006245028000c08001eb00f0f0800894514000400801709001740807e0803bf5006c54804208302990000c0805008001fd02b12080300800647877fc08094080018d085f98800c19d1000002040684003a082fbb70000a8800c081f3fd00021080601e573000c0042b70074608837c10000f480060a106800780800e4b008138802a08001510112e4800a37c5c000086f0950003c0804b2500057880180285e800540800f0b2457a080820802c6900063c802008042f1022aec804808013eb00a13c800c0292cc008809fdbc0002c94ba0000a0fbeec003008db940014164374001201eca0002808b9f170000308060085843b000030801e0800fbb09a9ec804471c614005834d06400020807faf005318800a080017f0c900c802a08b0e2700009080b001dbf014ec,
  0x82f7ef0009848002080080502ca8080240800dab002468802a079d4402da080187d00c81080b608087f7003244810c080307d00063c8012080102101a928807808005150d810880bc01f12001126d32b400620809a801b60801efd0052b480703368640134080010798dddc804804ac5400220816b4100063080626037dc000a0394080074026690008e08014e701b684801e0801c270144d8804a08f0bf5000044819e0803bb9001268804602e26c001e0811a3d002a00802c080020b00a1f8802e7c728c00b6080e7c50013608076043194001e080026500a368806608000e51ac46c80fe07cff000b40254a804f208029d50008d4801688d658004803b7d800320dd3b4000a080634100d590807e4505c40122082de110001908102081c3ed000f4480100800f4700eb44801808238690000cc809c08009f700825c802c01b334009008002a508005ab0077a5000a081300f0001f88066,
  0x67955c00480868afd00011c80c4414a74002c080026b007124801209660a500001080ca081a3b100108c8042115a58003c22b960010808000652f3430806009afb004f8024a2000143a0798002404b0d000042b87c8006002ab58001408026f5006380801808023ad000a10801216f3b4000c080013d046db4802449678c002208160730010c8805621400400246586f4002208056e7002f10808cc450c80016080a32b002a6c812c080337300210c817401da840006063b40009808003772a2650808a029a34000a09a7c35000018800e0881ebf00003480a201c448028e0802531008e4c80e20800ae7023058801a08003c720399c80580824551000edc80de08013910a36388002080406d032734806477c46c00620bf6f80034bcf1f00008587c800030080059f02e7e0802806fa50000209228400fc74ea6c0028,
  0x8003a1d3a6108042080015d0112ec803208048ef000b18802279b75c00120801ff3065340800c08040b1025728803608068030031d4805431a5d4003c0864dc90000848002027ab80006033874002a6814e8002e49e36c000608007cf1512f0800e3573dc0034081021300012c8026794680001078f7200018080032b01b090803e08799390000dc807208007c9004a90804e5834d404c008008f920502c80680801885001f9480a225e3e000120800a7b1e8e64801012e4fc00360820e1500111080381a1980002838ed10000c08021c101975880b6105e9c002abd2408000408047c30003f0801e080147100defc80b436deb40072095e38001a9b27a4003c661e04002a04526800221648bc003c080eee100059480180801b6b1337dc808409ec64004a031e4000a00800a9f006c00801a2ec82c00220bdd980062,
  0x80641500ee08801839a098000c080004908000a3155221000e0819919001f1c8028064be400240806439020cc480aa5a80980036080143300d0c4801202a7a8001c080080508061080182a2460006c1195080038080892d0003f880a6030984001842951c00600542dc00f60744f001ee0802b3f004634804203f43004900808759000210814a0b3db400601558d4004e0801efd092940803e3fc14c000608009590907b8804808663fb000068802a43135c003a0431a0005a030ef4004408019a900346c8046065388004e1c2ffc00560800265009df080062e282c00ac0a882bd00000c800204461800820802b6901065c80ba3fd7700026082be070000d48078055004001e082401900009887a801f308002a080008b080010f40985500aa0f3e80000c0860a8003008038d50006b8800a0800a85288c3c805a0800ceb08bec08018,
  0x862ac700004c802808037c90071c481760c1d0804bc09c3a000280c91b0000608007cf0039e4807808023590047f48002080071300809080700804903039bd080440b587c300000880d01ccfc80090080035b080038f0056e900125eaae4003e2e81d8004e0dff1c001608005ad00d380805063f8e0000608009ef0f6eb48012080425b0020f080660800a811177cc800a3a42b0005ad833e4002608006072cf41080b8081a2eb0002a0803c1c82580060080985100bc28803608002a508afb480260800b65007210801606fc24007e08220af00040880b69a9ebc02ca08020470021f884b008035170006588010083533500007880020bf364100000480e2082ea7b000300802409a18800069a57a4001201f9980006036a8c00740245cc0004021fe4000e08005c90038f080040800c8301a9e8801208859f900003c80180800fa700342c807e0805afb0009d880022f7f440016,
  0x7a5c0005e08112270024b48030142a94000c08171b900027c8066080035f01a9408018a65f300020289010009a0800b9b017c4c801e5e15e0003c17dcd80018cc35e800540800d8554bfd0803c455a78004eae3bac004a0800be90ce73880602b1a3800e826aca8004e08005cb18c2ac808a081c853000b5881920800e4b01fc5c800208096fb00038080060800bfb1d6fe4807c080710500036c8044119cd400280801b6506741c8020116d7400e8242c4c036c22a22c017a13249800d8022de8004421659000125a90c4001c08006f154e7fc800e04451800420801ec1002df4802a080152b0b66c080180802ff5001c90808208015f701f14c804a0804a23032c3880480801ad702d2a88034080ef27000180806208aac09000064803a08aac800020800f25002fbc80126d6a600042081193f0004e4810008000e5080025f015505001406e8fc0030,
  0x81c9d9000468800808004810d8578802e64e1bc000208001a3080082700da4900340804aef020b50805a095fdc00920c6a180034cfb6100108080045d08004ff00648100bc0851619000058809c215f3001000770d00440080adf50006b0821c06fc6800a00d0a28001a08c0bf3000034805a0800edb08c4508010080135d002f70801e08022f7000c848018021024001a0802507065e9080040804e050037f880020802ba302f404801cb2b474009249e128002205822400180802479001a948012080134301db50800c080285d0456d880da08e7971000014808208000899a93e080200801319001820807008001e70d5540800e206bf40034153b64018808031f7000fa481380800133080016f00c8e505b8081423300052c8022080055d0723d880240801bf7001d4080063314ac003608231230001988036083fbc3000054801408020b900525480060802821010708800c01ccf000400b5050003808001251188208030,
  0x6160d80060027a780078080015b08001b10109e900e202f2ec00620809ac700985086940801867000c4880785a856800020800b2312ae5c8022080204d1611908014080201b00d5388040180e88001408001e701dfe0801008001cd2a780080244e41b8000e380884003401b86400263dfca800600ec40800100800047045b28803008016d90050e8802a08017c90b87048054094882900000c8018080002508003a928980d003c030bdc003e0861f87000028806601d714000c89180c00228c05e000ce08000d353d6c482b20f6be0026808002bd0c5c1081b212cb5c00060802d71003ca08064080f731005028804a77eba4001008020690ad46c80a40832d0100028480a6080a993002c10800808012730a3900803c0801675002168803c08024c5068270801e66ad5c0042081406f0000b08004230688003c02d7b000140b1f38001e022c64004c087366f00009c8096,
  0x80041b006d14803618246000061403c400aa02ffc000a0028380025408499870001e884784f6c9800680800e7110a8a8801c07242000680cb470001c089f44900001880120800f4d2ed31c802a06b520009e08006530c4504800a080089b064b90802008007b50035b0804208004eb2c909c802a08012bf007148806497d010006207654400180aa82400640801a231220f4806c080093500c8dc801e08000b30547e0804a02483c0064080e65700096c83e60b5438013c87e340018808002651136908084201f28001c0800335036330800e8339b401c6080158f000be8802a080069d2daadc80120800f31019470800c081c3cf00052880548ceef00018080003508001335bdd61001a1a2e5c00100800679008ebc800209c2d8001e0805cc9002da4804c0805125001adc80020c3370002a08036f70080cc8006022130004c045a9801020e52b40056,
  0x89af40003402431800546b5bf0005c08020a10098088030bd7f28004247d7e400780800115080015d18106d000a19329001700801a2d012d1082a408003357428a882120378a4004c0808153008d0c800e0802573000d308034080022d055ed8801234071c002c23845c007601d4c00080468a4000ac080010f06bf5880360648b40038080004f0800259273b85001c1261bc001a080028d097fa0803604a174000608d95800dc08001a50756308026080025123c32c80f6080184d1a5c58802804d5c80018080006d080039708ddc9009203834404982363cc01660802f81006ca8814662ca4c008802919c00442941c4003008052db003fac80180800dfd18123480100806703000ec480120862d53000120800c080211305da9880022eb22c000611d4580004080b9d100015080480802ec101296080a808059db0006f08008090b00003408019510034988006,
  0x80082900a7e880602283d803f6023a54007e08136f9002a60801e0801ff3030d1480020805a770015e080463efdb400300b7594001a027a000006080260f031a248004320f9400260809941001460803c1bf548000a06384c0096080d6310002b880bc0800089052850800c0801d69009e38804e0805b2b00312480a813c18401440c6cc6900000481ba08022850b9a30800608001b108006df00e04d009e0800c91080f38802208000a30800151233b5d001a0800bc301c1508126023b0c0274080005903447c8012053ce800660250bc0012087e9bb000048803c0800a1f009c308002080e2570049ac809a4661b800fe08020b1001204812406d70400720800c0700c2708044080d5770005d8800a080029508002ef00a41d001e0802b4f03f0a88056080265300074c8024080020901262c800a08178af0001b0806012c87000320c48c400781f91cc00520800fe9044508808a1c956c02b20800acf0025808020,
  0x8016330f8ec88006080018d04cd04802a3ef9b8006e875e9c003a08001a512bef8805c044a2001186789f000020b5b2c001619d9400068080dac3001550800408038a7001908803c868b30007403d198004203646c01fe0396b8010808042dd002e28800a0800851003864800e13dde8006605615c0046189ab0000e4fb04c00884d15f400061f9758008a0444fc00060a684802a80806803005048824a080a84001e080316d015888803001bc7800688ddd4800465917ec001a37b3b80018119368000a02400c005cb0ad94002e08001bb3516f080480800ac102be6080a8080c211001d10808c08018d9191b58804837ec580102c68f54008408230d1000824801008014e7002f64801808006bb0068ac8062080116f018448802801d178014408001c9084a5080d802fd0000fc,
  0x856a9b0001b4802e080475100636083780800347017190803e4eccbc016c0481740060cf4824002a08019db08fe38802608001e73ee61c8016073e300098329fe00028054ed0006cb8a388002005d5780012081a57f00027480d0cff33c0050077efc00c6229a18000a08026b304602c800e080081500515880062d29240048080031d053714801608008a517bb908330431c10003808006850092c084063d9b24002c08017f32005c48046035670002a081825f000834802008068e100dfb4800a08001fd013ba8802a08005c9073b9c80920cfdf000120803e7700068c80041f805400060802a97001038805c080002f71a5c0801c0801ae303b598804202a8c4004276728000967b6dbc005005215c001e08000352899e8800a01a07c002626f61800240801df50823d0803a2381040026080013920bbb0804e080060702de5c82b6,
  0x802e85006da0802208022670089c4801e0881ce9000120807e0b0c640024168bf4003e08031d50009e0804272eb940124080035b5198ac802a08001e702da8082a808a95410000b080940801a3f00c19882344f926000360800283007e6c800c0d4c4c0018b3664c0026080cd670045a08088d33e900002072934001e08007e10274708066092ca4000ac281d00038080006708000e905b60100420817acd00034c806a080016101cf98804a0927a9f00001c82042f52c40138127a9c0060080912700d1e4807c828d74002421c6fc010a0824f55000478828e06d1a4001608000250adac080020800b9300aaa480280a63d4007405711c009ca8227c000408002ef0b69dc807a6dc130000c08000ad03b368800a0804d8300255c8084080041b024d14807e27f7e0000c08000fb0666a8802a080020b24c594806c080a49300077480060800af1030ff080a219a3340068,
  0x8001cf6613e0801442290800040807121010f50801e1d6f7c000e1973a80066038eb400d213080800a808003b31068588018080179b061168808424ab2005f40800c73199d9880540801a7b0016908028080042d0d4a00801a01f8f40004c02a5400a21b5880007e0804787000dd48018060d4401462a5738003403eca000240800065238d88802c9ebdc0002874a7500026552ecc001208013f30031008018080074500da90804608818b1000024807408d82c000c1f43d400580800d55006f8480ce89f668002e63bdfc005408119ad001b54801259d9f0005a080154300642c80de08003772a01e083b408008f5239d18803208004c70175f48012080019134d2d080400843900038080002909088080120705dc00f6080069d632290812608003a100c2bc80068019b800540800a2131087080ea19bcf400160219f000c8,
  0x277158015202f98403b2073fe001d41d7b28017a08001a30a9ca48012085a6f50000608002132d9c008408820fd00002c801e047ea8001601f50c002c08022390050848016080010d032f2880080805a1f000c38804821e968001c02313000420801fbb0054b480620800647047fd880780db2a8001c080080f091e60804a0800b290015c48060082112d000104803a0815cb5000498827603ee5c003e08021f5008750805201e954007e0803b110005708326080018d0a6dcc82e008043f90005648044024304001008000b504215c80260803995000470801e08000590b213c801e08010bb001f58806c08001f3691cc08016080102b217a34807808004c1003144803831fae4004c08064f90005f48014081a7d70004cc80940923947000024805a080222100100880020800a81003284800a08013810015008014078d5800943a56f0003c0801fff0db738801a0801d410077a48034080b821008f34801e,
  0x80122900200c803403c2940020312ac400ca0d1d48001410d4e0003abf1534005608006a302d0408010080074534bd2080300800cb301cec0806c08002b308002c50156a900ae0810ccd00152480860a048001565f13ec034c083550d000084810401f9e402921fa670005c3875d8004c08001c908002cf05ab410012083d840056083afff0003b0805e0801a21001854803202a61000040804e4f0008288038080a463007d1880100801aa71d3e9880060805803000fb4804e0885eb5000030800208028bd084b84803c080841300161c800a08003050df200806e08004ff020ef4816047b644003e08021e9002998806c354d10000a7453d400240800c2537a10c803201caf000ba0d54dc004008002930df91480600800115193e548008083ffa1000464803408000bf0cce4c801e100023900901880723661440002048800006c080242900330880160b2a34000ec9dc60013c,
  0x7fb0d40030c43504000424af8c00140385640010b2b03c007208035ef007890802608002b32de114807808055ed001a54804e08001e7105878800a08004437c463480720802861010260801e080019101e00c805674bf1800720910435000044802876c76400f25d2ce003064ffc9401aa08004a384a000803a0ba71400f02f211c02183c3c3400c0042f2c009a08f76b70000188024379380000e08018d91e9b84801c0801f3900708c80120db6780008080abc50002788048520918000402d2a0002646f8640030036cf4000a08003f50277e080328dd02400222d61680060080024b073758808413dd9000320801369110f7482140801393013e9c83323debc002e046ea8000540941b800024dfbb4000405697c002a04747800860803eff0296ec80060465a0003008003737ac500801e,
  0x80016f0cc97c801e0afbb00010080214f0580b0800242ae64001c764394003c271914002c08081a7005cd4801208021850073008028034e900048080001d0bf0a08002073e8c001e08720fd000020805e0801039002a9c836208006ad1bc02081b401c548019802a2b8002c3e13d000420cd88c00542fe8bc00243c7834007205af38003c080854b0012a0801c5320c8000c3387f000624c42e4002a035fd80028badf68001a26cc24001608000471074a880d408d21a5000020800a4d2b5400085fb2ac00168fc1f0008008030d7046e1080347d69580060177d38006e080150b054c4480e20800fa1006318850a08006b925da0c817c080abb9001e048028080904f00183c801a080085d00f3e8803c1a11c0005e01d43c000e30d7180028053268003c0238e0010a080152933733c8024,
  0x812409002dc8801eb4a4240022084f1ab0001c8805a01ba2c0012080001d8d8b8080aa5c8034000c0992abd00001c80ae0910180088b10c7801a048b0980238080d0a30052c8801a29e57c02d08b2b24009c2a1e1c0022080684d0005888018ba8568000c080007f08003e50c13e1003208002bd0d9184816c02b3d4007402e07c00a00800905048ef4804a13b7b8001c0800407089f1080060801e8f00e76c8006044b68000e0672440034083932f0001a48026872d58000a1cc3ec003e0a54d800040890893000090813408018eb049f1880dc353d3004e208349e1000644806a08a8b39000018800e4f949c0034a2f69c007815fbac001a01abd003046e2ba80044082889b0001408040080013d0e88c0800e13f4740036511da800288d0948001a280000736de44802a080354104b320800a506acc0020,
  0x3ba6000a40800f670037a8805874deb80008081758d000118805a08149cf00024481d84213bc001ea6ab9802fa174cb4007808f210b00002480f608056330027d8802a0801ab9001614801408003a909b8b4802a2c1f080018183958002a0de8b4005e08051c1007b18805a03594c004208006f100492082ba6aeff400060b1aa0001e08559ff000074802408000e307475c804e0801ab10f074080063e8d3c003a4bd140002002858000188226b000360cfd04003c080158f00307c80d208024bb0257f880f6c33c3402ee080014b04ac00818a17a92400420820363000228802a72e46c002a0800757001ec080a80cb250000c081b2a5001458800c080015b03d74080680800cb5030f50801801a24001fe080f931002b9480ca080605f015510802408029f30006188020bc13b8001022ff68003e0813b1100042480460800b470096008014,
  0x80035b016fbc8036080078b0058508060157c50002a2697b400c0986ab4009c2000007d1388c80aa08006b904b050811808000b50c864080320801c190082dc804e0802285000740806001ba00034cb2c3c80006081ab9f0018b480fe080220f003fe08022080a7ab0012cc804465ba440028a46c1c0080082a5a1000904809c080a31f000e148018b9a74c001608000e5015f9080a80d81e000026b8334003a080201d004788800cb7c0f001020823ced0000cc829008d9b0d00003480180800a310064ac80cc0801aab0a115c801c14d00c00540a6b84013204b960013401b8d802162499dc006a08001cf980ad8802c0803cf70139a0807008010a301bf0080440885980012080137b00418c800a2153400080078c40000c080006108001df064029008404e760001232ce040034081556f000324803c0805f09003f24800604f410009608000b3227afc80a2,
  0x8001370bbb9080620800061080017b70d89d0028426c6c0026275a1000820802353094fd4801497f7fc00a20801a51083780804208061390006d4802a16262800ee02d9fc0018085e65b0000e4802608002d7438410800a0802653002f1c800e069fe0003a08018850441b480120800053080026b0bfdd9000c083431f000570814a08009d90397d4803c08004693e6dfc8056080ae4d00078880367f309c003008005c90623cc802a0ad9487000008801c0800f6b1784a08302030c8c015c0841d1d00023c809a036450001a55ec1c007e073e400090022be003701e06c0001a01d6bc000408021b30077dc8084131c94003e0801949031180803408007f70248b88042080015100b70c805c080c3ef0001b4800a8c7888000c080772d003690801208032cb0051fc805c10ff64014a08001bb08005d500cc410042080163900652c801c0305640014080feb300419c804c08032ad00180c801e0aa8080006,
  0xacb6e0003a080015b11df0c800c3c9dec00720235b0003e121394005e04bcd8008a2237f40012080008b033540802c7a1538000a08c694700002480080214f4001c0802b9901cf5c803c2da62c00442d928400360705e00066043424006008007bb01255c8208080008303672c800201be0000640817e8b0002b8804e02916c003c080618b0010a4801e080607900f078806817c04804ec087c10b00004080300805c75001460800a08001190d04f4805a081a55b0000d880140800751023390800a7846740030024234003e081217300010080c408004c10031688024080b69f000450801a08000c505585c801209c878007008002f501a0b8801401fbd0002208514bb00015c80300802db5000f0c800c08000f101445480081536d4001207fb2000640800e4b3e3d4883fc08000a708000df021a210266080f8b300034480249d5404000402fc64005a,
  0x8159970000d4803a1e48a8011602bf6c00a00802cdb00f96c800208003c72737d8807c0800509018d5080b0080049d0039d080220deb9400ce105c700142c634a4000ccaf32c004e08016db04fba8816a0d214c03d208015670ead40809c0807f87000e188034080042723c760800c0f9d6800300808b5700d818807a568ad4000c1342e40064080349700b7e4809e080471701d4f8800c08006fd4ade00801e032dc400403137640024080098f15fbc480060803b39006bd0807808013d9007800801408011fb1505688004280000750bb9080440a52479000008806a0800c6d00b6dc80060802e790004f88054080046307a0408084080008307a328803608d30c001e081693300021080088e0400002a913f4c004c080048b109cbc80cc080061f08cbbc801e905ac00014cb2328000408277e10005d080660801307018b64819816f4dc02c0080f79f00030482c208063f50179108038,
  0x4736f800180801f51000cb880880804f2d03628880360800f29003e0480020800cf7001798803601a41c0010085105f0000b48002080092b63d628801c0802c0f0230a0801e5b6ddc001208009f53a53c0802a0806c350016bc802c041774003c0807a650002248012134468006c01c160009035d200002e08426070000b480d402907402dc0b8d54003a37743000420ef58c002a263bf800020400e4001c09236ef00003c800e080051501f2e080ee33c2c400d208000891aa4e0803802417000a245b5b4003003dd0c010808006df00b88480de08002a1066140821c037d680004080011b03e70080200977c00004080b377005ad8805a17c394007208014b7210ba081e00c9ba0008c080274d004798802a9c708400160ac548002008100a5000b98800408001a308001fd039481008c080020b013a1880400801b7300f9a880560806989007bec8018,
  0x80bb27001124802e08065c50079c88038109448001e0b29b40094081e167000774805a50fc1000800800c83002cb080400800a8b010530815e08001b10270dc800a1135e0007e0800859149d6c802028034c008a054bf0003c08000df0377a880a8034b08000c080095957d0f08084783d28036c6aab7002e808028df0af04080940d5a980030080005308002570845e900360800b8d3d34f4800c2811cc004e080808f008b68807e0803b8903603c800c0800aa903ad048084082f399000084801e769a4000621c460c000c0801253001c94801608004e1014088802408296b1000a508014334f28000c08005d1068f50801c02eab8006e88426c000a379a8800f80800277080090700657900041000025b684708008080004308000c5068d81009608004fd0154b480f02e91a4001e1691f80022080083f1ecc548032020a10009a080a3e70020f4807298c6e8025801e8580458,
  0x80175d11f418803208003590b4e24805201e390004808060e9003e408060080057700e100817c05ac08001c04e090003e63fb14000a9252c0006208452c004c083304100027c803208001df017680801c0803e57001ed88066b589cc038a080db110016f880de0804e1900138c800c0986f6d00000c8056080037700b4c8801e088245900008c8084022a8c0042145a6000a20825bcb0005148102ab7a08005208016f7068484800208007ed001d90802e9e2aac001a0291e00030080d1b10007c0814a08001a50fcd0c802a023e7800280801a51000cd880540808413007fe0801a255124001008051a1010c5c80a20800b5707bd988096ab5afc000608018490d3dd084f2080341b0596c4800626dea000868c66fc000a0812271001f808006081735f000294803c02e11c003c28bd74001e03a368003637eb1c000e08694e10001c0802243adcc0014,
  0xb4b964001e08011f5005a008102080419300372c805402469c0056121918000c5c61b000660803db500b26480126a43200064054858003c2954a0008058ac6000be080947b0009548096080119b006348808c080008b2aaf6080421bbcd400060800607003430802a01dedc001c08001fd0075e4800c4fa0f40032258548001c288ed000ae026a6c00aa494a20009608002e70b59548060086a74027a090cc000a4064d7800520803e0f036f24801e08004fd1170d880140844cef000050800a08014bd000b7c80e608025d90a9b50804e08c3a8d00001c838a04afe000ae0806253002dc4802e0801fb5002fb88090080064d19ed68807808004bd00c408800c08002650160808050081732d0000a08030cb7080001641ff640072080049d2adb3080680836cd90001a08036389fbc00100805ffb00053480603f8cdc005604db480028,
  0xb97a0006408008cb2ad038811408069e50096f0802a28abbc0092029918027008001cf08001d300e2d900060bdda8900000480703db4a400309772bc0066080011b0272408342080135700185480e00804d050007b480100800d8705262c801a2b44b8002a0807d3b003cc4802a742600002e04985400440637b40046087b10000608098870001d48072080147500cae080740808803000458805e08012530027cc8110080626500c6ac81360800d69161f70800c0808077004ba8800c080058f86bd40800e0803fcd004fac81540802ea300357c800208002930de32880c008001c1008ba880480800de70103a8802e039fe400500800985013844802a08002ab085f18802e0808e69001c44801a0802fdd01faa880280803ec3001308802c149a200010032c4000181152f000904c75b0005605ff2c00e80800611c68c3481d401af940326036400004691749c006e0800a1f561de8802e,
  0x293d2c00460804a8100913880088d9f28010202bae4001632737800da1cde3401b408204bf0000fc805438c6f405ac0813553000294800e090e800018081244500029080cc802e08003008006df002198800a9f95ac00720be1a00054083a6e100004880060a35e5300000c80120852d800200800a63002c48800604955c001e9c0e0000540828b8f0004a880060800755008674809a04393800380800ae74d4158803408060ad00054080302be8a000260ad914008823910c026608003711c6aa88024089154700011080cc080253d0010788388b01d6800da1fc6c4000424006c001a080016f071e588004080440b023a9080180800bc309b2e08078080250104e5108096a871ac00500800eb1001364802808d722d000054803808002e302fe9c80ba08040eb000410806c080100f2415988042069e84001001d8bc0030071dfc001a,
  0x80083302cde48036082a4d3000678800e27208c00060d9a50004608050530249fc808c0800e4b325bdc803a081f57900082880320800aed0130948006087b913000128800a02fb8c00961cb048007e08004bd00bae480060800407120de08036080ae8f00078c805a055e0000262c19f4000a08015b50019e0802a0b41140006080028d00c6c0808c080018508001cf028b69000a0800241012c3c803c06f8c40048080ca0900324c8050080010d05a1fc803c0492c407ae035058000208000611b772c80366a43a800240807a69000aa0806c0590c8002408002c50322c08006080096b003214800a0807bc70001e0800215b114002a066088001c08000ef080038b073171003c0801de100370880480804091014418808a47220c00420821acd000bd0803c01dec80036273bf40002083c1e7000158800a0800a99d5aac4806c0802fdb0428f480120800065067f9880209587980042080079d08c4448018,
  0x80007108001c902e1090034080013700e310802a097f140030080206302e44c80983098cc001c068c4c00141a170c00420809bbd000518802e528ffc00780804f85027a8c802408003ad02ac9c804e0374e8007a0841f5300017c800c080026500bbcc80460801aab00ccc0802a080538300135c800608a6600018026eb003c60801e171a976c8480095a11100000c80060ab5e800a2081646b0000b480140cb9e400be1a865000080800313011720804c080468b004a588026081f03d00106c80647bdbfc001408022e100149c801e0800cc701fc1080280807d770006c080329c2d5c001008024cb001f8c801409cf3400060801e49002fc8800a082d62f00098480560800425590498803408059e30004e0802a0800611066ad4800e110590000c0801813002008801e0bcdf40084149bcc00061f316800e2023c7c000e03ac88056a080e1bf000164818c078c4400dc,
  0x801ebb0063f08008080189b03a52080b41197e800461a3a2400180800ce500318c80680800e71030d3480180419fc0012ae2068005808317ab0002b880140802cb700130081c201caec00e2080006b08000b502d5e900c2194bac002219ef9000660800ddb005ed480ea0ce910007408012c1002b1880600826f210000c8804020f3b802580805c4b00abd881800802e9d0015488110271208001806438800220802947013af4803803f004006a080c9b50001e0805a0cc984000c080087103cfe4805603a2f800840375a000580802c090178b0804a46d5e401920800c83300208810e18d8d4000a19f1e8000e01bd0c00040ddebc007a697af0001c01cc0800d408270eb000e5080100800355014cd0801e080016f02fdb4805c02c8cc016e6b5d6004aa0807a1500385c800c080062b0092fc8076080010f08001612390e900069497940002,
  0xa896c00260409d802d408000533c1f50806008bf81b000090803c0800e09004e18800208f9bc001208023c9003df080240350f80010c772980086080018d03d354808808040f9001374819e080d2f10074d083840825bcd0002e8803008034810043c88038080118d001498801808095b700362880280801a6b0008588014080080f027850801c76a4a80020080815f007348800c0813c010007a0803008298610004008024153118007208016db017824808203ff3003b49b5578001255377c002408023e30007ec8038080f89f00062c80160800fb305e26080ce03c73c00240deb2c0024083a85f000244806c080356500fb748010081a9930004bc801a80f90800189095f80018080a897001ee880425f9c24005408006f118a30c80180f3f74008e0800515080060d0052b1018c0829e6d00016880720800c77002844800e085c87f00024880360d5f14001e080016101def080240804f250003b8807c,
  0x8099af004884801419687c002a5a5350001c13fdb8000c0809ab70026408008080050b00c1f08028082eebb0000608012080003d080048b06e065000c08727250000e4804e0803413000528805a0801613133b0c80020d81900042389f9c00040509dc00620805da9021e80817eb45a54018e26040800a21d9b7c023245c840004419cb880076049df400120800463023ce8803608002cf009fe4802a0904b0d000018811602d7cc0154080142f00b184807e0494b80002022f9c001c080016702d36c805608003b30056b0804ec51fdc002448e96c000c853b440028082114900012c807a08ec90008208012c10010ec80b408018b900bea482ae18b8a8003c08005f300be70802a915f1400ca2336b800564ec64400b40803eef00052c801801e9640052081280b00252080560aad5c006c0815f2b0001c480340800f0707c77c8078,
  0x8263330000ec805a081213f00017880420864d4004e6bc5e8015a080276b00075c80aa3755200006080164f007e2c804808028bd0303ac804c0a5e3a900000c801e08187070026d0803608211c000c1fa7240042080047f007e18806808003ad005d2886900904a800cc4417a000480842aa5000230800a1013dc004e080011b0dc860807e82e234001e0805eb700f888800e08040bd00106c80280800509076e9c80843b7c840032039850001c0800bf5204d98801406335000180800b11001600801c080166f11c538803603d29c001e0801459001020802408001f304c15880660ae7bc00440900b4d000014805e62f4480024054d8000e60800607125b9c82ce08000b3195828802ada0fac0002080038f01e440800a08328a50000fc8026080002f67d3608144bf5f28025204564c01ce023438000a20d83400120802fe70004e080b0052a00003a,
  0x80006d05a43883180801e4f077b98800674256c002004c964001e01ecd000220a4ee2d00000c8050080021d080041902864d005a080290308e8b88022080011b014034804a237be0011a0f8fec005a02c45801d254c7d40014024f0401ea08002cf08006170074b900e408001250b9c10803c0802e7f001998802c080062b0259c0803c08000a70c26a880240b6380004627ae6c002c0804c15002d74804e080018d0800277017c01008e9fb19c0138080102106d9ec81c805238c006808073c10007f4804208018d100a9108090080dc27000170800a08006231c8e1c801a0819fd30004d8806408004690032a0802c0800d0f0311188004080006508001070633010014070258002a0801c09005ec4808e03e598039ecaabe400280801c8b07a5d48014597e54000a08000e5520fe0803c0802ddf002ad8801a0800bc30176fc80b84d967c000e082d833000068802a48d9e4005a080d829000ca08076043ca4005c,
  0x80059303966080ec0804577000398821608753a700004c822208004190562e880c00800b510061488058880428000e076fcc000a025428000808019c7010e688094080ec6f001680804808013bb0c4470803e0a18e40094080161930f54c800614a540006608003b3007d6480362e084800063d476c008a38a708002c05d3d0011833b9a00030080019900c300800208004430645bc806008038dd03ed04804c08181510016ec801e080ddc50022f88074080010108001a508cc81021630b954022608001610e2c38804a08012c1001c04804008015c51519448140039794001008011471b216c80380801ec7001a24802e02e6f8005005912800b80802969056da8809e77feb4014a080010d1c184881542d1b00001a154534001617e620000208124750007cc801c080325d07be948030080033d05e08c804802376c008a0805579033c60812e080038b1ecae480764700580048,
  0x87772f00010480400803d91063a5c805401d78400560802051022a20800407f248001a130804001c080148d004d348026081cd29000460800c077648001e0803d37017c84803409719c100000c802603ed88006a080041b45b904803608006df6690d8801a0804327002af4800a081d563000b70805a0f363c0024646344006e2e2a7800780801c7300095887740801f0d001ca08028080001f08002510bc971001a7bfab4002247bea8002608001c108001d3043d8d00ac08041ef0153848024080664100392480140803b210006dc8034c7d79c0090038dcc003008028d500180c8026080013d0800223023ff1002208021b300a734803601a3a00042080fbb7000234807408008a5001ff48040388c74001e0804429000408801208000952e51d480482d89040030082598d00006c807a062f50004606b70c00380800a7b051a7c8052a729b000e608007db067ef481e6080064101da08803408005f333eeb08018,
  0x8008db0083a4807c08001b101cd6480800668cc00b2080002f0b94608008179d70007205f624001608000a350f94080cc0801ad700d938800e0800f0b027dfc800c08000c7116e3c802408000a708001bb0351ed005e0822e9100009082ba080028d005ca4840817e12c0022080206500a098801e0806ca10015e480240800fb51ed974802401df4c009608009770ffc3080085fd820003c01fbb8009a157914002a080023309bb20802c01c8e8007008001510605b88054073bc0004a02e67c0018080073706bdf4800c229de400b20809de70004808062080023b00a244801208ad54b000038808e080067923dffc80481f05fc001a0734c8003c0804553032540802e0805551005214809608c53800ba045e34004e083e9170001388006080005921848481faa4670805320800dc906b2ec809e01a21800048d6f000078080016f1d4a50806e0330bc006a08003d107722080b6,
  0x8246a900030c801208002a1007f50803c08003051902188014c57550005a080f8d1004384805e047520003008004630e100081ca0804ee902d544805e0852b41000030801408033ad003d288082080119b002b2c801a08007d303f19080340822b970003488050b821a800340806cc700192082b48fba9803e2b3f97c001a0801f51024380800408008efb5d32880560801ea1005ffc801c03cdec0062080030518af10800408003b901b79880240802203044e8080d41603d8016e3a57c4007c0803161001dac8008021c8c00401d190c002c14d2ec00280800d79005bec802a18a0380032395ef400640801459001be480140801093006784807608036e90427688090080086900b95880ec0a00400154047e0800b0c5aea8008206e61c001208000b52923b080d2080023b2d75cc81fe130d70003208030c00120800f4f4fcb5880480ccb48003a0770c40014,
  0x805c05002e0c806c02fe840094080016701a43c801e323d18007808003710044e8804a14311400c6881c48000a0802ccf002f0480d438db4403dc06bd8400320801591005990804202c5cc00c006e9ec00700577d4000c2059ec000e084247b0000b8804c209ac000121ec2f400140256e400a608082310010388078083118000608347b700009c806808015411a8a548034080161b07335c80da0f4f40003608030550032d481ec26d94c002201ee58000c1d20e0001e0801f01124cec800e77e418000408082150141c0801a62897c005473f4b4037208002c500578082dc13b358000a0862a31000054801201b210001826a060001808000a70315308024084d40700004880080803335009478803a0803a670228e480120811461001ec0807e0800b1b1616dc80420800bcb29bbc08044148898001e08002f9834e8c8034,
  0x800257248c7081f408123bf00191881ba040e8400b608023dd0041d8806604cd6c007810ac8c027408066eb00249c80260806fb500f118801c01fb60005c14a3e80004080fe27003ae08042080001d08001330b7085000c08072a3002004801aca3c10003408000c708001390a0c090054080085f03e880807e22fefc0062080018d0cc140805402bf5800703d26a8003808002770075f880220800859001bb4803608015f7004578803c08060cd009ae0800e07724c003009688fb00001480360800dd3080b2880ae080042d2271f4861808029bf000dc4800408005cb00554480600f84fc002a08001c9088ef08036319bfc007408007bb3e865480a20800cb900600880100800557005178802c080033b047800801c080794b018ee8806c0b8a70013a2e5dac00120803d7b000a28804604ab8c005411cf94003009abfc00260bbe68003a6bdffc001e020928000c080860f000690800e,
  0x80045502307c808a0472f80104387aa004fc08119e10033d8801e080052f5a4e3c80960a530000140b0a279000008800c0834d83000140804008005bf0f7ec0803008003ad097020801a08001b1018e3c80100480fc001a228008003c08005b30029e080480818e4b000250800605905c0004080281b0168cc8042aeb0b80032212b640156551f6800280333d80032080017b01fe64807863ddb4005202c8200014090fc80024083703d0000b0802e08011c320f9ac80560801543003548812008048a100113880540800a21007c008250919860005a277d6400e024265c002e0eb170003250d73401c2082574d0000b8802ed19fac005a08011c501a298800c080094f011b80807409fa6e30000088036c2e20400247f30840010080435700066c80241ad27c0018cab834004a1141480022099fcc00d8080e75500240c805a,
  0x800e710783cc804803ba9c000208e279b000040805a0c3d4c028c0815e3b00015c814405d1d40038080f34100064c80120800ce50013a88066080641500ec248036acc46000409a6260003c0bb998003c08008599414f08002601bf4000a32f29800320870b0100014c801208dfb2300001080a80800b990024408078030e30015c049f58019e0801bf7003a9c805820376c000e11d470000608003f5053c3c80120801147040d60802204937400c63608d00018080014b0364e0832008010af49a72081bc0818ccd000b3880040b3160003c03079800300809299002e6880120801d21001344800e09ec68000a11dc9c00620800481007c10801e080021d00701c8046080565f024b588002080013d0101fc80880800907024f0c80e0080115900149c816e08001011b14688028080007108009d901ff990020c6743800040844f2900012080b00238c0001c3e5de80006,
  0x3feac000608069c500cc30806e08005990046fc8042142ff0003c0806a7b000b9880580817bbd0000d8809c0808b070089108036080a00d007f148302080018d00b7a080340801d4100088880922cc9140094080909d00039c82400a6ddc01b208001e7080036d03e75900c40801337144a80801205a684004e0e754000540810ab9000738801a0853045000064800c06f8cc00060800e09073ac080fc0800ddb0301d8805210000b36786fc8012080001d256200803208001cd008354800caec19c000a089eb1b00003080240802ba3009108801a0922a2f000034808a0485600024088af6500005880420800049b57d14835202d15001200800c910352b08056080fd85000164802412e16400044dd77400a208018e500159080bc8f8f78008e080005308000b357e07d004a083ed770000e880103414a800a2081a77100153c80f20802d1f0965808030487ea000249d2758004806bc3800280804bb30249788012,
  0x8001b7080027701f5ad0028115be4003e0801c4500b2e88034080080f01cce0808c084f7a7000098800615c33400640800551006b4c80960a9e18021c0800083291c30811a02d92401b00801ad70fe10c821cbee6fc001a3ff370004c08023d5000768803608034a5025eb4801803d01400509a16ec0096080745d0001f08048114dc0004608006c521f18c80aa08009230120a080060804c1b001e8c800403740400866d2ec000067d869400360926abd00003880601bf928009c08010fd0e9ed081a408005656826588034080052702ade08038084bdf3000250812601af6c00a20803c0d00d3a080280804f25019ef080080805aa302b04082b80800eb70015d0804c85d4a80068080ab5b0047a8807e0811a130004ac80220800f7f001cc8801e0800a7500222c800c080221b00198c8066398ad8000c0230d000143bbe68002268fafc000294c78000281a3b50002a,
  0x2415c0056082989d0000e08022092f31700000c807a0df7c800b20849fb500014480ec01de5402e0100001f30537c801401e154001e085408002a0800c2503f2ec80120803a63000d7080400803e77006f30805a080035900ed54806c49209c00b6029908001c4dbfe0007e0802969005b74800208001011d8c60810e112f24008a57047000100803af300a710809292552c0096082481100014080a8080076101fcf0800c06d628000a100000d0800089acdc950012081a165000120803608018f502028c80120806ee30186f08018080017f080023b04e7e10044080050b00305880a60800727059ab4859c0a408401200d8c2c00340978d41000024801e081778900231080140801bbf00080880400802fd1083f8880b01035f80088071c280096cc9e1c001e080047f83a27080620801511001b748072155a98004206091c0004080279b002de4801a09ebe8000408000493871808056,
  0x2d55c00040800f07001404801a1a24f00054b113d801500df4480466080046301394480080256b4003a080002f109938807a0808af100f48482080800a6112bdfc8008333fec001c080092b005afc801866201c00200802abb0077d4802e080832d0023a080023ac994006a08000f1022098805c0800d4f02ee50800c08009ad001e9880a00800d6902d858801408066970016f08012080023300ba7c80d6081116d000300801808109c9002610804a08002596dbd94807e0a714000e80633300062080224b00c43c801008000c51187c480800b4be4002402707c00ae0806d2b000e18804601b5f400f01d36dc00a22852b801c806bb98001205d5c400cc88ccec0038abb09c007208137e70009f880700539b8017a63614400b4bde2a400500800a13040bac8066081b77b000110806c01b7e8001e0bfddc0060093644100001c8028,
  0x1f368004a0210bc024c08fb24019208000e508001510efed900062260fc0018080d5c700013c808e0804b1f000480804e081077700042c802a0803b2d0005d080b005c71000220800425047f34804e0892b81000030801205f58c003c39150c004a019e2000600821563000e608016712af4001e089fc67000018801e0800097044f7c8042081fb3d000468811008002090c221882e80809f610019188024080084112c500805808000df022c508042080058f016e3c80120802c8101da48809622eccc000c09326f100000c801e080004704a41880d80800119080040f0329890036294c24002408001df2f8cbc801808001a30204b480540800061080028d0dd9f5006608254f30005a08012080354100c3e4800e1e99e0001e557f8c00be0800a9f19be88800603396c00502288bc006a0800ce5015198802408000610f1fe0805405e0c80012081037f0001bc809c08092cb000804802a08159130002588086bc4e0c0018,
  0x1cdf80106083178d00012c8350080007f023fec803604daa0006c1aa7e8001e080064903bac48012080130d054cf8800a080507701f76480720827ba700009080060369e40066051d38004817a4c800200801619009748802808017ff003be88056080023b008e1c80582f571c00027c19d8004612627c00cc0804283055d7c801408001a3028cfc809c2a7de400b203fc3003565b590400ba0803b8900d51080460800bf5001ddc839008003ad05141481b208c3fa900004080100800623099a20802a0407ac001e0becb000300800281183b70804421fed8002e03b3f4001a0805701001bf8803008002e334259880060714f40042029018004608005d50157d480180805c7d0003248104099bfc01f2080074502128080de0810c67000574802808125c90000fc800601cae8002008024af040f7880120806ac901237c802208030bf028ec080183053d000b4,
  0x800059118e3c801818bc4c00060332a00006096f3f700002480ea08006fb0c78c0801a6895e401300800c77130c4480663c0d20003e0c746c004e042478001608002b3d3215c8002080157f0b68888054088cf9300007080182cffc000121478b4001e08008f90028a0803a08001c9278c94805029d6c4024a0802b7b001128809c08009250ef88080b615d72400ee7f7808013e0219fc029a0802ff900ac388054026220000e0804bb300145c807845f464001e03000800760800047080009705f94d004e0804c0100165080020800a31050ce48004181a040032ad39e000720805381006a84801e0801b2f07a180804208001d310ed1c8028080035f011fac804e080872b0009f0804408007610033b8800c0579b0000c08046a9045f58809658d61400d20804f8100078880060376cc00340264240044082b43b000cbc8102026a0801240800d2d025bc08224,
  0x83318002e66387c007e080af570002d08020080069d4f5a70804808003b3080074b003f81007c08001990098e8800e2ae8dc005804473c03ec0800c11038bb4823412c0a400060a6034b000010807666c1ec00600a641c00660800edb02b098800801bbc8001011fa48006cb77bf000200802e37000a108058082dc1900060080920800fd902594c80c00802ac50009c4813e3eeb20003692201c00100b4e1c000c080355100396c801e08005db92f4008018080074506a4d0805403cdf8005cb7601000400e9b5000060800ae72bd9648078c84a74002a08001b74bb460808a080013708001610a008d0002080bbf9001a78801c0fde30002a0c6fcc003047a57c004e0801237002a0080060800a7b094a6480860801273001538803406b58000fe0801073019e5c814e0b266800a40812dcd000ce082fa13186c0076080015b01f5c08008453ad0012a,
  0x8210f100030c80180801a11001164801a080116f003430806606cf64001e08000b5097678803a084cbf500003c8036080047f00e1a88030080065513d11880560801c27016bc480e208002dd0d70b880aa08010c1046304829a03ed500046080008b04ad6c803c080093503503480aa08007450bfb5880a20557b4009c080177b01790c81d208001df0e88d8801803aab800360805a2900a3ec800608133bb0001b080200ae4700016203814000217074000586781b0002408018ad02ea28801801f0380030303f18001206597c005c04e4e4016808000893f0f5c822605a3c0012202849c00220f5fb8001a0806c2b005fb48058080d1e30043a48068080332501d9e483045e032c000810000710e480c800c50dfa4000a0800d2b720b40801e0803ff1001074801a148cf0000a080df1f00146480180826bc70001148024080306702f4548036080201d07b3788146080099b0902a48012,
  0x800c77067bc080149aa3c8001232efc4007c3e787c0006033db00258080015d05c940822e08015970047ac800e0800fd1000e08800c0800133077770807e0800cbb10c46c80520683700084080263b00547880b47ea1a002e20800295080049301590d00321c6ca80084080300100565080240641180016080038f9769bc80205c9f8c0040080311900282c803c20d8c400380801db3013c9c8040546e1c002c080033b00473c801201c0e8000c0807bb3002840837c08006d30036488050381ef8002408002b3d61e60805a080045500d8a48076080215f0084c0801e080183700270c805008206350004f480340800d4f01c41c804e0c9f60001408011150136b88016080037703edb4801260af38003e027e0c0012020948003c081981f001b50811808080a5007f20805c08004bd007238809026a7d80330080f5630001b88058a42878003c08006070aaf40801e08006a10051848048,
  0x860f110000cc801e4ac8f8018605331c0050080038f0facc480580800035080013d095f35045c03ce6400180806ef3003324801a080098901fe2080066a59440018cbd5bc006008006170236e4801808002a10505e480540bb9c03000004805a0811f2d0015288024080017508002690102d10082121b6c00d20801ec7013a5882280234d8001408002c5431750804008044fb0014d080b0081654100023080305dc25000060cbc21b00000480101ddef4001e080c2930007f8806e02489c000c0823bcd0003c480060829e79000278802a08002e304bc94800a0800eb90596a080680802fd100679080b4084dfdd000128800608006530029a4807808000b508008e90148850034080020b00f7148062cffbc00018081be990013f0807808132a1000220804608041ab012ef480080802d3b00070c807e0804a81005f18801607425c00140805d6d016f1c803c080722f0006a480d208025ab0034a8803c01a0e0002208230f9000174801a01a6f80034,
  0x80057700373c803a0800d21047ad881e60801e6d114dbc8230080051501b94c802803516c00127e5f280026080094f00bf548016081ef77000f30800606003c005008ea14000408086d100084c8012280000755b5b8800256133400600800c0700c95c802a05366000583f07b0002c0549f802500800025080008310a41900322d5d7c0042080002f1fa450805808001a504356081580276d0019808042830008c0831e0800b1b005a7480d208018eb0010a080460868dc50000fc8006051618001a0cd30c00b2080055d8eda30801e09cae4500000c802a14a5a0001e080e5930003fc800e080ebed000718800a08051890034d4800e080006702aea8803405d930003008133c70001b080180802065005ee0806e08291230002ec802a21721000100805345015630804808001f300f6c0800c22858800d2080377f04394480560800ceb1bc8a8810e08d844f000064800a080006108000c113c0690048080033b06415880a2,
  0x800eb954437880243943600090080047f00a480800a20eecc00380826a19000424800a0801297114f188032082422d00008c80120800b11004ca0807208374810006448066080629f0002b08024080031300c6e880340800133012600800208003cb00dcc480b8a78e6c005a0d6a5800381ce3680022080787700180c8002084620006c27bba8009c08001f700e53080cc0806e810139b880480801e0b0008988004080e2030038a08024084063900007885960800dfd0028b4821608000a308000b502354100189141d000660800241015c5c800c5e7a940064080023b01cefc800c0800ab5001aac80120bd37800080807e7d0005c88004080150500f03080800801229006b50801c08095bd0034f880540800e7d016c508036080a057000a2c800608168d9000228803c01df40003c17e3980014080457f0004a080a80825ac9000710800c7ef328009c080007f67610080a20ad33c0154080011bd3617c826a080052702bd408032,
  0x10f14c0002aa26a00118080023b02f610807808004430276c0801a0801c55008624802a08000e90438988052d0ca34009c035b74026601a410005e083aea100023482e40804f85001d2c811e4d1e70004a2686f400281513ec0068081bcf5000724800a22d68800c098f5980012083f340050080116f01022c80ba08004cd0198d080fc08128a1001ec88040080031d00e7a880503b0c08004e7f56c4000a0805d4100d938804224b49c00020802c9f08cf0080840fc3f800420b6ccc0004115ee4007808008e903459c803e081b9b9000400804e08092c500065c807646b5b8000c206820002a11ffac00440809947004034803008000f10103248052273d8002308f34e00016502f7400380800371009b14802816074c001e44b3f80108051eb804c2081dc1b00020480120802d4d001a40800c0251280020,
  0x80006d102ee8800c0804ded00ff60809009dc80002c0f06e8009418ab000020044740002e0818e9b0003cc801808033eb0224648210879f24003e080035500e938800c08001cd009e80804e0ecd44002e080010702eb78803e01ee9c007c086a21d00002481ac0800af302a78480a6080089b00b010800602bbfc001e080016708004a300ba79001e043fd4000e063b3000421ec2d4018c7f358c00049946ec007256a8e800140802f830015a080a224e6540058080707900027c801a08188090008f880820814ee5000204802608088cf0055888226081505f0001d480c00800b7b0030e4802c08214870000748046080114701b79880f208308b90000648384080ca730001f48046080017506d380800818b8f0001e01ed3c000a06c5a0002a0804253026d54808008036d100bb9c801e8c99f0000a0377f4003608000e3080015b11583100740806b870002c8800a6689040018,
  0xd388e8000e2ceaa400669377b000182afe20002a0800aab005f3c801276fcd800780813363000c388006080e93b0005a4801c080607300072c80260996380028c21618015608857dd00008480ce03a490001008002b32ac0f0816e06e42401520801b3b01add080240353f800300800d3f0016b8806a0476f4019a2c5a8003b808000ef08001af010b310036080163d03633c806c10001915c58e4805ca7b784003067b8fc00a80800a9702380c803a08003f51dfbb0802c056f78000c0842a07000080801c080028d00f738801e0832c81000054801208054b3006a68804801df58003e05fb4c0094db498c006e1a26b800a802af0800540d10e001140802f75004fd8813002f47800ce081466500017c800408029ab00534c80cc0a2bccd00000c807a08018b3054268808a69a4a4019e336398001c08077ef00672081380805deb019a10803c,
  0x8009770192408010357ae00018080099b032f10801a659b240024092d82f00003480120813aad0021d0802e0801e170041f4802008048a101f66c80189c92fc000a04c050002c0353c8002a0805d190005b480480800ffb0b740480602ad8ec00ae08018ad085288810209d51c0046027b28046408021f106ecc080b4cc77c80358054b28000e0801567026464800625490000220854e3b000204801208020ab105ac880327f9064001c04d4cc00140805125000d0c80346ef66400321e8f3800880f6168001e08009a323d3b4802c167834005208fdc000083cfcb0001208000970354bc80360945e0009a0801ea101559482280371f40234449b1404980800c1100c60c80140909aa1000014801808008e12335dc801e0802ec3000cb0801008097150022b080120825285000c548018021bac000201ef88003608001b16ca6fc800a,
  0x81fa2d0000a88014119930000a08006d30caf5c801211e45800c008050c901e5b8800e086fa330000ec800c0802359001324800a4ec87000fe0f6a3401c80809cd900058c80940806947000f6c808c08011a700254c839c136c84011a02169800461e1e2400540804031002fac802a0800be9019f50802a0266340060080005905088c8014115534002a0824bc90002808040080795d003f00800617460c003007050c000c98277c00080800af10022848022080017b0fb8688008080314b0559d8803401afd0002a084450f000444802c080560b00079c80341857cc003208017f5024428801202258c0034080029500a08c8018080025102175c800e080167501df20806a027b4c003808024d9007ef48070040fa401ce1f1a6005ee086e5ed0001448288080008b0200948020028394000a08006f70fa260801208726a100012c80080803fe9001214800606e3e00030,
  0x80048151870081260806cfd0007a48020080017500c2cc809c1ede94003c08054f701f144801601bd98001408059ed00e8f0801c08000df0536888054085394700003080ba33dbb40096080b111000ff081fe0801b9d0013ec804e0800d55002cb8805c0805e0d004a608018052b1000421d89f4003cb897b400d6080142100e3b880d20d54d4005008008710025b480a066a0740140080102132bf3c801c080007f080082301d0f5002608013eb03aac08018080004f08005fb04cf71001804406000ac08015b5032e388032080016f01cbec802a0d9690004c0800745007c688014083738d00065080fa0d1e1400aa080024102420883e8085d53b000228803808071330030b880c42ac6000032c3418c0016080b2f9002730807e0800c0b001e24805c08008f908762c80304e9c44001808000c7080060d019ed5003c080007f152144806a0800071034fe080c008001910a06e0804e0387e4015808054df00073c808a08002870500008004,
  0x919408004824437800c6091f0c003c0800a39006064806443875c02d60800223655200803e08056f30055b48030080163300d07c801e260798000a0800355af9cbc802a0800fb314b680802c1cca9800580a7ec800bc08002d7065e00803c0bff680040080085d001b78813e0804325002154844c09c294d00001c802808007db17363480620800259080037300a46100120800e5700352c803c0800b9300281c807c08001250fb064800244ac880004087540000601c0a400aa080024185eaa0801c82fa8800020be621300000480fa0809eb3001d70801808009a9001f8080fc082d9950009d8802c08005990195d080180800cbb01790080a64a3844007e0801e6d1054c88086a4965c001c08004634ca85c8098094c16d00002c80f608000e919aca880220800f070214d481a00664540162080030109b1b0c1980818895001120814a68c7c4004c08007d3781044800c087b0400180e66c40036,
  0x80020b009f78803808009ef06330880040803dab0064e0808c080032b006278800618f344002a01bec80006082e9c90001b480040800fa7005c04808a080335b042cc0801e0806e7b0062ac80267a301800460800cfb045d74803679ac40008a20a594003e044450004c099828003808199cf000278800a24b0f4002408006530156e4815c042b7c019402c73400a00257640152080055753c25880b208000650374f4c1380804c610024cc80500329ec004682363802d0081d813000078803c022a10000e08000fb017f74801215b2f000b20439a4001408005031128bc80120806fd3000200800408005990d05a8802008049b50003b8803c0805f770070c08018080050b0f1cd080040997d7f000018802608005b3041cbc808a0800b237d52c8801e08027ef000f34804c0a337a100000c814a08000ad01fd40819808228a9000ed080c008015d7006ff0800808384430000808030080099b11ada0800c,
  0x78c58000408024a10050d08038088691d0000a080120809efb00052480dc2f47ec001e4707d8000208009710341fc800c080a3fd000b9c804c3b1cb4001408632a70000348072446068001c0803ec503efd080480800d8d4de8c080140545f8003c08194db00016080160800e57062b5c8050081b647000e8c80281fbc8400e00800a670f6e0c82e02ae7cc01080527940098085409d0000dc810608000970800133027a6900200fe3c801a201baa4021e080a3f1000ec880180802d3b001828803408023530ca2608026d07f6c0048032474002209c3c000506cbae0003a080e8db0039fc80260573a00004043d58005a08023b103ede4802c2e5c14002816e1ec003808097c300034c807e0804193000410807022e51003e623cd14009a0800593326730810a080497300f24480de08041ef001760820e08022b70081b480e0089a6ed00004c8012acb7a00004,
  0x8005f3088860801408001f32442f8803608017bf0032cc8286082e97b0003c08014a42c48001c08003971d472080060801ddb09759c80560804e4f00db388216031c24006c0804a1d00a40c808e57d2d80032080169701415c80040800bdd01952480a208006cd085548803201bcc4009a10df40007834f95000f8909a60001c08004d54d587880182aa1b800307573c8000c22c0800074080040901862880de05e66c01921afa98002208c8bb50000248020a03994003c080033b0148ac80640803e8700047480540a3f37b00000c801a080015dd32cc8807003ab180218153b98028c66cc9001c2486cb400140801ce1003aac8052080045d1d9ee0802a6abe1c00247d8f5c000e135c88000603122c004035da8c00720823b8d0001f8802008044bd00be28801c709500000608000ef080025901a19d002c08023f901bcdc8060080366b0004648042,
  0x39088000a01e2dc001a0800e35005b7080720417ac006c39b23c00840b76dad000004806c64ed1c00ae02e3a80324035bd005ce080078b5018dc804a0800ed10277a0800a1f6b5400020832d4f0000c88016080cac3000234801e080224b0019e08014bcf7380010080195b010818802a08f607100003c8008535f1c000c080483d0045ec8004080801d000624801a080055d005320801c0800e1d011c28803808003fd00d1c8801e14aff4011808000c10d5c2480243ed564005a081938b000e1080c808000b557ddc08028091d70002608392400b802a024003208004d500c2908250082fb970001508038080020b157fc08022080201b0008c48008080043f05e234806c08b68d9000014806c08002e31c6cb4824a9d55e8011408000a72b7a00802c080015b08006ad00c8f901da08008cb060fec800a0f86a000140815faf000bc880347dd390000c7f3068005a445d640012,
  0x80416b005d70801ccab0a80002133b5c00520800ad901a070800208116450005bc8012080028108009890069b90024037a20004c32d5b800c8019c8800427fcf24000a06c2a0001e1865dc001e0800fa7028ed8808c0604f00040048bd0007e09d1ac003e0800125080026b09fd490024080352d0009d0804c0801e2f081ca8801a08002e3080034700d8050004085c4f500023480d22096b800360800191026814802c0446fc00dc253674034e080276d01674082b40802ba500179880220800199009da4810a0ea880000a276b7c004408008270b9044805a0801eef0010f0811a080137b004de4801208006175a68a8806a080a0f300087c800802dd1c000c0c521c004c0838c950000b480200329fc00160818a31000dc8805a52c92c00600803db5001dc4802a060570003e08413db00029c802208028d500fc90800e0822d690011248046080d4e70005b8806e080239508ed2c805a,
  0x80d0ff002788801c08009230d78e0801e0d7b8c003e080010d097978800c7e54b0008808018551d2980801a0800b993e6c9c80d2080008302c75884e608014a10109fc834208002c50bf3a8803408011ab0a8db080380800223a0d48080160268d400c60800a9f01222880180800bc3003198801e08b8dd100009c800649e3f0002a080187700dca4803c080146f06de6c80140ce0bc0034084968100017480420be050001e06b904000c02cc1c003808077f3001f4c8004b1f714000208002d708002f500c021004608518630000cc806818dd0c0042080062f0f2840807c084deeb0000488006094f30500000c802603c4d00028982f2000c635ada400c0152c040026085cd5b00002880400851bbf0000d8804a08005a7cbd6048070080028713644c806c08015f70069cc80ae02286006a408269a1000068800c24fbc0009a2db1cc004804716c00620802c35001ac8805a080af8b005594802a,
  0x83b7800ba1ac924001002f6ac00080803a1f0154fc84da0800251022d80801817ccf0004e4b84d400300804f9100832c80041354bc003608d4200048080654d004bf080c0080026b0132308014080023900d208802a03518c0046081f52300028880d802afa8004a0dc73c0022080028d01584080060c7fd400d208008f50048908080080013306d210803c5eea7800520802e7f04fa7c80440330ec008208c41a5000048801e037d4c004e1860f000440804937004928807802700804800647a80436080505302eac48002239308004023aeb8002408001bb2111a0801e0800dd5006c0c800c12dbb4002a1616e8003016783800140803c4f004ed0801e08028f704c9c480120800c310049708028168780003c08002e70284888020080b1f1006b48801c080001f08003470748b1001e052ddc00980806cf500023c80660876d0f0000388060,
  0x1aadc002208007ed00e0b880020801645000f74803645b5a8012688eca4004e23735000340800ffd580c088134081b803000dc080180802d4d00e5f080042f3ef8003c0801381323790802a046f8c010e0800d87002760802c7c27a80010ccce2800680438f80030020108030408004c101ef3082fc8a0e48003c986500000a04814400140801afb025ab48006051b48003c01a5c0001c2747b80122080065501c1548066080010120792880a008000350cde4880240800fa15036108018670ec00008080007f08f5f080240800511308ac880220e41d4000c0800f40032dbad4800ae0838040060944b4c0022080679100094880420803b530032048072080051720082080180801ba706c330815608000b302415c80bc08068ed00164c804e0f6a9000e409ad98004631017c007e0d57e0006c6510180038,
  0xf82680038093bf8000a08002ef04d9c4801a080052700cee085400800e090030e083000800409083aa0801c0800f53003f4880080ea4780018080103904af98802e0804705002e5c805408000ef32712c806c080162500d94480303077ac001e6d5cf000929986a4005a08204eb0000b88028080368f00733880180800259042eb8803e08006fb0d906c80223495d8001a024d4c003405ae1c00140433cc000601a368004008003a90041b8800c0800b7b0019b0801808003e50f0480806008099af0033c08042228684003e31f3c0001c4da0a8000c08008e10060f08014080210d009f58800a0800c6d027d74801e3b7318001e08010c1042da4803c080a82b001b8481684aa4a4046229d45000b00804c0f041e1080cc44ab18005e3afa64020a0ff438000c080009d0800305016d11001a8e6574001823f764003a0800329007ff880020800115019ebc8024,
  0x29c064003c3b070c002cc58b5c000a080078d3b1498800e080129733f2cc801c08004cd0049d4800e0807091000658808a080c49d00055480300809fb300439480f409573c00180800bfb00192c803e080098915fb80803a0ce3f4002a6e3e08001408030df01c39080220802d9d04c0d4801a08002b30c9ec88016b707bc00240b9fac0006b47818005008471770003b8806008051c101e39880644078b0001214be8400b4080134500dbe4803208008c3099f80816208005f303b314801208006a1043918802801e7f8007808005fb01f5188144080986f00021080ae106bcc02160805d65000288820611957c00040a48a400745518c4000a080046329155880320808189002bac8018c65044008a0c6f1000ca08009f7006f84802408001a517ba4c800c0800e5700260480500802e79001fdc802401eafc0028080abd300294c808cb45524002e0304b000cc,
  0x80406d0299ac806ead9d80001608004b1041e74802636d16800060c705400c60800eb71891f080063620fc0024080028d023e1c803601a930000c0aee48001801ca3800420806be100097480160804e0b0036a8805c14540000062447e40012080023308007db00aa31013008010b11ece1082fa033ef40008080184d06823c804e942b900048027640001c0805d4f00cfa8802a080183b055c7483a208023b1073770806008035990184508002080055d0035d480780330f4003008002a10e353c80480806c6700166c800a08016d9002238803c0800059080021d35d54100800518c00042071cd400723d5538000a08178250018cc80540ad5740026084be23000050803608034550067b480600801b37000cbc800a08010930485d080782279a00008080384b008b908018021b200084088834f0000f8813607c554005402ad4401be09578804e6080834d00263c8010,
  0xd4f7e40074080a91300af3c800c0840b2f0001fc801601dd600080c32d20002a0899ea100001c8088084274b00003c801404ae0c00820d6dd0005a080028700693c8002052048001207b94400223d0830000603ad7c0020080fbf3000484802e1ed848002a0802507001d4c80025565d0003c05ca6800e21000047155b2c801a5f4a400334028b480122080d15700011c80d80225ec001c08001d30d0af4802a183eb8000e080481900ce0c80040210cc005411222400620813edd000c588388707aa8004208025cf0bc8a48020084536d0000bc802a0d8ee000a8082bd050003b080422ef55c006a04fb18002605b934005829ca84002c02421400360800fbb000ff88042080080f074074808808000e90340bc805008007ebc481dc801c08c844029a124ed8004e0800eb1049a1c8128080745d0111f48028,
  0x80391d009d68801a3aad8c0034080001108000ef4f4ebd00660844800096080015d00cfb480200825caf0001ac8054080181d00fa548016080013d08a0c0803606467400180865db3000024804a02d590001e728a6400780800e9512b194801c080b4b500378c802a08001d301f6c8803e1bd5a4003608000b5014ad08084632068022e08005091aed248534af9fc401621362a000d808038470154f0803601f22c00102639dc000c085ea4b000174801e1b9870004808080d7000fc0800697f28400260e18a80018080032902b5b8801008001bb03bc28805a11aeac006007710c001e0800139080015b0110e90030236da8008a4ba4c400a80a9fff300000c80480800a93a9338c806e1a04c8005a0800b3f00187480a8784ebc008e0291a80054080014b0a2390815e080017f07b1dc845a08018a70018008054080096b039f78800808039b30402b8801c08065930008d08042,
  0x80009779e5a0800eccbd2c0060316e4c007c080099b034c44804a08035b70483588108b5ef08012008000491da5d8805e0800f950922ec80420a5d98000c0997b000380801645000ee0800438ff8800244e2c10006685aa0c0018080110b002394801e080191501a898804208000b301bb34802a10e9c00084069cd8002408096a1002a30803c080448f0003488050026048034c0800757087840805a757e9c004208012290014288002080115f003b5480280802597000b34802008358f1000074805e0800df3066df8801e08000fb0127ec802a281ec8000c0804ea10089708012080076d062c64800e26a350002e080be07000c6c802608009050e3408807815512800e20315e401f463d304023e080007f01c7d08068080004f0718c0804e86da1c00460368580014033770005402f7e8004c11bc50008408006230070c880620821049000424817e,
  0x8003350b1e148112080649f007218811a0b5c2c004a01b31000180801bf7002840808e0894e400740803d030005b4803044300c00160800d3d32cfd0800cda4b2800260800337016bac800c0ba094006a12afe000141068e8009c43a980002808026b3064bf0801a08004070728e480ae0815adf0003a082220808e6300bfa480b208013ff01a80881c8080610f0004c8821c081c4db001b9080801102300078080179f00be40800ad80084002a03ef88000608079d900021c803e08001d335f170804205e57c000c0593bc00c604b7480054080059306e080800a080024b0800287049cd5003c080161301d4e4808c01b2540066080fcc5004250807e02919401660803d7301b6d880241d040000080ed890004608506510000fc804208027d10006608072080008906d584825a0874bdb00009882161561e4000608003290a477080f61532a4005e0840e710001388024,
  0x218e4008802868c005008cce6500002c807e2afff8000c0b654000123d2a84001c080be75000144801e11c3b800141203800070080016f05bc20803c089f5d1000078800e0f614c004e8b3310001008050830020708086080002f120c7c80060a8e78023e08000ef018b0480780810a1100090c80080805f3b001acc801c080410b008f64803c080640900134480861cb20006ba0816b8300023c812085841c00285a0ef4001e0801b590060c08024080059f00f2288014081183d000110800a0385bc005008023bf0011a4803c18ef24009c18d424003a080a9b1000378801208000ef08001cd07acc5000e33db380004080134f000e708014073b380016080739f001be48090080274d00e334800e0800dff004c60800c30225800581e3e880018080680300988880a80804a41004998800c0d2fc0008407edf800ae080694f008874810808001f7097ddc83f8,
  0x8094a500b9288030080025f0131e8801402aef0005e0854c4004e080081501cbd8804a035f5400460800683011f2880240801e7106eeb0802a0800eb700cccc806c08157e50025bc802c03830c03ee080009708000e901df11000e68891c000a0a12800030080044902976080603f46e0005007c84000c008018df00154080e4081aaad001828801e08029d701c47480e83f2ab400181ab2fc004e08010514d0ca0808011486001a204ea8c015817b34c0010023004002008023ad01e76c805e25a4f000741c7078036a7e2484009c21ca8c000c12333c0042080033500ba00800e08005cb05069c80ba082358b0003d0802a6f4fb4001c080012503ca5c802c08039fb048bb4802a083a0c700005880be0800d8100539480aa081580500018880b2084088b0001448038106034002a080161300c1c0804e95a1ac00c40800d4f527f9481fa0334280012,
  0x80019101f85480140800c110c0ff48024080b6d70003d4801c01ed2c000c080125f000dd48014073b0400be1357e0003e08099cd00cc2c80b21edd40012215a50400180803d3f00244480fa72367801200801aff1c873885e2080c3c700048c804202a09000420839dc002c08307670002148010080214106ce1c801e08009ef02992880081a2a78001e080035904d08c800a0839e21000198805c1a7e80001e0ccd94004e0802a97047848800a080092300264c8002080565d0081b0800c080c2770023f8803408005030158d080c808003d100a1808088d0de50005c08000f1112928803c083c1390000408048039f5000120801a8900091c8214081098b00104480420822ad70001e0805008007ed00ab408264155e8800a80800ae576f5e8826a363c2c002a0800ed50023008028051bd0000c0800c11005ef8807808039af02fec8801408003d7080095f003c81000a08006df01e8f480849fcf240006,
  0x8000a3080011910d0b5000c087f66700001c80060803cdd0033e0801c85150800602ac7080042080098500747c80300829afd00009c806062fa9c016e080887b0147a884221e47bc00880802f5103c1d480c80992a5b00001c807e0a32c8005a0800e7100bb1c804601d08800e60f611c0078a247d4000c4c568c001e0807039000f988016080e471003f54805ad2aa58005408023a70050708018080038b008100802608001f7050c6c8054b668fc001c0802ae30761f4801e4c9ff800ba6c5c940002084a11300032080281f1fd0004e0804a8f00432c801408118c9003a7c8064042c540482080004909d0c084ea08006a300891c80127b19c8001e0802f41002f4c805622b4a0005e06780c00021118e00048080064d1b8e70800a143634001eaa52c000207ac4800024080f0bb0001188004034c50006c080260f009798802004c648000a,
  0x805d19003290807018585001fe122bec02ba080946300d12080b20ab32400ae0800287067fe080f808007370e26908006228dfc00060802f0b002d8880180804ec1008d38804008012af3846a88020082a2890000b8804e5c446c00280fb63400a808005650031ec802c5a49cc003c30c14c006a08002a10f9498800e0808eb1002dac80b20424f8000c08901000182b1640003603aa7c006021bcdc00c86cf7fc005208000c508000e31fcf21004a080084100dff480100800cf700623480c0080230908bd7c802008037a902c3748088080e7df0001a481ce075240054c08023270031f8807408010e71bdac0803a08007db002d6c801e0800c0b06219080260804a570454fc801805b81c001209ded0000c0800da35793e880060808c170001cc800c08003a9035e4c802401c23400780802f09000d6c802a0800de7010388800a061a940126131c280054112620000e,
  0xce9064001e08002cf0077108008080013988100080060c6724004c09c14400200338e4006405d06c00a8080469d00c15c8032080a8a90003208138082a1210002508010b4597000364024ec0042088f2000c20850ae50000bc80f63a141004300800eb712db30803c081567f0017e880800af27cf000008801008039790722288042080137b022164800808007db003bfc80180801da70031cc80340803c8905063480b0080010d1036dc800a08014d5055fc8802602d61c0010080696b003e34801825b5c40054080138b007fa480562bce9800460abcb4100000c800c080539f0004ec80620800bf5008a4081aa09b58400069f7ea0001611ca8400140807415002644802e1b4170005c333448001608003add02d4480140801849008984804e080e41900020880640ce7c0005a5450c40078acf134006e0804289016e40807c0800be101843880360800049341a9c8176,
  0x800d3f3ddf78801808196b7001e5880100e8b78008a4fb264008c01db7c002e16029002be023ba400905f64cc003c1e03cc00080bcb5010000048088080403f001d34803e081e63d0012208004094f0801ee14462c0042081b4e70001e8809c080690d00140081d47eee180106080001d08002e34069ed0066080094d4a0e808006080a1a5001d7c8014087b4400460802911095640804a08001f700862c80240800c2f06d4cc801830f35c001203fd90001e080116300193c80c00da0a4002e080b9b7005478801e15f744003e081e4e50006408070080007f048ea081c8080481d005e5080b0a8e830003c080135d0066e8803a22a2bc000c08020890405e4800804052c002e0bda800060088dc190000c081ac080013d8e1fd884240830e4100006080b00815b890014c0802209479400b60802335000890804e081b2710000d480108f478c003208036cd0021508052,
  0x70a3a000a40fa6a800c408001b1d966b0801808015490160e0801a08bfd590000648078080836f007c4c80845396cc00b4021ddc019008002f90af494813801ce54037e08002a500c9008110080591b0204e0807801c750005208931c002408001b101cf2c80360588780074080e5210013f08046704eec00d808017b900c474802c080a745000fa4800479047c003208e471300001080060513a400f6112c88001e05582c00280800dc900333c803003a5e4000c08013810149dc801a27da8000041e3d08001402309000120800b2d73b9a4807e15547000107ac310014008030710007708006080007f0800301034c4d00704fb4bc010a024fb001ea080059f058a94838005decc0042080009708000df76db59000a8b5e340020082738b000094804259be20001623364c006606b8f800023c08e400100800745c33da4800e,
  0x8014330549b080a208147e3003814802845b5a4003c06d14c0230086f13d0000c480e408003010071e481fe0804165003460801c08003290075a8803c080013908003b3034e91014402f448002c18e69000160800df30014dc803e07b988000a0850777000054801a0812ddf0006a0802e0802a6b030dd4803c080060705450480140653cc009a080101f002e50800608002ef020e148006a88b08004e58ebc400180800025080011915b2d50006080014b060600803811f47000400ab870001469ed98028208142610011e4847e08000f101d808804e85b1bc000608009250023408014086ee4b00015880a65fa744002a080074b00592880d2080496d00780c80200e993c000430f3e4002a0801afb0036d88032080026514026c808e5b28e8000208203330000f4801208003df0f4e1080a09838b000020808b930029e480180804d1b001664800408107c30017f4804809f592b00000c8062082c8f700034080d0,
  0x1423dc028e166f180324028b20002808006791786b080420379d400060210c00072090814f00005480060800e1d050370800c0808cdd000a98803808020e7062218801e75318400180fe4c400160578d000140830cfb000068800a02aaec001a1340c0004606624c000e08002571ad238803a08002819c069c808415927c00360805afd000750803c08010510f23888018080050b0323588048a6a3e8001a080040706af54800a64b45000c20809f89005d448004123654001a0456b0016c080033700b59882e889cf5804b80863e950000c8803a08000650800751023acd00362143f8001a01ddec000c08001fd3634f48018080c47300469c804e08033830020e08030044c000034056988000c057780004208e38c000208012c10033388010262f08005c080151f00d8e0805a2222fc005e3e46f0016e080061101a7848002,
  0x76fa00034080094d0ee638812c080010d0d0b6083f60bcf1c00262538f8003c0802e9703ae70804e0800053080024102be1d001c2345f4011007880c00e805c03400200aff9c0058080e6210021b4802004802c00220800b512fbcf88066082cc1500021c816808012b3000bf480208f7b9c001608003479f05d08012297954001aba1928001e037cf400fa080018d4e0198801a72a8a4002e080035501c36880680804d330057c880cc080085100487080640409f80068086e26f0000f8801e76b85c029e046da002ae080098504c88c80e80800a610d401c8030080411500813c811a0801ddb0041a0803e6e534c00580803e23012ad4809eb396780006034dbc00123004d8003432a7e0001808007c900ee508024363ca8000e8ef3c4002a028f78000a0fc33c00182a726c007e080174122e4f880444a76500336,
  0x5e317c00020801d6300b7e8800408112910012f0804e0800665392a6c801402d03400104ae7c400020d0598000a03053400a20803a27035cd08038144e800088080122b1574708042136d3400020802aeb0005f8806c08000e301c930800ad0947c009e028cc000360330dc026a080042d007a8081f62882c4000208009050320308010081e8b30004b0800c0807603000f1880840800277118650808c02cd280388082f3e30000a880480800f0b018498804e03444c005002e0fc004608046f90024f0805008006ad011dd080460f30e4000c08008214cbe7c805a0802773028758803c238f200020080006b080016708a32100120842817000064802208ee78900001880140b55d000900806e33000e50814a9cd234016020cfc400da0849dfb0000e8804c2740b00038043b20005e0800943090144801e0800397042e58801214b92c002613c928006c,
  0x30e15800160801a6b00300c800e08007cf012ce08046ae77f4002408003fb465fb4801e080062f009ab080360890b170000fc8012062280001a12c3f4002a0803a15005bb8803403de30004ec7af4c005a080240507c74086d802fd3002040983e80036080021d014e8c80140da83c000c92ab3c002e06798000480800d2b012f9080383b5a800040080022d017a008002080025700833c8012080030102d35880847af890002801db80006808024f5104db080cc3bbb38001e2c03cc00300e0e84000a0800043080006d06d4e90026021c4c004208005db126cf880dc0800b93024ba0830c0801b7f00e6e880088e0bc8001208006f1003494805a080332f000be0800c08004e1006548800608eb1c00160800aa90ae51080440800f4708b058802a8816840090da55f4041e1cdc58003808004bd0451b8801c0800b2d96387080960800ae5329bd48024,
  0x80116900147c804e030e8800240800035080004707fce1009c0bc3280042080018d00a3d4804847532c00bc0801f851012c4800c9e9f74059e0ca698001808000ad3c7c088024080a3b70004b0802c0818451000458803008001f7cc8c7880a8080156b0051b8805a1efba4012020a37400220800469c577b0800808000652411c08022080018500ec648036082ac6b000090800c0372a800c60d2d8c001ecbc4f0000c080092f6f2d18805c0f7ea0007e080121f23f95c8090080095f09187c804618e8c8001a08244450001e4801ea3001800280807ce50046f8803c080183b1bf6008060080055d0ba0c08092180a4c0084080323508e78c8588aa0b94018c08023e300154c806008048ef01138c8004080069d722904814a082f2130003f08012080034710ca7c803232fd280030047c98003a20ee24001ad42c0000280804d8d015ed0806c037b7800122f89740026,
  0x869214000e080467b009ac0805801a250002004de10003011ba90001c1407a8002a04f1ac00120560400086ba1c8400960800c830014f88012a23224008e074808005008034a5012998802e0801877147e7c801e01ae500404103a98002a08000b308001f30aa885006608002654f7cc8800a3cabfc0030263004002a30e9a0002012e7e0002208007ed0050ac8024065754001a2b7aa0001c08000b30347e880140809023000a40802e080a52b00aa4c80500800515005c54801e40e83802ce173cdc003257593801140800779002b60828e02b604001c20b6ec001e5b5bd0002a080008303a4c480a208002b3092a78808608073c1002adc81740801a03000dac8012477b2001140801cf900279880300806d9300029880160803199015ec4803c08058f9017cc4803822decc0016a1e4b8000c05e8c0001e,
  0x80655f002d888040060408000208003f5237284807e0800095201728800a08170e7000fb48054a368b400420804c7f0008e8800e09529c00600674e400300805cdd004e1c8046080b23f000390800e080195b0018f4800a080615b00c900803c080146f0d1b98812e080d9ff003f94820208000ad08000b502827900c82ecbf8002208025ab0011f48032096d039000010802a9ad62c00240808047000e24819002a2c4003208031910171b081f80800dfd0023e080f40809ce3000798800c0800d690277e08098093b9590000108010033b70005608016b5001d0c80040801fa506c8dc800e08000970307c080340800bfb1021688026080289700172c803c51a864000a08514f90001808042331bb40006d8cc90003808359ff00028080a0080020b016440806613c944053009c271f00001482bc08cab40020080032b76007c8010080043f4929cc80b4168bc4005012304400700c330c002c08009852caf348010,
  0x800337064d44806c4120cc0028025554001e0809127001ce080d4081ea45000ef880125f5894001609bfb8004294571401340803e3300d57c802406afdc0040019bfc006e080036d6bb1c880161294a4023a26fa48057608051890097d480200838273000064800417f69400740a151d9000014805e0800029080004912276100300833d490000c08060c5280000144fc868000c0800805062fc080041cfa8800320fd2d400040801b5500555c800e4f6cf00048730160004e14582c0024554b1c00060800815063130813c08851800205708480012056c84002a099c80012c3ca7780012a6bb8400340801327001314828208074b100238882fc09a12000e8080085313bc30802008001df021830805a2580c40058098ea4009608006798ac000809e565c1c01006a725c00720235e00014,
  0x80009d023184819217c7d801f84823e8013216f6140050bcd3d400c4080018d03d82480260814a9500013080183572000006654434002a0541a000342b741800622caefc00227b31b0005008001998a233080be08000f102fb2c82a22793d0005a087c8b900002c80183328e40064080775f000aec80623a1920004802b150004216276c000a08084f7004e78803e61789400580801ab10053dc813a088586700015880463a4604027c05403c002c0824bf500023c800a033588000c080136d024ff080140801b730019588004080033787e46080d208005cb00ca8c81048484a40202080e9a1000150808c1adf0800060861c400063e3680004008000df08005d1016e01000608001c95153ac801208009ef078210802408010af20f5c8805003a288002808ec6470000188054429b70005c055358001e02809c003c,
  0x80022d3e170c809c08006a100cf44803404b63c00060800cf10030a88050081b9c50005d88054029ed0000c080224f0ec7f882520800b11248a4481004505f4010a12fac000b40802719005d9881de2257ec00c80800cb5024f4c809c08119cb0002a4802e08026b304fd588012282c84005ab49de0008408005991debd8800201b62c004208292e1000b50800401bca8000808019a90ed69880589327a8000c0800251016ad080a4085a1c90000888004080075507236080a4080b2fd000278808201aafc008c080214f05635c80de080085f00e8c0812608000fb36e9a480d6b2fc680122082121100021480c60800d8b0112d8817e0804831009aa48074080137b003b6c801e08026f500495880460800281012c0c80fc0802275112d1c805c235dcc0076058c50001e05463c0036139c38001e8acda40050080095f00fbec80100861f4f00003c804a699b0800580803ec5000fd88096,
  0x198be80006023394001e08058d300c84080200800b7b00cf80801c0587b8000c080325d021390800e08078850063a480d003e55c019a081737500074084f830e8d0007c08b5625000018809c0844aa30002a0807250daa4000274a6580022080c77500051c8056080ea7d004588800408770e90000c0807426801800160803d210117e480120806901000e8880080800151080033501215900040800bb9020970800c080001d3ef77880560360c40018bb976c00a0066f540018080378d00303c80482800005d7b7dc801e0218400084033a0800020e7c2c02ac08067ab00056c800a1d01a80006080559703405c808009e734008e2da0e0009c0804fdb003b88802a0addfc01c208e470018c05e698003c080035f00c780800c080013d06745880321c726c00be08071e1014b68807a08bcb7f000094801e01aee80010835308000e082f84000c,
  0x327f400180805ea5003d0c803090752c0016d23c48003c080210d04941080380800529003fe0801e08079ff00070c8016200b98002a08006ad002f048030080045d95372480800c6764b00000480ae0800295080060d007b09000a33c75c005a96e8e0002434c878001808002bd09f46880263094cc0016b5edb0005a610074000c7568c4007208039eb044d00805408011d10b6ef880060806811003f3c800609e4c0003008004bd3302a0803c21cf180006087a06b00002480020803f410288988082094122d00003c815e7598380304086571d000030806602eee40014330f640166080006b0800269044311008c08005e70c16e8807601ae14000e81ac700132042e3c013e024ad0000a082848700017480681c754c0010080481900a3bc804a080285b040f2880240802ff5006830801e0800a8500e834800a19dbe00024081efc1000fd8802608053470016348082,
  0x372254006a080051103d980800e07320400caa53ff0002408005a70128b88048080031d00646880425029bc001e0636d8003c028bc0000e72eac4008a598670001203c394004c86114400ba08044db000d2080bc0800c2f001ef8800408020ed09d3e08006080576d00d6a480900800e21108804802402c12400500827b75000ca480ca998b08001262f8bc002a0800a3903f0c0800e0804b59000e44809a0808f7100063080060809f3b00027c801e0800139011598805408038d7008880816408003a9041cc881fc16df400050080178d001be08100081fdb9000420803c1459f800660804751005ba480020801fb50b22588012ce9f8c001608002cf1db638801a0818abb000374800a0814a6d0015c0800208281f5000604800408043af0031a4807e080044516bf48801e080480702628c814008940400dc08007090b7714816a03187001aa02ed1402760a71100096,
  0x31f518003c08001250bc310814c0fea68047298fa24003c080728f0003cc800c0800b110121a4800e19e86800220800b03185454802a08005957708b0802636c50c0016080166f09e5c88006167a9c0026080bea9000160805201f11c0044b65ccc00060801b9d0029f880060a2619300001480582a10bc00140804d9500041c8054080c8e700014c80f6b55e9003244ebf1801908480e8012808025730752488142021f8400180d1244009c080001f085d04800c08004450800851004eb5004e0800161080017b0e6e390044080392f0004908052080004f08001eb03708d00180a3b3bd00000c802c227a7400723ade40002a080e1d100089c802e29cbb0004a389a4c001e080090701c6c0804610001330902ac804e08001c9125c588044080002905771080340800905002568801e40c7dc00745de8ac004606d75801640ff4d001f2080cc1d005e0482280800455008ce481d4,
  0x8655a500013080460800a6f04587c80543fa524005004d17c0042080299b0013a880900803e87001e0880160a0374001e0800065028350801e288b940006034e18000803483800700802a8906ad88801208010030139ec80cc078d8c00306823ec00aa080560f0003988016080260506f8ac85a20800683003ad88184080022d01e09080120849f370001a480120818805000138800684e03400060801df91068f0804e08007b5001f44802013987c006c080944b00bfe4801808018a70033d4805805ffdc00120806ef900073880b623d91c0030080491f00f25c802ad26ce8000c146660006086afa00028080004f203130805a0805921003edc800e080028705bd00800a080422f0004d48024147a8c0006370c6800564a711c00b40801945003d54801e4107080192b3143401a208000c708001df0122a1000808371f300059080960806c190016248052027600000c,
  0x2872680044b31b800048067c7000540960080006d1cf3c002e0800fef212be08020080582d0017e08046384c9c00020800101017ad0801808001b7503260800c0814c2d000118808e0803e57001d0480601ed704007208027b30ec3b880201298d8003011670800b408031db002000813808370c7000070813008005090034b0807a0808b0d0024f4812008032a702944c832a0800e35153ed880cc02603000c40b692800ea08001f722398c804408038e100e9848028080085d0127148054080d76b00048c80060806b7500025880080800623063958805a1afb3c0016148ae8003008013070031c8803e01b88c00961f3f100004080836900028880300801aad00e8c880b60cdad4005803615c013e0823a2b0000f080b6082d3c046082e1ec005008743c001c080059f00873c808608001f3014020804010506000140af7fa900000881560307b4004e,
  0x25cb800240800053080008b0b3de10010080017b0e3580806e0806965017d2c801c0800761011d2480020800d2d02c0d8804805cab800100808641001038800ec02b94004c960b34007e20c1a80036258a5c000e08176cb000580805a0538fc00160838a4700006080263c6334002e033078003808002d7149cc8810e0523e4004c0801ff300263480145246bc0030185cfc0016080083f02ac60806801bcd00370080002f28ad90803608034af0043ec8096cad2c800fc080229f11a12081fe0800139013b3c81d00b30fc00060809a4b0002f880040800623003330803069f6300044081dfc30004d8805221aac4004844709c0026080043f165578801e08040df025dec809c2e10d4000608006df003ff8807243b7c400a616309805cc03cb80002e028f44004211e8600066080383300078c8012080327701617080480802e030025e0800c,
  0x801e71034e68800a08002b300c51c80480800d0100627c808a080700001e08008e90fbc348008168f2c001e0c7d78000a0434ac00f00802d4901704c802a4607d000300801edd01f2f0804208016f70017f4801a209f68002808001671631b88048237e2800f233767c01080800b2310649c8046106c98009008007eb002f2880300816f51000f78805c08000d301a48080300800be10141e0805e083b4b900014480181b63e4030e8d65a80366440c3c0096080629b00c620807808004fd014f508030355e70003c0800209772e38801608003d70b4a14800e080138b005b30801c0800a6f053aa8803c0800a3d96c360800601db44000c08009fd00443480780802ed30008ac80300825a8700036c804833066c00080802ba9041c14801e0801db30009d0802a080043fcbab24805208005570895c8802a0c909c01b26b522000704f5d80072674e53c00180f1a34000e,
  0x83bc40022285b10003208011d102642c8064081280b00123c8020080011908002ef023d7d000a045b7000aa4bf86c000a0800151044c888018082fdc7000108803c080001d0e1180806e0c70d61000004803c17ab8c067e08129d300037080ac080042d01108880020810399003c2c800a08000df08003d10414c1000e080001d0d144c800ace07f0001e0803dc90042b4805c082702f0000dc803c246bd400ca08bb0010000308020031190002e080015d1a2b248054080124102c3ac80902d3dd4002a31aad80084090bd00006a880ac00481706c400120802395016fb0801a0c846d9000004803c096541f00002c803008003a11eb60c80249de55c006a44d3a80012454dc40042080006108000f17c41c1000e0d33cc001004038c00ba0800d8d0d0bf080ae08055e7008c34807408004cd0035bc83fc080b9a700430c80282698a4004e0840ded0002e8800c0800ac1001d70829c08001750e65b88030,
  0x80564b009738801219161c010e080e903002f5880a238907c00b627cfc801a4080002f080013d05b70100b4a64698003623cb04000a08009fd024fd8808c08010c9001a00819e528c74007621aae8003c21eee000321b2164000a08001f7013e4880180800269080028300df09001208000ad042ffc801e05620800380bf378008e10953c00a203f2e800741299a0030c5d30f800542c23a0012c0855f8000ad3bf3c000c02c21400ae406200003e080b46500751c801c155cf4002c4aaae4007008018b90b7a8c802404437c0032080467f030548802802e608005c080076d00dae080701d748000140802b6f04ef28808204dc1c004e08001cd1d9d78805a0818af70010ec81b05ad0a40026ceda18001233d2a4004608006851015f8811c080079d706670803631109c010608068d10002588152,
  0x80091d415100800a03e9c400500bf3b05000004801e0806571000dd0801e0800d3f019f84807607cb7801920809581000714802a0800647a525b081ac0800a494b10e88058080bb61000348804a04c8f4002408158c3001cac801c062ba4000c01aa540050630fc4005a08005d100b1f8804601a3c400b609b39e300001080581d22c0030c080017b0c97988012080092f002e74801a080b1410010308006514bf4001c13e21c00502d66a40096272140001e14113c001e080065b20e9e88042080d523000124800608000e9080013d02be59007608032cf07fa34802c08143e10002fc802803081c00380c58e4003466c4d400cc080002f080009d068f05006e081c7e3000358820ebec5e401ac02a75400220809b8d000ba080601f9860008606880c012401a3dc01520831a7700054880460801c4b1aaf24803e653fe0003021460000300800bf50f9ce08034,
  0x4ad8d0006008001c100b91080440a488800ba036ea401120800a6300657080d2080036d23cfc4802a282f18014a08029d5019b3c804440a00c003c169b7c000c08202670000ec8078439c64001c20fa0c000c08000a70f39548008080023b02e8448070353dcc000e0806c5b00554080d808005bf00629080729f710c016008000250f4c2c80fc08022ed007dac81980800fa30a484481767bcec8008a08004d5110d348012083034d000460801806a2500010080087100b6d080140801b7f03ba888028080079f003d6880480800b29003708801a08046330007b4803c0844d7300049481f0a8f48c0078d73e8c0050992c9c003c59a0f4004c0800ce5067a3480660879151000090801a01e90400040801e8f0231b4801a0d1ae0000a0800cf709e694803608e174b00006080f804bd7004300a7190001e08048a10013bc800c0804b850075cc80268d3f500078,
  0x8067bd000f5880540840465000100807802ced0001c13d4180026d6affc00480801763003494802a0b3473300000880061eaa440018083c90d00016c80b456d194002e08006a1002b08827801cd180018b26b38002e080742d00021c8036080020b0d6bc080a40812f83003a28800401eab000320805c7d000aac8064080015d06f3fc809208092ad002c2081561ff504032408007cd032fe48058034a04002a0d48f8001294de740050cbd6dc003408004a305358c800808016190dca0c805a080546d00aa9880280804f8700073880120803cd1042054800c7af154002608007d3004f60800c080010100e438804c1ca6d0001808791cf000180800608017bf1ad3b4801a266a40002808039230028b0806c08128ff0002288050119f08004608003592e7e5c80e608c09eb00002081d22cd78c002a038dd801380808b210021a880ce0369040036138e500010,
  0x80233300c39c80140462040018080dee3005f9c8006080132d003488802408003d100a000801e0801697002b3480046e6de400060f20d0004e58bbf4000c0800c2f02c40c8002080567500218880940800599017d9080660838dad0001d4804e5aab18002cc014900012080526d006f34802a080217d002c4880183baf58018a0801fe7041afc80ba080448f000de0801e0805e31000504802a0800cb53376b0803602456400aa289610001caab81800a83a630801620801ca31b425481e6081a0a500115880de08000251ff88481740a0b3c02d60807e550015188002080792b000d94802e077b6800180800a97004578801a0874b400242f4484009c081fdf90004c4805808009f50018e4805a3562800048080022d006db08026080722f0056148018639f44004c08005270105e4800208067e50002f88036421d84004002e404007a0800269a0476880360800a9f0804ec8072,
  0x4af87c0016080008313d400801a08004cf10cc64800ad3d538001e08e314003c080e203000384802008108eb00164c80841f987c00720383a800060a3f9c002e080025f05b770800e30932c009c082ede100006480be4fb5a0015e080109110480c835ed585f8001e099186100000c8026080045d6d0f60803608000f102014c800427bbec004208156bf00145882c00801c09003698801808001f7833af8812408005270b6250808619370c00040805e8b00588c802a080e5930010988056080855d001b4480120802a6b054f988028080174100295880020980a5d00001480340800067029d848020071fec00900800fa3000e2c8016494a30000e08003370856ac802e0805fcf00025880622e6e94007025704c000c0802c590138fc803c0800a1f24953480445260ac005a080004f03bee8876294901c0040083cbad0001bc80300b999400020827a2700016080b80817c650009308042,
  0x1e3eb8004482b860001e080006d0c02248016080013900edd88042216a5c000c08007b54405d4800e0808e6300260080c408000b508001af027ee900140801ca5088270807005a8d0054603bfac00f801e0140052889b300014088b31b000058801e0824d310000ac804e9e5d9000220800e094f7e448038055ab4003a080006d08000f10258d902360d5bb4004e08132ad0018e08042081239d00020c80accf29ac00180f942c00240800287239e5c801e08005570b08b0800803c5800006469f3c003c08023c900682c80040cc03c000e08001cd0153f8805808099310038b8802c082ede90008f0805a75c1240046021870007e08139b5002184818608009892b897883546094e0007a076fdc00d6080004f08000590ce641001412f06800285ba898004808012c1342d0880440682d0009a99197400021405d800420700e401fc080e39f00018c8068,
  0x80f769003318800228674400820bd810001e08075b90002c4800808009430082b4803c08007610347ec801e090bf0006c080268306e33880480800c6d0148e8802a080d141000e0c803a0800d2130da40801208008210218ac80a40803bc30005fc8102111430008a5066a4002e4d3e2000308d480000a202841c000608004c70202b080e0731fb00162080078d0c373c80460806da5007ce08054080118d04444880480e20f8001a06e99c001654c64800021dc254001c080020919746c80ba24bb380066619c5c000e080390101d8f080a001c65000a40a3ddff00000882e801aa9801c846a8d80084464d8000c60c0b8ef00000480ca081cc970010e0801e08001a51c938c8066096b9fb0000188006083d62700027c803c1fbffc00ae28c248001a0518b40028080260b007f2c801a080ecc9001340808a0800517d82b94806a0801e4d0205688018,
  0x19ea18000a07ee94006c08007cd002f34802406e5ec001a080cef5003c7080060800c310014148094080051701a6c480d2080ce51001bd880aa080f21b0026a48036072a78010c113820006c0802e79058f38804a0800c9d0024d4810208001a3080025701d33100580809c4900d08080a2080aec50021fc8072080356f0062b8801a080090502c9fc814a665b70009608054410355ac81440800b3f780e14800408029d701dd548042224670001202ca3c000c01ca1c005a0801c4b0703e080bc08019790025b88046083c6400560801efd000c108022c9585c001e08e9b0001404f9b80046dbfb7c00060215100006080af9f006eac8038080122301174c807008001af046bfc82120800dbd3ca2108340080032b7c4e5080360b333400420d3f80000e04751c009c0802867004004801c080521b00807c806c080028113ffec801e080020b09cae0802ca00ce80024080017b00d0c08064,
  0x1f6ea80018080374f034ea8805a024abc00320804429005b30812004b55000121912cc006a0800175a5271882a2080013701c2f4828e44ae18004e080005308000e95418350018080a1ad001cc4801c0801d7b02aec4805608042cb00ac48804608014330dca1c803c0801849006b6480ba509cd0001e0802b6d0b0f4c802420010c0066080028d040c20824605769c002c080032900acdc800c08028bd0198d48016080961f0001c8809ea208b400be3e2ec00050134a20005a08025e1004d4480ca08039250316f88050084753d0003b880700800727298bd8838c0895400046080ce9300168c80120815529000a50801216967400180acdac00320830ff10009e880240800713011b30805a0800af108abd4802a0baec8002a08016cf253da48042095a0670000108078a3204000f008000fb07fa2083b2080f80b0015b48006573870003208005ad03d75c80946e610c000208001c901df608054,
  0x3729400a2080040f04d8c080128e178c00280b735402700826ef100015c813e054090005a04e7440006ad9430005c0800515007fa880e80fd5780038080067f002b7880061891840060080ac1b0004c480480260cc00487a4934002e0801d09085110808c080295d0437d8836a08062210046ec8032164d20006c080014b0894e8802e08029e9002f048038080f2650015ec80360807e61001cf080180803c97004820802aa6b5d4003a546c480050080010f0403888034540570004e056e44006cbdf6b400800800a9700202482d608003b90c6fd0813608006b92e956c80120800305dbdce0802a0804dd702e13480b007f33c00ac0bdf6c009213fed000340800d030075a880c00270480066807b34001a080028303612880283bd7380002080114700755c802e08c4087000018803e0803dc9008c148040080038b08003d7003ef50062080026b23edd881f0,
  0x80229f0203b480e40808ce300191c804c080172705691c805410bd4401aa09387000087c51600048080143b0017f0804c35185800620802c81005ef4807c08020e70019a4802a074628003c081d429000c90803208019cf06454c809c0800463013de481b0081ce19000284803c01e73c001e08005ab08be80804221cc040036040490007608009ef056e1481c47ac6bc02860807a23000cf0801a0c9bd1f00000480580804fdb001b3c801e0800cbb3c3e10800207186c002801d7b400ec082258900008c808a080024b265970802e100f5c007e15a6f8004831a6b8001408027c10094a0803a080274d0065f480a235aeb8007a080bbed002a0480be9d5708002c274ea00024080189b0f210880ae08329ed00005c80b424b8c40286b812c8001e0800d2102c7b4801208001c15664a8803e0800cf7039374801c022fd400ba080004315b280803c080094d0085c88002,
  0x8003e5018114833e3d360000040800ce3026da88074080021d21115080a0080531d00087080360800a9f08bb84805a0800fef00ebb080780805d65000540801e080049300f6b48026080046308005930047d900c613c32401fc0801c2b04d334800c080baaf009dbc801e08000250686a08098093fb0006008008e1055810802ad9691c000464a3dc001e080006b1248488068025fb800780afe80d00000880180801f75002ba8802e0803e0f00375c80066da5800062080025700733480f030f52c0280ad02d401a6083cc2f0000b0805403d46800460800175022e6c804808001c10e667c802a1803180026080067f06d024802a24a32800342f439000b0044c500028080001d137f4080ae3be71c00380802231001144807c022c1400260803f00030080003b340850804808548bf000040802408deb9f000038834008001b7b0bc3880363b3604009c0800265046f8c810208005773f9f908002,
  0x6c3e00036081a64007c080404500e2bc801808003051879a480240234fc003e01b148004608039e50050dc81ee08001992b36a0801848203000c0080085d00d250803002b3f0002a28d32c001c080003504e3b4805ca0ecf40052080049d68c5c880240805fc5001b6080546927a8005c080016f00c640804c0867b8900007881080222d8004e0800ec30c848480320812a850024288010080011509c4f8803c02b80000d2080058f0328a4805608128e10003b080ee22bda400c80800b1582569480fc0844dcb0000748088080023989943c8032081e779000e38803c08097d3000e60819c5097a8001e19e48c0140045bfc0058066a44017c08043cf0046648072d310e00108080025701cf1080340801e2b008a48804a082445d00098c80100808717001dc480300809509000e7c80061492c8001e06597c004e0800dab006b1080b0b7ed7000c001eb90000a,
  0x1a65c001e0822aed0001288030080534b00599880b409b2c0009c288568000cdaa9d00040416b5000184a6340000e0ca30c002813355400440377bc004608001bbc71dc0804808005ad028d10805c08009f5007d48817208050d50044dc80f008028d9065c048050553a54033c11237c00d00801b31004f74800c0802867013e9c803008004cd00ec0480b405e95c001408f83cf00001480b2a84fb001646e3df80040064158002a6d75a400e6080016f0572d8800c08105bb0029f080423cc964003c12ef8400665e19d8002a080ae1300b99c8102080009d01f270804608037f30003fc800e080114703a61880601491280040080654d009978803c4dcf700032080115901960c80100801723030f84802a0807115003df88002382514000408011f5031fbc80180801915008f648066080017b009e108128080080f024c208142080044f03402c845e,
  0xb11304000a08066890042188066a40f0400600801163173dfc801a022478003003aec80012080a4ff000e2480522347b0002a0362640026030dd000a808000ef8193408058646d70010a0802a6b00056c823e0800b9b00750080e606c95c0270061e7401aa080059303130080e8074310001408000a308000c507f19900123ebb3400100801d3900203480120804789002e20800c08011a101dd78801a12b68c001601d86800200877527000038809a14dce40002080b08d000190805e08000c503765c80300802e5b002cac80aa0831ead0007c0802a0804c21001bc4806a0beed802a04359a8042c585480006e11b55c00040807bc700035480620cfea8000c01b34000b437f538001250818c00580806a8d00128480120800a67008b20800243240c000c1b041c005a08004690033b0803c0473680010195f18001a,
  0x44f600010008000df88b00081a0080134f083cc08018080075103af1080060800443046c6c801cc2b68c0036080030101d5e0806c080e683002238804e634d94002408329b7000084800808a438d00003480605dd09402160800e756ad25880c0080bbb10072e88058080006708000ad032ce90020417128001008010f3005c58827808dc8c7000038825e080ab1900083c80d8186a94005a071fc800940b832000028d637400b808000e908002d701689d002a080059348b68880120800a75a9a16c802a0800469166020802a0b057400140ae1fc000a042150004e382c14005a08188090003c0805001bb20000c079aa8001c08007d301b7b080180801b910049e08018588210006008006f7037e3080c2083576d000074844e080004f10761081a4080107b0089588048080010708ec68805608045ef01132c801e03a850005e09edfc00b60802b7b020b78801c07acd00038082a03d000380802a,
  0x5ffd000c0518b50002608078a101238c8022080ab73000180806208eb47500006480123594c8001603e724008c06a66c01c20f01900004088f6cb000048857603bc3400b67f5190000a2289fc00360805e270004508002080015103aafc8054080d82b000bb4803a08001fdbd5670800801e640005a4042dc000a08010250073c8800c0608a0007e72848400920801f6700b9c080460827f5f00006c80aa08b0e43000020801801ce70002e2256fc001a080014b00abe080040800aab030ac880180800779479ec8809c1fdcd00014080463900351880101f5c480014456640000a080157d002904804a0800d8b001088801c0f94e000780802b2700075081be05d43c01140800bb74ca96c80220802db5008088800208012b9055244806408001a301c5fc800c080015d238404806c3f816c006c08006110a004481745626ec01ec33f12c001a,
  0x808a0b0005d4801002e53c000e081bdf7000380801c01c188009838c96800060800a211747cc80363d32a0008208028bb0c099c80e608064f10061f0818608002bd011674815a5b9e90006e202b7c025808042b500160c80161a2bd800080b6b4d100000880224c0f14003e0801999001ad8802808024f7025728807e83d204001e0804705001e00803c3c598800b60801541006c7c80be0800b8d011e20807a1e22640004728a3c005605c6d8003c070d80005408011590021288022080079d0037d483786c1d9400f80800b2d05ea14811808a6acb000054800c13a75400080a1d1c005e0733e000080801349222b3080120806bbd00f97c802a08004e14ee1e8809a0800dd500116481e049a064002603f118001e0867d9300002c80162da830002603de74007e6a2508006003fd78012c035dd0002208021d7005e5c801e,
  0x80076d34a160816e080018d0435fc826a08017230cc390836c08006f70fa7b8800c08002cf267b4080c227bd940030d9424c002a0845043000238800a080121d0029dc804408064270004f4804e08706a3000050801608036e3032d3c80200806e450041a480602fce8400580817add0001d4803e054308003c02300000480800259007970804808ea631000020806c1871c8004635d8dc019a08020b90018e88052bb25ac00ba08003735950b083ae0800f170087cc8062330c70035e08002930164c48014084eea10001e4800602afa0002e02a99c0032080017f2780608004067de8000c0804c010003c0802050000028db78ec04e08006850027ec803c08003fd003b24802a08001a5080047f00887900425fc414006008017bf0051748024080489b00bfa4800a06a158000c0800833001ce08074080037700bd58809c080c4d30011c080120ce23c00420322e8003c1f92a00006159a4c006c,
  0xc68e5000261a272400044468a400a2688368001826ff2800605fae580008080189d000cc880120803dbb0055b4809a08003a135a4e0801a7446f400fa0841f3f00007880da0e01c402ee08005cb002798801008006cd004338839e0806f530114a48028ae97140012080226303eef88068080094f081fe8807818c80800be080002908000e30665ad00500b07ec001601c9b000080806403019c008016052e3c008618b4b800040638400044080008b03171880160809f2300093c808408005150268ec807e08001f7095ad880020800e5d0066348034080083f033bdc8012020bf8006c08018351960e0802c080025f0082488028283fc800180805e6900100880ba08541670000548074083cfe900015480480ed0ec000a0805dfd0004f880080801df90a787880160b1714007e080232f0adeb080547dfec800080785780046080d44b006fcc80e011c6bc00d6,
  0x80118d2d670081ba08004455f280c808c0805a95002aac82940801a8700af4c82da08077590040f88056083eb4002a06db68000c0800c89080d80800a57bdb4006c29c724003c08005b3953e7480500a7c6c002a04b2180054082afd7000080800aaf13f400360809815001500802008002a10618408006097fd4300001480040811ce300285c800e37efd0005208006f715570c8066092be0004808037c9000ab080b408000f1017e388024080079f016da080a2070c1401a0080325d0022e48100033ccc000808011c300714480948d8cf4003023109c00560802113007b28830c11d800024c080013900e548802e50919c003c0be68c000208005931c7c308004080501d0004f880120805d4702562c803024e3340018057fb4008a08047e100054080140800b290041f8801c08017f30032a0803c04dd78000208047830006ec802a09b21000d06716100030,
  0x5aa080026080178d0054bc80160800b7b2c1600805a034524001a08118c700011880300a2c080036080025922264c804858d76400122610f800422cb6b4002e0805567004158801e0f97ec006208016250dc558804c11c16000060820b97000c84800e01de1800100801343000d6880140803703000e50804c045df8003c08000c504aa60803c08010af04ec78806c92ec50003808009fd34c3608030080358105f080800627cdac000675a0d80024080d2170024e0807218b074001e0805723000400802813e87000920806a2b00259482ca0579080114264fd001360800cb91201ec80507667a4001204cf600024051808001c0899841000060805a0800b03034c8c805a080c491000228802608006fd04fa7480820403f800300800d550030d8817c13b9700016411a2c004a0811c9b00013080880800035046140801408013af000d48800c,
  0x8a001b0000408010080019100efa0801203c00c004e080006d08002ef0e0e210008b2e0700018080419303d6a080120800b65003df480cc0c45c4002e01d9e8000e080476f0006c480120e0a6800160247bc0012080db55000c188008226e38003c080035904ae708036080130d02d544806405ecd40032080067f0b5538802e05ccc4014408024dd00c2ac808016cd9c004c04073400b00b239c03600578fc034e080384b02a56080420801c7300481c801611b7100008080013d05456080280804417001770802a7acf34007e05a9c000420806a67006a14800808a16d1000034800c05036c000608048070015b8804005e1580044066e8000f0082252b0001a080340800199080023b03a1e900920800119016774802203537000060bba94003208566150000a080940801f75010c38822805674804c208003fb05f16c803e08003290656a8800c0801567025ff080ac,
  0x2cd74800ba0907b400164275480014080003b1f504080be08005c9003ffc801e394338000e0e323c000a085d62f000048800608244c00084c81cc00220a97e8006e70bd84001241a6b8009a0800f0b04c71c80d8080122b00f92480d20803b1105ca30809002f9100026084964003c9dca54004208034bb0010a88064080006d03d5c086fe2fc6e400ac0801feb00198c800e0818955000c70801c029808001a08128a1001244803408001b1035f34800e0d2ca00024080032b174c88801e08015d70156448012c8b078001018ab48001a080080f00ec54801e0d51880048d0c7d8004c08029a70012008018080175d0121508062390224001c0803c11052d3480420800089080008b1b1051001a0d9e2c002a08009051f7df880340800b5d00c42081f20804fcf022104801e0800ef900264080240804dcf010d28811013fad802325b0a1c03da,
  0x4d490002a0800133089eec8044d04d6400c0547fb4002e067ff8000e0800bb9020b64809c08021b300cc64805a0800fe901df30802e0801723071f648042020a30003e039c1400a60800ce303ca98802c08024cd001d3080dc122aa80008080d721002d288174080003507498083d208005cf004d6c808e0803d6f0579c0801e080026900816c8032080100f04982081ae30c8dc00e41bcaec00120800acf0097988006316074002608000b5080016701b281001c08033a10322f880080e7ae8004c0800e210025e080381fdbf0001e08000c10131148046080259f06079880140802333005b408004762498005408005f30909f0801808010f3003120803e080150b007da480dc15350400627283d800100804cf301ecd8806805b0e800a6cbef14012e08688c30000508274080009508000d301ab690038080475d009f5881fe080017508002a100980d0118259974004402195c000c08046d50005fc8012,
  0x818311001b3480300800f31265bec80b20ac7400020527b000030386b6000460831ced000144801a08005b310d1e080100873c00048b44350007e34d3dc00960800419015348812808193ff0002c88012084845100031c81ae15ebc801886c01e80168049538009a08102830009cc8020080490d0046b4800a19fd70007808021d7002b20805408067c1005778808a678c6c00800800e2101642c8084d06d14002e080071f63f6c080386ca1f000640804d27006168802c08015bb0072508046022284005c0801307006cd4802a080013303111881c229393c00100e7abc0032080098f02cb908016080010f20abac807807326c0012096145b000030824608007d3042aa4812e0803a2b0080f88222081154500334480a60800617221fb8810a021b74004e08006558f939880283c622800662ea61c0018082e7830000e4807208002871e69d8801e1c3b9c0066,
  0x828d000e2080099b006dbc815e08001a300df1083160c474c002a0802419001950800c08bd0e9000018803208002e30338a4806408000f108000fb0b60350012080098f082b18800e570d34006cd81504004c080002914e26c80681f5b140030080035902388480303af7a4002e080127d36621080780e72a0007209b5ec300000c805c08019810060f480ae236498000a080150500222c80800b0e4c00fc0800e7503cb2480fa0809bbd004de8815c0817693000270818808003d70078e080420800c830123f480160801541331470803808ddc0008e0800de50a3b2482be0dc8d8004208697c00980800ffd23be14803a0800409140400803c0800fb3040d2880d40801b5501e46080340802b970016688002a614dc00360800c91004b3880240801faf017cc08046087deb10000e480540880ad100002480f208018b9086768807c0344d0017c033db8022c0807aa500096080f80800853028e50800c08004a300b338802a,
  0x8224bd0004a48078104d24004e0800a630015a880501b5128001e0800277037c3480481823cc001e0848c2f000170800a5f43fc00bc095284001c0804adb043ecc8002536f980016932e44001808002ef004c14807a08000e902a0f880040801c2d00dd10802c26dad800160809a57000474808a58d178001e080133712543c804a8f3a28001c037410014a0800a9fbfa8c480180fc834000e0251b0001e080033b00467c802a0801669008d4081da4a9f8c0288097bac037c083813d0000fc80180808ab501008c80200805ca70173548096105248004042ee98005601b65c000a08023590904988018056d78006804b2d8006a0cdd1c009e06e69800240818431001850800a0803c4f0007ec800c4ae50c002c07ae4c0004022be4007a0813d000ee04c8fc002a080004708001152e9e61005a0804717045894803e,
  0x8007c3018eb4800c08115ff00319c80160800821014520801408012b5002b2880d247eb5c001e083857300024880700809a75002088802c03fee000100800fa30033c080da08059b300c014800a3c8508004408003b3017570801c0975d80248523628008e0808fef000b4c8096080e37d00066080240845a6100007880189c2bf8000e080ac630027bc807c0800745288aec80260b894800040800d1f035280804a08021f1022fb480f608871f100010083a808039bf001a9081b63c31f4002e08011fb04e8888006076b24004e0276c00002080f9cd0001cc80280801c4b03df2c806e08003a1006310800a662c0400121f2f18000c0802ccb036240800e080fbb10013cc80a833af6c0106048b58003213363c006a080003508000ad32dcf1006e01a9140034149814006201cd68000c0801e4900cd10803a080b50d002cc4804e691ce0002c7f301800a60844293000054854c,
  0x8954df0000a080ca0ae74400c0084b8b9000084800e0806aa300025080340e09e8002009c50800161c5d14000e080152901f9c0805a0800b5d002374803c05ba5c00820800f1700ddd0800c0834d51000078804809d8a800fc08007c33b5590801808000670552c0802408003c700775880720800d2179cf74800608057470006d880240800b11051540805408008f5265518802406897001620800f53001b8480060ca8000048083a1c3000630801208058f9006cfc80320867aef0000c880be0801db301002c801822cc4400427d51b800bc88bc400028044a90005a08000c5080028d0bfae50014095be400280800bcb1006d480146fee9400160800f5b003cf0805a04a9ac00b40800101080011900f475009e082de7d0000f8829e131e14033626b8300014272d880054080083300392080f01a6d4000540416a800180880ae900014880344f2a8000060a7b5c0008,
  0x6ba714002c02a97400a00800ed5002b2c802a0800f0d50a73880120fa584001a221e4000602e7e00000608015bb000f64800ac81ae0008c2c67580102082cf1700018484aa61dd5000e20800a3100474c801e0800443b2c2f0802c0801147024028806c13de400022081406f002154802c084d1d10003dc80ca0801327001590800c071178001e0806d610056c480a2103938001204fb0c001e0800c915e62188006033cb400b01c162400100800b2d2f2614808408000d30800101015c9d00bc0801f0d0107fc803a08009230722588002082ac19000064806c08002cf077cec80400818905000954801a0800191018d18801008004490bbbd8801a0802a1300097480340b4d1400d20802b3d003bb8807e0803dbb002cf4816e08019b50404d0806208005b30106c4802e080134906ad70802a04a04c000808627650000c4827c0806c3100065c813205f7d003180800a57002b40801e08005cb02cd648012,
  0x4ace40034080099b00594c80080829acd0005d4807c02cae400120800fd9011f58801233f56400184ae13400bc521a5c0040080022d168d44801201cc98001e080062f02d1bc808a102d68030223edbc01de094bb61000018816e086004700024c8018127a340068080052f030e848042067e6800060a04fc003a03ddb80024080011502cca080720815fe90026c4813408037070007e480120816997000110800a0a056c000c3baf24000e0804603002b18805a08006537e7c84813ecefc6800160cab6c00060801a2f029f40800836c0d000780800b2d17b3c081065dad040188080708d0188fc845c08043330047e4819e123070003408000436c12d880060880b2700003c800e080175d022220805a084def7000224801c504ec4000c083bec0012081429f0007388042080164f00dd34803c01be940014086e36f000074800a019740001e,
  0x348d540024381b7400302b1d4c003008009d90890bc8070635004003e0ecfc8004e060b5c001208e174f000028803c03b8d0000a0e05ec003c080023b02879480500801ac9000974809a08012290636308008081473d000520803c9d3798006408f1fd300006080740589e8002a080046305899480820838dd70001e0802008000596a466081360582fc01520800bcf008c5080189cfbe0002e412c74002c135af40046080024b00a920802653c9bc000c81124c002ed76d60000c602e38006c2e30b0000e08000c50322f48022080b91b00b370801408392b10000f880340a0500004e0812db7001d348276677ec803620bc92d70000048036025e580024080063d3c62008046bc868c008c02704400b40d7b9400964ae5f800c66a40cc00281b3f8400bc03a264005a6a07c00012,
  0x1f8420006c0b8fc800382138a8001202048c00584f2234001403c67c001c08003712d90b4803808064db0017cc804e3f539800480800f6b0015e880767fc80c009c093353b00000c82ca08b71002040800d6925a988807808005150ea2288054172770008002ee500030080fc410013d080040800c73004ed8803e197bf40036080003504a8a0802a080e2d900701c803008023ef0059a48054081051900259c80b40802f8300ecd48084080a8c100a27c80641d5404001e080110b046a108018a0ce60000625ac04001a080012508001cd016b21003c21716800160210cc001a081434b00185880480c9fb800944fa550002008003fd005a508214037188018c08293e90001508408577380000e090d0c500002c805808148630027b48066150cd8004e081c7c9000aa4800608012230258c08014023048001808001a302e91880240804729000620805a,
  0x80a5f700093c80780f42fc002a5ad788003c08000e30aeed080ce083af6700008c807601c398061e08015c100fc9c8026962c00002e08147e3002484802c80d9d400669fb68000a806a850001e2f7e5400101615ec000c3d56e4000808002d7008c6c80d60800209020700802601adc4003475444c008c080cea700029c80240d37ec000408000b3030f3c80140ec2e4002a08993cd0000f8804e21b914000c0a8f94009c07c72c00040800283026b5c80867da268002a0452a400223b865000680c8800003c080955f000188805e29237402f008014e3006e54800a088bd8001a5bc53400520802395129000801a080157f1da28c804c080015b00d7ac804208002a50503708032080201b01587480de22db1004b6080a86d0005ec80060802353009ba880820800aa938082c801e0cbe98002408002870357f08078,
  0x492dac003a08002230bae8880840800cbb00267081da08088f300075c80360642f0002002161000040816dc5001b78804a080a11b009ba480186ebb34000673e2c80096083ef470000d480de08042550025d082aa080015100be448014622aa4002e0800301329568805c185ce000720800fa322c8dc80a008047050003cc805a04b648004e08001b700e97c803886ec94000c02149400640800b512f9d2480a40800511002f5c803a04e1e002ae0256f401620800c2f234940800a08002e7080037702415d00480835371000084801880ce4400060a572000920800b6f00399480de87ee000268080368b001890804808000291ecc6081ac0279c80006027d4c0004040224001a080008b08000c754d901000a0c39e400380802051001144803a08003d10eec98806651e0dc00a808008270037a4800e08007c3009110805208068690097ec801e08197690007b0800801b560000a,
  0x80008b08006cd030361006c080245f008058803205375c001c083fcd10004ec801e1000061049110807208001cd00abb4801e5249700024080001f080010717d3d90012246ffc001a08001750ef35080285bf7a000420810e5300021c82760e6cd00014af0e8800120524840016674b98000c01b3600044080221b000c5880b208011ab0043d4807e56a7c8009604dfc400b4080046902f6f480180339fc00140bc04400dc081d64d0006fc803c09c2c4007494d654004e08009ad039848804c080006103cc00808c08001a503051881060800463005b2c802008342c002408009f5031b4480280800c77009f3c803e54fa88002208018eb000bc48018080206301a40c8324080015b0978e4800608000f1080033507a7c1001a0801ad7000ac4801e0801f1b0075508028080004908000ef03300100b0183b20003c08005db590d08800c080643900c37083e816efc0004e31ba14001e08001510dc0c8806e,
  0x80009d3f5b108046058d7c0020a7779c005a080024b02fa10810608273f10000e480080800d3d35171c806c080622700044c801608000c5024ff08066049a040092370960000a3bdfe4004e0679b000140859395000098800c0ef83000ea5e966c0478080357700c5ac828a0f3da8003408000a3219210802008250db000250805801b6c0007802e5900014058598001c0800599448410802ac323dc004a02ca08000401b900000608001a50ae534806cb757cc00444101f400d208000b302cfb080185497c0000610999c000a06bee000361ea554009e585f580010080033b0134b88024080f341005430803c08095f900c6d8804411f39002f4a2ae9800ba804d840492354430006c0801b830045b8807e08c9c83000034800603b1d00004027a68000c0519f0000c085230d000048800c,
  0x8008714858cc800408006fb00b3f4804813086c003c0800f0b00218480182897c4004a08000c5157c90800408391d30000a880260913da90000148078080c10900134c80be1aa630002a0807f6100531c8006134f10009290431c05260800119080015d013e0102043109f8003e10fbbc000408016cf0059dc8008080fb93000d3c80300800683002fbc801208020c3023260802408009c701b928801804cf58000c091af000041cba08003608050fb007dac8084083ffe900012c802a0800259106680802408000df05fda88006ba873c00bc8c966c0030c70dbc001c3729fc001e08005779b63a0804a049f6c001013a8a401b2b7e5e8002a8d932c006008b97a700001480300801e89005704801eabc7a8003440e1b000121f08b400860c44800070080006d08003290d1fa1028404e12801120801a2f00257480c8080862f00287c815a0d14f00020,
  0x80832900fc808414382cb80004029df000d80284a0003c080137b02b57880bc08073610029f0801e089a62b00001c803c1cc1140028b92464006c0800f4f00416480480811e990000fc806c08040df0026ac802a0801e8f000fa88006d5cf6c000209cb080030080052718753880040335a0007e296dfc002a01c4d000660800287143dfc800876f3040138080074f011c84808808001cd080023b02eadd000208322af00023080a00809f77001ef0814c3102e800ac81f6c000120802b31052adc8014cbd7b4000c660554002e080042700ff00809608000b35b827c800e08159cb002108809a080048100636c81bc01ba2c039e500990007e0807051000b74807201a0f00144081caf900152880169cde9c003c035b5c0038080121f00a49c802208024670895b08042080032908007cd0066e5008008001612b42b4805a080d09f000148805e4f26cc0020084036100004c803c,
  0x80029300768080fc095220100001880320818a750000d4810e080116f130f48810813eec8000a0588e4007402137400064bc350004e080c70700047c80d6080477d030348804808005810073f8806c1a514000480800b297054508216281724003e0808bff000398801208009a302318c80606c304400100d7d0c00a8c10b0c00200800c774a9e6c803626a3e80010080033b016f08803c507030000808017cb001ca0800c03e648001e080dc31005b048072080059f32da588276212c240298082242100036c800c080094d026cdc807a0801a231d6e00808a08150430000dc80360800071080024b0a3b81006a093a44002c19609c000408acacf00006c806608036f700078081040806073007dc882ac0800abd0ab1a0801c1165680014080ff710037408006080e893001ce4800a089427f000060802a2cf574000e080058f3846d080061ba7ec0040101784006008000c534e6e48032,
  0x80014b43a814802608049ab00864880401c61e800020c2de130000048022080016f138630801a0a785400721d5298008403863000960800053080015d044aad034604c2d800fe08004690046c4803008004cd003e6c801c080010739b244804208021fb065580804e0801e131a99348084080079f005394800e08009fd158b40801803b7d00058080b213006ea082100869df30000c0802434fb78001a080003b08004490e801d00221023000062070d24009461272c00ae01c6f8001e080017f04776c801a23fe88003008017e9000f5880b408006cd00658082bc1c5ac8003e05a5b400820335b8006801ed88001808079d9006ef880cc05d790006c6da76800484e60c800161c449c004e0800515002c40801208079d500cbac811a080082701fcf8800808024d7000d488118081bb81001f688188034dd800e449d59000582b5d20003c08007cd01b5e88054,
  0x80097100f3bc807c253134000608006f1036ed08006080298f0bcc34802c03ebf4007004392c002a08001853e48e8809c6647a00048080125f00e1f0803608083cb00048c80180803481039ffc803e080ec0b002be8828e2a1324002e0800407029b8080f8083a889000070807214ea2c016e08005930b57508150b8b6b001321dc7d4003a080cf55002358802a01e8ac0014080224b0007e4803413578c001402261c006408003010b039480620204400004730db8009608013bb000f6c80122abf88002a0804bdf00057c8060081e31d000ce4801235505000180ab6000012080c9d900030c80086b593c0064bdf0cc00543c7f14004204c728003c0802a9d002a60813246cca40072080083f002748816e080032902eecc828a080a8c70001d8803a4272e4002a080008901b960801408005db015548807253071c00180ff94400d0,
  0x1b470c0126080008901ff008072083677f000764801e04bf2000420302540090080b0530003bc820e0373e000060658ec003003abb40038207bec00040801e9519d7fc802a08016150237a8800c080050b0053d080062345dc00180e4a44001e080ddab00127880b40800abd00945080f208001b700db1c8010b3f39400ea0b3778011c8ad4e001f002c7000230cb146000100802cb7009d80802a0823c9500044480260800e212b5160800a09d044003e110650001650c25c001a087cd0001608000e50fe49c800813e41c000a07c56000e00816f6f0008e080e4080095f00797881d4080d86700145080a00800239345d508018614a000006054f2400369b0da8007886077800240800655004fb0805a05858400540803ebf00777c80ec075134006453288400720d9a1000440800f2506659880ba,
  0x802291000d38804208499b100012c80e0080616f00214c810c32ad1400bc2bf5ac00d022d4e40018d831d4001e1f5348007401b8b001066158dc0288085d19f000264803e080606b01a3d8804608007b501737c803e083d66d0004f0800c081125d0002488004bbc410001424944800243dfac0004e0806faf002c84800a080013701b93080560860b7d00007c80400802a1300069c8078863a3c00c624baa80422693acc0022110160001e01da54001a0801b230ac8708040080013d0c30308020249830008208000670800199066dbd00444b937c041a08004072658d08034080d1170004c8802408007f7007bc080140801a2d01943880160801f5101139480261acb6000161a793c000203e8d00006080004f076a5c801627f9180012080023b010f2c80181731fc0038087ac3f000064801e829d08005a055ec4012473272c00f8,
  0x8020b9001ad08020ab311001ae13d55c004a477b0000340db948002c080008b039040801008014a101d6a080661763c4010a3dbdc0018a080232f02028c818c049bfc02000c709c003a080033d420420804a349a6c002a0ad1051000008802802cbf800680221a8000c07cd80007008002230149a0806c08002c503e238802c718e70009c080005308006bb043289001c703b00007a59007401fe08008ddb2c69080fa12cb04004ebcfb8000240800665024ee88044080236b0022f0803408001011bc28881160806c29001dcc81fe080050304b4a0817406098800d80806dcf0008988048080134f00171880580217c8001e021d2c0030d1ab7c001e08bf500084080103f06a33880e6032e240018085ccc00061e51e00004080bfa10004c880240800035221cd081109732d001963026dc000208000a355a1408004,
  0x801b5504355c8054080299b003be4803408003296608648014080ceed001fcc8034b8b6fc008a0802da90041a080a40803d2104dbd8803a0800cf70935dc803830529c00160a4358005a7f3cbc002a080095523afc080120800161078c6c801809044950000248044021c7400ba08009350d3f10816864682000ae085a33d00002c8028392ea4001e080359901153880240800409079b90802c0b096bf000008800c0801ea10b5c00803a080348b009f54801212c2580048080160f03fa6880500801b4700654882500807ebb005b98832613c93c00660802287002180803c08000c7080036d028629001c060bd0005a0813ef1000294804a08096fd000d28809c028370000a08027b9000ec4801e075300002a7fd93400327debe802a4080ab01001500801a14c36c002e08003f500933080660800d79052c4480140800dfd00f07480060803fd300a750806a08057d30003b48056080004303da9080ac0e8b1800b4,
  0x800f4d000f48800209004f3000044802405e5ec0048080a40f007124801e0df0600078065fb0000c080122900dda88006b559640012080016f014c98800608028d900598c802825205400729f1d58003e08004a9118dfc800a01dbc8006c0800125012780802a0662c4000ea46a70004608095170002dc80ba080164f003b108180082913d000270801a03e24c00ae0800133013a80812003bfc004fc080014b021f78801408002f90cc32080a0b396a0008608017e9000c048024024844001608002a504c4a08018083c1c1000210800e07cd2c000403ab6c003e08002871e5a10804e1ab78c002e1433880002080025f080087100669500d20802335002f308022062b2c012c086b71700006c8096080006b1aef3880129f36cc000809568c002808008bf0b4bf480cc081d6bf000204803808026dd0ded6480ea0800355007c78801c0279f0015c0801df50048a88482,
  0x934ca4001e100002f05f100806205552c0006145a90002e1eabb400aa0804219024e8080280801a23017df080180800047171c0080320851b4001019155c00600800e27015e64806e080059f0bbee086c4312348003e0804bf100cc14800a081bec30000a8803808254e900011880580804e9b005fb880180801a0500ea48803c02460000080800f0d001a90800c08028d502d538801204eb74008a163a600022080098f0259bc80aa0ac2c800941dc9a00020081f2670012a080a201c9240082093f009000018800e0580b4002e0801c73083fa0804e0802ba90ab0e4801a5b4e30008e080094f43a4cc80bc080f8ef0060bc80be08001b10cf60080c2042dfc0016080195b0bad50802626477c00a608050ef008bc880540802c0f0028b0802a08001c10fe2748054080059526d5dc800c086227b00003c800c045e64005a043e300210080015d014cd0820a0b594401c2,
  0x822ddb00018480340801fa5010fa480540807dcb00045c80060801b410156a8800e0800dcd0021dc8042080483d009c6880ac022f500006d51cec0014072494002aa54df800362b7c14009008080f50140ec80ca0acff800680a5c3800402eea68000270dcbc00a2626b700094061d2800025e3b2c00880806e95000324802a080038f32d840807218e724005a1362d8005008b53b7000058809a08004e10091ec8296080f7d30015b8803081fc88009c080046901b890801806e360000a36c8dc005a0803c65000b58801e080003d0800107061e250048081ee8900102c80aa0f0208003a268c8c03c2100046304e7008040080a625000180801e778adc0054080ee0f0013d480740904eaf00004c801e5d4798005e08000c70800955013aad00180bc79c00140805f5d002a4c80b455c444009c0fe57c0018080fae700101c80a608255790000d88006,
  0x8a7d61000084800227a678003001b718008413547000166228b40002080003d08001bb09b6c1011408002e3006338800a0800a85013bb4800ed3e788000a04413c0012080243d00255080200800ec300b230805a080011b02987c81080800ed5397514818c08045770008cc813e91f2b8006c08015d700a3c084620815a400fc0804609001fb48010080374f07a88c800c0824d0d000234801e080118d238b90806608000e5018edc800608018c1002328802a080033708009eb004c8d0006636d38000c08002d777de408080026440003608bd56b00001c808e08013ff040c08804a2102ec007c59c154000805c38c0004080074b05d30c809e03447800ac166b00000608058c70003fc80080801c8d18c04c802e0804f6d0013088018080792500d578804808019fd00b83880121fbc54003803838c001e08004811b26f8807e09f981f00001480e8100a4c00e6081abe1000fe08610080166f0d4040800e,
  0x800d8100e6c8803616b04c004e0a5888d000010802401ce380006080455300145c80421c87e8001c0800905042e4080421328f4006e0265a0001ecafd540024080028700afb480ac17391c00120802e33000d20801e13c98c00120849e11000300800c01dcb8008c2e117000c6080e837001114817858ade4010a0803bc30170c0819222ef44000608628930000d0804008006d92a0bd080061b1734003e093d2250000288094040da00032049a1400422bf898005803ee080044b38e4000300800a6f0063a080360834f40064114d8c006e081082f000950804e0908e4003a08002833957c0802008001cd04880080d02fa66000c0080bbc90014a0830c08001371afce881b80f5e88007c047fa0005a0801499390f0c815c58ab5c002a6ccde0002608000c5080017502af6500c01891f4005e0800683061ed8801e,
  0x1f021c00220800095058aa0800cd5d0f800546e11200084082773f0000788104082c97d0007d080527f2ffc002605d160000c099da800c0063b48002e080915100030c82760a9ec004920800d3f09090c80a80800e87011c3480567a8de000180800329058810800c,
]

theorem S0 : RSFrame.seg 52065054000000 52065054997526 0x410400001151541114441555550450455451415451555555451450550414011455555051554455411455510450411455451551055550450450411540545451451551551055454514455555555555155551551451555455555555555555555551554555551555555545555555555555555555555555555551551555515555555555555555555555555451555554555515555455555554555555555555555555555555515555555555555554554455555555515515555555455555555555455555555555555555551551554555555555555555555555555555555555555555550551555555555551551555555555551551555515555555555555555555555555550551555555555554455555555555555515555555555555555551555555555555555555555555455555551555555555555455555555555555555551555555555555551555555555555555555555555555555555555555555555555515455555555555555455555555555555555455455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065053991808 0x0 D0 8004 = true := by decide +kernel

theorem F : RSFrame.finOK 52065054000000 52065055000000 52065054997526 0x410400001151541114441555550450455451415451555555451450550414011455555051554455411455510450411455451551055550450450411540545451451551551055454514455555555555155551551451555455555555555555555551554555551555555545555555555555555555555555555551551555515555555555555555555555555451555554555515555455555554555555555555555555555555515555555555555554554455555555515515555555455555555555455555555555555555551551554555555555555555555555555555555555555555550551555555555551551555555555551551555515555555555555555555555555550551555555555554455555555555555515555555555555555551555555555555555555555555455555551555555555555455555555555555555551555555555555551555555555555555555555555555555555555555555555555515455555555555555455555555555555555455455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065054 * 1000000 ≤ n → n < 52065055 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065054000000 52065053991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065054 <= b) (hhi : b < 52065055) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065054 52065055 RSData.cov b hb hlo hhi
