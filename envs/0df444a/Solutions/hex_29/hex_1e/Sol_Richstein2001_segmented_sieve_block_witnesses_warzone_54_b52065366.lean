-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065366
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:35.770068+00:00
-- url     : https://prove2.me/submissions/04ce0b5d-5f40-4504-b7ec-594aa3f6e78a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065366. Every even n in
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
  0x845c470002dc802a02a5d00032081341d000a6480b8024b640036080004f080006112bfd100a408092b9002ea881000800a81106218808c0800d2b2b16b08028056ee000360802c5900171c80a2080035b040530809c0a2828003e0d981c00163cfb700014081611d0001d880580802681009a98808c385ba00010080413f000e4080560d436c002e083f68b000078801408003b37c4b10800c0761c8001c0800617004ec0808c08000df051f68802a0579dc024c08016d3106f1c8496730650000e081984100087480060800fb542116880d20819ee9000184801e26d9f800180806ae700029880281aa1c80002260b24000c08fa64b00001c8012080037100593880720cb42c001c3a77cc00121ba4b800900809409000738801408016bd007dc0808837e510003c06a608004e18389400060805d6700045080060800e8f009aec803c0804e8b00146480901d414415ba,
  0xc2a58005e0440c400ba0802273005c8880540408f0000c080132d075a08802c08005a71215a080882efb3000300802c77001050803259657c004c04845c00f008a06c00ae08015f703106880027f5f4400720800d690101b0801c0800a49364d58800c080001d08001cd711541008030db4001c2087d02f0000bc804602e0b000f8080006d03124080b8afb4b0026608006d90e4e24801008004810499a4803008311fb0001748012241260004a08000c128f37c80a80831c870001dc80a04abb3c00200803e0f0004e4801cd0e39c0150080033d507ce480560802cef003038801e0800815273734805a1b3ce80150080002f1337d8807c08052b10009f08018080002508000651b21c100680801bbf002650806a0d34ac00608f84f4005a0808e63000c188036080028346425c808c2c0f3c00a604975801221f906c03f03f4c54004e080098f100b58800c0825aa7000080802e,
  0x70913404925a15d80024080002f05f370802c080013929250880060431d400220800d2b0012d88054080949f001b608020080178d0c7060801c082998300094880500a0e70b000008800c080071300479080300800e870053f080600801fd3068890803cd4f2180022080b015001524805a2bf2600002080028300da5c803a0b89380074083c989000040801007ab20004e1a5d6400b0082b57d000284807c0805db901f3a4815803554c024408005090d016482f40800e35025e24804a0ff0f8000c05cce000040801d2300c5e8801408006cd0a68508024080009d08002a10952a9004ca1577000780820a410001e080260801de101fffc802e0800b157764488078749d1800e00a58dd3000008809c04081000120803fcd00f65c801e0815ed1000e30804608009fdad6dcc80620801f0f000aa08228056230002a0801ebb00416c805891e51c004e0819e0d000e1081760886e1900003482ac0302440042,
  0x8001b7135e4c81e616a640001e080eccf0010ec8038082bed300019c801280fdd0001208002dd008e1c8094080011508001250100ed000208005fb007120800a8a89dc00142134dc000a08000890296d08002225064000a1778580024080044f203c70805c040538002a0d3bac008a0803d1901b8f080640801885253578803e08591cb00002c8030d0708c007008002b301995c838008031a9000c8c80a201ea280120080009d03b138819208000d308004bd01d72d0004383d24002608180a3000710800a0801421000d148074148b2c00ba0800167080023b03616101620c4921900000480520417a8001e0801763002bd4806c1037c400140803a6705d13480180ff19c002e080300d03f4b0800e08060f5000aac80120804d9500db10802230fb7c00123f90780038441b38002e08000e505901c804e08014710035a0801e4a597400ba1cd610003e2c8f1c0406080002b8931188126,
  0x71b3800860800c6d003fc4800a0ef118046808000ad08000f101f18902d008005bf1fda488114080010f02eaa0801a0c015b5000004804c6bbaac00200801c3301e904801c0801ab10afdac800e3800002d8afe2c0a8121610001e080d5650008148052300e10006e14f27c003aac2480007405b148005408034f1000c50800c2364e80078bea5b8002404c360006408000490ce748803cb54820005a0530ac001e1a2e30000808007c906632080040802f45000858803204b9a40024a163cc005a09e9c8009c0a5040034c885378004a083b5930002d4801208009f700faf0800408000e50c03d8801a546c940028080038b004434809008006c507476c806c0800b030adc948650152564000c3dc82c0058084409f00009c80020800529078c80808a1c7ee4005e080010d058830802a5ff9ac0006080175d0dcf508062082cfcf00022c8040,
  0x2865d801ca07b82c023201a1900098086d76f000040803c0802b3d05dbf8801e7480840012020c180058081c5df00016880180809a0f006168804e04388400025f3ac8015a0624e4000e0800397080071f007fb90036080148d30b05480660800049046d208022086a1b300009c801208010a506d458800208000b5072df480240806a7500ec2c8004080cbdd000d44805a0801a11012b70802608052450130ac8124080015d1ef3cc800e080045500374080ac08005999c1a58813a05f8cc04240a8c0cd00000c8090247d1c0200067f0c005806798c00720803383003798802a0cde54003068328c00800814363000604806c57521c0006080044f00502080360cc82c00220801391001d7080063a9614001499e8fc000a08007cf1e39d880140fd9c00006080661d0040cc8030a6ba24016e06b1c8003609a76c000c1123540004a2a854002a,
  0x2b8d9800140801ab10b54e0802208b1d3f00002480143521ec002e786a08005a09fb05900000c80363930180056041da40004032f04000208004930e27c0801c041c8800480800dd32e62d8801408381000aed3418c006019c684001c08dd17f000024803c0317c40006080576d01f2d8804232a83400323c0190001e0800e211356648082080002b2bde5084aa29f7b402ca0801ab901aaa8802408002396ac6208056080100f0057bc803c88d344003c0802c35003fd4801e0980175000028808208066c50002948008082856d0000a4802413cfdc00760966000024080214103e958802408a1a0d000030801a0800f4701aa2c8030c847840060080c96b0018d480060802a13009470803c2e1af80034084cecb000030803808001cf030ec0804279ef740054080a8050009a480640813f25002484800619824000ba08171530004ec81c40215cc01ae,
  0x80efe1001774804c0803ebf0004748084221274007e0809b3500066080fe08902c000a04d310006c08002cf1c6308801e082ed9f000a8c80120c68280032082556b000af4803c21494c002208000611858c88026080486b0029cc800c080061128dfcc80060804a230009f880ca0351240578080024b006af482c807b2f40012233f70006802854000400cfb40004a0802069004124802473e0bc007c08f668900002480201f198400dc9d7ebc00140868340078081649300077c8004080015108001b100ba0d001e082364d00013880480826dfb0002588078d018080078080023b04c8d880080800a7b0091e8805e0806a3d012bdc805008006850cd1148016080079d0948f0809e0800259d50d948030167e340058b702ac01b2032ea0025e0801edd0481c481ba0801d9f00f4b0825a0328dc00fc0800dc762c59c804e040508001c3a6650001205d6840042,
  0x800fb50017ac8086051c88006a0641040032080091d0171b0800408034bb02a0788006143034002005ab84005a18f69800460800e21002424800c08004250072fc80502ed39c001c2d1efc00e4080118d252eac84280874e6f000164840c08001df080057700af15000c049ddc002408011c500ae54802009a2f400126e4d180022031a04002408011d712824480505a93d4005a291ce8000402d51000bc3bec280004081eac90016b08018080089b06e760806008003a1056760802c14b948003408006b9002b20803eca18fc008a08ec357000050800c0807d0900c358808402b85003a0080049348e25083660198b4000208015370240a08060080062f25cba0803c1fe8980012092808700004480160801169003e58800ccc0000003208003470a447c803032fbcc0078080004308000532a865500be5a3570001408022a303d298800c01ee30002a,
  0x4f8f200010080029307bc00801e0e388c004a1950d0000a166a94003671e470000e02e87c002a0804c1b027140800421f738015e0803373003f44802e08003b9006a208026080232f0035e480520800373019ad0801a08005cb80d284805208ca75300001880207f9868003a02eca40032080291105fcc0803a49e06c003008044ad001b248014048e9c002e080015100d3f8801e4dc1840054080ab11000804801a060470009a37a4e400a407799c011e09130f900004883a47d3b10002208905d50000e4832a616398006204cd0c00100232ec001e080490d007cc88024091530002c080632f0002d8809a080ce99000e1c800201bd40003626cedc0004131d9c0062098fa8007208003050feb548028080205100138c803204be9000220f8a3c00360801bf70ff6c0801a08000710ea0ac808208051c101d868802a,
  0x69187800cc0800511021b7083a80801f990f0f6080b0025e4001ba080022d080061700fa5d002a01e4f8001a08636c00281fa9dc002a50916000200800d01001960801c08008cb019788808a13db5c003c304c740008185444003c080033508007d30063dd005a21832000820256a400020801c45005578803c08003d7008020800c080148d001378802e01b3fc005608001af0b9ec0804204d7ec02700cb1c1f00000484a238b5a8006e28f67c00ca01b4c8001408085fd000200801e0a400c003a08001cf301bf08078080122900df20806c0813a6b001d58803e080006d08001af07123d00ac0804e7902e8fc801a0b04800054143c48000a0801181023f3480480800a8517ed4c8032026350000605eccc001611998800260800f53187054802a080017f00b288800a16ee040012080457d0099c0808c0800841010978822608a4e550000b484b8ab511401e6,
  0x800d8b011f4080060830a790001bc80068725f8000e08117370010fc8024080015b4b7cc48012040760000441f8c800a208009fd00303c8036043848003e080820700f71c800c1279cc0046080003d08000a3073a59002408003054c2f008048195870000e0b8034006a08000431b1980800e081275b00264480280801159005f1c804e0804eaf0064f8803008009e36c1b78800c19d400002a06582c0018080da5900014481561c6650022a291764032402e9ac005259e110003c083059b000258804ea2bd0c002038ac5c003a0800f67000eb880180806e29000d3880020800bcf03c0448006080074f008278802202058c000e1b4cb8000a085911d0000e4817408062d50003fc80620690880018082fe97000098806a0808ca70110f4802a080166f1d05b081340800047080016f113af900960802a8b03c5cc8006600df0002819ed20003208004d5014abc81980800bcb02cb7c8142,
  0x804fbb000b7c803008a166b000024801889820c012010f7ac0050584cec00180800d8b1144cc803a1302a80048096513d00001880cc080011b018870861e07e71402a808575390000ec8042085b8f500014080120358b4002408076f101015c800a9294c00014042e08006a0802c7700137480140800de501afa480360801675000a108072080fe2f00113c80460800f076a8840803617466c001203a8900014039b98000a0800257b73414805c5a44a4000a08013810014b88062c0c31c001c080385700087c804808c945d00003c803e0800a7b00f560801c080006508001250ed829006e01c174005208007cd033cd8803c0800515832ad080920815c7900020c80b80801bbf003954806e080bcb700998081fe06998c07260803be3019fe8800c5fdda000061eb1bc0036080045507f928801e0804ac500f4b4801c0804a7d0036b4802a5de2e0001807ec90002a08005ad0fffb4804e,
  0x800dbd107d7881d008000d308002d70113d9002a09a6ac00d00fe36400121a43c004c20800c0b01310480c837a64400ac0801e01001824803e0801bd900b008800c083dac90001c0805e080014b080017f00cffd001408030a30021f48018038b040082080040f172f08800c0800b510b7ab0802c0802b310024588010a4dd98001a0bbd8c00ea0808c9f000d3080120800bc302ea3c80344b9234007208023ef00fea0804a0801b9d0775348336080103902bea084d432fa280022081ec3d0000cc803c08000ad0800427056905002c0801bc50d200480044bff6c0060080092b29ced48036080077302fd90803c08005030039488032080025f144f94804c080072700fbc480a208034f10137b8806c06b2e00020080127102c060800ac0e5a40008088233700007c800ca5cd640012abf80000340858369000078808008001d30083a8801616254c003605d60000302ad3e0000c03460800120833b0f000084806c,
  0x83ed0700015880f40800025080005906b401054879fc7000ca0800b990062dc814608003b365d43080040a78f8001208001c10111fc801e0725880086359d7c001804e7e400660f352000121052e4004c0800fa7004c4480ec249b2c003a3c98e8000c08002ef0a8840803ec996dc000a080032900d710800834ca6000220800851cdfe84800e1e1fc00024080013d0a2fb880120f647c004e08000c1080074501ea79008e080444b04d55c801a153c58004c7a9d9000da080337f0267f480601a373406f608004ff0108b0800a082a0730004748020457d84001e080373f02b4608034694488001a4796cc00160801da501a0e8809c04b1200014080dd230032d88028916938007e2cbb24000608004cf06b3a08002075a0c00100802ff9000f0c806008008270568d480ae08003470698a08072080374f024aec80e60803d7b000a9080c608000c508002590fa8d50076,
  0x8115a90001a4812cb7dd4c00149ccd0400360805e8b000f5880580be9980038080465d000b9880900ec8a800d80801b731a7c8880ae08431b70000a480a20805873003968805e0bb3bc002446a9dc000608009a3039fa8808408039a70008a08056080222b13a83c80060401a8002e1000017b0223c802c027c34005809873c00f2080052f0030a08004080095501b108801e080b44900018c8036084ed0068401bbe800de6783cc007402f37400540800223007ec4800631dab0000a18e85c005c08027e303e65c8034080045d7855bc800604c710005c051068000a2a5c4c007a09a121b00001080060801723007334802208fdc0000204099c0024080079d0c0f44801c1f18bc0006080295d02aa50803807db400066b2f7ec006a0199e0001e0800a6714d39c800e07a27800b40800aa90641608064d468c80098,
  0x568540166080151f005b68806c08005b3044b208050080276d06e380800c0800107150ab8800c080006b08001eb0265f100063b7614002405bf1c003c081f4d50008ec801209b5063000020800c0800683004258806c082cad7000070802a080051b0364c480ae080120d09aac0800c25b8680148490c9800780cb448002c08047cb00095081020553fc001e08003a108003cb013011008248923400080291c400ac0cb73c001808025d9056dfc802c0809c230039a4801e3c586000040802875003e28818608a412b00009c807a0808867002c68812c08006df08600081203c3ec0012a12800400f80800f1700277c80460818c97001110802a080bd8f0001a4801e0803215003660806604b66c002408003b3006174800208015cd003db8800c1b269000520803c29009d8c807812849c004a08004810268e880100845e51000048804a5dd58c000a0800283006240806005da80010a080141b004204849c,
  0x80031d03c348807a08021c108b0f4800a059df0005c95ac58002838a708004401c7600028080033b02c370808c08027d1043ef88058623a1800082468f8000408011a51ead10806232e11400ea08001f3182b2880ae08043e7003c04828e078ce004e00808dcb000aa08090080064d080097100238100280801afb01d910804204815c001e08004e1031830801e080075501e30c80320803455000d70803a080692f00b424800e376b40003418d2180024080099b0c87308018080020b08008230085e1000608ff1cd00003c80120854f6b000030807e09bfc400f601f068002a1f149c000216e5b0003c0fbf98004e066c7c001012c27c0084b6996400320813d000780e10a001fc02bc98009ca4fdf00210080172320d8d08056080753d000fd480540812dd300356c80e8080aac5006d5c815c06b934001208000a305aa50800254ae1401a4,
  0x13929c00560803ab700137080a00804e8b00081080e008001a508003df01097100e408268c1000a2884f80815e3b001a08804c080351d0570008074080febd0009f880a86855680058aed0f8006eab11fc001608005bf0473708096054aa4002a098970000e0806e770011b4801608012fd004308812219d3cc0022045fc00014081ffa5000a58801cada1e0000c0801c5500f9188036103284000c08018e502f9048066080094da68a68801a08008f5002bdc809608003cb02aae88064167d90000605f3dc0018416f1c003626e488003c413df00024080020b494a18807808018a7042d98806060082800081534d8004608004eb2c6bbc809e08003b30e56a081a8080017b07e2d084b608008273aafac80bc4099fc00ae1a02100028080017508004c700f901001a0808951000524802e48be500008080191500a360807008016b500558080083f91900016080085d09a71c8006,
  0x809bf900b82c80b0080a32b0010fc80f40800eb90c995485420819d1700134080100806b41002160801a08002bd23e75480220801c4501ad1880120c6b9400420804633010c8080c0080001708000b56e37010002070e14001e08059d1005e40802a0801c81014b64804216e388001c7f82100054080dac300580880963f4b6c00e4080006b3bce8c80121fb9f00068a43fe0002ea82304006e08105e3000a48800c080e071000730801c023dd800240783f0000e05c83400be08014bd0040f88098080035f9ed0b8817a12b06c001608c57950000788066080aac9000fcc834a47193800401e7ae800de080014b08003df012da50126083633b000180804403de38001608018c10009e481220804067000b08801231d65400c65cb228006408017d51a3970800e1e3efc0042080e753000d70809003d2b00004cd67b8000606d2b4003c08004a900993c805a0800dc90240f0808a,
  0x22977c0044080946700eddc804e183968033c082a72b00044080a60800047110b2c807e080089b077cb8817c0800757196180814a1ff16c00ae0a61101000010801c1e7578000c38e5c00036021e4c001a0801079002e6080220890acd00009c801822b24c001a7d56e8002e06257400a408003e501181c802e080636d0003788078080063d06ee088008080ac8001c0800871052bc0803c080187d1d54e880140dfde000b807ba50009ca79b08016a081dec1000194801e08004b11f5a4880244af3e000b84868d002cc02cea8022c080077328a0408044082c06b000068828c7858e00008bfec9000061c5d0c000a0f03f0009c08002f51bb3e88026080009703c1848030a74c5c00160805bd50002a080563132040028213564003e0279e80078100000d655d38801e080153d134e6c80e802708400e422ce3c000c,
  0x18a5c8002a0965740004080081501509c805410f7dc000208ef10007608003e5a08234807a6a76f0000608025cf008674806c0803f3b0093dc802416e7dc003c080059f01459c80b83f3dd401220802e25005308811202e974005c1df6cc00181625a40004080468d044a3c80202ef984000a056610001422fdc801481b6b58008a080013d08001a303c83500fe0450c8000608005db018394800a0d4418005404e960000e0800481010744802208077cf00030080f2030a1c02980800869008dfc8128039ed4014808122ab0006b480620803cf1000de8805e088d6400f8081e76d00065c80b27c2b58003e08186250000ec806019171c000c0771dc00280b223c00320827e9b0005f08028081d7f70001e0803622637400b40800305383004803608079d500b6a080de08003fd006c8480a4080983b0056d4809a08124cf0015488006,
  0x5edefc0016080189d001fe0806c0800a310017b8804203aaf40164280f3c00d2083442f0003e8803a08044ab01d94c8006050e08009208002ef05a51480700800709027ef4807a080071f81e9e080b20259bc005c49b124004208004b1898a0081cc0801e2b06ec588032080438d01570c802808005d503b7cc83c8080c659004da48018020aa40096030758001e0800f95004ab4801c08013ed353cac8018322704000808021b50017ec8016d45ba8003008003a90136f88042080092f01acdc800c04482c02520800c0b00a00880f00807a930014b8813208000f1080024b07dc1d002c024e5400180326b4002a0806e75016b98808a08008e900509c8130034374001e08338770001c8801272c1bc000e0a605a5000008801801b368005a05f56c00723dbb900030080046308004a3007df1002a29d82c00700636cc03a8080ec0b000b0480140875293000064803639bd280030,
  0x84024d00026480c208b5229000070803008005f300d750800c08a878019618e844017c5da7a4005e0200b8000c032880002c08000831a2ec8802a0800067040934803608005570f0db8802804f638005a080023b01ecb4804e08000431b29588008173e7800be654384002c08474b500004c84f00ac67401d60802cdb039d888018078698002a0801c2b00cd54806a080091d171600802c08010af2fc338800a08221e9000354803808005cb0b9ec48040b0a7bc002408080770007bc801e0800b650079e081ce08049e7000bc480080800d03012034805808001e70d1fdc800c08079a3000564809e080c3470021508066069244004808128e300022480280800f47001bb4834a90a73000122741d4003401ef9c005a9dee10009c01f7e8004a1a26e4004208208430000a082c4080016100e42880ae080cc2b001e0480247b973c004c085dfe900015c800669c0300062,
  0x80121d00907c800401af4c000c0829aad0003e480320cec080004080010f066360801803dfb0001208003d19eb614801208005f358eee88032080a1b700239c806408016750017f4800e069ee0004c0800cbb02c2088054081c871000360807e02c72400363e5668007e0988ced000024850445ce04002608021e500174880400310f80108080087102e84881280803bcb062068801e080b5fd002174800608254350001408090990aa000280800161a53f3080260815ba50000a4801e0aa68bf000008803c08032770004908046083ac7b0000cc80440800827104e4c802820565c0012c050b800205c735800120801f0100208c800604cbe8006a084a59900012c81a60800dd3027118821a5ec91400720a1a6004020b384400c6833a30001a081a8d900056c805a03d7080010080141b0021488032023884000c253e340012054038003408003d1141a808006,
  0x800167c80f64800208015170125f0802e123c9c004a0800683078760803a0803373066d148072681468005604728400042d750c0006080013d022b788002090d43700001c805203216001b2080545f009a0c8072bb9898001c6941a0015e080df37002d6484e008001cf080038f015fd5005e080329f00625880300800ac10048a88108a0e8b8000e36b7ac00640805fd5011cac80480805da9017cdc800c146274001e085e4f9000030801a0801fd3007b948042080cd810010d8807c1000047d93a40801a0817fd100031c8100080166d02af6c8036080098500af208008059350003097789000043f85f800540804d9b008d00802c080de4100306880fa080276b0194648020305fb4030c08c034d00007c8468029c6c004208459fb000058802a69c90400340474cc007804e6cc001eb64d2000062fcc3400b00279c40100080f4250007bc8020080020b06da3c8024,
  0xd3864002e02a660000e0873f3300007c80880583ec01761052d8005408005950521e082fa081767d000bbc81e60821a310000a080220800eb905bf14807e08008db6a806080309a62c0001e7a283c000c08003050e4ffc801e080022d080025f013651000208f783b00001c80420aa99800220802beb0b39dc800c0805fc501f704803c080057795f91c80420809e8f003b1080f8d8c6a001740807a0500dd1881900ce658005c045be0004cdab4b800480810f750009d880fc0800047046e00801e0809145000cfc8050107ec4001608104890006488008080048b498508801208003fb00fd8480280e33dc002c50a3ec003a08011e7060af8804209e6b8100000c80d40880d37000104802208004eb00a0988012080003b1a718c8048080032b0800647004b85037a081e9730000d081f889a2200006081c73b0006d482e0080287502ac9c818e080289f06cf0880040a10d000260f3d7c001c05fbbc000c,
  0x8044ab006ef0800c70b8d8001c080002fd47600808ca6b968000a0800e1d009b64803e0801b6b001d48817e0258fc009208009f700b33881360802069009894808c080354100071c8070080059f3703748026022b2800040808c53000a8080900807121017be085225313cc0008080078b00d0fc80180809ef50049b48060080065b002f6c80220f2b68008608023ef00203c80183f7f6c0030080463903acdc80040f3c8400240804ec102916c803e57dd500006a0057c00420c46a000220803e05008d3c806008912d1000084807844a204033c081e1c01e2300d70000602d3d40030081f2b50000948024080037308948c801008000b36f00cc80840805b870012e480240800199057c8482de09f66870000108258b28ce000281b79b00014080025f0612b880240822b110000e0803408003ad066fa8804e0938f9100002480060d42500006080947b0014dc800c08083ed00024c8038,
  0x8006b90059048024080006132e62c807e0802e7f004cc88030026fb8008a03f2dc0048082f1cb0000cc807a0801843003220819811aaf0037008961000ba080049301527c820005317401a2080067f00640880e00a5548001c08006fd045060800e07cf3c0004080d559000864800c0fc24c001208904000845770380018080017b1f630880501cc468001e0c2d445000004804208039bf0014c88072080cd9f001dfc807e0804ed7012778800408753d10000c0802408001250fb38880140c3f5000280214800080198b8000ac0c66d80176365194016601ad3000740802ba300da38800c1f1b70001e0800281008e94809a080778100060083320311ec00c0080089b0151cc80220d3d28000208008ad022b14805a0800b6f9312a0802808000b30609f0804819af40001210dcf400800803b4500089c8010080062f0029ac8036cdf8f00020,
  0x9c2e080012081d8cf0001bc801a1d444000360800a8110267c8028026de400322fe660001602c664006208003a90da81080600801091018cb0804608021c702b2e480720806e17002a0080140806c2b000e08800a08a6457000024802008000e9244b0480540800529007a8c8024080023900c10c80b44dd884004e17383000360803067001bec803a080118d2a4950804a26e44400182e798c00424fd63800600800b3f0497c880220802d1d00345c801a0803e77003a70801608008f5005b448044080060d01255c8034080e37d000174800672f258001e0801445020dfc80f20800b1b1e4da88148080001dc4bf48820c08001150c1cc081549161b8026c04e7400006516e24003c24e2f4000608006410038b08010708ff00026080299b0009dc80e801eb0400260803a270038a8803c09ee4a300001080ca0808ec70013ec808c02c02400222f9c400008080089f005590800a,
  0x4e798008c1889f0003408001a50ebc6880da1237dc00520801693000d5080120821acd00051c802608035b7004f6080280802e3f05055080080800bcf03f58080460800acf0025a4812c080032b0699e48006080022d09ec1080080802e57040280804e080152912767c800c0f817c00280d8804003e981100006a3449dc001e166c50006e060374007c1db6d400c2312278009aa2da7c024c080010f1b62dc81041ee6b4008a07399000460d79ac023c0800013797f84822e01f7f0002808000f103a800802c0806b870005a8800c0c49100006048a6c00340800359175ecc803008003d701ee4c80c002ba940132080398b0021a880240450900042080067f5d0174800803c194000429bf5c00446ea6a40076117a80008c8440a8001e083626f0002d4802a0804dcf031d08803c08c16090000a080fcaa6c3806e8,
  0x80015d14782080187df7100088069360002c080248500ab088036084004000a080038f031758807801f728000601ffd4015e08056b1002690801e3d35d400540800869286e7c810c080124702d92481620804fbb0006f0806208233fb0000d480be0800043080005907785104c208002871069a480482172fc001a080378d00c3588054080062f19e7a0800604661c001808001d303100c802e08032090007c8807a08ad7c000a0800043036d80801e0801093032f648012082f3e900006080380802159000a908006020ddc003001dce4001e03eed800ca1e0d5c00963579d8000e126fd4004208006cd45f088800c0800935326110804c080802100aa888060b266f8001421b9f001d2080014b00ede48014081f2c10000dc8018083fb4d0002248090390e6c00a20800139080025102599101ce08000b52c05ac82a6080795d0052a881da08278830000ec805e0801ec1003528800c080144d13ac40800c,
  0x8027950053e88090080015d0298f880440800fd30b8ca0804608010fd002eec80020800fbb00a570800408057ef0014e8800c5c7510010808002590269a0804203233400440801d4b0048ec825c08115b1000f54807e038be0029a090ae75000024822e0800e6b014d90802a1a5df40044081c1390002fc80583496bc00329150a00028051bd0004a0656b400243a717c00cc0aefd40046080980b000270805427fa68001a38ea74003a51abc000080832b3f00005080780808509001cc0807808006ad008e308030080281b00cfb080240364a8007208007e1003524801608001a508002f903220900d40800f6b0068f0801c0806a3d0115088072081ac6900135c80800800125080026501335503520800a6711c49081e820d0a00046080047f00990c80fe2db76802261a73e40024081dd9b00012c801209fa20002c080035f0a3b68802a0809f6d00d184806c080008908000f101d85500a00800bc3001fec803e,
  0x821d49000fc0800c080035f004ea8800610638c006e080125303034080520802e37000e1c80a82cdabc000c12501c001a094a800004080076110f27880b40222f0000239e0ec000409897bb00000c80b00802a01000cf48078107f2c010806404c02b6099648021826e1780214316320001e0803be10005dc81e2967ca0001012a8c000020800167028294801c2f6f94000208003a132b180800a01e6cc00bc0da92c0046515bc8001a08005fb105d54800a8fdc6000aa0a258c0004083ed6500035480360800c0b2b042880420b44a40020080f77900026c8072242950000a15e4b4017611753001000818ae1000150806e4be1f400a80800e75218b0c826e0800aed13dc58829c4a455000b40871b250000e8815001d0980028080336b02452880200bb5f8000a080c911001b6c80140801591006e8c800a,
  0x805617009ccc80a40f511401a808918bf000084819208021730028c88002030094003408001af3e7414802c159bb4001627cd3800320800d79026b9c80040800dc900aca48032080052700abc8803c080c27d0023b0818608009f527c6ec83780800161080018d0227b500a61b09d8003208016af06211c802a080069d0252b0802822bf00004e2e4de400249e223c00320800281008a68821a744804003204e4a000b424bd6801bab32e24002408009d901cc1480780800053080075502bc8d001e0a72b0004e08618790001ec806608006230309a88012080028dd04ed4802c0fdba400060801a2d0959e080160800e4b00173480a278c150003e08004fd00730c800a0294600036080038b23fcc4800c080235900099c800e1c09c0006a2eb86400f2630ef8016e15a58c025023e68c021208001f3080061700ed5901bc080305b00eed080040802da9000b28804a04ff1c000a,
  0x773488001e079b5c000408000e900f4448036081512700295880620286f400ac081066d000b648002080b14d0002c8802408061f10087a080288e503000fc0803dc9026c88818e8a2adc036a08017f30eda38802c08004bd0bcc30808e22239c00260806c65000338800408000fb0310e080b60802cad004b5c80544978e40066080003b0cea408064080922f009858809e32eb04018a08040db00085881d41c5c00000e813a34007e08005113b78d88028080445900a668800203ebdc0052080007f08000c512d411002408000ef01c368802008072a3008b58815c08003b3015c70804608001b70de0e480540807d390064a4801e019ec00026080076d00632c801e086f55700012880520809dc3000c9c814a08000d3a8a08082ba0a9c9c000c08000a309b7f4802e01a478002a0a8c05500000c803e0800295005d08800a08053db00117c815808253490009bc80f40802e1901314c80380846e8900007c802a5dd298000a,
  0xcf8c1c006c0807e6700078c803c080ee490003cc805aa199a0002408006a3073e48801a2ee76c00a2940be0008e08370b100017481703d05c400a20883899000020829808010fd006f30802009f830004e08005d101b67c800a08001bb01a340800608090230001ec801a0801b4f00af0080ca08005e703534c8084037a7c01b8d484cc005a1e364000f42ad458001a03d3e4000602f91800160849189000054803810a86c003661451000283935400008080021d20f5d080700801faf10b7508062093dbaf000014812631fac00396080962f0001fc80940eb5b4001826a4d401400478640030076e7c000a0800b1b008358800808004e105c878806408009ef00b6d080360800469015e048024080134f00416481402a272c0154080a2470078b48032499d500030392cb0002e812664005a0870a630000c0806c0800a9fb721a88098,
  0x8a06800220df46400aa56f9c0003c423518002a08000a708000bf1a1f1d0018019e7c00d0319ddc00062c188800d8080007108000e512e029006e9e87440022057348001a080183500122c804e0d4068001c0800b03302dc0802a4366a4003803fe84006a08947a1000018809e0808119001a14813839d19c03d8080120d003a2480f008002ef01432c804008001513dca94802608004090ae92080040807af5009e28809003e2f800fe51d07c01200805945000a64800408004d5005e14800e0497d8004208c854f00001c810cc85a7c00241f7dfc0018110fdc002a08003350058508030056550002a04551c002416e48c00e642132801cc08038d5000a50800204dcfc00164a8aa0000e080124742991480460330d802360c52bc300000483342cf424001a08067ab01eeb0800c01fe88000c107b40002e,
  0x3984980082081500d000abc830212afd0000a0281c40032080059901a1688004082100500015080ae05dbf400420804465008e50801a2041b4001802a25c0082082e6c30005e880a4085580003c080299b005828805a0599e4000aa73f40002a080251309a17c801a027da800ac08164ad00072080b40800bfb0747788002089074005409331c01fe0f4bb000ae082347100034480100f07a400180800593080065300453d0014080547100ec7480062d1510002ed263fc000e02bd08021608003d7009ea480ee08001af07a2b0801e080009d08000b52704d500360801a2d0104588054080018d010b6080682db2f000785dc520031c08f7043000048805c080013d0800233038811003a080069d0c507c804847c8a400303fb27400660bb4400138080614b00a17080d20811fb30036cc8026080067908007c30037a100480853d0004808296b90001c0801e086f04100004c8096,
  0x80181d003ed080020805cf9000de4803c08001d301841c801e050f08003c08006c5002f0080f608010f1001fdc804008007791e861c800c01d16c000e041de000049e443800620832cf900008c80721ae3d000d60800a85064e6c8014051b8c00043eaa2c001a9460a0005a080016f07a4dc811809bc34012208000c7080010101d60900600385e8004c076020008c0309f8002a080863f0002b480520df47000ea2d6c6c0092081313b00027880120800cb9179c0c81fe02937800c6080010100e09c800a0820b4f0009d8801408006fd031790800402c4d800120a9a9400e408221330000b4842e08006230fe7e08046080c77300344480545461d4005a4b95b800420800aa9021d2c80661b13c80020139f5800420829e6100017c80480801bc500084480280821c310004a4805012a364000c0a5ecc001202b298002e080ae2300027c801a,
  0x8008cb00779881021fb644001c0801edd0cbafc8026080010d080018d01133100360804d05000824801cbba81400020800f17014318803a0842bc50000b4802a08005a74a16c080b408000890484f880060800529046224805c01e974003033774400160d3d88010801a1d8007808024d90c57488018034068002c0801069013a00801e1434dc01140808c810018048112b6575802ee05982c004e2de10000020801a2d000e548012084646b0000c88054066a90024c54b96800ee026124001e0802ab9005280806c4c6ba8005c1e2030005a0801d5d0045c4809a0800a810098b8814008023b10084c880308021d80082cffe94002001f4d4001208035410479c080460262ec00422d0cf0002a0800cc7001be480200eba9c00100804207018834800e0800a31041660804c080012500e14880b008238e1000158815c0800ffd00ed5081cc061ea803b4,
  0x8000e90438d88116150eb400760805551004140802a0d0d7c002c15503c002e47ba5800080801e4f00ef488052d79574004808007c924816c8024083ee030000e4805c2ae02c00589413c4004a080067f5b945081de08023c502fdb483d8b51a5400320801d0908fc6080540801dd70294688022080029507c05c802a01a760001a0802bfd0145dc8096030ac000183172100018080062b00562080060cb5f4000408017f319fc74800c0800137918f84809805a02c00066a6568001e35881c005e08009d9437580800809a1f00012906524007201dbd8004821e6f8013603e9dc000e080191500d8d080160800e17001be480c20800295093aa080460debf4000e0810391000278802a721ba4006408000df01539c808c239894002a0800757008b90808a08c057d0000148030080026b03f964805ea2b04001160807f610012d4846e,
  0x23a6400340eecd40066080163308f988801a08054fd00a94c8016583f98005c03ec80002e01cfd403cc1415dc019219b37800183e9c28002008009e39fc7e880360949c4b000034804e080179b03a3f0800c01bcc8003008003771eb8a8804815c308001e03d364011804325402480644fc00340800d8d0068c48020080259f003f04804809278b500002c80180fa09c007207a66000346b3fb800120cf63c005608107650038d8800a0809185004f14800608025cf00100880080805f09000ff8800a2ab45400960800665002928801a613bd4001e257e7800240e39c0012601bc2c04b62d7018012622768c004002d09c00240800fb3018c84802a17e260002608034f1000bec8052080080f0069f0800c644bf8004e08d672900003c813a080205f0017f88004a2c000001e08227f500006c8036,
  0x80083f004178801608083cb0030cc800cad2b84002403276c008408012410230ac803867bd9c000a081843f0000c080363644f40002080690d001d908028080001f15d500803208007eb7059d48010080017f08001df05a8350036874e9000261c231c048a0801d2303afb0804208091f3004ca48054031584000601b8280008cd22180010252108004a08007450c3d24800c08009c701c214800a7069f8000e080028106d73c801e080d03d000a3081021c95dc00640829fe100080481c80801d6307548c827c2ce0bc00780802f4b000d74804408018a70e37f4802e0801345002da8803603c06c0020082fa3700007c804c08000ef1cc71c80200726d4002a082362d00007080b40800f250ed208814e045f6c00b0047b9c016e33cf7000660c3a9c00ee0828b7f00025880260b9487300000480a208006f1014d98800c0801421000e2080fa3a8a8c00c6080011b02706080aa,
  0x17e440002c08aaa790000988058080003b0800233069859003808551d50001a8801801dd28003c08174f700026080a611499c005a071fa0021e1a606c0120080035b0427e4818a44a3f0019a8a5344000c08083ff00b4f4800a01e4500068998960002a4effac002a02814800060801c33083f5c8052080056500895880b622cdbc0012805958001c0800e4b0599408060080058103c1808044080760f0064a881740800293032470814a080008b033cc4806a08000df080011528c3c900360221c4000603f570002a0821997001494803c0803c2900fcfc80ba0801d4b09e8b0805a080042700ed9c8066080041b339a50802a0800551010f5c806e12e0c0001c15b6e800b60801993012b2c81fe0deca000523000003893e7c82a20890c80036080047f01847c800a0800a136fdff8801208025010afbcc804a080789500598080a608062dd000dd480322c5e70010c080edfb003d0882f0,
  0x80003d0a5d98839c20ca00033e08968c00a637084800480818e6f0000a8803e1d7bfc000a082159b000918800e20c80c001812c22c001c08003b31ca82c8086bafa58000408001a3009480801e080efe100312c80f0359b2c00383f0fa40004080037701a22c802c3a198c005807902c004a08004930a3450804c183828001408017e9001270803005651000060cc29c500000480f6080181303342880d02173f802c603466400ca639e58003e082148d000b2480840801733002344801008af84001419b9dc01421795380192080048b09e31c82c40812fa3000e1c80020800a3100c848803608016e512a424800610be000004402af8004808008ad18bf2880321af144007808003fb0157fc80180785e400220a9b60007a0800049059f748076080013d0e79c08084080008b080059f0470b9000808169990000b880063edf94002e,
  0x85cad700008c80820800b3f00f7f880020e0e9c0034080869900d9748024080283108ae1c8012080026508002ab02bf810272050b0c010c46695c024608007eb010cc880f608000d31231bc83b60825a830000a080480802807017450800a0801693006264802008022db01348c801e080146f004b808046080280307ed14801a08000b30664408052100002bd76d0c8014254a4c002408c7a05000074803c4f67d40016080f35b0005288008053c080028080c1810007c88138080266f02c448800e7d4acc00120986f8009c08001251829c0811a080008901e62c85b608000c116836080060806ff50006fc80f608004ff006bb8805a0e594400d2080159700dfb080567e1bac0046080aef5000348801808c3db70000188050765e78000410000178abdc080562c87840006066a58000c0818dcd000790801c02abe8000c08031b101abe0808c0801f0106db0880f0086e4f700006880f0083328700005880940804ce7001c2080b4,
  0xbf441000462bbccc001e0804b43037848801208168430004d4800608242ef000198804208011ef00ec7c8012080d12f001c508020c3fcd0000c081c71b0004a88034094b90016e9afca4024e080358f0043588148080064100283880a208002ab018d44800e080073700bd688006177f8c001e01fd60007608009eb01256480b608560ed0000c880360806467001b2c801e0b9920001801b9700042080071f04b134802e080986b000690802c032e78006a080097114f6f4805a01d5b000cc0820d010004f88128066148004608b16b300003c803004e60c000e0d9b4000c40800b23008aa88110080025104f8588130080963d002208819a080004312ed448030084d7190002a4800c853e04009640f8a000101d13c000320803ffd00c92c80b40faba401ba0800fd900d50080620810543002ecc80720805a13000818801c08004450046e080120806f8300cb34800e1710e00042,
  0x80ae710006a4803a08022ed12bf70801a0807be9000854804c2c2284000c11cdfc003e080c41f009c1080063c382c00ac08003c708b74c81980800ffd0010a481160801ead006a7080240808dd9000b78812a0a3eb4009202a650000609e33c003c08002a17dab24808a08085ff00e5e8816e456aac0088637884002408263cb00092480444ba84400060800685004c30803078715000660800029391c34802e080e18900016880125d8ed400b40b4a44000c082cfa700012c82280801f0f001cec823c08005a701873c800a0802a6b000a38801808046cf0054188036080e327000264830e3538700136080b1b9001044802408004cd03c1a4802c080089b0087f480300800d817cffb4804c7d154c003e0b0bd0000a8ea3640062c79298001808070c701c6e8803c2c6170002808019510ac3808092080098f05305480d208053f50134f8822c09522001e80806bff0004308030,
  0x7579d000480802fdb000760801e2a61e4004c0800137668b2c800c080770500a8b4801a08047c30004c080184865b0003c08031db00d56880a6c8c91c00480809d610015cc873a0858dff000028804e081a17d0003a4801e096250002e143db40026080d0cd0008f88006080470f00791c805e081190b003a8080240802af101f2a8800e080bbf700034c800601a930003c08165790005688004037e300030081662b001b30800c08046a9000dc8806c08008530b8ec0806802929000fa03dca4000601b3f000d20800e8705274c800ca681a40026080211300d0e88004069ea000440801cb70744888042080124100e03c805403c56c00a00547ec003e08019c70f85f0847e08069e5000264838488157400080803ae502351c802e08001b122d280802008000e505104080300806899012620805e0b9e2c0038088240500007c805a074f00002a08006a332af8c804008004cf00348c8074,
  0x27f630001410c298003c0801273032450802a080085f33eb04806c09d8ec002e0801af30014e8804408010c9014120803a28db74003c08000e508005650267b500a80805bb101aebc808408050290006cc80480800c770029ac811603c820023808009d900e370802402a1f8000608002c50a9fec800e0658c000125fd63400a21dd18800720818b9f000a7c800a081fdb300162080aa1543f40186080002b05480080360801529031bec8070283ecc002c234b0c0004284814000601ba98010808008bf264fd8801e080c8f9000144801a2aab0800ba0197a401a23212d0019808057c5000d208054080002f43a088803c08003fb26e5c0829008001b13ea620808a0804273008ef4801e0807133013570802808008155c3400800e08100610009f480120800c070062c080a0080002bbdd08080183420f00018a1a06000b408000f1080022d089ef9002ab67ccc00660806ddb0094388014,
  0x23499c000e403be0008a0801d99001c348016389e200012080002f080023b0ace5500540839a6100011480085aa77400b2080004703552080143f351800ea0895540234080cd310039ac83160801ad7019110804a1674bc00780800bb905980480100803f8b0019d4806808077710003ec80161719f00030080028100e9d0801a046c7c00520801faf00106880b6080023900f43c807608e6200018080010d1df730802629218400b403c614003a0800b7b829e48803008061f101e588807a08064010003d480765f5248003e080014b080015d1670250022080e90f0004c880d20802c410025a48164d20d0c058c01a16c0020080d70900173c804e01bf58002a080082701501c80280800443013cd4801a391150005a080bac100014c805e080006508000ad0abf6100080801fbb0cdff08108080588d02cb408018085eac50000708048151d00000408036bb0005888038081741d0000c8800c081941b0000b08010,
  0x696488001008001eb0a1b68801805a5b80030080067f437ad880300800a930272e8801e086b8e5000054806e08000530e5d60811a084611b00008c833608000350800971045f41010e08d2f7700001c817804ce9c00d84513bc00a40812689000c5c80220800283bf64d8801a080223901997c800a01d490000c0d6128002a08019330207e4804408708c007802885c00d008008bf05486480a208022e106a158812008000890800257032ad9002a08033eb0051cc801808008dd16a064800e05f6a80010026f5800742828000018080a141000c50801c0287e8002006840800d2032134004608028df0936d8805489b680048005c58002dc04e4c80020080061102d2c8801804e1b80054a70470000c0800d2101799880040808b930001b0802c4a8118001c0800011119400806e08004cd3204ec8058119ae40014093ed40024ba44b4018c080250706ac348058,
  0x28968002a1036bc001a080109d022ab080b80bda2000243fd8d8005c4a7b200210080e41900370082bc080064d021f488012086bfab00005480ba1fe750005a05f52c0030080017505bca48026080045d00b81080048c0c28000e62f774005404ea040024080586d001eac80660816ecd00181080de2ddaec003a080cbdd003480800c080106900100881fe01e8c4006c0801381019bcc809608aaad100007880f808033a3008fd88006209ec400043db6cc003c1f3d04005a080dd0f00091880020811c0f000a64807006a164008c03c03400d80801f0f070784840c097638300002480a8080cd1f0049ec80060800251027af8806e087aaeb00004480240800b5d1a22ac80be03ead801341cedd0000c15ba680030080092f0023d8801e080d4400460c4e30008a080c91f00119480fc088ffc300006c805008002f502adf4807e08030a9059ea88090,
  0x1b9fc006e080013308002cf0417a100a2b17eac015602bdb00006080904f00796480060a07881000008801e1d580401f208015431124f880940826e5700069080180805cbf01c26080240804e4f0083b8806c08101c900594080420963ca900000c80420363a8003c08041e70003c080300800ab500d92080900800089080015102a9c10014080246b01e128803c17c860002808043eb003870805ad0fd940066038670012c0ef2f8008c080062fa3b6e080b8072930002c080226300db0880dc087ba000ba0804bbf027aa4811c08701ad0000d4803c0515e4005806ef64000e0cc0d000760ec904000810771400fc080044301909481b010dd3401da08001670535b88006081680d00097c802e080013305b680805408007f704a2f880060801e6d000d5c804e10000297edb90804208000590800373123b35004409070c00a6080006505c178806e08024df115c0481aa080038b0a6948813c08000c1080016f1abcb1000c,
  0x803ebd009938802808085e1000288801808010e702f0288006080bcff000bdc80120424380032081a1cd000854802e44e608003e080903b001aa4801608063c101776080060803d7900089480180807dbd00a4dc803208023ad0fe0c080120800bb7007364800c0805bd500d6ac801608131c500031880240800397365f10804adc2eec00d00516cc008c08078850028ac80e8d653fc0074080c7bb00178480ee03177000ce06a06400760801d53003be881e00802ba300451880de08013d9004d34836608038c9000de08038036a1000301d8bb000280801d750501c080720809ac700066c80060807243000f3080020801ecb000c44803c72ffc40090080aa39000d3c8042bcdc700018080175d031d00805a08014a1005d2c8022995508000608001919a8b6480180800be943a6f4810e08007c3020730802c08304130004b8802401fed00168697340010608000671650e481b008008bd005f34818808005ab0045348004,
  0x80003b080008b04a131000608a3ef500003c801802fb4400180862549000024807e08153550020e8800654888c0050080161509905c82100422ec00fc17e7ec00164c057800842e809000aa0803659009e2c834818ca9c012c08004cd08005cf0042dd00286156b4002c08033c10468448034035d54000e0849bad00003880121b9d1c00940338c4000c080024b5f7b7c8048329364003601f66800062443ec001803f1140006045cc0001a0800ceb0a83a48046080002b07e9008012080416b039bc4804239ac98004a080385700236c80280801a8904e75c801ea0d8c80024080098f0173708068080c46f004b20800a0b739c00900801d390014f480320801ddb001378802e10bec40048081520b000294803601ce9006a808133c70007e0826c08035b70031588006022ab4000a080092306631880bc08182710012b080100ea5d000e008003130ac9f0800c,
  0x3668400127af59800fc08002dd39bb808042080031db2a7b48044c115ac007008017f501dfc4800ebe35580064068eb0016e08003474289348476080085d005d2881ba1a922c019408a21550000ec800c08000531f22b48028080399b0003fc803658d1d8002c08240bf000ce0800c08895c70000c8801845fb9800a01443480030080c11900562880080806e7b000988801c0802beb002f708006050e5c004e08009f5001c68803008000673f5868805018cb0800844732c0001c0f1158000c0801ae30008d080420800be101e20480ea06cd98033602e3d40054080446f000aa480540800ab5008874805c01c6ac003c086d8c010208009070055d8806418912001e808011e7006e5081180800115760b6080c008007db0269a08038092b66b00001080a608b0de500008480800802e0700302c80120800fa103e08080300e31a001080b4a90006008244330001f08010,
  0x80002f080028d0a7941001e0805803000a1481b269e120006c0b1e9800300d14e801da0810b5b0009d483780800dc70510bc802e0803e0904a1d88006cd54d4004e165540003008009712f5da08036081a02d00195c8008080ec0b00280c803c27600400421987880004080004908000e5279ea1003c080c18d001218800601ebc400064b6e70005008081b30011f080042c8248000e1400fc00dc08009a30737ac8060080594b00afd4817cb4054400280802e2d0007a4803e0216b0014a464bb40172084b1ed00016880da1ca15c00160b39e800320806641000a64845407a1e40018080114705547c8012080021dd604e8809e5061f4009a04ae08002408024d9001ce0802c20f34800160801a870492fc8006025e90002c5c4b980036060014004808002bd00b8c48036080ecc30001d080120802c3900490480420c0e48007202638c0034,
  0xb7b8bc000e0bc168000608010c11d4e6c801e080c857005e10800c0810a030023f8804608006490047ac803c08007f70020f4806208002650b423081ce0809c4d00398c806c1b3d0c0040081b2710008c4857208001b72deaf8802208001af00d194805c0b02b4007e08c000006c080551b007da8800a0802f09001b0c800c0c5e2c00080f232c0016080020b02cc4080500801da7014e60804804eef000940800af3046de88008080356f0180f8806a0801e0700a7ac800608000671470a8803204996c00280803bf500416480360808e8d00079881802469d8000c37adc0003c0803127037b18805c01d4d00030022b50002a080122b00a4a4805ab32be80046080003b0a7acc801408021af00095c805816c344002a387f30001a080179b0034c480dc03f63c0036080160706a9f8809eac92ac011a346d3801560800e4b011bc480d80801f9100116c8004080215b05403c8042,
  0x800d810304fc80600800bcb006bbc800a08025b10030c0807208067c1002f4c808acb72e8023608016932df844806408008dda59654800c041424009e03e2c0019e08003b304a5e483ae0800d8b050eb881980c01580034306a50001a0806ff700701c801c1edaf4000608006bb009d388012071eec0012080015d0800683014eb1003c3978a80032080019900ce54802a22e560009c08021fb08dae8800408013bb1b6c60802a08011ab060654801a097b58008e0800aab00ad64804e3d13a0000e08075a700023c80400d4a84003e080041b23fb1880b44160e000d60800989cf7fd484b6081d0bd000168800c0806c05011250801e0805989008dfc817008018f511847481ea348f0000263da78c000c0800da30405c48036048430002234bb34001a08017e10026f880180b6158b0000088072088d39500001c801c37745400540800ed5530b8c803c06fd5c007808003550072e48024,
  0x800883016dcc803450b5cc002608006a1002ac8802408008cb17a920809a50c7840042080141b03a848800e106304003c0325840048070b5c0040031cbc00260806efb003dd8803a149a24002a080f305000450800c01b4c8001808012972d4ed8808c0801e0b001430806413de980050062918002203b0dc002408000a30c7d6480202d7094002894b27c0012080154316fdb88018080094fbc4ca880126a6b0c00720807de9001350806e08011c545d0cc80a604e228008c080089f115f30805e08046c9002fac802408000e5016b8481e80814c2d001364804031cb0c000660a470004a3ed90400529abc7800f8030158007eb0f3bc0022080006508001610db55901a408000950ae1e0836808330850001f08024080028d05b97880400800b9900f498801a0803e2f001b44800404e27c0074089af19000064801c02282400e6bdc5200006,
  0xb6220000208010392bca3c801608003e5c6c9f0800608000611a433c803208054fd006340805404c53800d801f228005449c94000e4080061704db488262044124006c590b74011c0800f4306ace4815608047dd001f58802808004250040f880123cb60400482cc3ac005a1983c000360db864007a080cd25000be0841808000a752b870805001cbd000826f3f6c000e040ed0001c6773e800e00892bcf00006880d002c1a80012569ba40008180000d403924802a046af0005e080052f05c1e4802c08010bb05785c800c0751fc008208004fd08f8e0802a10e114003e080afd50006d08030199af0007e095a14004c03ce6400360fea30002a0800833d148f481921f4e0800e608987550000348006080556700f3e085c408008e90350a8806a82100400960800265009ee8802a9cc504003e08072070032688036,
  0x850d94005413d1e400260800115019fa0807217c63c000a080010d032c8880080abf2a7000008805208004ff14d384803808007db00eca480400809e8f005964812c088785900009c80f608009550021c08186080629b00201c80d491f204001e080285b000cb080ac0802eb70202088134080f04700187080280800ceb0018c0805c08007b5005d888004080038b0d3f808038080130702e210805a08b803700002c8006104e10003653f2cc00400802f6f0031bc80b46b6b8c02000805ced004ed481d464c714000a080045d003b408002080094302a01c8244086f9b300012c802608134350003c880a20806a87016e048064080f751001d4c81ec087c43b00005480e444eb0c000e2154e00018060fd0000608132f7003e8c8004092b74002c0801079000d9c80460801b37125118805608000bf043ce48048d3e8fc003a0804253001728808408006850b16c0809e08001f3145abc82fe08019b5006cd8800808005d1181ad8804c,
  0x10668c000e33a6e8005408037f10004a080c608001a3010054804616db68002c08001f7056b7080dc01aad800f00ad4d800a8244ea8012e0802d1d0038d480060800283432a60801e080903700035c8022050ee0000825faf004d808005577622a080c80803a6d0165b080640802a890aa478806c08000e5400a10802a080201d00591c804e08048f7027d80805c071008004c0800067037ef080787cd6400032080660700275c802a080244d0077d8804e01f3e401d8087957300003c804805ef5c00321ce1a8004875de9800d0080008b2896f8800211fccc000425d78400ce081c6bb0012d080f007e7f003de0802c93000b9c80063e1c28000a0811b370001a4803c08000173d97948084219ec4001208000efc3fa50803e442c3c001608008db001998804418ece000e20ab4d4018808018b3008a5c81600800fd3033984809607ea200006,
  0x6f6594000e080a7230001a0801e081e9f500016481120803d75037f8082360bfbd4f000004801801afec0072051b0000460800427030dbc806c08001bb4419fc801276dcb802fc0801de10be480800a1de5cc003008012d1022d1c800808006fb1c2964807814e53400342316e400080b919400060806a3d000bd88010080025f480198803e0807c37000fec80760800ed10726008030080127d025320807a08011d10045ec801208000e5024d488100038e68000608030ef0008ac80305b3ecc002c01f94c00280c1ac4014c080013d07595c81aa0499a804800804205045c58804c08048ef001dd0801808003cb00ffc0808a437c7c005a0800119013c68805008000610af6b8808e0805d5500174c800c08004a303df8c807808002f5080048100a3ed0036d12e1800420244740036080142112b6b880060827feb0000cc80366b3160002a0800bc36959c48026281140001e1ff9840010,
  0x1b8100008c0d247800107446d8009e3f65a40010086e11700002480b4080025131c044805c107d7c00ae0804261009d70827008001bb08001c1067ff10016084c8cd00003c8014080c0d900292c80720810499000188804602c3c4001801f68c001e71c76000485370f00036cd7d240008080017b08003a9027bfd00ca08001256ad1c080360fcfcc0032080359b01b6b080840807a57001ce8800452c7a001c242f69c03d408008dd01d91480047873a40020080ea5f00274c8016308940007e14c04c00783cfef400320808ca70013d081300805eb7007fb0806603402c017a080103f0b8b9080440800f4300a16880180802e01023ea88096818074003c1a34bc00360804207005098800c080160f0018b0806611cce4015a01c05001620805c33001164802608003df0ba9a081180285f0001e080d0690007bc800203e5f0003008028ed001310800a,
  0x18b94c006233ddd8007c080a301003db080420829b630004d48024589cbc0038892dbc00c00800095019a4480700877ca500005480300820a5b00057c802a08be04900006082ae0800fe90029a481660818c6b0000a880a4082d529000130800602d5e400960802fe700927880460802d7102043c802a0802345018768802a019c8c001a07dc90013cb6fa18008a080103d23979c808013b4240022080074f002280813e080431f00177c802408008f50376ec803e08005ad0251c080f44060f8002c9e4b00001e080121d0021a480d6080006d0b8068801a54b8c400184f0c3c007e0f6a78000c08015f70074e08066080187101d5e480102003c4002c0800e75003ddc804e08016330db4c0800c03f358008203c2c400d43c164c01f20cf068026208004a9004e548050080121f00a1bc800a0800bfb0593a08066826d64002c1c105c00840830869000104803a,
  0x80023900eee880d628d3c400265d3d0000be0800095030744801a0807eeb00e6b08088c49a40003604a73c003e080658d00dc78803c080043f005aa0814808000bf11cdf0801411fe78011e080016f023c3480081f15f40024025d0c004c0800da30ca4ac808a08006b90bd8e8801a080040f040da48042080017f03b3b080ae0803e65033bcc80de1a808800ac080307d0018c0801e0a47fc00420803b81004e0080d40fc1e80390d3610800ba08000a70e336c802a080010f52481080160606fc0024087cb4000c06c714003c08047dd001554808a3f0a08001408016c3012ef080b81f13400146080025700969481440801ae31eb5b4802e08014bd2b54b0804208207bb000414807e13fbf0001e0800fa31610ac806e08005c914c788807c08008e1d6e3c080080819db3000bb0808e9793ec0006080008b07f3c880208f10f800a80cacd8001607e54c0030,
  0x802a2f000f74802e0800a8b01254083a208bea5900009c800c08001e701c9bc80e00801d3f000e8c80180800029071bcc80c008002e7019a14803c032654003405a66c002a0801607247740801a039f94007208002e300a088801c0965eb7000030800c0803d4301bc1880b00a9fd80046080116903366c802a0800e95005658800808be9800c0bbfbf80012085fdd70000648082080dd870001e0822a10c84c00180800053080007f183eed000603983000940819f850015a8810e15ae54007a0802ba30436a880d008007f773420881403363f8000a08029ab0024e4801408102f5001b64801c0801b250023648020080080f004054800c0825d3f0000c480280802e790614dc802409f204006c08000ef01611c80180965aeb00000c801e080217d0bdbd0802608003710874c480720735e000124e40340226080228700507080a80800071080031d0d7fa140e603032c008a0800e09097480800a1000043080004906d6bd00f608000e9040f808344,
  0x80a74d002700809e081f03700033480460800059078d98802015d9a8000c0ae5e000406c73e0005a080031332bd1c80200800a8b07790c803c6e6284002808001c904194c800e081195f001588801008000a706c5e880d2707d6c0206080018508001a502ce79000c08015410a9ba0801e0db614000c494b4c006c0800eb90155cc803402b2fc000602af00005005c1a000a20801a051e1f54819c0802011019d4c80440806f65000d0c810c081b7cd00023482be08036f700520880140c72e001bc0800aa90137988012081b46900144480280808b9100093c803062e3140018080047f3d068c802403bc7c003e0802ecd0089e0803008006f756cc0080120822c4009c1d168c006c5a68bc00ee08000bf0206708012094295500000c8014935744002208a7f1500006080c60c20c40030080116f001044817408006a3007404804808025cd02b83c806e0210a00172080919d0019d48050,
  0x805aa30003fc80260b538bd000008800407f5c00024708fd800060800427007cbc807210b70800380800709003658800407a9d0003808a3ba3000020805419391800240459b002b202179c074a0801697014bb8801608041bf001e6c8006080430700048080600803bcb003540801e02e1dc001a7189f0000c02a268007008016b5002fe88018080399b007d8880140811167000200800a0800b2d83a294800e0350b0002e080049d106be480660800083080019901b199000c08001c1019350804e085d7c001e047fb800181b79f8001829eea800780d79e8000608018710009cc800e080009708002930ab941001808000a30271d0800cbc9f1800dc080027719c1408062020cd4000a080034730ed4880500812373000388802a080082126f0148040a86a140018080043f01502480420801d23071c40804208034bb003e7c8072082cdf50001f8804a084d8403e80800e5d013f8c823a,
  0x840049000054805602a530011819c6200350080317f063bc08018080508302cc50804e0800e2f02d15480ae08001331dc008802e080e1f7006054803e08002513764c0801001c260000e045f2c001c0801a23000f3c800c08000f108008c301155d00c608003fd10f608800208016330011b48046b5ea0801e20883cc90000748120618a7c0228077104001e080045d006bd880040ad1000024217548001208001f78f68a48062043990001e081447f002594805e0808f4b0001f88036821934001e083a0c3000150805a2d135c03d81e51b4013e0800a615d7b90805c0be688000a030b94008008272a70003ac801208bb7890000208066028e74029e0803c3500115881f808000e540b19880320819621000344800408032630036e4802c083fafd00005c805a021230001e080ada100462480120800ce50531b08012567fa4003c08b7aaf00002c8004080ec6900318c804408ae440028,
  0x1d49c4002e080017f2afa8080aa0957040012080b633000718800a0800095080017501a4e50006287fe800da79bd0c0006080089f0214d8809c0804adb033b508006081b8110009748036080b7350028a8801c08004190204c0801a0bad6400700800959566094826a04b318005c1e6860000c0802581000bf8811412e1a000a00806f83000de0820c0807d3f0048b88340081a9bf000138801201dcc4001201a7c000268506040048084ef2b0000648052444fc0001204fe84005c342a0c004e049408001205117c005408a79a700004c801c080002f08000471babfd00500813a030001cc803c080be6f000244802208020fb00871880508039980010080008b02ce9880a408028f70b10a0802e0800287029f04801e08002650fd728801e0800e7102565c80080818e330017e482fa0800fd1000fc8800a083455b0001a480b40db5c400b40800577b736e4802a9f3c30007e0a8509d00000c818c,
  0x6a6b8c0024027ecc001e08001c90302a8801c02bf800014855118000c04ec40004c08003fb00e62880020c8f74000c01e7f400ea3389f8004c08007cd0082e0800631cbe4003e0805da300cd88802e080c7630019ec8054168e0401ca0800bfb1ad100811a080044326c36c804c080833f00a86c800c06930c00a408236c30000f4818a080c56f0005408074080d2b300012881321c102403fc0800a9903767c800a1124e8001e08001e731c5cc8020084669300004c802a089ac800280b18e800060800f4f4a67e4802a08001a308001a50946c900140846f21000040801c02320800085228c800221bf3cc00120801df5000c3080360850c6b00005480ec08016250071848022a7dfa8006e0892c050000448184052f2c00de0800acf624708825e0363e403660800b5d0088e080261338f400540800d210a90fc800c72d31c000a0808bd50032408032,
  0x800371018e2480281f49dc000208002330aa890803a09c71400480757440024080103903cce4800e4cbd4800e408002ab02aaa083540801b4f03d408801008008dd5cc358802c2387c000400809bcf002f40803c0800b155ee0d8801e08004c100720c800e1a58500094136b18000ecb61740010080438d00cc24802a080079d02ce08800c0800371004c208018080008b0ce1f080860c08e400160811767000fd8801e11679c003c07278c00cc334a040084a5191400d2080001f08000a737974100c6082242d0004a4807808000c1080011501baa5001a0800d2b015a30801c08059570002e88006080ea350017c48002038d88002a08278570003bc80a627136800600801ddb00229880ec080007f1763308072080128f00f8b48060028c6c012408042e301542c85c6080006d034af88034080007f040710810e0807b1d0019bc8030078d5c00120bf07000960800b511459bc800c02a1d40008,
  0x80055d064974800201d3c003dc0800f2902d438806c08038e3009bd08086080010f42201480428bdaa000400805cf90008a0804415029800280802719067278802c2fb330001e08006531cf4cc8042080055736cc70802a08001151603fc802a0800a7b23ab48800a08078250038dc801408080410006348010080617900533483e08063240048081a5930000a4801e0800059080006d092ce1004236784c0046080083f15c93080200975127000010800a0564e40024d3bb1c001e0800373207978802c1419e0004c2a6f780054080eef1000420838a03063c015e05aef0003408156f1001518809808018fd002818804c0a34a0001e080409100348c80320fca000006203e7c0030082792b000e5c81aa04f640018608016d30bc36c8066081970f00039880160802c0900104480121356780050081019f00183880a076dec8003e08018b905f2248082bdc588009216130c0018,
  0x570ccc0018173e44004408001af08004eb01282d00300fca7c007e0810bbb00221880460807ba1000c9c803635dfc000380800e7503d01080123ea6ec003a612c1801bc08004cf017040802608053ab005b94804808031c7000c5c801e0800d1f102128804008029f303652880321c443400060f1c88003c0f20c0004c08ce125000078802616c10c00b4080006b08006f104abcd01da124c4000a80800b8d57a4908334080028d08005c9006d39000c080a26b0006f0806e0800a930026a480e40808d8500053c8028080043f0142448018080015b0123b480260c590000340acde80012080010d0aef5480480800d0100db6c80b009f4cff000014822009ae9c01e608001df080025f008689000e0804c0f003d2480183d5d94004c08177dd00261c804a0b570000360802f83000db4805208151bd0010b080cc1deb48002a08073e5000294802a080786d000270807e085b97b0001ec80d45385f40054080051b0091c48010,
  0x8411c10001d4803c080021d056e4480360800d4f082128807e0823561000084807e081ded30000f08008c6a220002a0da8cc003408004d5731b8c80240805cc30048b4803c0805c4b01d244800e080f269001ca880341ecf600006492a1400860848809000088806a06cb4c005a0800b9b00294080ea087b21d0000e482360a000002b608c64c00126ad1300002052d440058088e0c00d41a83cc003607443800d65e1724022e080055103c960802c080268f012ed880305e1278001208003c743d5648012080094d0548608040080082133e520808406a638004a07933c0004bf0f4c000210b0b80078855f680004080002b08000b505dd8100c0c7ec0000140802a890071988018080259d105f3880f0677d08002208980c9000024825808c81401ce3b8a58003e08001bb0218d4800a0802755004338847c4c0270008a080fb8f00028c8028,
  0x80025f00a53c80680810e71000304813008016690088bc80060800115062b8080321d0b9c000a080094d00de1880c8689d3800060800067197f4480c6103d20008e02772c001809849c003671a0d8000e0800683043bf480063a0a00009006b0e0014a08001b706c15482e25ee188005a08009ef7cb06481ec0800b6fa261fc83c6080c09b0057b080100927d7100003080540442f800180800dab100ed88078038d48003c03b2500006079adc000c0801f7511295c80080800cb50026b4801e08032150009a080040b3bf8004808013d90014b880240800bc362f340801854d6b0002c0800935024fe88064080139100c8d08018081975f001740802409a278002c1bf1a0001601cbb40006080040900d0988018027dc8008c0800f2501b0e080a6080069d25c0ec81f4081191b000dfc80e4080e70d00716c81e6044a28001003dc9800080802345039578802e,
  0x110dfc00200818e1d00026c80660528d0003abb407c0008080151700d48c80240802f4b000d2480d284e200000a0800d2b00564c800611436000660833ddf0001148014080146f0468bc803a081c7e3000d98805a0ecacc002c08001d3080035f009c75004e09ebf0000c0800059053cf8802408029830010908022042d2c004463f5bc009408165010007bc80081222cc0018114b2c00760813b790000f08036051dd4000809a92400240800125015d0c815608028c105b720802893b070003c080018d0165a880d4080dde70036508028da9a60043a0872aa900002c80dc1931f40260081b2050003148012080121f0353908078080034702c7e080b4080bf5f005848801e0802eeb00544c8016080023b08002ab018271003008032d10004b0800808000a708001b7029561002a08e3b99000064807008023dd03a9ec801aa255b800460825601000a44804804b8ac01c208011c50258788102bc15ac000c,
  0x80244d04d2c082d60800b15012f5c802808017cb007ddc80780806439000f3c80200807b5f000284802e08003b94fd2c880065e2d8c000e2da330003c08002953648f8801006979800720835c0900017480840800da3013074807a0802a6d00695880dc08002c501e4e080020801aa70149d48118180264001e0f7590006c01c2a8005c08019cf002560811434b68800a008099fb0038b882b20811ed9000a8c8336080046909211881160800d1330631c803c1c4d8c00120801fbb006520800a080351d002664800647c640003008001670125a0805608024290023548070080003b06534c8002649490001e0421f400640801945002694802008006cd004dcc8012088e26b000038802e0c7914009607c860001e3fd77c00020800335032320803008008ef440a4080480815e3500235080700b5a1004981ac220005c09f21803f408193e10006008008026e30000a08002f50050648030,
  0x8008e90b771081483048c0002a14615400e66524e0028008000ef0118e0801e6fc05400ce0800d795870c8801608127610000cc812e08000a394324080123dde1c001665607000062541e4005008017c9030fac800a0801241065c70803c080004308000490d02790012c8b1ac008608011e70154a883180804b5900068880880da778002a0807243005574803224d850007e0804e3500149c809a080217307e5a0803c08a8c890000a8802a46890c00262518a80094127aa0021e0fc3d401980e1bcc007854e35400dc76c71c004e08000b35380b081b008004cf08949080123f126c0002080a5c1003bd8802222866c00aa0804465001af08012204794002e08016b50030f080680fd280000608b7b4036c08265270000748004080015102d8dc80183c5bd4002a1b9b10004a29d47c005e0800eb70687c080c816bef00138,
  0x48e04002c08001c1019f9c801ea6d44000060816ab90001cc802a1f936000843e0d3800600805135001ce880282d34f80020108b18001608019790187bc8054080165502ca84802c0800be1004ce480d036e994006e06842001ae0a32b400b6080881b0005d880300800a31003778802202304c000802648c001001d97c0014089266900007480180616cc0042cef368029e080075700794480a4175ae4021a0800de501f3b0803c0801619013308829c120080009a0800827003dd480da27f0880012a10a74000408405df00005480a8080ed41000ec4802c080cd97003254801e25ee080006080044500adfc8072c1cfe8003a0855b370000fc801e080161b000be8804241f184001e280000373c5c8804a0920aff000034803a08052eb0014a080cc08001fd011ec881760800eb7127354813c185f1c00680800fa1001e048006a24ad8003c,
  0xee9840084080015d0796b4808a0816165000ad880a601c254006e235b7003f40800959034e1880180800db74087c8809e081264100041c81ec2ee55c0222080042d02ff80803018a9a000600802807007fa080224eafa4000cb85bdc000c08004c1005ff4800c0815edd001e6c803002793c0056146dc80046080ebb7001aac80d40807e9d0009c4803606522800cc43bdf001420800065080048105229d000c080015101305c800808013812161b4802a084dc7d0000d0801608024d9019614810e08007eb3db5288414080051716ad6081bc686d180288081c73500016880200802ec1000d5880580801b311d8a5880140af7800016080f42b003ce48008907f54000c080f9610010e4802a082e87f00006880120d04fc000629bee8000608913d300002c801008006f70104dc80b41ea4c400b40801f7b003bc4800ec0923000180b01e0002a08032170063c480761c1ee00066,
  0x8013810011b880182674c8000e183de4001e080364d000ca0803c2388e800ac080477d001f508150080808f007530828808018c70f70e0802068fba0001c96ee080098d975d80138cbeb580028024df800e608025130024d480160800dab07188080b408022e1006528809c08001e724a860801404b118005208027b306da94806e2bc7c8001e0cd0940024080909b000b5c8004139c2c006c08004bd1799f48036083cf89000048816e06903c00620801a87006c38806605da84001e080123100104081f208000a7080022d0a10d505aa22b6d80006036cb400060800e4b00ef1080080d9ba000060800a49288ecc804010d6f400140812f050000f480220804c2100d42880060800ceb007df4800e08225ad000bc0801208001df01ef64801602abd0006e0ecce4000c21722c002e080065b00276080140a15b800360804a0301a35480220875d63000048804a,
  0x3fafc00ae0a4f980054624140003609eeb400481fc7bc009a0ac0b0002c080004f08000650f4f59000618709c00ae01aed0005a02a68c0048199d140046964f80007413d558002a087ffbd00004c801c157fd400660806791002f4081380800cb903db90817a82d274006c06d68c0018080189d1692cc81f80346ec0312080002b080014b096841009e0802fdd001154803c0801369058de480840801da5055cac802e0d5f48003208009a92bb5ec802a05cef0000603833c003608045a300d078803c6b2c00016e080023908002ef03054500240803f370007fc801c04fcbc00380603ac001e085009f00014880fa0e889c013208035e700c5a080ec08b35800822b6e84000e0c38c800640fcae0002c01b6c8003608691b1000044806404a67c016403b974003c080dcd300277c80480d8694014e,
  0x8030fd001d6c802a085f88000606d93400122f1698008808002ef02e1e880060800595003e1c8048025cbc0012080042d1fa748801e08008e902e4dc802016954c004608007c91f3c80807e08003e508c0948122086cc7f000040856a03b9b4018608005cb0039208028097230001808001a501b960801e08030850008dc800ed444580012080cb990029a4800a0802be70020d080123aff140024080416b059ea48068d3f55c000a6c1e00010a196e1c006c12cf2c001208001f701a630804608000ef36af74800c0800f29001dac800608132f70000c08018a8f810002a2b2d8c0074069f8c001e080055d1107388028180000d79c638805a155a54007801af0400361a3fe800540848c070002108354080026b015888831e08004fd006fe481dc0408d4002e08824d700007880020800b1101a854801c2b9314002a08040a30036a88012080033d0089948050,
  0x8003f1707d3c805408016f900231c804208092a1010038803005e1580062b196bc008e08188800c6083f44f00038484b8620f2c001ea40d200070090240000208009fd0bfd648012080025925a82880640801bd7000c3080300895e9900003082ca0801a03002e8c802a08a7b910000188032118c4c015003122c005208013d9005ee080422ad8e4001808068ef0198b480020800119018c088012087078100002c801608155b9000d6880140662500078081104d001b408040583bc0001e77042400ba039690005402da980014080035b011cc080189d6a30000608130990003c480961cb2480066080062f01564480182ac22400900b1fd4025c0801d3f0a9af48084080037703459c80925af9880184ba2a30001a0c2ddc00120800355080046900d209009c080004903cbc081da2689e40190080cfa9001d1c8020081b7130011d4802806735c0080,
  0x800f590032ec80b40802c09030434800a07810800360ddf9400120800061042a68801e100a04000c08001373aeb948012080102b01815080840843a80012080016f07f404800e01d1b80010080007f08002e30eaee900ea68b89c0128082fa0500008c80a80801d0900648480b4080229f000c6480840800419923f7480fa080006508000b50ce8b10018080046308008cb0036c100240b425800200809287009d78801c08005ab20d780829c66606800460231b40036080092f34f410800608000130d467c801e080103f002928800601fd34001842e0940038080e657000524803c08024a10224cc800a1b10b000120802a9700294c80620800869003cc88046d2a10401b80804ed100062c826ec7e15001fa709b7c004608343bb000450802c080036d86fe78800c1f792000547e8e880022080020b123c6c80200bdf34001c05c43c003e027dc0005408117710002c880244f2eb00046,
  0x82162f00080480624acbd000a808000fb080016724d0010004080010d1182d880c031c6c80056080e21900035c817e080017bc97d10824208d4f2300006480969327e00058109530000ead35b4001608007db0928c881760803d9d0129ec829a6d4a28002807c81800182c8db800866e869400703072b400080800fe9003464803a1ffd88000c39810000a808012cd002df080440cdfb8002808575800722e013400480801669003e0480060801e6d00ca088030080003540ff98801e1756d40054080468b003abc8066080f0710018788036080094f0057548020082303b00017c801c0bfbec008401d1b400128c14f8000c27f06000260800151080038b0519f5006a6d500000f0080059fa7532080f802917000960b9504003a08000ad08000e50e3a31001e92a93c00483bcbec00ce04730804b6a387f401140df9940030,
  0x800101669a4483481b32ac01aa029b20002c0814bff00018880280816f39000d68809e0a03da9000014801225478800060907a29000034813c0dd0f4005a08086a5002b2080022ea45c001e14b4e000520e3694001a0801583001a68800c1b5890001004a9d0002c787f780042093d7c0018080042d01357c806c5ac10c00cc6ce0140120215e9c00603ab2fc002a08008e9020a8080280800059080048b0ae51100480800c9109dc20801a01e8cc000413dcdc001a08077b900053080640897411000048807a0808423001324804608001cf080044f00dbd90134081002d000380846008001af02e440820cd448a80076081108300029480200802eb10073e4801008036ad00cf5480420d8318003c17a420001e43ed4400d808001a300d50c804a228fe00088080033b0077108020064b70000c080224f000a48800699181c006c0809d3d00037c8040,
  0x847cf30001cc847e0800067031dd0806c317d1800ec4aeea001300878bcb0000c080ba15492c0036cc46e0004a01cdec0042080e3d100207880400801a35023628815e08028610153948006081417d003a00800613495400100838f0f0006548012080023b0563d0802c080249b0024c8801e0800ed1000efc803a728b9800c008000b565fe6880a8267ca80104081af7b001bd084420800709107f34805008016070b138c80520800e210032b8808a084653100021c802c48c674029a08003d71066488018080010d033d28802e1d856c0012684618000e080acf700ca8480840800b290ba7f4809a08000b308001a3058aa1000208069c5004f9c802204e34800807747d80048080065b055928800408007c3653580803633a3440060080099b0b2e3c804a0800083026ec080240800449080088300380900520800acf0071ac80f80802fb300e7dc8028082ed27000504800e06186800ee08002ab6b9e1480a88d08f40144,
  0x800065080008b047f710032329b9404fc0817d7100105c801801f0d4002a01d2b0000807b04000d2083b77900005c800a080089b053d48801a097fb0300001c80101bd4ac00801fa8dc0006032db8000408001a503f7e080307029c0004a0836d690000bc8040080336b00336c8060084d5eb00009c80080811ce90004f480420801b9100d268802808116bf0004c8801808000e3450eb8806244da5400120966b050000108220080661d0037b080482eb36002e2080035905fcac801a0859e45000058801e0d9754002ab3d968013e080013301675c820e0800397c97c8080427d4bdc01800807d5300c2f48008047bac00a851eb0400960805ed900217080220800c0b632b14804216f788000c080295d002f7080145a6538002a080ce4d0026bc801e0269680094a3a67000382aa7c000720801f4b06d6548114114f440024080014b08007cf00b70501300803b7b01299c8020,
  0x560e0005ebf96ac02de08042cb000e6881f639d1f4000e08011a1084be0800a08000ef76a1548074081dee70000dc803a0800a310021f0813a086f0c0114082f9d500040c802a0800b1509b500800a086c4270000b4808c080387d0012ac80c6080024b021fb8800c04169000d6080107b04f04480560800fd9001478801633b2d4006c0807d390017ac800e0801433005df8801c08003ad006480800c20ed280194081640f0013c081901fdd60003c03b1a8001426738003cc080046308eaf880cc09e58f300001080361d7c6400340800e590f738c80d202c178001e08006550cef04804a1faea8001c0800373080190805c08954a9000038800a0818b150000cc80180805171003a74803858d704003008080a5002084801062277c007e068e08001e0825a830004a4806c33db2403bc95e2a4001006489c002c0c15640024315764001c1a853c005a,
  0x805539006b1c8012297d50001e0fab0c0002097270001205ba14001002d5c400fe0800329175b508070027c9004f808000ad03e28080b00800185b5352080a00800af34f9aa080cc0800bdd00a0988008023578002a081e5cb00040c800c8133ac00120815c7d000448801e0800b9304873c8006080013d15fa60805a1724b40010080383300603c80a80f0b1c004e0802d070005a080024c4584001e080555101ab60815c06c9f800d608595c004259e9f8002608011f5073574821c110e6400d20814bd3000fb0807e32c9e401140800e873d0694801c080812f01376480721b4350007a058c34007c036c9c021c0803a67001cbc805608504000242aba98001c080074f01944080200801741059d808022080834100341480622b9f780034375f3000428c9a2400c60801381267c0080b40800a75003ee880246050700038,
  0x9aa82f00000c804208385690000d880060802ce1012714806608000470463e0801a01cf6c0028476124000e08691af00004080100800dfd3d39e0803e0800d3f022ed4800a028d70004e081051900048c81380800955005d8480ea06981001040805bc9000a1883fc029c50005406d19800100806efb0060a8816e0800f6b00891c80660800fe90023408008080374f061990800c0800b4703b0f880880800ef9009468800c0365100020080010d080082900d9710030080021d40d99080586bbe6000b0128fc001965f166c008408004fd005cf48066080045d0e9f408038037a50021008002c500ba5082263fa11c017c0348f4001e09ea50000a080002b4cee648002171538003608003a9005d1480120801021124df880e80804a39005fe8801a420acc004e08004c109263880c408019510019208008025db0001608002090dbb04801a10001df01e050808e06849c000634e8b8002a,
  0x801b9d177208801e81b8fc0058032ae4002a0802dc5042888802a080110b00540c800645d0c80122035ac4004625b1c800740902ba500002080d2043514005e080901700048080180290d000620a0c9400160800e1d0235e0809e01a48c03780801549000ee480ba080bf8d003a4080ee181f7400bc80c654002808000e908007bb01b2c500540b12040090100006503a08c802c589c34000a04ab98009c2a48f00018148c80001201b1d4000e08079d50005c08022080de6d004df480483d7214000e0809dc30020b080a00612f0005a080017f01194c802c2e43ec003c3984f4019208011ef3734f882f217e3d4011c0f57c400f408013af00341480e61a6ee800100800e951731188014085ae2d00029080609d8490018402086800262b1ca400480800d2b002474809c1fb5ec009a709bc00042,
  0x80253d026598806e08089cf00346c801281c5a800160adb74000808038e302cabc807c08030230022d480c6082941f000bb8821212451c00d008011ef048fcc802a08041f900cb70802a08023f901e35480140807eeb00e04480280807d4d0034a48026080014b17dec8803a0801a351278e480aa08003a90084b0807e08554c50000ac824c0804bf700353c806c091a3c006c3e4d3c0004080006b47e0ec80420803d430281a080201049600052395ba401340806dcd00247c811a08002f5ab7820802a0e01a400100801acf000d5c8066082c10b000ba0800c743118004229825400201ebe1c000608004630044688010081c613000ee88072080113900b8bc83562bd5a8027c0837d810001f08016038b44018804417c00487c490c0036080022d095b88805208004b10371f480c60800dd300670880061c09a40006029130000c08238c3000948803cbba040001eaed4dc0026,
  0x207f800820806c730056dc80060801c33001b4880240800c5b120e1080aa08005d100472480400800d8d0047dc81920800c9502abe883c808020b1002cf882b608496310001ec80060800fef01287080980800773127be081fc084062b0000a8802a1cd1e400020800cc725a890802a23b5340012080071300702880160c26f4000603cd2000260800d13095bf48024aa966c0006024b8000184360300022080c17b000ffc80181673c4006e0800a13031300801c1c0728015810001a300b1b88168080058f4ea658810006394800a4aa2600005e08001cf036f6c840a080c8e3006a7080160805125001584807ea0bc48003608059e3000774801e08001990fe160806008000539ec0a0808608299c900095c801808016e5011734804c08000ad05430c800e23d4f000b4143078002a08066950013c4810c08305dd0001d48024ae7c8c00441f1df400520912553000018801a5d109c0046,
  0xd3ae8005a5fc0dc00149d8db40006832730004c6021d8005c08019ab000b008016080031d080033700b605002c08010f312f9048004262bfc005a043740002402ae5800cc1d352000020801d870007c4801008024df002184802a663468002608156070002e48016080091d0047d080060ee17c0078073e0c002406053400180819db30001ec80380b67ac001c080011b570c54800209c730004c0800115018ee8800c3b796000560474440442080d5df000270802c462748023208001e70110c480080fb4bc00b2080048100c6c080a408011590244a880460800647607dac801a0800a850038688072085326700004c800a0800ce501ecc080260807603001994803a02df0000620291ac00820803ae5000e58805c08001997a648080300321a0004284e4c400060941b0002a085a8e700011c805a7dc15800580805b3d00bdd88098,
  0x8007c97e34cc804e0800c41001e2080baa4461c00160802fab059880804e0800ffd0c5604800c08001070600cc8078340ddc00f00925a401d023ef340096080098901b29080220805b25000a5c86364cd58000380803091002e10802e080543b00641480c07bdfbc00140800287009fa480240817dfb0011fc800a4daab000187c8d800002b31b9c003a03a158002601faa4003cadb934004e2000007d6ee18c00401c860001e9349bc000c08007f7dc311c802402ba340098324be4006a08000f10800281036301006808165b3000a30800aba03e4007e0805dad00fba0802a0800d1f1dbcbc803c0808f53000744801e08010210182b8808c529900001c1cdc58002099ef08009a0d85dc001a083860000c059c4800a0080017b083cb8801e8704440074024d9401802af5cc047e0800af30042a8829c08078d300cfd0801c,
  0x4cb02c001c39326400060836cd300075080244a11980024080005908004eb098941006e080144532b8c48270080003d07217c80ae08592330000b8832e3f005400380920daf00001c8010080023b09573c805008008db04744c8006033ef00018107c20003a025854001e080597b001bf080302f5350003e0800aab0bf774802e419688002425c7d00006082c56700030c8084080079d434514807e0800df30d5ae0830608001c1080023901113d003c9a4b14006608016f70466b08008022dc0000a0801bd11540a4801a0237e8003c0397000066080f95f0015048076c836b8040a08086a500069480be0806a6900a63880243f11700024080110b001128805008047fb003358801028cb480036085a30100009c80c8080008304d084800607e5e000120801d4b043bbc802408004cd005edc802205ddb0009c045d3800260800757137b9c806608002e725a42080b408014591f83c8801e,
  0x7049800125df4940022bf9bb001143e50f801bc0800071046c5080bab5c5fc01f4b4ba04019289f5f0000c08381bb000058801008001d3027768800208002571c488480820819f7b000d508038080091d00fc408018132c5000340dad78004e080426100e0dc8026080052f6523408034080403f00067883da1a221c00cc8b213c001608062ad000ae0802419b5b8002a080298300879c800208000ef3116c0805e12f0e4002008002337e9ba4803608006d900b46880ae34443400240cbc01f000004804c0800e8f0014dc80181cd7cc006e0d5c10004c0800be9047838821e0804dfb03ed4480460802581024030809208003a90ac7b480ac08018b900102c80260804a6b00120880ae6def7400c60ea10002d05ed260003008002a136130080067bd8bc00220802ccf0075f08038080019118eec0800ad6386c003008702c7000144803c0311940020,
  0x803d7500d5208016d26bdc00060805c090096a8807a82d9bc00227708b000a808007cf0be8608014224fa8008408096a1005cf0801008001fd5019f0804e080e23d004f1480420800dff019b30809608335ab00008480e40802e03027aa4804e13a6a0003e275a2c00e8080220f004c44800e0bb65800340801f9d076890802a0800c0b0066b4800264760800420800a49063b8c812608012b5001d68824c0806809000950803c080321d002b588028354d68006c0812a870002d0804a080127100158c804201d6c8021c08009070254e082fa0808e91005c1480be0800e9506c69080245d1248001e080541100039c806009b432b00000c80240800c8903fa5c80361a9268002c02fae000163560c4002c1dfd640004080139300197480360800d0301b9d880140fd00000100810c67004b60801e0801faf0171cc805a02a87000de08228ef00038481ca082719f000b608046087251d000054800e,
  0x5bc1c001e080100309b2288076080850900057c8120080060d162aec80a406f3ac01441fb7b40028a5cd74003e080229d004ba082820805c77006c6480fc08fff2900001c80180809b2700232c800a87a1a0000c2000005cd66c88084080008926b200803001c7a0006208079f3001ad480f00657f40016035f700044178738023408001cf09496080e408001c9080024100fc59001c08abac1000060805410b7c8004208001eb0d61f480504fb13400b808767bf0000cc80602f3f340006080118122de9880241f7f700084080544901c9388026080175d003afc81da1000067291c9882ee3d3924003a08008ef0a6038800ccabf6000540801537356aa880061a37fc000815e824001c3993240084199f4400800806f1f0035fc800401b5c400080800443114de480821c3800007a651854003a0370f80078081f7e10009a880064f9074003e,
  0x462b40001408811c100008880223224dc006e08024290006f88046464eec00fc0a9611d00000c84b60800151082ed88212037b7c01ea5ac3f0000808005b300478080108fac60000e08868400481e6d240034019e0c00020800347009ed8801e0805cdd02b7bc80061c5200003c02a7d800040802add005e80801a0802c8700080c8016080043f006960801210da24002608009250b7370800608046130160fc801254ef80000a082ea710000cc806e7e247000120800191010fcc8052081048001a0a866400642e36bc012802ad04024a0800b9b004f3880200801b37000ba8802408f57a9000020802a0a08c81000014803008018850015648216024380001003c72000240831e950000a8803c080089b008a6080d83a0a70029cb3be0800dc139800001808027a7000c90802405f058003642b22c000c08000470e32448050,
  0x2f01540036030e8800140a4e60002808d33b1000030800c080d34b004b788036080288103012c801281ee68005608006231a4e6c806408000fb047cf480061ccea8007444624000040832e690006a8809001e4c800e60806f9d00100c807203014800a8095bbbd000028804e0800a617c253c809c034f54001c0aaa5400740800655034eec80de0800757059f3884a4080119b061ba081920e1dac00040800b516f7fec801802921400420819f7f0006c080080809e230005b0804c08001c1c3f4c880600800fa7001fc8801e080d6870001bc800e07838000166501e400480f933c001a47d8f000463b92ec00c008094b500c60c8012078420000e04cbf400820800d810068408006057bdc0066080150500796880140803c97010540808a08002e7027aac80340800133053c64803c08005b3445584800c0800c41009294806e0800647007c788028057d380024,
  0x81a53f0001a88078055c2800524ae76401e20847a00250080011908003cb00f181000e0802285000a9c803c0d5c34002446822c003008003b9612a7c800c466474005e0802f7503d11080720800b030f39cc803e08007ed03cef0804e18b704000a08d14f5000060802003a760000608041f3005d3480ac0bf24401200802c5701f914803e081342900020080c00829e8b000080834c028f38002002c3a80004085c2000140800a97330a588082dc319400180807b010027cc8074099b5d700001c805e1966e00018080036d05b830800808000a3198ca0805408007c3001e68800a08055f302d6b4817008001b700c6f4808208005774050c081d60800d87136b648016159a680096196c8c003c0666cc004275bac0000201dd5c00420800c41043a9880600828463000158816e36f22c00040807321007104809c02c4fc02f0080384b00430481140202b40010,
  0x8001077fbee8804408071cb001f90814857cea00192080657d02466c804482f25c0006080207d003f58802208011810078248020116f0c003c08027e300cb84802808000490ae2f48126080202d008af08026081573d002c3c801e086f6a100003880306b2b2800540803a0303a900800409641590000188042080fbb100069c804a04aae000240800b03055178802482d750002a50c2dc0024080005908002ab08090d00162c8a5800c208156910000ac80360802bf30bf0d88252a3ddd4031e080064100273880340800be969aef0803c0800119061c08807a9e7674001c08004ff016e3c800c0800f25048f0c80060833787000078801e12a2b40014a8445400540576dc005a08005290124b880040800b29001440807801c23001560802afb052314829c0801da705679480180803ad500295c806a0853b550000488006080044f00b3f480a8080f22700066c802408530d700009c806093be5c0018031d04006e,
  0x80006d080017b2ed911007e08021f50350f480080302d40058062f340030080107b1d541c80200299b400340aa3ad300000c805c0222c400300803c71016e948100080b25b0045cc806808011ef00343c80be0800cb501111880aa080015d00f0ac80fc080170f00a1148498583cfc00160800dc90331e0806c08378fd0007088018090d98005a0804e530301448006d030680014080686900037080040800dc7002b08804411bd20007654c2ac004e081374b0001c880181e95b8001e17f2ec003c5a3504006c036f9c009608049ab002850806e3dc91c0012080008b034330800422bd08000c08000c192df90802c070958000608050ef0275b4804e029e10006c30dd38003c1c68800034080037102f0b8803cc13b60006e08035bf00619c801c0800d85152ebc80540a8aec010a08020fb0045b081660802beb00b154829a08041350048908060cebcb0000c,
  0x61350003608000e508000e94fd6054032403e2000120d91cc002e0817c6b0002a08036041ebc0002037cf00018080006d080024b1eb24100841692e800400800b3f001a58800e8ede7c0004080142f024474800608008bd00c888800c0e4cf0000201c07c001c0803a3104de2c80ae0800551835de8804408020c500e630805a0801a89001e1c8010080526100036c80060806b2d0093f080240800b57075af88030080214f008cb8804a0c796c00760801445037c0880c0080071302431880080800c77005d98806608039910097b4801c04b924000208011a7000dd0802e0800239287dfc803e08002c56cbb2880280800c610e9b38815e0800c732f00bc832205b2d8047c2a8ff0005a229c64002231a418000822a078002801c0f800780814d41000a68806649f5b4000821568c0034080022d2cc4cc802609cf481000008806c08004d500e1a080120b8c64003c084708f00011c800a,
  0x80096b011e448008b1c9d4003090e894000608003d777242080dc08003a9080065b007b79005a0ffd7400140809c9700a55c801e08008ad0029f0801008002e700e5b080480808ef7000420801a0801c990051ec801013731c0018044184005c3001c40046080028705de588116080018501c3dc80060803aa5001c60836a02f574052e2cf370002401a658001408007c30d7000807699e16c00060806e45000648800802cfc8001c08011ef0012c08026080326302a28480064084e80006080574700125c80480801b5500293c801c0973ec001208022a3022d10800e0823c5900019480ee17e4b800180473e800141be66000180801ab909a730802a02e784000a0901c800c813b2a8006408002ef05ca30806208166af001574821c29245c076e0802b690033b88058080230b007c0880180804bcb003af880240880b0001e7dff940006020c28009c,
  0x96087900001c800608111fb0008d88076413a24001e08000170ccc00801e423624001a0204b0004c0800f670087a882ee080033d075f0c81020a60c8008408002e3400cb0814494cff801e609985b700000c803801c264001826effc0006080305502f210800c0ae658001c08000ef03b4c0803e08015d700e83c8012d2442000a8151190001808003b905b060802a95bd8c00f60217a000486c7a90006408199370000a8816e99a79400022355c8001808009eb845528801803bf980006048aac00600286f4005a050168009a09828fd00000c80da080017f0ef7a081000829717000360803608006f100cf2480206084dc002229e6b000480800bfb734e208002080023b08003d1008c85002a1fdf18006c38fc9001240801d8702b21881b6080326f07698c81a083275c0138080462500457480dc0803b8900f38480320800cb502f99080ca,
  0x829ebb000228804243869c000e09374bb000038803608368bf00004484c656aed001be08007d3031984817a052780016c4e9d380050babb880034080006d42bfa080060801edd062e448078b9724c00180a59b4008c59f17c002808003b342ca44800e0802d4d0011f080dc080047f003858802c08004a301a8a08012020abc002a08213c5000248801c97fb30001808001eb090000800e083093b0000ec8046080017b019f988002082561900008c803a08011d71f34a08038080d9a90060d080dc06ff7801b2080024b01757c8160cdc6d401b2030190048c7b6ba80010080467b000a08800601aacc00b60801a3f01b680800a0800265025a348050080015d084d94800a6af0f80056311164000a080006d08000a7122e69007a034814000a080031d35caf080b604176400128dc7a0004008068ef0017a0806c175d5800260800e4b004b6480762460f0024e,
  0x808c1700054882f408009230101c0801002dae000241b5508000e08000e3137c7480780801d7d0107b48058cb6b2c0006080ba410049b08090045a5000488ff5e0003c210ca80018080045d00ec28801a080016f03ffa480820801b73020400804208001bb08002870249b5006c0218c40006085e7800360b7324008c0800a3133029c806602f698002a08c4040030080428900053c80e40c305c03060800cb9006440806006d70004a208006a10106a4800601f1d0001850c280004208001df022524803c080094341e68c806eaec7480064080017b08001b70475e10054100003d03e4d880728e35fc000e4d2598000a080316100050480480837b6700005480740451dc000a080094f8c1b58800e080029301547c80100801dd70080ac80188d0bf4003803ce7400120800bcf003d48806606e3d40034137a6c00f0364bfc005a08006fd0cb0108024,
  0x85774002e08004cf0052f880020b7b8c008e080017500f228806202500c013208007e10a85e082a44a31a801500800bb709d008819802734800067661040006080089f004bf0800c0801c810255d8801a08035e70010948028a8a22400720801795041e5080020800509080062b0033bd007204abd8002a12ab74019026c51400088aaf640072c9da2000fc0b8a48007ed0350400041bb5ec0012080060d06fe40801e038b5c0096ac8eb8008a093038d00003c805c04f6e4005a0801df906c0688058080163900520881102e4248001208074dd00049c80340800ec3040c14804e0800c5f5f00a08020082660015c080099b007f5882e610e4a40008768694005808005cb00e7fc809676bb100024080357d058d88804e08ca6b7000024801a08458f50002c8802423281000d808001f70564a0800408000710200888030080917b00e56880c8,
  0x93b9c020e0800223051990800802b5800016ac33a404ce08360d90000d88068133768002406e660003a14b4940062082c959000a2881240be0200060081fcdb0001208048237f30000e080335b0023bc8024080b6330009ec8030080110b0747bc807e044b30005e1976dc001e080097106a188802c03d0c000640800ac1008d4881200e36e80084080006d0800101024c9100327d8db4008a0601a8001ed4975c0004020fc40026082383f000ea8801e4b21dc00240804c93006aac815008003d776ee448072019a2002166e26f4015408010af00c20480d40801619153b54802402a6ac00d0036b94006646d070000c0801e3d0040f88006d685c40018080b3c5008d3c80560800be904d47080de08001bb0306c482880864ec000633b18800b8080016700ac9880060fcd44005a2ebd08000604c6bc002c,
  0x8004b1434a3c808401b0b40014080132d011edc8004080c433000624800e482c98005801a4780008570548004c080041b0e5aa080360803c89002e5c801e0816d2f00091880060bf36400063da2200032027de400840379ac009c08036f700095c817e0801393000b40809e3d6d2c0070080002b08001eb553aad00663ffee8003208005d50221d48076080015b8ad4288026af89ec00180800d1f0048d4812c04e49c003407e60c00aa51585800a01cb3d801620888ca900002481fe063138035608031d500226c80160812ec90001208018c4f470000e0427f400340374ac001208a7a4d00004880380800209008c4880540945231000010801203b2cc008208031430009d8808408004819f5e8080120d0fd40018a32edc000e0800d87067690810e031724000408001b7334fd480300802c770086c4806e080062bbf455080220264cc00e0,
  0x23176400403b4474004208000f1159540801a080146f10127c802823f09400180800f4d000ef4800e030b500066080009503ad24807e103da801300801e6d000ee880a80802d4900058886de08000530d06ec802608006fd20ad90801e080703300fc1480220804ce7002310801e0800a610027e4803c08002f909c24c80081cb4fc002204441800723419c40002080906d00280080182a6130005e77a324000e03f3e800160803857000da48050021934009c08010a308a4e48048065e840012157ac000180811ef30006d080060800f5302cd1c805835076c007e044cb80044039110003008035bd0262f08154080006b08000dfb571d900149a7860000c080683f01b3f8802ec791040038080009702a76c82b808770b100008c84c81a97f400b21cefd80060080013d04a86880ae0d70ac00060802e3f0023d08054d34928001a5b1e640004,
  0x80085f6c824884420803d3f0025bc80900844ce9000174804e891468016408000a70dad10818a0813dcf001c2c803c09285c005c080585b0040cc802453f5840036080c39d0002c88040080009508000bf0e7f7900f0080033d17ba28801408084af000650800c0814959000668804e0336a400e83192b400080869d8d0000ec804615beb00042080008308001c11dc88d006e080022d00ebd0801808003b901ba00807e09efcc004e08004090ac5b8802a022a8c008808086390001a4800e01db580058082231900022880da0801acf0037dc85c23f8d000032086923900004c800a084e227000138803602c364012e0801efd04ccc080f438000036b7548802408020e3060db0800e1bd774002408001f36b77f480b41a368c0076080266f07a2c88032080eedf0000ec800a08006a11030e08066080280700fd5c803e27b8b8000a09edef500000c8006541098002a080229d03f80480c2996ee0001e0825dc9000ca48090,
  0x8000d308000fb331c21001e55d004001467e55c004c1574940008088736d00004c805e4a3868004214ca54055e080b56900325880200804e0b000388801c13e8a0003808042b5010f308048344c20004008001cd0d9c20800e083f24003c03394c00e20800e2f00262880420800a4926235c8068434c44000a08003a93b2620801a0800557029dec80120800d4f1fa8a8801808006410122488030083bfdb0005c880900800aa92f0a98800a030dd40006081188100232880782a523800f8295ca8023a08004e1005a44818001bbcc002808002ef0242dc8008424d8400040d8d4400420802ddf066918803e15fc6400120800617002c388028065928001808003df0638b8807e08002e3053fac804808f6dc008c59e9c4008a08001fd00a1e080120ecd2c00460805903000ed08024aaa2b800243832e00084080158f0a609880600481f80110,
  0x803bd100094880263217ac000c0810805000b9c80160d29a8003c0800a85025a40803c43e8b800186fddb80006332cac0008090d3810000448046080011908002650c2f7100662a381c0080047804001008052a501cddc803e01b0580072a171f4001e08130ff00401880461000013b678dc810815095400ec0b0ee40004055fd4007208abe6f00004880080ab0b800640800481092c708014d8ce08001e082461d0001f480a2080c8110028e8813e025d3c04080801a69003914812006de34007608116b900045080380438200022029d6c005c080006b0800095619cad00040391bc00260304100006080022d00791c80224a54400006080013908002d702c24500c001af04005a0816000008080ae59008e10802e0801bf7077b74803c2c187c0012081b0e50006488006146334003c080004708003b90378e500de100001d0c4e7881a60463640106,
  0x9c391800080803c65033568801e735fdc00582f0e8c00204e84140048080b8f70008ec805208048130004f8801e0809cc100b01c80300800be9001d64801e0812a4f000270804409ff88001c030d50003808006f701948080b202cf9400620805f3b002cd88058080f8ff0006a8805c08000e3080038b00faf1014e080156700a9bc822408002b306bc8c854c5113240114083f3850000f4802e080086900285080140824d07000cf8801608002419dfac4805c08de63d000034807c0568bc002a343a2800180804fa5004ae8801e267fe400067c93e000500800eb1003980801c08026c9006b888018089301d0000d8801a0801499021f64800a04125000180861ff1000060801a0340ac00a0080025f699474803e0800c31005a5081425541fc006608000b512f720803c34b07800e4080035502a5a08012080073700396c87a608118270000d0809c080033d5a0e488006081a22d0002e4804e6b6bf00004,
  0x800d792e5794804608000a31f1268802a0800d2b04f0ec81ca058cd000340440e8002a1462ec00122ba430002c0801093181178806408000c11b621080a40903e8006608000fb01f9dc81a20500e80002a04204005208004c128fef080a2a6875c006e0800cc700b4d08040080007101f9b08164081125d0016b882e8080a07500744882bc546ea0000c08014b70027d8800e084dec10000948072136a180016268c5c00308ca90c0024034c44000608092bf00e538800e0801ff3003874801c0803fdd00c75c80440e9854000a0804369000348804809df5f900001880080f1c48003c08007610a56e0800a456e4c01e00311dc00d401a26401740808ef700649480227b8d18007808000b5bb44488014076220001008019a9006000802c081dacb0000988510080ca01004d3880c4080012549d400806608029d700132c800208004eb008fb080040c54780018,
  0x8001cd0179e88056758794002a080452b0004a8804808058c10048b88012080329f005674802e080401b003528801a089985300007480042de184004213eb28004e033774009603486000bab23b840020080ee0900015480040802b3d006024804208003290a91a08096297ad4003c080024b03924c804a080083306dd38803a02163c005008012af001744804e0986d8500002881e40803eff001650808a050b8c01b685eb7000a208000c7080048b02456503ae100000b080009dc20f7100a408002650800427016fd900a0081f2670012d8802c08031b1000530801008026c300705080c208325010000748094251c64004a4503b000185445e0000c0800061055d48803c08403d9000230800c05fd58000c0b45200058845250000208408c0060080605f0031c480a897f0b402ac080014b38d9dc80be08050800125bcd040020080018500df3c800a085b60f0000308024850d280122,
  0x89b6990000dc800a085df790000f0805c58a948000a03dd94004815d32c015c080748901080c803e313f60014e15063c00028e7740000c0a4528003a080493703ed3c812e0834c45000248801002bc08003e095e27500001480645bfc5c008c6a1b0c00460802a1d054ab080c20800eb16bb0c482ca7562d8020808189c1000e58802401d0a0008a081cce700009c801208005ad01a92880260803bf5000454807c08013670014c48030080006706b79c800e080052f047948801208016eb02243c800c080184d0064e480dc08000c5974c34803008001e7039204800608000ef01fc3880c20800a97342604817a0e4c50001cb502a800421017e400260b60480046080b6e3003dbc800808026c900800c800416f70400360893c4900001880243e86b00018080001d080024b130981409808084f700cfd0800a08144c100308485b4080f20f00071c81c60816ab10014e881580803fad000f888010,
  0x800abd02b7a880120800047782464803c086da400340809efb000534802c08008510024ec802a081ffcf000cf8801208027b902ee7c800408009a300528c80120800b6f0417a8803008042910126188002080038b1136a4810c082de1b0001bc806608014bd0014a0812e08003970107a483cc06dad401bc4551bc01bc08f77c009663dbb0001633f15c001a080102500aaf0801626e7ac002a080214f000cf0809c2bc57800180801a7b018618803808006070498b8800a08095ad00eed48026cc14c8007c0a21800006080008908000df20f0050006080c307004ab88024080003d080011b5896210018083d4990002108054a5e0e800200222b8000a08103db00012c8048080227f0e58cc8006080163d0016c880240801cb70aa790800616236c006c08006ad002a84805c086bb6900008c80de3322e800e8033138033e5fd70c00120e84c8000c4276f00298080083336b10080380825da7000e508006,
  0x313980054353490005c0b65a800180801c8d0f35a8804605f8a4001a08001a508005030139e900340802065000900804e0802a4f00c774803644c23800180801bd7000df8811a0800829150a2c8012047b5000140800a8bbca058805e4f8834010a02ef2800660802db301ef14849e0806745000e5082801658d001be080100f019e5c80541acabc0064080d925000114801208001f7015ae0800eb21c3c00120800be9011360800c88a75800060be4ec00040804f75000444801e151a8800780800293026478801208033d3000c24800608082450003188024ac5f900006080b46b00288c8030c16404001ed6681800d809997e30000188092c5eedc004808000f110006c80b408026c306a44482a40800bb95a3684826489ae7c002c20743c004208ac213000050802208001a308005f300ed0d00a40800a1f093dc4804c0929c7700000c82f41636a400ea0857700014,
  0x45e398001202885c003608012af28a7e88018109b3800ae473864003407ae14002c029954004c0220d4020c53737c005208005a70605b8875008002f50556388032598dfc00069ee04800060800b1500e42c801c0803a790028748062256d90000408e398004208002ef07c9d48012081745f001920801a0811527004ea480280d0044000e080427300418080100801a110056a0802c080462500a5588072081e3ef000cd4800a080015b06fcf0809e04e4940048080416b00131c802a0593f0000403c0a8001441d04000160800e570076d4801808004cfa7a6b4803803f1240076102df8000c039b70004808000ef01326081280d7ef00132080002b17a34c8652080026b00e0b880140e49e0009c08005170296988004080003b047ee0801a0806c83000b748052080015d326928804ab0399c0022080e0b70005108086080421f00122c8016,
  0x800097275880806609f6cc0030080132700e664802006f544000c0800a6f71973480040940a4000647fc8800421443e4003c05193c004e05f070001a02e7e40042195c0800b80800071327a38800608000c105517c803c694e84003e081e76f0008d8801e0800ceb00358c803a08082090006188062080c71b0006c4805e080014b00bcb88008053f48005a08016090090c4801e0801723000ed88018088b535000038806008c545300002880160800397034a3482880242ac005c04d014001608030d703d488801a7a7b8c00e408029d706064c800a08819ad000048849e081d1850013ec8096080d2fd000e108014080024b4efe08804e42e444001e0801079003170801008066b500f150802c7cb308001008003a90042d880080813f5500065880760e70cc00360800c730017d08006080138b01e6cc801408023ef002c74801802c734003a0198d8005608021c101907c80ea,
  0x54817803000e3118010e02348401c8080146b0bcd0c81be2f450000641cc7b8001e08005ab10fd64806e08005c9025ca0800a1dd444009c080431f0004748002a854700006067cf4005a143590002e080032b58d9348044469744000c0826de9000194803c633c44008a083ef650000388064080083f016740804e08009850f4704803e0800c25189ad88204080177b05e8e081780800c89003f3080ae1f9644001a0800287012820804208007cd002fe480acd7211c021c03e37c027e05bf90000a080006105bfa4804a1b9ad8007224fddc002409f80c00760800a670b6910801a080b1f10003f480281f1874000c08071e1002f94804a2f6c600072080d12f005f2c80fc0804a2302786c8012080485b0018a0800402548800f010a058006c0800acf005820803c08005e733592881340ce78003ee080ae6700024c828408b2cab00001c808e,
  0x734ad8002c0803acd0010f084b00fa45002ca0c4c5400846bbcb4009608013bb01128880ac0811041004b30806c71f598000c22a40000140800c2f00567880285029080060b378b8002a0801d530025bc804410f7ec000408011630048cc802002b21c003c080742d00617c804c1e9b64001e1c92d8004e55c4dc001e080116f008880805408076210001f8805a71106c005a08039b30014d08020080179b04af90806a029784012c0a5dd4013408006fb03ce0c857a08b8a800087718c8001e33ae1c004c0807b3b00051c80320abe200030080480b01150080120d0c3c00ac0265ec003e08036610445a8804e080035f0048148058080bce1000f3c80720800e270015d88018080006d03c4f880320800c77001c4c800a08032630527d0804a080015b08001910d6305002a0323c800460505a4006c0801855002de480080843b7d0002bc80d6,
  0x81196f001d1082761924a40012080d4630085808092082257300028c80060800a8b0142d0806c080014b095648800c080198101c520801c08060f5006948802a35cba4000c08012bf0033b4803e02a5c00024063e98001201c94c002e0808ff900fdc880140800737002c50808808006cd0c8640809608010253557dc80660800b5d0224b8805c080085d02df70802208000e919afc480ce08000e301c5d080909175f0079831f720001e170794003408283450004a48054080055d01ffd480500800e27015884800c08008bf06b95480160800ae73ac1d08024080164f21f768800c08039790388b0803208922400e80800d3f010dac802a080388f000cd8802c22d050004c08a6d3b000018800607a3dc003008003550ff0fc8018080032b08004ff0075cd000c080db8f005bbc8024da31e40026080b54b0002f080282a78c0007208000e308002bd0886ed002ab52c48000802e288001640164c00060800b99017ac0803c,
  0x8000e9016278803c080565d01b7508092080ace10007f480100aa1cc00180804ce100390c8078095e07b000024801a03bdf800521e73440006286998003c08c19ed0000308054a91cb80008080042d0050c8800a08253c000c08010c10067a480560801069003fe08010080031d04bc0080240800f2508fef8802c08000351a0f6080b8080416b047f10807208007c900ab0c800c9a104c006e0803d75001c7880580976c800ba08007d30023f48162080010f049fb0802004ca5000062ed61400040800265024744808008001cd01c4d481b01d9af401c00801ff3000a5c803e0806e9f004a80801008000d308005d1016da10018082063b00165084a41118e8000c08011830fc630802408001a5087708800e4a186c005417b504000c6fc8a400120800dff08bfe880341528e0000210c30c001603e250001e080a9930002f48006081c32b0002588020042e6800a80800989bf0e288244,
  0x3669c0066080067921d338806208032f3000e8c801810ed6c00120801d71005780805808009250061b0802c243d18012c0267e0001e0da51c00766be6080086093e3ad00001c807e0800773006b30802208101f50001d4806244c968032a2f43bc03ea080a7ab00994080040cc438002408010f1281d30803c81ff18001a080010f055e74800c0800ffd06fc1480f60903645000040808408005ad004ee88102153bec018c0801145003cf480220484c8000c080015102b5c0800e8510fc0022080928d0011a0801808011d1001fb0800c24fc18001215900c000c0b53440012b3a378000830c6680082080238f12870c802a0800d87780450800c1ce438009c03e580002608000e5162eec83ba080a12f0013c080583dd3d0023001c57002ac0e56d8001c08056150007e08002085d88300019c8046080008b0282f080127e39cc0042,
  0x7012d80066084a73500026c803008051d30038148006062320004e12a6340012cc97a0000c0803847000ce880700801675021ac8804a08124cf00025c802a9d3640005e08000c7020cac81c20acb00000e22ccf4005e08c418004808044650005e884ec0801c1307524080ea081a7850014f4802c08011a53e3f6c8012266dd000780806c8f004d808018080092f5a3eb0806a080201b0b115c804802f48400aa0801df5008a888084080490d01a150804c0273a800a49d94b000100802ec1002df0801e5b647c0032080037301d330802a080260500112480640809b9f00150c8092569650026e081466500030c810e080031d024b58802a02c85c005008003c700a02480100801d090a32fc827c0812ea700035481824c3a38004e25594c0018081fc090000bc80343b8c14004e059388001408de72b000010802a0824a3d00065c802e08009053e2b008032080650b00134c801c,
  0x80076d07126c805a08003e501c3d88042765a34012408002c5064f74811a6503b80090080093500637881ee080189d026c0c82563cc99003ae08043370062c4801e6327a80038080599900d2f88036082368d00016c80069f1c7000348f509800022c7074000a1251900002080296502460480600800c310019b4801e084d407000050803a08023530694bc8006080d8cd0008d0800608039e50061bc8012080051b010740803e17ca64005a41b630005402ec18003059e20800761ec2c400205c5ffc001201baa800f40801505003ab082760218dc00540800f0700a8b4804a0807c19000218800604ec7c000469d4ac0044080082106002c80580ccd5c02fa0803335075288840e042ad4001e0800dcd001650800e023444002a0800f0d08c0e080305b58c000280802881001350803e90b83c001c080047f024f6c806c99aa340026,
  0x8ab0df00007881ac08012af24ddb080be19e4a400d4083091100060480c608000c101d0c080180802c93009bb0800608011f5177434805a14db900078319d2000100acd40003c08133810002e880141eb560006c080009d06cce8819808001670af7a880b8022758000e0800aab06e674800a080529302653880020800335012a0c800ab488e00050080031d56fa4080585288d0002a080316108f214802c0800dfd002d4c80ae032ab8009a02586c004e08004eb00502886da080398300124c804e174c68006a08070a50074ac800e08056ad01f86880960801c271e76c480a808001d325a24c8058080c81100033c803603fc60000c080004908004c7030c49001a080ba7d00ae4c804008000c1043b548030081235b000c54801a080002908003fd119081001608008ad0ef5ec8008163b44004610927800ae0b301c000c5282340056567188000a0800f31000ec48044081195f002d4480ba6a1398001e,
  0x840a7b0003fc80208eb86c008a080220904213080760800a85157eb4807a245ef000821f809c000e08023290017b08040201870013a8743540016080e159001a10801a071e6c000c347b84012c08001d30d6604823808003d701712480180800233019e8480aa0446a800b8249d3800fc08000430800139916d1100480803a510370e0806e08967130000c480d80e387c01d20802eb1006ff08182081668500114480e808630400020804d2700ec0880d808005bf003bd8801c36fff0000e08001f300a45c80be11173800740801147000fd0802a0800329173aa4810c0800f6700600c81e208015c10037008028082d5f9000870807208000fb014ea4808008012232290548006334cc000180808717003dd0800c0906103000038802e080075500201c803008104b30004a4802a08037070531d88048232cf8018c0800fa31580408356082f62d000814801c08004e1007b8480500b73f400d00800c73001bcc802a,
  0x1489d400560243a0004e02075c009408005651d8f44800e080013d121c00802808002e3080061f00cab1001a087e5dd000064803608871f7000070800a08106af001794807e080004304ce00800e02a34400120804ed70104c080c00801a69219dc080be08003b30055bc81260811d250009788050080037101dae880a60a38fc000e0800e87006fb080401aa9300014080cae50049a8803008000471a7a488064c30d200026099b0c0042082fd5b0009d08040667c500176080f5290011cc804808009710306148060121eac028c080b8c1000c54843e080003d05418080381420f00042d5514c00347e99cc00427b65a0000c0807fed000ca880262ae4440004d1a234003208032c90006d0804e080250700661c8004c0bf04004e2c60d00056092c74017296120001ec0839c050003488068138e080006080026901e4c480280801d39004164804aacf17800e2,
  0x35100020a51858c001e15d3b0000605526c001425b55c003a080075138536880aa08cc240006035f180042692fe4000a0816f0f000e10806e07ee3c008219a910027608fdcc001e11389800180806f790100f880380672280030081d36b000718802a080f2bd00328c80300803607001664805a08003f10458608078ba65900010d00f50002c0801633034d0880480803455002a08801201cb8c0054085ec8d0001fc8084104ca4002208006fd002c7080a20800107080017b033b95000e080177710fd50803c08009590183b8800a080095f0027e4806008009a3bcb59c802c0800aeda3da34809408816403b6081a26f0002988010080564d00064885048f3d9000da42ce44003a066c78000c0801849001770802a4d303400320801cb517ac5880160800ae700555c801215e478002002c6d8000a1e29ac00440801229000e8c8010,
  0x1dbf8001a22d99c000608052ab01a878803c0a98b0004202623c0004080790700573c8006676038006c080363b0006c08002022024000c08455e10002cc80e208015d710ede08020080dc6f007b2083ac0825ef5000ac880963dcee4002608038c50035f080040dfa58001e1b46a40008081434005a0838443000668858c08002812be3f08032080006506a07c800a08001f308001f7038ce9001447a3b000660806ca9000274800a05d870000c08001d3791808801808003ad0800617004a2900062af5dc0008194374000c0800ae5013d74801008532c002c345fdc003c080059500dbac80a005e4f4008c0beb405000004809c0808ec70038548028080026b05f8d480680805fa1000b248268085c3a100003c80a41ab0fc0028316cec001e0801bd7079fb0802608017b31fa80c802e080157d0168488006080543b0048548006081672f0000f0801402ae68009a0839a4f000714826a,
  0x4ed9740014080004f080038f0c6c95000c1df4d400c008170e1000874805808021950459fc802c0802173005aa480182ebc7c00b83a82940042080b81300225080240cc348000808273f5000b4881c8147448033408038ff005940800e08125990031fc800a08098830061b08042833604000e1ad190001c2fd078002a0bab0400080d39b40064080004f08d1bc80c80a5e9c0126270410016255e9bc0156b228c00012057a04006630ba10000a081e45d00012c802608f6277000010807c0801b2300a218802a08032990527648012202980007e1c16c400360800dc90134b8800c10530000061721f400200804de1018064803a205bc000deba9a7400f60b3f58013a08019a301e554849c34f524001a08016f7000c8880ac0800b030b8ce0800c0800a7f0895c8800208068e1004a8c802e08011a1000f78805c0800edb05e0908064,
  0x83401b000078804a053ca4006c061204001c080035b08004a300ba55008a080374505ca9080180800853b55f00801e080538300321c803208c54d90000208030071200004817fe90001c08010af0380b8803e082c9090001b480b208005cf00f0788066615984010208001e7045b28814c1fc81004984bee4001fe11c9bc000a08000d30543f0801e0e93ac001a08042e3005cc080d86e9bf0001801c9600010080009d08000b312da410030080011902d8a08020080049d0064a0805e08002ab08002e300d17d00388964bc00223bda50001e5c7564006c08008bf0034d4803802435c002e504270008a226e54003215938802080801b3b0840d8841009e6c8000a08013370366cc800c5230d400240807fcd004ac4805c0cc2e402a437245c004809e28c002608003351a6c68802208000b33bd4bc8024080826f001e8480de0c70b0003211b1ec0058,
  0x258ab400220fc0c00008081191b002ff08066c8f3b400b2083760100030081341187f801fe080013d0800241010b95066c07555400220a0080000e09b684000a0803f67001470800c080470f000948800608006bb005fdc80021a6b2800640801d41166ce080143e7e08007601d5740012080080f019128801819906800aa08006a106ab7480120800065080009708c781000a080002f080003d265b25006c08002419695ac80020802a4f007670802a080082903474480280829e610004bc813408015cd0171ec813608002f91759f8803e02ce6400be080dd6f000120802a093dbdb00000c8014084d7eb00004480a60816d27002238800c083a31b0005408026080753b004c7c80d6080486d02812880440748c00024072e3800d60821a4b000264804ebf08b00180096624d00003083741d7a28020a0807af5000334804e0836ac30000e88024080083308bb70812c080e219000128801076ecd800662916240012,
  0x5993004a4080042503b6488034ab8ac0020c0800c771bcdb88066883d44004005070c000e054bc0004608090310004bc8072080c3470008d0801202b9bc002a0801fbb006348806c08000a303de00802a138c84005a0851b870001088006054654000e08029a7001190801008001fd6b8ad0808c08000e5010c7880100800065115b7880420637a4004a080003b095ae0801c08003cb08005810076c900a808000ad080023904ef49006e4e030400e4080ddcf000c74803c0801bef000b5c8162034358002e080134f00e55c81a63fe2100028080023300690085580802c4101341080240809185000408804e027b7c002012593c001008001b102e7ac821c086158900003c801e080606b003e58800c080026b008b80800c083af970006d8802c0c7030002a6f0914001e080050b00578080660400dc000a0805345002ca0800206b3840078266014004e0800c310698f0807e08003372a2f148048,
  0x4ccd8002408002770dade080183a3d50000a27a23c002c0800e9b06c8ec800a4f2a5000028a0f5c0034080076100411c80a8080002b0b23a480300c48cc00ae93e71800ce08021b30028ac80160805f0900069080ea2f92bc002c080da7d0050cc80a2080047f0292c0803c08575cf0001b88058075c18016a04e1c4064208025bd000d4080280802add091e30806c0843c2d000528803c080db9100456080080684d000400794d0001a3467bc002a0a5cf800521edf8c005608017b92315f8800408007d30896d080062483ac009c08435d90002f48054083064000208004492cc2c0808e082ebb500093c803212634000d813edd0002a30c9c4000a0810e77001068800c08a210001e080015104aab48042080a79300a2f0803c545dd8001a087ea9100007c804608000fb011088807e080028d019cbc804a234fe801c8080c6230002088144,
  0x34ed9400c60232a8007c0f2700003c062298038c88709000601370b0003c08008dd6692c880180807d4d009e388048309c2800760801de112b9dc801e08010733492f081b0080078b03a0b080120e744402f40800935012a44816208001fd9a122080020800aab006b9c80460b5fb000320800a7f0a8fdc8012640108000608000d305240c801e0869295000040801e089c8ad00001c8018064a5c0084052c64005e730bf000660800305005c9480a8080138b000b64801e0801e6d01b258805a082e0c100095480ce0802e1f0074a88018080055101049880180b42545000008802a08028c10027ac801204b4f0000c077c0800120802f410014fc8030080067f0035d480184747dc004e2d8038011808003f11221a8808c024ce00106b154b4036c0800067022b3c82be080016708006fd010801001ac1bb440036069d60004206f9740066913d900054,
  0x5d41c000c0802b13011074803a080017b0a81b080203d52f000be1a59ec006203a6100144171bd800a80802ddf05d6c8822e080163d0010f48036080006b65ff3082d004409000100804a03003cf0801249107c00067946a00024083f2db000168801208017cb04a61c806802c6bc005a378790001208060ad017c8c80a20811c71004658801c76c9b0001e080f93100021c807208028df0011108036381114005c080021d080059f00b57d023e080a2a9002cd080c81ba78000403a260003025bf3b402b8080033d2932b480a608003371386c080a23f711c00320820f890010d880300800649086218800409ec7000500f20b00024802078001c33a4d0001807b7e0003008032e900078080020a44c4004c0c89f4003c08007c9243bc480aa08490a30000e880ba68114c00be0803d33000f1880264baffc00ac08005ad013bfc8080,
  0x5fdc0008a0815edb00014480140801bd106394c804c0804cf30020dc806001c67400d40805b3d0044b480d008002cf0c52ec826c09de81f00001484d81a9fdc000208001f3080025f04cee9003a0cb0ac001210b840001482aea800240594b0001c14da38002408006ad04ed50802a08018c7001be48002080181d01a3f88016080577d0016ec80740806d2500d28c80a808010a30076e4804c0800c0b2511cc80184fcf1401a4037674000e0a717bd000008801e08029230033c48010080222b002ff4801408023b10db464802e43c4b800180256c800140800fef0042b080960800cbb120cc480340f53ac00809db284026808001e7080027704bd4503080800c072fc95c80ca080008908000e5032a490038080044f006098806a0802f45060ef4802408006654d655c801ed96f2002880e4ff0003832062000300646000016081d64d0000848006080a5850025f8804ad666ac002806e40c0074,
  0x204f1400401abd04002a1cbc90002a0801cb511625c812c02157c001208001b108003df02d78100307763a000a20801ab90030fc802008021e90039dc808a0803be10011f88040376938045e90df0c020e0800ce32bd01080209e269000181db6c0009c08030e500e498809a0725f401b808003f10038e48006080215f080e588016080023b0101c4804e0802c81005550800c08888ef00004880380db1d80070080041b05f1188032080028308007d300959d006c7e6d5400360800f954e650080341a5548001801eb28000c080059900ef1080c0080079f04b63080560fca34034c080788500171c801a0f7ad8014e08009772e058482b208005930800805002d19003e088848100010c8094d9afac00120815c7d0004b0800808028f7002c8080160803a2b000d5c806e080163900cb48807008251ff000198802008001e70d7c18800609be9c000a047a180002082549300019c8006083aa9f0001488034,
  0x801247005b14800c08004550a4934803c08005f300990c80780800a67021e1c80b60802c41020e28802e147264004808057e5004fec80500801a350052948028028cbc00a20499c802280807d3f00898881340800b11024e80801608045d9035394800608287b300025880140800053080008b0597e1002801b990000208030d1001264800608004c1041540801e021a6c001e08016f90347c8813808836b9000028800a08008691f1d3c80e008045530005cc80068132d8004e0800d030089ec82820805189001ce88226080061110cb9c80180dfa1c002c080112700c764805e080b3870076688038042e98007203a4fc006a08010af000f60814c02082800a81d777800240982d00046080011b0800493013c450096080277f00d308815808001b100ad78800408000e5167d008042080042501992c80560297d00078062e6000960802a8b0033d4807ecd4e4800400802b4f0556f880a408005e703649081ba081454500030c802c,
  0x80035b47b2848062083d6e500019080a808307ed0003a080165cf274001e080051b3c55c8802a0d0fa400504d631401ec256b9400880804aef0060cc802a08001851141388014080079d00d3a08330080009508005ad01c3c1031808021c102bf708040051a5000060785dc00cc080112d002c7c80240223440030082688d000f0c80247d934c00080804717000914802e294f90005031d890000c2d51b8007808002774496988070080010705e728803c8827b000060436ec007a080019910e9b0808a4be9b4000403219c002a8510a0000e7f6e14002a8cfb9000d60800be105b29c80c2080496d01c580809c0800cbb030f68835805f6b80054343e3000140800b7b1370d880040800989046ec08098081bbf900023080040805071008b98840e83be3c000808002dd054bb4801e0800577018ce08064080bedb000258800231a4c4002418e9fc0064,
  0x3bf3001984b910000160cae2400500800061080015b05df4500be063a9800240800581009db0805a274ecc005408021f10a7f7c81be17f6f80042bc576c001208095cf001610801c099b8800120853f87000264801a08001af080049301096100460819e9100051c8030,
]

theorem S0 : RSFrame.seg 52065366000000 52065366997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414501041110510555504554110550514415455554555144514410114514550514544114555445414455554411555555415510155555515451551551555415455514541455454555554555550555555554551555415455155511455115455454515555555454554055455511555555555555414555555551455454555554555555555555455555555155555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065365991808 0x0 D0 7562 = true := by decide +kernel

theorem F : RSFrame.finOK 52065366000000 52065367000000 52065366997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414501041110510555504554110550514415455554555144514410114514550514544114555445414455554411555555415510155555515451551551555415455514541455454555554555550555555554551555415455155511455115455454515555555454554055455511555555555555414555555551455454555554555555555555455555555155555555555555555555555555555555455555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065366 * 1000000 ≤ n → n < 52065367 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065366000000 52065365991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065366 <= b) (hhi : b < 52065367) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065366 52065367 RSData.cov b hb hlo hhi
