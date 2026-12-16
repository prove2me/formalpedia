-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065254
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:08.531917+00:00
-- url     : https://prove2.me/submissions/b6b5c581-abf3-493b-9394-f0a08400698c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065254. Every even n in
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
  0x8003fd0baf3c80327a6d8000420dbc7c00220800175010758801a095e19b00001480220800295044dc0802606616c002e09389190000188002080a58b0011bc80d00802c0f00327c801808042190004d48012021de0002c080474b000ef8801e07b4fc0046103f800014080398b001bb8801004fc680062097439500001c803c09e4f40018080d1ff001c548082080371b0088c8801e08005934dc004805026bb1c0012c2f858080a023c3c0084080015b080026b01a57d004e249f7000160766ec0026080146b103d38810e080d5370016dc80041436ac0026197c380028080030102488880080824197000298804218868c002808293c30000fc800608060df0018d8804e2ae55c000e08024d708e8b08012080164f000dfc802a0806a870089488028026b08006c08023c9002490800206431c00100802eeb000774804805cf1c001e08005f3a253a0803008017c90086409624,
  0x866bf5000084800250573000480800c2f00a300801209e921b00001480640802f2900102c81ee04568801864b7d5c005408002870e326c81420800aa901a40080142591f800120800eef001bf48022080ada10002708008080e4eb004ba0805818000072ac1b0c0720801b83011a9c812008001c9048e0480624c488800a2080ea3500017c8264080015b0109ac807603147000300800511047f708048080a4d1002760800c080743f00c318801209cb9400180805a1302804483f2099dd000d61b0024010a082209f000130800a0eeb0c000e0827adf0009a0804608001d30112a48072080058f0030308024080112702f808802008039a10139e88052080152b0018fc805a02d450001a080dac3004744800a0801567011268801458c3600054080016f0300c8800c08005ab006aa0802834d7f0001e90210c00080804be900964c80580800713408e04813833feac029c835e1404ba080860f00043880ea,
  0x80f11500066c805a0800eb7057c788122080b2c30006748004080452b003aec813408383c30003348102080038b00e86082d007ac8000340801d7b000e88805a08a605b00003c800210000431b356080520803f7905c22c8026766670000a080b4dd00405c80120801d3910c728812608009e343a42482de20ed900018080a331008900806a080127100f4d48042080d2e90014b8801802f688001808011a712c0d880020291ac00548b4194005a080629f000278800a0dffbc002a080006707d28080020cceec0076080006b080017f35ecb10134080631d001d7883100800e952500988066080004708000611d1abd0090d55f64000e08004070800509005601000c0c98f800540800ef90010c0801e080021d08002ab01d30d001608000c108000c517c209000c08300350000c080202df3800028080b3f9001a1080900802b5500351080500b8af000fc0801f750491d88094aa4f30005408009c70068e88168080015b2c07a8807e1cbda4013208009850e5f988072,
  0x8052a50085d0800a0803ec3000b3480362b1250001408005ab15fa888016082946d0000fc803c01c44c00801df7ec02f4080059912de748204214294003a0803acd0301e0802408002694a905880020832b0300080c803443f854000814ef24000a0c66d80012555d2c0006b6aee80006080003d0dde14802a08cfb8004214c694008408001eb019d348078223ddc020c0801b470adcd4802e4e44b80104080062b01e8c0801e05e6b40034021e3400127253580018080373f001098804402f240000a09350cb00000c80561241800054030bf8004613e33c00e6083dfab000080812406d27803f20555ec00280800527059f9480185cc6f4000203a1b000480a954000161bf78c009214e970000406cee80008a38f9800300bf42800280814ad30007f8803e12db8c0010,
  0xbb5f3c00c608033f10014b881160833e6b0000dc800a0806949001428802010000471e7df88012080026901070c800a0808a0b00d5c0805c089ed8019c0b27d001a008076550003708130041130007222e63c0048080004f066c24804412fd1c004208009070af07080280812701000120801207c6d4003c240e940402080082391a7c0804a0800c5b001714801c0e97b400020801387000c10802a08002e30729bc8036aeeb70011a115b3400de0800b03001dc080ac25f45800180233b8003e089c9c000c7022fc008e08353a50003d8810402b180016292878c0142c371e80002cfa48c000c188c2c002408002951effdc807008001e701cc74808a5546a000180538500096080061785fac480f608002d7151a58817c7851e001ec080dccf00375880e429360000c0082def30003808052080a757000f8480360d25d00050,
  0x3bff000420239cc01b408001e700a464801408009ad08acd4802e0c9540003005cd60002008047dd03a66080ac08017a51489c8811a08003970d8eac833c0810c81002ba48050090a64003c08002a100c41c806008356f900005c807808004c713c40c80040800a631c2c0c804228477800fc123450003e080774b00493c807e08d2f0d00005880405d40c800c8080d1d5000cb880fc08017b3000e3081800803ca70003d080162df30c003e08069e5001e08804808003a102c3c8801808004ff1eb998802808011fb01384880060786b400140bfa74001e046d18001008000ad0999a88018080024107cc0880aa08021490041248076080156b0aeb58803e083ace500004c81ae080260b0489c0804408031c70010a8809c08016070a1b00827c08021a100477882c40829e21000580808208000e398c0ac801e08022030015c080200813ba3000100801008007d3115620804e08019b1004cd4801e08071cb0005e8803808020b9151298800a,
  0x80009d080010f02094100680800851a7d31080100801343009e7080360feb44003808640d900026c800a080013d07cce0805c080333502223880300805f5d005758801203d27c00fc02914400340800ae5c43f2c808a124170024e01b97c00cc080121f070c94803a0801b9d013de8801e01ee1c00480801433020334807808a5dc0026524780003401ccf8010a68dae401d4080f8f90001fc806a0dc998024808028970560788064c47a900042a6bad400420800cb910a0b8803008006bbc89a7880380800329028a088004080009d10ebd080ba10000fb049a64800e83f14000220803a5b0016ec8042075b28000caed9e0004e0821cc10000e4801e01fc0800a21b1a3400020800d696029c080340b6538003c080099b00486080440b4ba8001c08020c500276080d20802e9d05b28480b6080049d0f8bf08010163110004a08000670b9b248016803af00080,
  0x5ffe0001c0e053800083451d800220cc23400ba080008b5293e0806889c7d0002a08001d30800295030a550082050b98010a711fec04180bcfc4028a0801a6b000b20818c749b480030081193f001588804e0f229c001c08002950376ec800e080832d015d58802e0802c1700912c800621df50008c0817eff000c9880067a00bc00b80800d01062ba4803827effc000a0835d37000348800c1858e0003208011830ec834802e0802eb701296080540807381014aa880140c7370004655ebc40026080012508001cf17dab9001608011a500c26480260806221000280801608069f7000f0c800801f84c002808059db001a7c804808088fd0149f481f408031a90005cc807008021b3043e6c806e08022bd06e84080d62861040056080095501b428843e081565b000b2c81a8b87f3400907c60d4005a081f093000588802c081ba150005b0802e4457ac000e3551a8001c,
  0x3830c0070033fb4006008004c71c3a04800814cec4005e08003010161b8802608004b10309948004080127d008acc805a080169f000c608050020140008a24aa3c0064445f8c000c73101c0006080326b0387c080c00606c0006c0a57080020c0867800640d1b2000e60f23240078d2f99401d4084b8030002448552080056504722880880834f4f000138806808006a30371f880d008007e105d4f8802c08493550000808028080048b038af080120bd12c0024c69aec002c08001a301181c803408020a108d2f480248cd9e40062679f180010b02c68000608003711dc43c8008080169302feac803408001eb08002e700b0f500cc080591b0005348014088667700002c800a08001df03e880801208100b1000a5c80a802100c000c08008e19e8c14805609e1f69000008802e08090fd004e9c80600801ad505966480a81cd0dc00480a83cc006e0219d00048,
  0x801c3300ed1081fe0818ba1000fc4800c0327140022227148007a081150700026c801c77106c007a0800871561b4880a0080001f088f6880840801ef709ce10802a080010f19830c80061371300018080269b000cc0804e084748f00006c80bc7083d4008e71913003d4027a28000a01b66c017a0815c190014a080323f0e6c003a0c86e8005c072b500028082f405000780800208117130022e480122180680028080001d08002950afde9000c0ec2b0000630f7bc0050080026570369c802a080017b55fa5080709aa0d0004801a2800008080d96f0031d0810e08007b5ac1d5c801e09feb15000008809cb2e7a00090080150502c2c081ec99d7a8001008581800ea3d5e340032067f10010c0922c23000018801208120df000294805c080041901f79c804c080394d0712d482d208002bd5ecd6081e475dc380014080016701bf10804c07e9780002,
  0x80582b0003ac8048080048b06c544800c0803fd3000cc48004030144005408065a10002c48048be719c001415ea7c004008005a7142d9480560233a8005a0823ec1000b5c8094c460740060026cf4002a08d6805000078803649239c00540800e350217bc80569103b80018080161500375880c4080c7d5004d7080180775e000868d1ed4001cad4954000808035ef002fec80709cb88c00120946b690000188104080189b000a408138080c8f900023080ca3fad34001a081a0c50017088060080271701dd98802e785f6400320800139036128805e0c28d401b6080011907b8a0808402e188018623cab401442d921c0266080122b015778805a08005d102babc803c13deb4001005cf34001a080017501b388803c080110500178080761f113c00bc02d2e40078080652f000514801608003374e4b0080501acce0012c08016b5005318803c,
  0x809f430002e8805618782c005801f164000c7b4b540006080094f004d588032212fb4001808001750800241036a9500060888fa3000028801e01a7ac005e082481d0002a0802c0802bbd001d68828034cba80098034cd800c002e62800280810181000138802408683f50000c0800c0811a3b000528802a2203d400121f1850000e08006df004a0c813004047c01b2269e10017a1d0254001e8d0c20000422c9980080239638001c0800425342f60807a05085401725721d801ca08027b903cc44800c08000b5052e64804c0824d69000684805a736d70005a080c137001d7c8002d3bb48007008112b100028880260800251343e74803411c094010a09f53710000108064080028d030468802c0801475000fd0800a12030c003877026400f408007612f1eac8008080236300364c80d60236e802420a8d8400c09ff46c02b8,
  0x8005f30324e48020080179f048cc4800a0801945197490802008003fb5da51080240801f4b0a3b0880520800c91005fdc8014198854008a056728007281c05c00f609c968001e4776f400f60a1177d000010818c02834800782bdd38006c08009850019d0800c5cfe18000408007cf03f87081ac18c3f802640800eef01f550805e08018eb13c92c8036080087109a2d88020c38f38001c76d1900096080215b0d5b64800c0800d79006bc480122b882800e410c980002608206710008748052053430000c08007b54458a880b4501510004e08123dd0022ec806807aadc009c0e809400b8080654b00bab482220800065030318802c097a3e3000020801e080155f0021148036080fca7000b78805e07d01c00140803847011984800a319bc00038080010115bc90804205a3bc00c608233ab000440806a080c91700255c828a0802cb7001dc883400243d80030,
  0x2da340094087cb400d808006b9005664806608002a5a074908002080875900b44480480803e3300059c80182273cc000c08004ff0285dc808a08009a3016d808024080152500393885b0395c88006c0ace00000e0803a1301164480a208012793a23e080220803c4300363c80c821cc040028043cd400c2d19e180028080c7310013088026030ebc0078084163900053c8036157f000058078ed0007a0800ed1037304808a0360b8001c080458f000690806c08000c708001c114d8e90024080094902f970803008016d307ef30802008039fb02219080180802fa5044fe08010a74600001208047e1002cdc8008b4247c00cc05275c002408015d70029cc800c05dd84004e04efe80160030cd801aa089671b00006c823402253c02ee0801a69010620810208068ed00560480ea0816a51000cd880067f07c4004e08000d301ba2080023662e400180819bbf00121c8004,
  0x23f0a4009404b15c00140600c4003a0802ee7001068801e08001670b7bc4803c092486d00003c80181661f4006e22d2b800360800b9b00b26c80280800cf101a7b481c208007f74a7a38803816418800302c14b8004208499150000c480361c30280010080051502c568803c058e6000180cc81000de960864017c08900fd00001c801e154e80004208005fb011a1c801e712b400030bc0560002408072190066288036351ddc00460800a9f3f40208048080473900627080020664ac00120c30c80022023d9c0474080035f004cd481aa085dff5000168800e024db40042080040f005e88808a01f35400be06f5880056080026bc3113c80763caf20001208006d902916c80fc080028100c93c81c2080013d02ef8080060802eb10058a480060825f51000198800e10ae7c001808a22cf00005c8024034ffc001e5c3df80042,
  0x8169cf00166080480812c47000230808217979c02100813d8d0000fc808444316c005a081564f0000f08002073b64007e01d3b00006b6992c000a08000ad038f10801e0800e9b00cf2480420801613015bd0808c080020b08002bd011919003608136b1000824803c819f1400240623a4002a080c7190005a8806c0231e0000c08093730034d8804215182c000cc1c8d4001e080058f006b3080520800ef95071ec80e42444c400cc0800665021e4c801408016b51157b4801e07c9280006c7dfbc003005fa1c00660e8a30009a02186400140804e35006cc4809008095e90058e48036080591b004408804208040bd0004ac809a15bd90007a083f6fd00005c8204080048b047234800a080005308f8e084e20800455030764800a0808153000348802a0800577552504801e01d6e8006c39f4e0001208034ff00276c809001d91c006e083c883000400803a023e740068,
  0x801d95001b88801e312c2c000a08017e10d585881220801c3300b3d4802a391520003008001910590c08096080b3f900755c8004bf5e240024080149f0cb724807e5b14d80006100004f3f896480ea080008b03ca98800e0801a21220454801813f60c002e08001d3082440806008043eb01c68080240802b6f04c8d8804e0204240072af4b38015e03ebc40664080013308db04800c080003d0950c480360801a230010b08014087899500012880100802e930959e880144bc9400040264840001e08000bf01422c80360801343004848804808003e53293588086080017b00e284807c052a7c00662df8e800360804625006f3c806e080018d038f30804e0800fa300295c80060d0be80004019740000c08035c3077a48800e064894000408099d7006dbc803808718a500004480f4081bd990003e4805c04578400ae0800c3138fdb882e00800b8d00445882ca080bb9700015c802c0faf1c0006,
  0x8001f7007d7080785ff9a0000808082330004d0800602c78c008408111e90044fc803a08000490c8ef880380800eed00176880067ddd7c00221f5708002c0800e1706a9d0825e53d254030a02dae0001a080f7eb000cdc80180327ac00ac08019ed02f2bc809c0805d17016224801e080028708004630096f1000e022f0400ba0253a0011a08024cb0022648012080030500624880dc106ad0001408038ff0041788064080013907d82080980801b05009f7080282960a000e6047fe40012023a500040100002b643cb0c01e28719c003c0832cc900006c810808002510379d4800c08007093dae8c803608008210055f8810a2000005d7512c8096080e8a9000ed8800a080006b624ef4805c53b85c0028ae7254006e08055d900035085280815c0d0025a08042ceadb400040800d2b001b3c801a0a8560003c080078b0257f88024080b579000160809a0800de704a58c802408001fd0f9174800e,
  0x80059f410628800e0802a650028848010096024004801af7c001208a8f29000018800c0645f000a40801ab1000ef880b408015d7001a0080bab8bf64000c1c077400161824a800ce04e304013608035dd000b4080680d0ff000103d0b3000360af4f4000805879c00c408013070037d4805a5e7bc80072080384100159c80320801b7f000c50801c3d2f48000c08001c9546300805608086d100027480c025a0e400c04717f400b40cf08c008408102fd000a24800403f1d400320800089022078815408031210010b0838a08002ab51254481aa0803f790008e88008091833d00003880642001300020520f30000a040fec000e8d0aa000ee0b2d4c01c80fa50c0192080279d04173080320801c4f08dbe48018080095f002aec801208009c7020948803008077d5000b18800c086fb4b000020807e9d0acc005225f4400018,
  0x6d2e4001e080071f33cf30800c0f070800300800cf7003588801e0801381000b6480020801af3055618804664088401b81bc754007c1123d4001e0853980024080471701d88080de08033b9000684800c080022d006d8c804a080013319d428800a080ef7100255c800e08088ed001628803a1aab1c00200809665000274802a08c8d1700002080c605efac01021bfad00156080060d2c7cf4832808000ad08003350488dd004808011472c745c801ea3ba9800020801f5100655c80640800049080026912dac5007e106bc000da4ab9cc00b4080333500447480ac08001f71984bc808c080059f0037dc803408005655f0814800208bf5800880fccd8019a080169310bcc4801e3dd948000c0803143005470803c0361b80010612a68000e080120d001b8c813c3c51e400660958f806020802aeb005f54801009381c002c084db0100004c800a753f48004a0800de502aa24802e,
  0x821e0b000280807801e5500028080037100ce408008080045d5eb970803c22a19800180490d800480800bc300a448801208005bfb328dc807e289478013c080300d01d520819a080994900821c806008c08c006403fbc400020800acf001760809c83690800160759cc0012329e6800c2066fec001c08000c7080037704142541ac0f02b401a80807aed000984802008003a95d00f48010080b9cb0057e48014080ba0d000adc80160800ab50363008044080411501fb588036237d54003c0803be30053cc802e08008150066a8809e05b0c4003c081a1e30000948072088018900002080a8085f70001c0800f43255e58801a01eb24002808e6885000024801a080008904e7a080d00800abd137c40835c0fa328008445470000a00e4840000209169c001ea45180002e078d8c000608003556cb23881208a0858002a081ba07000dec804a1b54100082,
  0xac7c18000c080199300bde080420c723cf000004807e03fc2001008e2ba00080080a3210001a0801814edb00028080085f05d1e0805c0802ab90921288060081772b0006b88120086b1cd0000f880a20806d3f001d7480160802755004458804e2f7a74003e1602a000f00805ed90040c0803c0435680028080749b0006d88038083285500023880100199f80018080283101198880660807f790010a4814a081dc35000168815808017e900510880f433f9c003241291c8000c665ca000080d0670009601e2240024080018d039014800a08009c70311e880741aa820005417246800421df2c400180cf5840042080f7cf0009808010b14c20007808027a706261080de0800f4f00699c803c7815b401860800293032850800202ff0c003c03537400ea8533a000480801e9502ea9080400d30b000900800a3d0cb850807a08ff5c001e,
  0x805437000cc8807608011c3142ca482d610362000500800bcb03dd808066080074b0ffc448082080006b08000fb18d8f10186b2c44c029c290044001e08054fd00e4d08010192690008c080017f010528800408667f7000210806808015c50ed22080300802011009c408040080033700abc080080802ee70029b0800a0801e170015b4805c0801e8f00110c800a0800af137617080122fa47400501ae9b4004e0801df9102430801e0801d41003f34800a119d60008603b83c011e07ee2800b61b726403d608001e708002dd029ac101528b4794001201d3a800340815cb900105080440836a4f000118803611299c0010080a4d50001a4808a02446800022c0aec01620800751182d20811208b56c000c019e24004e23aa98010a0bcfcc008a0801271128620803a0805e2100038480141854ac001608033eb0201a8804808014a10022f881aa0800139162f2480300219b4030e,
  0x80392504d118807e080095f284de48020082ee2f0002248006080055d0a03d081e6082ea2d00038c806a08022730f8250806c080177701a958808c5d2600025c080c56b0028f8808cb5c310026e080085f001b248120c8496c00f00800aab002cf4803e1d330800301ed5580006080a021009aac8010093429d00000c803626d0c0000e4b6cec0076080a29b00016880140abb3000180e39600006d5ae1c003a053e20003c0804177005aa881ec08187390000f080c6080025f080038f005ed50294080259700630c805008923c000c082c5fd0000dc802a081c14b0000d0804852264000220805123011bbc81b20a7408012408002ef0ca77080fe02620400a6080215f0409f880560800295083464800a08000950e995880e00ee888000a0800c3122ca94801e66e9b80086baac24002a068a38004e5ec3b40022034d580008080003b672cf8c00c0806c5f000650800c,
  0x80549100c8a88006587e54009a965748001a0800a8165dc34803cbb45b400400803bc3003a74800216c4980012085f39b0000f481d826963401b008003e50253448138a5de3c002c10c6fc0006318ef000900803fe9048370800a202c5c00209bf8fc001c4ae89c000e080263b005518801e74187400e4019b2c00a2744940001003d62000a412f718004808017e1002f7880880800a210d4e688062080a0df00061c80068b8ed8008208002a1d8c72c808c08000b308002cf046c650028080fb4d000d2c806c08001330beddc8080d2df8400d20a7f8000ee0248f402a26975a000d0059c40032c081f277000718804208013d9001ffc8024a8813400180fc52c002808020a1025f5c8006116a3000542174580042080008902910c80120ad04000440802a01000938805e080edd700270c801a08064850256e880b8,
  0x814d0c001608000c53db5e8819a08032b7000b9c806c080037187a24c801e3b8bb0000c22b09800300800223453f98800a520c2c001a2503d0000608001750307e483b40803cd100175480106dbd74003e0834af900014080401fb24000300800269006f60809e03eb84037c081c7630007ec80385e213c01720800f6b204648818204ea9c00180800da30109c480068288f800100800ab59376c8802608002f90caf54802208243d7000318801208007c3076854803208142e1000460801828c370004617e6bc005a08083510027f0802c08041f3004418802208040db0195cc80ba3fe9a0000c08071150080e881ec080002f3b84d0820a0a1048b00000c80ec27d15c000c2f8d8c00c008028f700b704812a0800053080006d0488e9033c080035f01ed208002116bf4002401ae340078085e8bf000074800a08000d3c5253080020803f8b00157c806c08003c7552f4c805214f5500044,
  0xde130001e1a06cc00364888b80004080008908000a72fdcc1001e0b442c000c3755040026081dfed0012e08048056a70004c3a4238005c0800b5da0094080dc0807b7700046880200801c090617088028127bd80006024dec000e0676d0001091cad0003c08026690015188012138f8400180a5573900000c80060819211000c48801a0802c09000d04800408014d502021480181f0254000608025f700ac2080ae080055114af0c80d40800a3d0030748022170cb800140803e6300841081001a49f0004455661800340801da5082b0083d80bfb5000ae08002817ebbec80e4a5396c01c2aaaca80084081a6ff000f60801ac78434000c04c1e4001e080493d03450880360464b4000a08379130002888018080f6df001398810808059e9000318801a08560e900004480240800b9b01ca4480060342b00012cb996c004208000e5a546a88012,
  0x801d87001ec4801c02226c001a07ecb0002a8739bc005208007790181088084080268f0021f080561fc96c00acba4ddc002008673610001dc804608007bb00222080364d0eec003208013810208d08046080202d097ddc801408003470bca1480100800da3004bcc8012080063d0b05c8800608004ff00c9b4805608000df27476082520803841011174801808042c501031c83a2080348b06e88880c06631e8013208000c7080028302236d01b008025cf01580c805808010bb28251c801e0800455051888804808056ad0030d8800c10000352506b0808c0806845002ea8804e080b587000704800c08065a1008b7c800a08e2d8900003080240800c95152958801209b6c4005408019a3007d4c80d8019c2c00182c8be4005a6166980012019794000815607c00d80800a9347deb4803613df78018c09d780001c0800b9b00c2b8851e7277ec002808004cd01742481381120bc004a0579c80024,
  0x8ae96500008480360800095932760808c4c05f8014207baec01f408003ad009a648460030b0400080800923619684804c0804b25002a0c802cc9ae04003c080aceb0079ac803408086b30049bc80120809aeb0060d8804e08001f3080062f00729d001408006f700501481180800cb3003b4c804844492400260800bcb015ce8806660ba14001c1557fc000c087a51b0000cc801a0801f67001d18805a0800209b89e7c80e808001b70770c4801408004cd16691c812c08004a915a75c8072042790001c0800065080015b086a79002a080023308003b302bddd001408006df042fbc802e49764000180ff8d0004e0804e95000594815e2a822800ca0542c402de080a4d100a808828c08000df080033d032cd1003c5a18d8004a01cccc002e024d38000e0803c97001ffc8010b5a2d400260801ead0018e08036397d9c001c329c04002cca49fc00940c827400020807051004748801e0801e2b00293c80f0,
  0x8002590958cc800c080047f079e1c8006080349700fbe0801e0977fc002a097c300042050c2c00487f04cc0030083352100004c807208001154fe1588030086414d00002880160800647003024800608036bb0015608096080148d224eec80200801ad7003214802a93ade0002408007eb0cddd8800c080854f003980803a09b6940024080040902f4e4800e051e68003c170470006a081e8d50015b4800e18d5400192071fd4000422938c012c0854695000084816407948c05160818c2b001828800c0801d7102d9508036aee77c00640805071018774802c0289f400160800ffb5dd638801465d49000826aeb94000e08236c3000710807cb57ce80042080016f027edc80180b24ac0002106c000040081f42f000d808024021588001e080195b0021b480180928a400060804c4b004d4080ae4fd25c00200813c7500385480b408874070000dc8058,
  0x25e41c00940803c4f0010a4801808003df03aeb48080080181d00252482462545600010133f800072080020b00a9a4801e080144d007f20800e0285bc00520806511000d208084c5107804103a839801e60800641005eac801631038000660801675075ce4800808030290005148072339ac00042084d9510001cc8016080006d02a6f0804e081ea1f000fb4805408006ad04c35c8038035c140012401ba8000a08005930f8724802a53ba10005468e158001208001070ed69c80ba08033f10417f0800e01d8fc00300837f750002e480400800823010efc804e03c948022e08019ed0044ac8014292714001e080247f00bf188012081ccb100128c806409cf24d00000c802c1adc4c00060432e8002e7cb8c40054080004f098e8c839008000c72fec5c841401f2e400080800d8501865c8084081d34b0000d480b202b860001e08009430144e4804e0d63080002,
  0x8773280030081a681001468833a0806b7500324c803608098cf00bbc8809c0856eed00006080c808019810024b0804014a390000610000df165bf480320897877000020806a080048103aaac802a0f2cb800140fa3f000640823c050000d8808a22806c005c06e58400480ff9dc00120800c2f0050188042080097108854481260f8bb8000c08ad44700002080764fc17c005a081c4a7000480803e081b121000bbc802808006410053048042100008312165080080d0a6000643ec8680078048b8800746edc80002208816ad0000e481560800b3f174f30820a0800bc30767ac822e4705e001d00801a110a3a808262080a349004fbc800e01c7e0000a08002ef00c00c800e0800833002650807e08007f700322c8054682e7c00100813af50002dc80200800d21039b0c801c01a2ec002a080024b226aa0804458b278002a024e1400461dac18002a0800c070cda1c8050,
  0x802acd0006c8800408006fd0505e080fe08011e700515c809608001750358a880420801da7002054800c053bc400120800c6d4f1278802883f02800780a597800a220862c001208091610099f080a4826738034808023b10158f8804c37f860000608011a727050480361061b80048080a7b9000438805a080189b00378c801e03f6d800360802a6d00e2ec801e0436800024080374f012a9880140800125043fd08058c09d2000fc0803037025c3881040ef92000b40800ec3010478801208036530787ac802208117ad00021080020bfa1c03240c57f390000048078080012508007bb0159bd00c416f7ac001a8406e8003a024e4c0018062cc4001e080dab300613880a808001151170d880b666e674004608013270c2bb0804e0807057019974801201aeb0008658ef5c00c4080152b01500c800e0800edb004c0080ee08001670800185024a2d00b6080153d0de038800a08001e7066e348206,
  0x8b91c00367b57580024080163d004430800604f88c005852974c002a288ea0002c08002811ab798805a0ba404000408278cf000984803c01ddfc00aa07e200012c080088306d0b8839402838004ce08060530088ec800208000ef0800481016c61007808000470b99b0802248d47c00360800c950b2bc080240243a8003c08022b70d0080801401aed800360803eb9008dc480160806fa30003c0803c08000650a5d98806e0813927000fdc8046080008b080011b01ffe100260800ac10a0a2c801808040a301053480060803bd100041880243258b0003008612eb0000b080580800097407400801279410c015603f570045604dea400021ccd80004c0482b800922fd2d402ce0800d2b1e6348802408009f56f7da0800e3bbcb4001c02952c0002039428006a0b529c003208002a50080b0800602b2ac0058019734009208000b301d5f08024,
  0x8410d10000fc803816571c00183c921400a0286bcc044c082ef55000074813c09ed84001a080022d080081500a3f1000a080049320b0bc803686013000140804e950007e8801096c43800a4080283f004de0802eb745cc008c12f3d4021002bef401721691e800240840ac30002a080065fb4940086080058f32e2c8801e200ad4002a09e098004808081c7001028801c0856fed0000f080360804f2d00054c802408051cb0240cc82d2080ac93001288804ebb9e8c000408017f50017048018080109d009a2c8002080001d19fa00807c01b8e800aa080165500243480a6080602f0038b884560800f0d068a24803247a8d8002a080bc5d0003748024080181302f03c807e080a37900344080a001f38000780800907002970800807d080000c0f966800460800d03033ad4804a0800e7d001e68800403474000081000025080006d202b5100040800fef018be8806008000f17f8bb88062,
  0x601c20003c37c42800480e3148004408284590000b0806008001b1332650809a0aad48700000c8032080094f0395d8802e0802dc700621c803808040db00fd3480ca0814d85000b8880305217780170080020901a7388226080026907593c805408007cd0b8fa480388ead1c0004080477d006e34803c0800025643fa4816801cb6c0042080004f08002e704a8210296080116900206c801c080039705430c803e08000ad08002bd0f49c10072080ae13001304806c0808ad1006ecc8042080061f2beb80801632607c00aa08021e5006e0081d80fd410002003be10000a102b64010808000a305fc04820a08018c11de54880b4225e7000202c05d0000c0800aed24fc88801e01dc6c00b276ac8800380495c800700800277080059f011f59003c080013908002f500c7b102ee08055f30025bc809e080041b030038802aac682c00164bb4a80080080018500b248801c08224770002a0802c06401800780bef580082,
  0x6badc008a14564000280f1d10002c0232d801440810f57000bb0800a08018e5005fac80202f533c000cd23e74003a0800b1b00393080320801549000f8c80480803e1d001d8c801007a3f4001e76dee000360801c55001d34800c2583cc002408152bf0005648012028fb00068080eee10001a081c2083d07300010c8246059f900004080067f0439c8802408015c5002dc0802c08001b7011db8801604db5c000c0875a4b000024802a0f723000060800ad90537b4801812c27c006001b15c001e083f11b000438803606f744000808002690395a4806a0d861800c8c7ad3800e2041a0c0128080011b0305d482d00802ccf010e64819204c5a000101344c0000626016c007805bd9400240803afd006f54813404d144002228a61000920807ebb00043c81c80800d130025c480300801a89052f2480161467f00018,
  0x59612400360800407064a58803208011ab004304800c08001b102807c80421775c80136080065b0199ec811a0282d801320a477cf00000c80864271480082311acc00060801f390104e880ae3de87c051654c2a000b408efc8002c062060000c3ccb98000a080281b0152ac802008245b10008cc8006486968004212e4bc001208007db001d80800c080035f005d68800a043e840050080931900feb4802408a6f6f00008c8030112094000420873400d45a1de40012085d3350002c881184574e800b4080033d013320806208061090033f4801e08000476e1d6080121bd28c016c08015f7002acc8012364980001e08057b5026cdc800e0800b1537f4c88006080151f0028b4801e080689f0037a0815c5ec2880052054eac075602d4c8000608048f700042c802c0802e3300103c8004022404000c03e5d40006080269f043f08807a,
  0x80116300112c806008204a10000748046024de0020c028f58020408002e300c980808229d96c00203ad7d4001806af4c0046081424b000180803c5988a8001e08b994d0000848032080098f00324880400800aed017568802a0800bcf00e754803c08002f500c77480c20815a5b0001e8803606beb400284ccf44001a0cb0f80076083b9fb0004d480980460540258510d7c01da080118d09360884bc080026b039a30802a08bf84001607c2f000540800b03c139f8800202eedc002208023b10504c0806e1fad44004686704800603eaaf8003c080615700186080364c7bbc002408007db488f64802c178a74001208103e1000170803a080187f0185c48014098535f00001480280804b7700abcc801208000a70c4b6080660801d39166f5c800227deb0004c03bf2800cc080035f15a26080300800065047400805a5385cc005a0759180012,
  0xb87b8002c024d4000760801b9d09567c801408059f500181c813608000970800259020f4101f208006a100daac827e5800a001ae046b6c00b6080af7f0002f8804008001915a14888026080038b005d14800a080079f00a0f880b6053984004008008290028bc800e22f490004e0802753013fc4801c08011a1022f4480060801b250014108108027cc0000c080274d0edaf880e6080004f3cb11cc08a08005810120688240960968001c08058f9014f7080301dcc70002c0804f6d003608810e075d040172c97e78001e08031a9023c7c8056080008b06dc9082ec0804c330142c8826c080045500bbc0800608027ef005324801cbdb55c004808000ef03cf0c80063cd7a0001804347000240800a7500241880020734140048080141b00c8bc806a078780012c0801b41081fd8803008008ad038c88801412af6000100b598000622d191c00a00a2f5400620806f7d01dee88066,
  0x800a6f074048804c23faf0003e0801aad00390480060786e80114026b40006005ff00039c0802d9d00077880ee02b6d4004808026c904857c80300801feb00903c800205b618000408015372f31f080060800e2f001b0c80800801c8d0059b4836608002a11b5df88024030350005206f1bc003c0801a170014dc800c724b3c001e08012d11e4f20807e02445c004808000e3d52604803038ae7c0054085b4ef00008480b00936f5100002c804604cb6000020804b25000794807c08034ff0074dc8044080921500929c81c8292acc01741dbce40144078d3c0388080448f002a5480680e788c004e3ec560007c10516800380808d79000fc880900802a4f00a378802403c9b0001c0938e800185e9488006c022fb00048080009d0af5c0807a024d34000a080bc80042bd089400e41d91e40014ca139c0016,
  0x25b48008c0801e6d002d50816804ab0000dc0800a1f35af488200044af8007ea42cb4017e08016690075308152294bb401324210b8010208076030007cc815a080062f005850805a08001e700933c800608008535771108012bec674001e080b2c70001b0800c0802b4b0096488012080716301a244800208009a39d6f308028080311904dfa0805a1abf74001424a19c0046058d28004405b3f0006c0825c910005c882e208002330171648016080066500589880180997da30000188014a49c90008208059b10084fc813e084aad100003083120817233000e34800e0802a89002e30801c083c8f9000258802c030380002408008c307f148803008009052e5c68811e0a238a900000c8024080113905b7ac80322000007ad1a108022d5a91400861695200004035e680030080037301141880e402a15001ee0800a9902effc80280a1236500000c8026933f2801c608004690badd48032,
  0x1d1d0002e08010f300f324800c025cec003e081e3b5000860803a06ff54003607fc8000140801f4b012b488018080b249000b08802a0801a51000c1c80160825d930000a8803006fe28000808020c50d988880ac0800d2d0054608158038d500090080263b0007f082fe080356500075c803c0800bb7006c24800e0800829009b80806655a974005401db9c000a08b68d3000018802408007d35086b080a279152c00920801aff04667880840800269266740801c054d68002a081589f0000b4804e04abf8002c0800b2d00ff4081026b8dfc0028080025f43685480980805f7700946c83a00800b7b00990c808a3b96b8017620bbf400103f54fc003c08002870adc94806eafe418004608010b12bead4800c05ed9400020883fa10000208052085cb6700024c808c08001fd0167bc807e5b2728005a08001bb502a6c800c0800a93001ad4800608042050031908010c263d00024,
  0x7cc380056088a0c100001c80520a552803960ae864000c3b4174000e0babc800280435d8006028b888000e0808e75002cbc805a64f8580046080057716b18c8026082a271000260805808006c5143070801808013490122408060080001f69000080b408001c1482808802c04c3c0009008013930034a08072ce09e4002a0801f990064b880d60a7a84005608010fd027f5080784d1d60007e083371900006480a008020ef005fdc803c080af5d001cd4803208007cd00318880a8080151707c5e8807e1f72940076085976100003080a810b3000026080170904c04c8028050cac00062b2288002602774c00124f2dd800540801ee3000ec081e40b9718007e0802c69087234802408002ef004fec83f035709c022a1f0600002808e82f500003080089d22e0005e0e80140036080d3a50024488068307e0800062a4ba40126,
  0x1a06002bc0802635029d7880243657600054339df801b00800f47004608805609ab6400120a5f133000008800a081c5910001bc8074084958b000224806a080002508002391641a900088257b8005a01982c00b808289cf0009e4801a08007db002050803c968f18000c105e000016080045503d8cc80120801a87001950800e0806c050003ec8022080040f0912f081e62519dc008c0801a17057b8c810c08adbc100005485a803c94c005810f32c00321c22f0001605e95c000e0800c6d1361d8808a08024d7006064801e1ca438000c0805e8b00194080066c5714003a0801069008040805a28989c005608002a101c0a080240e7e7800400801ea100d7e880180803b53018ca8800e05870c022279b8f8002e080009d13cfd4808a08011ef027d9880120800581051b1c8020083ddb10000ec8016022d28000e01d1d4002202ad0800321b40b4029e,
  0x8001df012c14800c08004a9008c6c801e0303c80016080e81b0002f4806c05258400a8080018d03519c80080813fdb0000d4804204ad700028c70f80008a082629300009c800209b678002408009f7052b20800408074b9018eb880120802203064c1480aa030be002b0080162500dd4083b008000c708000e905632101b4c4a0b8010e0813cdf0000b4802c080005303532480065020a8001208a932d00001c80280833b0f00018c801e037e7800d893fbb800180800c894b71b88002ce57d4005a08004cd015ef08082d2a5b4011c059d04004008017e1000bc4800208000a3080011b1809710070080007f025a70802a0800727005c348062ae6f68012408018f500129080547d5728001a2fe8d40006222608001208031610027ac8018a6bac40066080299b0adee8800408372d7000420800e163184003008005d50bbe7c801208008bd054a00801607c2cc021e0f3058021c,
  0x80032b0260dc80180801b7f00cc6c800e080efc300070080483dd770000a217434001a0800445013da88070080d36900064880200800709d20188805409ce60000404d0880098288748004e0803455036b8480060810800090094d37d000020804e0254a4000a08020ed14e0b0802601e52c0034023d8400080803109009e3c802408926470000448024042c5c00120bf848051008185ef0001788042084009f0002e4805e0802ec306a128801a0800eb704c0cc8034080bbed00609c8042080156b001c08803c080015d00c840805009369bd000020802808010910a7130803e080c3b5004b8c8034080011b093a5c80b008e5a0500001c8004080112705466c80440306c40096080063d889c3083340802da1001ba8808408003df9b2aa081be208b1400dc08006b9004b84800c0800425089724813402dd6400481ba06c000a08029ed0022388258080059584f46880680881c8004008014b7002178803e,
  0x802ce300175480366b2930002802262000320dede4047e080238f000c00800e0807991000854801e08007f744f788803a0804fa902a06c802a08235b10004e0804e080138115633c8062084b8000340800ef96a9758807808050fb0044e880e408002e3410ca081fe08a35fd00006c80686be6cc000c27c7cc0004080238301e06c8128081990700009480420800a31004060801808006d307cc308006080189d0019dc8028080ca9f000f3c804a09548000540806d3f0056c880165882ac006608001b7908fa080065b98b4004808059e9002e2c804a9b503000f6922da4005a080122918b5f08016b9589c00200584cc014406dd9c003c875dec012408000bf0131dc80c608215cb00009080f2080452b00db7480040800137170814800e05c0d800600228e800102fc538000e080011b74adfc80040235ec002a08000e578f2d08116083e76b00005c808e273648046e,
  0xbab3403da1133d801080ebe28001c7a0490001808044db000360801a08008512e6184800a080004f14abb8800c080151f0064808038197db0008808001cf039c008150064e6000a408002ef00b21880580804e2b002178800201c70c005e08047b100040880560bec54005a080028d1ab5b8802408000e508001af09fb01001c08002650c7de8807208f7f07000024801a743d70001008023f9006b1080080802db30095808066296b9400420aa23001e008101ff000f5080900801073045cb081180256e00206080dcc700038c803a6019e0003e37fc5400ac08022a3006ccc801802cbbc00560800373020c90830608003a1035e64800608211af0000f880306e53a8001014aaf800a2c4b77400660d1ef800020f85cc00241264340054055ad40058d63dac00e4547af4001817903400a408008dd003e2c8016080da7d0025f8800e,
  0x801c3d0d941c800e099a2800462dff9c00b61ebb3001a81722c00062089754100003480ac08000a7047f64804408004a368256482bc027b340030d5b8bc00a80805d55000e7c8056063b3802100800757002168817e081e4550000848018080011967ff74800208002d700b608809a10e1ec001a0313d00018042be0003c0d8ae8019809e20b9000008806408520a900003080b008000c10133908010a8b6d00018084fc0001a491b34003a4bd7e8000603818400187ded4c009209c1d8003c0802513000ac0800a05820c00180801a4d0013bc801208030290005288032124d1401da445cc0021602f87c007e08001250228c881140802923003110801c0812ca300100880480800b8d040f388086023c2c000a080021d0c7ea8801e094d4c001e0805bc9000c908012080327b01ef848042080010d753c788066080136d001dc48048,
  0x80179b03564c800e0802239001700804208011a1001144800c080b32d0093c4805a081c50d00011080421242dc00341147d4004a021cb0005e02610c002c08ee1ad00001c800a0800035049cf880660800e9b003d5c801436a814000408004090089f4801408071cb000f4c807008e610500003c802608000a308000ef38b9e9002e060b0400080804453003b8c800a03b1480050073048001e0816b0d00041c843e0801499001ca082ac0b1f98004208111710034cc804c0677c4003808021af06214c800cadc96c00301fa644000a0800061043e9080540de8580024080035519ed8081940835533000178804608001fd0efc4c80420a6ba8000e01e27400581d3934001a0801acf00e7e8800a0800de7066ec4806e0239180010022cf8001e08006df018384800608003f500af50803c200000558e168c05c09e24000062b8484001008002570331d4801e08020690cae78805a,
  0x800815017eac8004082eda7000054803e08037ab017378800a0801e2b04b89480260805dad002b588048080013305b5e880100800761002508806e080008305ec7c8232080031d6602e881980800a57017868803e0ddd34000a08003970cca6880087ad6680018081292f000f58801008101f9000e8880780824d75000ca880a20f54b4033c05ee0c0020b5b80c029e0800ae71867b0803e08c19400180d03fc00460f56e8008c0800b5704cc6080701c11000020091600f00004080060803d0d00eb9480428f16700024080109d2a5cd880220f88d400c2742960005e33e52c00660803d0302e368801e084234002c0806d3900052480280800c110117848002a6af900018156e80000a88dd54009e08003fb237bf0801c080030512d248813e15f834000e080008b0508a080a2080139f014644800a080160f00880883b4058fe0047c1d738800364ab0540010,
  0x800481022f7480260df87000c41d4eb800507cbcc8009408027350056a0806c8755c80020080073705b8f8800a0800b51008c048008081116700026c806c0807f3d00163480340800d0f00387c80f83b071c014205c0d0008408014cb00d6c8822208356e90002ac800c08002f51b7704809008016af001404801a08117670003e8801e06546400ae08f860013204b94c014e08001073a3260815c0800427021ac880ce11db5c007e55de10001e080087100377c802e2d82c80002c7a534004208005cf02713080660808f1d0028dc80b808106eb0003e482ee1540f800180806c670009a880140800071443300802a08e836f0000148004038124005008c026b00007c801008008cb00369c803008306f700008480fc080002f08000977b9fe50020080004f0545cc80b2080227f0352c8819e58b32402d801be44002a08005e701adc8800601ec1c004e09a4000028a2fc300032,
  0x80017b0450308008080015b18ad808004b469a80026206914002e080109d01f5f0800c9a24c8001e0800ae502c754800859350c001002cba4015e1075900234080bc1d0033388222081604b0000ec82f22aff00001808ee79f000030803008000a301f1d0801e080154906c4448044147e3c00ae041830003c08022ed073d08800a08004a9069954801208030d101ffe08014080075101f9288016080172304238480022dc758000408b2add0000c080a4080059904f55880fa08d65fd000054800c080029569ef94801208005810068b8803202e3040006076798001808000e502e2f8801c08154b7000a508008080283100be6080c00fcb20003a03ee1401320aa83800cc902eb0014408004fd03d3988030cb5548012008013ed388ff8848e233ec40042bafec8003008069830004e8801648ef7c009e415b20002a02fbac0004080010f01a19c8024,
  0x8bf47f0000248086080b105000aa885020803e77004c74809cb2dff401b6083742100039080200800167025a3080ae0fb26c002455d8f400303e3ecc003604c2e000a0080881b0110a0801403cf08003a075d1400143d705c0028104154001e3f50700014019d480052084fcf70000cc80e408001b156e884802008023c904c8d480421b4f7800c420ac90000e03e21c0018c94d8c002a021910001208047b1000b44801e0847c350000b0800a01f9bc000c04740c0026072478001c080010728ed80802a0801639100cec80b658834000cc08f328f000038820a0800d3d00baa48450082b51700028c81a40796dc0012082402f000c38804e0808be10062fc8034197c64001208011a50090608066a25c1c0042c586b000426590c4003c100006b29d06c801e080836f000c48808608333c10005448034d8b724002a,
  0x80566b00214080840800fd3058648810808070ed00af4880cc0802b9901e6508304080f563000888821808016c3030c28801c080057701dee0803e08001150a535c804608003fb00c0a88054080e1e50002708018080028102cdc0800e08010a504cd3c803408009251de35c801208003f10a8d0882d608d2940018080010108002f505b71d00020802573001028801e01d7ec000608003010178908016080031d00870c803e131d68000a0c272401a40477240036552f00000c08008230057a880360802fa504e27c801a08110d70033b8801e0800359080047f004e35001808027c1021efc801e0f3aa000365d1f54007801fd8401aa02ea3000a008010bb06363080f808f1e79000040809c083eb800d808085ff002e788012a5b18c002e08033790048d880540800f310018f0803808025e10016c0803408023b103e1488080080150b001a3880ba08003ad0366ac80ee048f48002a081306d001e0c8008068a1c0006462dd8000a,
  0x80046902c94080260803c97003b0c80168c9ef8006824c74801ae0800161032c648060080041b04319480300800eef06f15c801208000c7049ea8801408868c900005080460457a400140c45f400b4366b5400040800bb99e30648014b1edac0022a36c2000c205b5dc00d208f3c800280800be1088f38803e1273e4018c0800ce3001b9480c007d86c03540800f29001bc4801c080801d00045c807a0800685007fc080fa08009f7abeacc800e0800737039d7081f808006ad00ea40801c084f3a5000168800e0800185026404807c080298f05ae1c80240ae7140006118320004e87ed9c0002026c00012608c02400880233ac003208000c708001f70d4e4100185457d00004080051702761880020804e5f00be648046080023303dab88066080015d894abc80120fd728000c0806179003690805c08011c5000e7882e0080ef6b003408800c0a99e0004e8903640002,
  0x5d482800402154d8001e01f13400123e3058005664c76c001808007bb08008e1002195009c2a301c002a402b80000c080014b54677880c60806cc700c6ac804e0806607024440800608047dd00031c803a080079f385140803e1f30040208612aa4000e019808009a0819655000dec80625eaba001ec080cd803d228f244019c08000951c809c805c08df495000074803c080fe930039ac801008034bb01316480180808d01005ed48014a67d1c000a08002d7497130800820dc2000883acc50003c079008000e081406f0004fc803c08037f30008a4803a1b8550004e080064d08007ed002f35004a0800cf1041ae0806408003d10669a8806029e128001808007eb003198803006a51800120a8922f00000c802001cebc003c01a6bc00dc08008bd00452481340802d4d03082482f801d19c02366d66100058080156b049ec0805c08f2e80064,
  0xc7ebd0006277ddc4000a08005cf01828880c619026c0020080096b001bf480280800a8b04fb24808a02497800b408001f3044160806c08ae28300001880320809b9f0037948010c363e4010e91198802c6125134027008095750006ac802208210670000d8800693d89c000e02d1d00006080006d26c59c8028080fc970008f4801a1460c000121483b40076080150b0458d0804809ba60000c080032b0104e88024080906d0003c08078080030500ef10800808009850022c080220814b010006b48002080041b1d4a888076080e76700084c804e08001390dd13080c208013ff004e9480e20802593039a08825a080725500461c80dc0220bc03ea136ba80096136eb400380800e7d00b3ec801c08006d333f1ec8054080146f002124801a036b6800480802af1000578801808000c508002b303b889001822a6a800220800c3122f91480120809557000960800803c850003401c6380050,
  0x8002e303fc9480600800e9b073d8480d008020630128c48038080d5230040f480180816637000ebc8022048c180056080076d004ab4805219c2d8001e080db11003ffc8018080fe410003b48014080160f001814804208007db021890801e4cc2dc002a080004f1da32080ba04354c007e087d5c10000d082d60801ab91cbde4804628f2a8009608009e3056e148014d332f401560802263001e08833675db4c01c6284e800098080d8670007d08030080114703e3b080160756fc003c08216410001a4800c082383300015c8078080015d3ac2cc8032b3b6a000100807d5300cfc08002090b69100001480280800071086de4803c0a37dc00de08162c70005b880924fa564025c392c34000c594954009208006bb00ece080182bdcb0017a1d99a40228080abbb00789482702581340024080018d0193f480045f2344006615405000020814f47000dc48070034644001e,
  0x8018d10df4b4802e057f48004a080023908004a300712500ac08002810069548072ac5588000c08001cf12b0108012485e5c00aa33b168007808031c3073fa8854c080005906e8f0808202670c005608002e375cb0080de0a573c00643b7c3c001a08043a9000358805e107b2c009c080aca900039c802c08032cb00dff4802e61ede001580800cc70520108010246330002a4da06c000eb84c600004081314d000d388020086f041000028801c08006ad0043208014089bb800640360900042314c040006145e60005ca8e4980046136a1c00ba087be8002a08eb84000e041558008a01997c004208005e7007660820808002a1008c7082941340b8026c08006f701ae908040080003508000672e137100c6064b540008080089b0fec8c80ac080052720d4ec800c08005816dc584801a02093000966028fc000c080570500161c8018,
  0x6838c000e4080e16d0004288106080a10500e70c808076bfac00460802cb7000a2080621f3ccc00166889b001680815f790026a085580801b55001d10806608784d900008480de06cd08000e088549b00001c803608fae000280800dd30268b080120e24dc00140800095080029302c2cd0090080c4bb0002a480b23c3cc000080800fb500325080300800fef0b3690800628fbac00120f89e001601f25a0001808002e3015e7080de03f1740002242590003c0819db9000ec8807602fea4013a3f3b9800240872d8d0000508072d18e74021c0816d33001cb4829a0800fbb00230080ee0801db7001014809c4afa0c009c0802bcd001914804e0804f25001098800e06281c003c0800f312e5134803c0720f4001676cfe0005a0804fcf0386dc80080800679011af480063509f0011208007516882fc801e080037712429080ec01fd0800360740e4003c,
  0x80326f009a5c80480800bcb01fdac80da080c313007930812a0801c4f0be10480860810e1d0008b08234080afbb0055e882340803b2d065c00802e0a6aa9f00000c800e0802b8d0007d8801c080009d080016f1c6651003c062a48001e077d6c004803696c005a08020ff01c51880665c7a8c0056080afab0006e080822d882c00cc08012df01b024803802a01c005a490160007c0803059000678804e2e4ebc00324588d800a232fe3c00d2080082100bec080b4080132d047938801c9f126000e408000fb13c2488018099ff0300001880aa081942100158c802e080e43b0008e8805c060440002832e3b001144a1858030e0800445080099b00346d00c009c664008408032ed00120480940801aad05c82c802a08001c100ab48802c0ec1700042080025f0061648010311f64002a4c807800500800bcb21c748801c1a83800012080375d00804c801e08001e705b56080241031e8008c,
  0x8002cf072bf88004083b34d0000c080bc08011d70258288048080010f080014b291929004808028ed000b9880040802773000ea080382c79b000280803d1b04f3208008080531500bd50801238476c003a08001fd00c13884444353f0011602332c000608022e10009e88022bf019c001e0873a80056081197500115c802408002ab21b5c4804805815400303c0424001671c928001edbb39400b608243f70001c0800a080008902cacc804e08032150063f0803008005a70235508002080556300034480a8b1c48400280801cc9002094805008039eb00bbe4808204f998011a080c3d30009b4830e081eac7000da881f22b90cc015a0800bfb08e680802a78e31c00120800083052218802408006c522e9c080080fe4d0006a0811ff90008dc805608158e1000130809ca8b0380064501450000c08a7f4d0000188044080775f00131080040800409107388807e1fdd6c000808030bf0564a48004,
  0x800a8100277480cc06bfb400040800dd303e91c803e02ad78003605cb6400c6080032b013900800c7ab978007e0800dcd10ee9c801e08000670b6f30801c080079d0199688006041b1400380802dc70058348004080736100428480ce9d145801600803865007c08807412721000284870200042080083f0064a48056080cfd1000af08036785b9c038e08022ed027318826008005a700fc6881240801105041b2080184fbb70000c08006bb0060188048a4098800b6080146f0654c48046080538701fc50800808146650004c0804e08003e502b714800a5a1ef000124343ac0050159a4c003c084e23f000134812c8580c400544cb6dc00be649fc8003805e6e8000c0831d230005508058c5c0a0005008058bd02858080060809635006494802208001af5e4730803e6050cc00fa0803335056f4080ea080585502e35c81aa9ffd0801d0080356500c3688018,
  0x80098500a608800e165754008a641108001e027d1c0136080028708002bd02b6b1039208001c1080075100ae2d00061b4400004008734b70001808024aaa3480020080386f001508807808010510ea428803c3e59d0000c0e3de800220bcc34000c08077d5018f9c805002ecac000c04af6c002a080b53f0007f0809c0802f57003368803a08014450097bc802408004c10185f4800843f7fc004608008531edf8080480804357051b7080120804f63000bc480320800a750031588028080033b00ca68800c08001d386dc0080f0080052f00b460801a36202c001c080010101062c802a08001150ab72080202bcde0020e0810ba9000c9c807eab0c7801f236de84062011948c000a467a30000e08018670038b4801c0800db7001c2c802608005510839f080520938ac001e08006d90abc90801ac30124001608113cf0000f0800808000ad08001b70390e1000c080102b00cb488030044a68002a,
  0x80264b0a28008030080e0710009e08018097550002a032584004eacb08000300951a000b410551800843420d00222080025f01505c80dc01a22c00201e57940004080008b0258248012a70808008c0809da9001b708048226f600040803ee0010e38d0b4009808119990004248028020b5c03aa080055700ab108172080109115c744803e287ad0004e0803a1f02294c80220800b5105dd50801e4ec05400260800aed008cc8804608004fd00c1d4803e08000bf0142a080a8080093501c1b080720802eb104e794801001be0400c20807c49003cf8801c694710010a08010210130ac80f49dea5c00260b5a68000408059bd0006008018080001f080015d145dd1001a0801a4d004a8c806a080099b20578880e40800d8702130080020818b990014b48040080090700642c806e08006b904e0e080dc5f4be801be05062c001608002dd1218c080800800053031c40801c,
  0x220b8003c04d6e0004208054eb0021dc80103ac01400080812dcf00013c80640806811017a54800e3711c800fc0c5570007e32945c0192148fd001420651240150392c7c025a148588005a10058c002a0b9ed000406521700006081002b00057c802678d65802d60890ec00a208c7f80028083ef05000078803c08010210065408066081121300020480c008024a108d54c8078b44284000608041f3002148802a956ed4000c0fcbdc001407f22c0072022000000662f15c008808003cb1455b480680253ac01540b253c028a347458006408001cd779f1080440550a80028083bfd70005e880a808006b9004b78803c882390001e0802fe7025cec8044401a7c007e27df1000dc088c44f0000a8824008005651c630880fc02af00002a0800d4f8426f48026080314b0391608030,
  0x80e3c500066c8012069d08003e32ca7c001008003a9005a3c805405eb9c014601e1b8001c4582200002081d563000b2c805e08012af0076e0800e226b140052080007f08000e57e2ca1003c0801db319bf1880500801733008458800a080244d000654802c03e704001e08838b10000e0801c08000b50800527015dc9001a0804d27011fd4805a0803983005c00800a02d4d4000c0800815007a9480d21569900020354230000c08006494e1528809a080008b08005cf0326350228100000b080010d8bdf95003e08004b1008e788012080f17b00256c80120b00f0000a03bfdc002a080003b08004bd06a4290044080455300356082d408ad203000048834e1766c4000c5547cc00a437cebc009a3a852800680384f8001208007e10808f4800c0f76f400160800e9b00213080240541c800320800a7501070c800a379290001408011a5000f28801e0801f01002f44805208001cd1133b88008080016108002bd0179f90030,
  0x80023300ab60802402f898002a080098f031bb4803c3a7e74001434bd040016080ce2f000978800808000b35445e8800408004eb711360805409a1509000018800c080016f0dcaa0800e05408c00b8080183700c96c810408006f10bedb480240d55e4001e041138002e38df9c003c08182470001a480300800ceb0278ac803e75fd7800846d5ef0007808e160002e0886da100014480420cb9400302080115f06b834803a080f60700328880141b6ee00034080ac150019688072080015b31b6b4815008006850298148114080035f049854801e2715f000fc045918005664cccc000a0804a39006078800e0595340028abaf14004e0830e9f0004b0800e080020904ac9c80120989455000010802ada550400120a1348007e1e5d2c000a03d8a800742d3760007262869c01a408025bd0088dc8066080458f0219f886e2bc202c000c,
  0x33774001405addc0028024f84000e08076f1006f50803402677800980813cdf001328802408044db000fb0800a0252e4002c11372c000c083cce300028480d201b0e8001872ed9800880835e8b0003a880060822dc5000474801e08000477ae4a080260dc7540034080b0cf00af1480860801039022d60829201ae2c03300800a2105be24834e08027e3000c0080060801dd700eb148026373fa8000c08001c103dbd0801844e7e0005e162a1400b408001af03147c801aae8ae800542a6ee000a297b74c002205ff58003c9979200008080e521000490800608016131dda04800c080206313c784800a067638003c49926000260803f3b017f2c801846a9b4012008002b300c79c80120867013000040819e7399f401aa08070f9013f7083a2a3c4b4028e282890006608052b10004fc803acae870000c0800ec3006ac8806c,
  0x5e04000100803cdd062460800202560c0034093460500000c8006082d5bd000468805c080028d007210803608003d708003e500c46d00120aed600010080043f0054c0805c5b119801660804a6b00075c80b002314c003008001b11e824c8060082cf35000094801e80a080007e09ae4c00a68762e8044c2d6d60008408001910800233057399001008003b904d4788018080134901da7880062f9db400d82d444c00123588480008080047f01e208802a848e6c001022cc7400cc09b32bd00000c814608016750082c0802e08001516b2d7c803880788400b808005d50a4454801a0800dc700cfd08118063420005a0815f9b000a14805009eaac001807425400ae08023dd07a740802a080467f00148c807650b200010e080045d04b87c843a08007510147d0807808000c7032780801c0200b8002c0800c7301ae108006081c2e50006c480a60c3df80054080a2d70032d080f6,
  0x800281010bcc804ecb1900001a08223e700070c806a08027170034c880300801afb005388801e0fc87c00140ac844002a118ea000300d5680003c08054f70003288264080833f001fc0845c081a0a7000398808404b9800042082f5370001dc802e081339100342080505c420000760972d1700000c806208006b99b16d082100804b490004708004054288002a08003370836c480420836a250000f08020440fb0002e1ec09c0054cead5c0030079e3c001208005fb580878805c49a1b000220801a5100b7e48032053a880022080384103f2ac807408055ed0020848004047244000e0800b3f1479e88064080bf89003e70804e1a90dc001e9a65780036089fb1b00006c8438024f0c036c01a4b40008099e61300001c8054021f7c000c0212fc003a0414c0001218bc940050080254f000a648096080022d013970801c08005d1036558802c,
  0x8488c001c037f5c002c08108a700019c80160364e0000e4408c4002a022970007c0947b83000018800e033dcc0022039ee8000613c08c00180801acf003aec802668e61000640801ea105eb788104028b4000226715d4001e080064901aac0801208020fb0978fc8062080079f007c8880160806193007974802a26e818002c055b80000c0802479000758800a0800949001be4802a3b250000380800ad9001ff0800608024bb046ed4804e0dbf0800c00fb72800240800493184de0807c01bc1800e4080041b051ba08546080999100707483aa0800065080010d031d810030085038f0001a0804c0802849002e088018080264b0597d88074399fb000040801b4f02b848800c085b9030000f0800e08065e3002b94803caf9bf40004af005c000c086078100003c80e60800a3902afd0803a0990b9100000c80140659ec0018025c84001e02f1f80016,
  0x592c00132acb9a4000c080562301776480046e0034008a0800ffb001f9880480242b800ea08015290464f480b4a8039c002a0800773002aa880260845ec00e84b146402de0801c130271d080f608092bf0018ec8034080058f06438c802a0800089129bb880ce0404fc003c080010136a13c81360800dd500133880801b0cb8016c36be50002408082d500acc8804ac7d744000c028534006c09198400ba08000a76e4d9080460c096c00ae080062f0040c8801a06d5dc004c203394000837fdcc00c40802467005a9c801e0802ce101b5e88050053b18003c08001336c52d0804c05bb48007e1daeac00d408000f1213e5c803a0803509012a208284359fc800280801e4d00c2e8863018000250b0898804a0806343000afc804e374c680018080a12f003d888076025c2c000861f97c003435cc040032082fdc10001c08012,
  0x80de59006f5480120800b11003240805608b9a5b00007c802e080224b012e58800808032d1000838801e49feac0052084a05300007880304d15880018080020901c9c8803008021410045d8808c080337f001cc08084083b3f90000f8803c02354004ec05e3d8006401f7a0000c0801169002d4880420ee494017a0815e590002108092080f8ff0036ac801e08001390cf11080281c932000600e9ca00026087cffd00004c8016081e1f3000078803e10a5c4010008004ff1efb1c800608005e7590460814608086cf00887c80160811f800620355fc00640801445087b04806808170d500048481a8087793f00002481ee76b9e0000c206f6800300800b23003508804e28cd8c002a15ca1800460813aed001a3480025fdd78002e08011a501863c81ce1d19f000080800cbb0168a08018080026ba2fcd08022080a7c90006848074080d405000a9480e20803c5b00294080e00800ab50026008120,
  0x3c1f58004208210b50008248022880710006c08009fd01a0b880500800eef3ba7b881a80803a2b00073884c4087dc65000020805808004093444308014a4aba80048681e7800ba08004071655bc804e0ad0abb00000880160800191031b3c80680e2c04001c5195ac00600800233008274801e08044bf015168802c0800985264e20800a080632f008b8c8078080028d66186c804e635880000891589000a6022d0400380316dc000a0803307000d2080d20801f99137d248018080768500e73c8024080014b035fac812c0800a75d0c5b4802608059e301486080e80800a5704f29080e6082afd700051485d001c2d400042437d4005a080629b0013688050594fb8007e0801ea100083c801008b7ac0006a1b9e00026080485500052c8036080217d10325880ee06929400c03c6c2400260802ed3005b40804e082ceab00014c80100395dc008a08008bd014f108048577320007e,
  0x8001eb0800347008c85004c080011b55e7bc80180808ac100041480080c68cc002808c35d100003c8002259eb0003408f1b19000018802408009f76916808018046a100096080033501ef9c80240802da90b2d7c80360802b97000db080320adb0c007608fe23700006080088c27b0003a08000df441a5c80060816c7b000390802408001e73facc880a229cc34007808013c30452c4815608001b1018258801a0e801c005a0800cb9003980819e6dddc401de04e28800123fef940162597c60006e03cb74023e080092f04bc78800e080326b00073c806608003a9005c60804035f3a00002087dfc00840802777008ccc800608078d9003e3880c00e0f38008408b8e8b00004081320800c6d070f4c802e08001b75f4780803608081590152dc80320a30300004024bb8003c080006b0c8e50802a5cd5c4007e3110a00014080091d1dcd388058089623300004880540213600014,
  0x8352e500033480660800bcf01c588802a080026923183c8054502574000c08013813988fc810805ed9c0090141a3c008e1a0dd80014080026500e560802a55c534002a9c53f800401b9d68005008018d103f268808201f23c003615f288009806ef980004080de970073b0801e02af2400f6082daa90005e88344045100003a3ac32c046414f92c0048082315f0001b4801e0323380058080391d0004f88012035a0c001e01cae8000e03bb7c0028bdd44c0026099d3d5000010809408003711afec8800c391dd0004e08038650151bc801e1c92d8002c0ee54000a8080079d005b70800a030dd4001e0955e0006292794400760801faf0369f080fe08486730000ac801608000b30262f881280d77f80160088cd790001388002082cc570000d480e40747c4063c08eec400ba0800371a3e9808012,
  0x8121c100063c80ae0812fe5000210802011fd5000300920ce300001080ba926a5c00a00806155003c9c80560864bfb00023080223aa6940078dba9bc014409b1b4003c1a93c4000608000b3080014b0374d101580800e57001e8081c61e321c0236080017b0c72e88042080002b08001a3082035007c098909700000c80863800002aa58b8c066079d6c00a80803ebf00212c807008011f500185480120801bd10017a0804208005ab08005fb003ded0014080011b00e5b4800c0810d27002d6480481c304c0058086343100012c804e0e9f40002c0800b150016b880b4a770800010081def300012080c816c4b0002e080760300027c807e080cb990005288072187e9c00c608003371a2ba883b408000b35e84e083c808020330096b080040827eef0001c88024d73940001e075204000608008f9851a18802c080094d00b2a08024d582d8002808001c1040d28808008001b703c4e8800a2f0994007e01a6280002,
  0xefa34001208001cf05cf80800c2696d8004c083a3000d40be2f800160804261001014807a025f280546082f9401a2080690d002bf88048080b28b00058880540803bd1000600804a08087c7001424804e0800469008110805808013490082208036084951f00011480b008016b5003fbc80ba8a152000060833f5b0001cc804e14a308004c0d39e0001208019510592d48074081b8750009148046080076d2b4e088020615c880028080022d31e4f88018080497300559880b029565800a0080010f011aa8816a0800ed5005f5c8088080041989f64c803eb7c0c800040800515007140801208010af00419480fc084b78b00027c806808006830026bc8064438fcc0042082e48002604da5c01fe202f40022608186a300081c806e0d043800101ace9800d4d871b0000c0800a93001eb881180628c80012082dac00080806d5d000bb480a008018710085ec8024,
  0x80281b05f75c800608002f5c0b93082440810aa5000168833c02c3100038080944f003b2080180802627005f30802aa30afc002a085788d000248802e080009508000df122965000e05489000a208017c9150f34806c43e904000a0c14a000081bfc1000340e33580026024b6c004002ae1c0050080215b001c7c80100802e790005dc80fe08008ad0e302080302a9b000034084b8ff0003a8802608097870010fc80fa04fff800501a3a08002a55c3ac00420800295065ae080040802b3f0109088014080da77003fb0805a08003a902f8e481c23923d804de080038b004e0c808603b6b000e2061c7400f2080045d080052f004799003018c5180054080a6e7008b0080220257ac0078bb08e4001e03a530001408005d101a3a880060800755075cf4800406db540018080160903c90c804e8ae5f8000c08528f7000090802a08047c300081c806208057af0053d8805a,
  0x800409064840802a19027c0028080b0cb00018c80dad9f0e80030044c78002a080055700401c80ca08002f508e4a0826022ad2000d8082ed390003508004089ed5f0000188008080009d08001011cae59002248e8a400060800025082848804808005150160688038136aa8002e08a90c04ceb882d0012008006113b6070805a081fedf000dec801208001df0800377014a7900120801d9f04c9d4802008002a509e14c801e0309f8006c08000a35f54c0800c0cba98001e080cf4d000ba4802208032ed00694880140800acf003880801e08a5df100003480220800c5b001800801a38754400b80801ac905fc6482be08002dd21dc20804e080152b02b55480920556a000e4917338000608472eb000034801808044ad034f8480249d759400040801247002d6c81e0080271701fc44810a08002ab02675880e20325ec01320e88f000721ab0ec002c6389e4006a081d4b90000c0802c0c78380006,
  0x8009ad002b20809808039a100047083cc01ceb8007e08000b3b1496483000802441025d2c808e038040005cabd8b8004608007ed02946c802408030b900113480323d871000b80df4a0006c08146870038b8802a49aa3c0006080060d002478802c141a300064080438d0014b880200f2c98002e08000c71f68b4801218574800326114d4002e08010392c29f88042080030500515480320a3660000408150e90001388030093d63b000018800c01a160002c080127113f2f88016082714f0005dc8018165dd4000830cc7c0010dbca14001e210780005c0800d81001108802202cb5c0144040dac014613651000a00800313274350813208013eb00b61c807a666a5800420800139015b3c803c08006530153bc8226033c30023a080157d014b74818808002ef0b56e4801608013f328ff20801a02401c0004080137b082efc801a0584900018,
  0x8bafa300007880320842a97000334805e86db880074024590014808392090000c08048893910034a0806e7b000584800a05c748003c3a341000020802bf9010ec4806a0801c4b044fe881e808035c3001be8816c08ffd0000605ab940024081f8cd000114802622535000660852ec002e02bae80002081385f00088c806a08004630280b08054971c58005a34b5dc00380b371c004801f874001808021c100277c81aa0d5bb0003408037a3012738811607a42c02b00800f170010ec8158080441700196c802a0807ea7000f3880880805bf30026e8800c080420500063080080801af3003520801e08026c3000fdc800c08023f300a53480d008004439fe214800208022a3002078800c08011ab248b30803a4e29dc00060801cc907ea508024559188001202478c00200c1fabb00000480c4100001d21bed4804e08027b3000a80804226c304001e08009a90869408150,
  0x8015b5239154800e08c3787000020816e01cbd4005a08004fd041b108006219c7400940803a4b003f3c80200803c97052684800c825524003c0807c810013dc80527bea7800ba08035bf000c6c80d20807e610002d0801e08004630142448062080033d024550804c13d538001e080504700ed3c8012bf7d08001e081c7fb0007a4801208093ef000618801e0bea6400c2080312700d568811408027950025d0808201ed5c004e0815d9300051080b62d6eb40318028664029a0811fd1001a2080040809af70004f8802a08053b901965c8012887820001e0800d8d093a748038080173300248c80480801d351ae564802208005ad115fe08030080013d1389c0802029c78000f4084b8800240819247001ad080240502f8003609d0ec000603d950005411e96800240804d4100096080300393c00014080b69b001258804208022f7048a04804208008db04ae70809a080b07d008e748042,
  0x8002dd0800409005b9100180808ee700044080243e53780034080b131000270800808000f101bd00800408008330040f8803020c6b800e695a07c0240080065500778c86180802417006a248040083091d00024c804235cdd8001e080092b1e97d4800e080035908644080600807b3501600080460800305012384803c1fbb64001e08001d36678c0800c0801c33005f2880a4787be0002e030174002016985c0016080e02d000468804e0803cdd000d8c800c080332f011d8480300803b2d00084c806608003cb020718800e0f563c0006091f1000ba03320c002a08002bd005f388088080a7bf003768801a0801b65000fec805e080f0770033d880aa2c42bc00b822ddcc021c0805ae50009e480aa08098b900daf884f823b3e8001e084aab900040c8100080042d6b23bc800c2797440012d4661000325e1dac000a080116f016d28805a080061702e914802a0810bb3000ed0801a0801d890039a48010,
  0x8032d10026a48012081816d000a708006090c5c000a36d0b0009208070e500061c862a0811933000a4881c213cc3c0034080dca900048c8060080004708000a705a655002636ebc000dc036258000e1419f4001002f1e4002a08001af08002410367690080bb6f88004c080413f0013e0801a0803ab701a8c4803a55fba8002a085ebd9000294800801b8fc000c098fbc000a08000b508001990b78b9000c05f61000b008005cb004e10800a3ad58c006e64c840003490b988002c02f0000046029844043e0800c9505c32880b4080151703a2f080980256a0000a0800bc300a2b4801a0800d2b05a368802e2090ac008018e13401ae0800d0f04cda0820424e05800ae0800c3114177480740806f650033dc80060800595144788801208363730000ac803c0b9d04004c08003f5070854800608012b3001908800eb15474000c080bd7100463c8036080035b42f188809c,
  0xc0ccc00861e6490009a36da4c00320801cc91aec18801618bafc0026c546e0002808104ed000e70803c080059501471881dc030760023e15612c00e624bb78009c2fb0a0019e0a16fc0264023494002e0800611005640804e080299b00357c801a0801fd301bd108040dbbe50002a0800161080022d0179950008080827b0031fc8022099254d000018805c0805921001490808208006a300390c806e080191b00797080460849d6b00027c804208000c7216420801e08008a57a55e48002028d6000880803f7d00e7f0803e092edc003408000e91f43f48020080336b03f63480a60800df3006ae080de080386f00acec807a4753d0001c01bd68002008006fb0036e880640801c270405f0801808000f102f0408066080020b00b34c801e080023b018a38801808000a77f8fa8800e4d422c0060157aa4009a0258a8006e22345c004c08021b30081cc8096080205f0a0c688032,
  0x800e1711bf50800608023530011c4800c080031d035d54808c0a2634003a01adc0014c4caa680078080015b0e6cf8829801b798008009a0a80034080008308002bd0e93a10012205794000216dea8001c0c0540001a080025f00e054802a1a33f80012080832900c934800a0800049d55d00802a193b24002a697ab800120800623080bec801e045c180036500904030823bd9c00540801a23003d3c83f608018f50026d880460809faf000204800e08021b50007408082080012503fd8c803c04dd24001405318c004808045bb004234807c0800a6723d66c806008000678a64a4800e08002bd016538800c0330e0004626be0c002a0866b810000c080300801093003a20805a34a01c00660800e5753b3e08006029454002408005814614e4800e90af30004c412c6800360800ce547a38480020801127051fb8801c0800923018930801a06ad5c00a0,
  0x8147830028b480480800a97002dd4800a08000b5af67a0809c081b8170003a8805a08008bd04e0548060036a1400ba08030e50111c0801406a6580048080016f016688800a2786dc002607b5980022080059918ce4c804a0526f0000408000e542d608805a0802abb050d3c82360a2278018a0802f450700d48062080026500aaf0804606ab6c0068080150b05536c84020802e250025d080460800115080041b03645d000c05b86c002a08002f500ea48800608025f7002a6c805a55e768000208ebdc00300827bab0001f4800401977c000e0805c7d006e90802208011a1007cbc808a3ad1a8006e08021c7001a2c808401be8400640800dc7006984803810000830389448024080243d02e034800a0275a000300800c6d006c00802026c540008808006a36724b0814c1ba2b802ee080063d004c9480ee0800191009ba0802a0801c45000f54800c080356f01d33480920809a8b003a708058080006708001a306e1610018,
  0x80042d01c3c0800a44ba34002ca19d2c000a262d400074548ed800962e7aec00069eb060001808002830091308006080134300dc3c807603cb28002413e8d0000608001c90081248012080004f08000c103c6010006080188f0081fc806c081939700081c801202b098004a0e55f4001c08012b3005d9c80260800c891036a080280800259018ab083c236a804007608001e70709e0801804da9000120800cb500134480ce0800e27011510805408167d70001588168140608026e08c57e900009c80307c311c00b0034394001e0802bfd050de080046348480024041c7000ea0805d650002f4801e058c8000200801c33052fc0800427a1e8002a088b6c000880faec000608006a300a55880460a39d0500000c80fe08001a5080037101ffc101740835c770003e880340826ac700021080a807c5600158115ab0007e08064f900a42483cc0812b5700046c806c,
  0x80017f0276c08042156c2400180800da30029dc804e080010d02f2508008080739300d8e0806c7b62d8005229d27c000808015111fee3c824a32afc0006c021588001208002dd006fcc81f402489c003608008dd22f67081f0082e20d0000f0800c05b0980026085a8b900026c808e0801c13000bd0801a083bd5b0000948010080003d080032b12f89500382060fc00340805b0f001b0c800608053fb001398801e02a3cc00240836829000084809e47bc5801380800eb702cbb882ac08003b910bef081ea08de340024082be050007ec80b0042284005e08000bf08005cf01b889001808015912f3fb8807408000ef6f8680801c080094f012af881400801b590ce91880a808042970007a880280806065000258801e08001370184d48068a1e64c00ee1f59c00020080075164b70080e26f19a400ccb465c4009e08005930e7e0882e20daf0c032826973c000c06d34400fc0800f17091fec8002,
  0x41832c00c6418ff80084080489b0005a08396244aac00180804c33000444800208002ab1595c0807866e150006c08007db016978802a484dcc00dc080890b0002dc801a080067900fa78801e0801ad700152c8004080955700a7c480180211a40038080159712b20c806404110c000e22d270001808016e1001dc0803c08026c300bd08801e110b2400fc080048b0186c482d608009ef002e18804009082800780bd7c8000e080011500f28c800c08283d500026c8016048a980002080009702d1fc80040829f2f00027c805c14b234002208004bd467d30806c0462d800ec32542000a608001750f0d44803c08089cf01337480a4d7de8400ca390e4000fc08023bf0636d8832c080433700169081da08014d50029e4800408001bb06c204803e0f7fb8000a08009550017dc802602025800c60801cf302353c8126d2da00003a92da8c00140800ab50049948052,
  0x800373048e04800c080926b00051c80800800c5f003df480360809c9d00434880220eebfc01f408009a302f30c8078084045900016480528c5a28002a08082c700e34c801a08042f1000a90800a0806c83000bc480201bd384003c0801d2105873c80a20c80c0002e0807baf003054803654fbe8003202acd4004608002ef4f0338802a08010a331e54c80960800b7b526008862c0800a99005ad08042080062307059480a004f3bc002a0800cf70379f880300b7138005a080ad5d00378c803002145c00684e7414002407eab4004008014bd00825c80500825b850000c4808a08078250005c8800403e07000c806394000040974743000018802c9cf260001c0801efd001c9880ae0804e1d00345c801a08001cf08005d500c6990058080ad45001f088014083938f00044080220803b5900d65c801a0a127e500000880ac080cc89003cf0806eb4ee8402280802683000e44807643c4e8006606a1f4006c,
  0x4fc644007808296b90001a4801203349800185c470800201bca28001006b8c8003c0818ae10002d0806c087f163000048814a081c17500044481500801d53144c84802c084a9e700012486be0807a11002e50804e08002e3081d5c80440807f150002e4804808010a500104c800a628bd80026080071f005a8c805a256a98001203f2ec000a20c730008c0801337012568805203440400b608156a90000b880a81f33580018375088003c08009430039b0801e0804e170225a48022296310009c08010bb016a28803008001070b7888802408bd10003808002dd1d7c4080060829e1500017c801c3aeeac00020800b29064258801e0801ee3005e4c800c0800a8103ffdc801e080136903d6b8802408024290171e0803c220748045c081f97b00017080a82213600030080cb030006408004028818003208003b9011af4815a0801115009f6080d408a46f90000b880e810d8980006,
  0x8002410c1ac0802a53248c003a263bf8000e0808411000d04803a0721380024089e689000060805cada86800761086fc004212c558001207ebc4002a08002e72173808006085b3d500003c80121a5cb000840d4058000e192c94002e0c23d00054059c2800420802fdd0005dc801e0809a13006c488018080006b080016f4d5d89000e08099290007f480883181ec00b0037bf40036080e66f000ec080ba1c2c4400545f500400ba45c6d005f44e34b8021c080553d0003d08010080001d08002ef09aa110020283b5000420803e1d0007c48010080cf55000cb48008142dd4004c0804e4f014d3c802408007c300d37480301116fc004e0800a9fcf4c20801808000a70b81108044606da800420803277080e0c800a020d90000e06a0fc0088b093c40024080eb070016a4804a041b78001e087a3db00004c804008687b50000548030,
  0x88f4b500002c801c080ce930002dc808c08007cd01027c8066080b0050003f88144080006d0bd2608046080023300e6c4803e1ffdd8001c08000490316e0801e082a2710000cc801a2b0ff0000a01b0540096080723b00c33080869b7164039408021850012e482586d5174000e080ed59003cd080b80805245012180801e08001f705343c807804f44c00440800fa1090524802a086f4930001e880580630d8001e08000c5d1b79481e008170ef0005dc80082fed5c0004041f1c001e0800b157cfc988092080b5ab0001b480540af93c002a0ace00900000880245bc75000760800b6f07c98c8020080014b3cf76c80160603780002080235100077c803c080098500226c8012138d4800a0135558000c08007ed00a740800e9290a400b8c1dc04006e041dc8021c0815a430021e086fc080040900de088054032180000a0817419001adc80180a5a3e300000c802a080fe090006188014,
  0x800c9d1c63b0800208001070135d4801c08024df00663c803002b674004e01b8b800184c3ed80026080139d014924808408101bd000a7c831872131c00180806faf00020c80220806ffd00add08012080240b008bec8008080128f374054800a11e78800186e0b0800380804df9000308802e080028d03c9e480e00583ac01fe291ef000d20407440172058d2802280acd2800200800b7b001688801e080061f05ddc4802e08003b900e160802a08002570173f480301c4244000608032a7001320802408001fd27dd2880200d2688007009023610000488060080023311acd8802c0804e530006a080dc1a8008008a0800281010e548042a29c30000608000df030384809e0810a7b000d88802e813f3c00b00801ab9001c1c811e1800005b90730c2a8080121f021e80805a080072706537480ae080401b004c10801e080a82900541c801808002d700ceec807057f9540020096552300001c81b0,
  0x825ec50005ac801e080035502c5688036081685300090c80240802a9d00054c806c0412d4000c1bed84001208569b1000240808a3ee4640002150998022e01a05400340a5cb4004808059ed001ddc801abd20e000160804b0d00035481f408000e50617148150080d6d90062ec800c080093531f04c8022080326f009a50802657491c00120828ecb0000a080160d0d4c002a08003f501c0e08012028c5c004208b3e310000a88048080017f0513d8800c03cf30001e91e66c00200b6f7400460810b13000be8800633aeb4010208002ab17f44880240800a6f001d7080560804be500060482b28f74600022080015d08003590392950042084743d00016880860800ae50063dc8132a6191801ce19f87401b6080009701b2608216ac0ba400280d0014004208006791982a0801e081eabb0001a4805a465690000e08108730012bc805e08006d30457988018083249d0003a8803c,
  0x30451800600806ca10003a880540800977001bf080420cbb2c0024080099b0056f4811c0c349401f2090d2800f60c3ea0d00000480a63547500014200b7800760801fe1003054800c08074ab009e7c801e080f5800120801e8f003414801a0801e6d02a79080729823b4004c08009a901695c801e08061e1027e88802042afb8001c08001010d42808006080ad81008d0c80683c199c001e0c94e8040608018c100129c80240813c690010d4807e080047f0097688032036fec000a08003e50448e080cc7361e8013414f02003189d349000280800851002460806838939000102498d0001a074b1c000a0800a9700f1688014080059312c140804063fe40002408005f307a148801408005e76fd51080040801127002748804436aac004980806b39002fb080285aef40000c0802b3d0c45188012080009d03d4c4800208002a10246808036080179b0013948028,
  0x81e2bd0007e080201b79a0001808db4d300007080840580e8009a9251dc00061a047800120815adf0005ac814a17889000c0301470002008007eb0800859002631002a86c2dc009008004fd004424834e02b7e001fe0557740030086272b00004480d80807c730019fc801605a25800020801e49002944804e1c5908000a2babec0002080346d026290803a080042700c9cc804a0804eb50240588094080aee300810080621ca2b400b483fdec001e080006b0379d880580802417003b28805c916310004e0802f0900313c800c7e1bd40064c8f15400180234b4000e08000f1017f08804608002ef043bcc800c6712a4003c08000bf879ccc80120800c41002208803608003a1004e548024080166900185480660219a8004e141ef40002111278008e0802a13061e24811605a8c002d008002ef08003df01ca210028086b50001804ff200054,
  0x8722570001448056024c68004808000610800335029c4900360800a61323d74801e08e279b00007080b46cf128001e80cf24002808013eb00132c800819ecbc004c4689cc004a5c2460000c08008e1001bc8800a080e1d10011c480240cfabc00982f1bbc02b00800c0b07128c81989317c4040a5616c8000c081600f0028c080120816999000a24806c1044c40018044234007c2bdf4c003e2c0ce000360800269027dfc805e026c5800183285d800120899aa90000b480262648d8000a7e06fc004a0800611066af08028080049d5798a0800808001a500f55080280800d2b00d980803c08010250c7f38800c09b31000f008003df06c87081a608000970796b480120822b7100022080303ca3c0029e4cff2c00484f6d0401a608005990e2178811808000b308000e5050839001a040aec002208007bb018a80819e4fd664001a01b4700058,
  0x80109101e544801208006f71c83888004021e1000680800e1d023e40802246cac400b0080041921cd9c800c0b14cc0040080144d01e8f48056849ab8001e025abc003c080206501dccc80c008013572fe0c48012480080004e08001d3008324801011ebb4068a3485d0000e2473dc00161745e8000e081a8f9001dfc800c02842400041f4f940018082899d0003b4800c080156b000b7c800e08044d7003c98807c9c435000240cc078007401e6e00054080026508004a9008dc9001c2eaac0007a0801040112085da7b0000a8801408000b31ce9808060080153d1736c0806008001d307d00080400848d67000480803808002091f9e10804eacc1440018080357d03e4bc803408110e1000e04802c089df4001e0801549005c18800615ebc4001201c648002a04f42c003a0802b690006f0821208001c10ac49c82500800f5b21c3cc803608055b70003608036,
  0x267b3c006cc1a9a400ac080266f000bdc802401e92400262013e8007cd7a6f00026072cf40210080efc300092c809c069f2c0022080ffa900154880540e7c000014081a7e50000b88010085a9050000d880200c389800041d4ab0000608041f9001644802c080244304d674814e08011ef0ae4b085be08ad78300006c810e0802d8909ae188020080004f68ef4880400807bf100130880147f97300028080406d0074a080067401e4001e323598000e0856a1700022c802e0800aa900e6a0807a8627e400ee0805227011c10804808114c1001f8080560800d875d773c807008420fb000384800e0800c6d00ad6880425a5834000c5c8f9c001e933b00003a082aea50004ec803c08002571005cc81f408000c10a927c815402aabc044a28c410009205645c01a2167d48001e0ccf8400420800d1f002f28800c0def30000808020ab00cfa08072,
  0x7f5368010e081dda10008bc8396080004305b700800a080a74d00c5c4800869620c00162dc45000300801f1b000a5080a4124048024001fd38001e08001a32726e4804053f42400ba0aedf80026166bd4006a01d86800900814c9b0001388048080132d0049988020080082106485880520a449c006208004c72de4a080b26e715c0012080031d018bb880a40800bfb005b30813c2bed0802be0800649080069d002bd50050087b5c300010480ac0c33e402dc0810073000bc480080806ebd00022c80420800251012a2880640800a97024e108020080134f001a90800c1cd678007e080004f143a44804c2fb1f4004a0800dab19b7108070676fb000a4081b6710000e8805a080086900aedc804013c31400ae08eab800c0025cf80452080139301057c806408000f103c99c80ae3b70f00032080a729000364807c064e6c0014080079f8ca20c80360813c75002560802a,
  0x8003471f8e80802e08e690300003c80442be9dc00a20ea8f800ae1b6c1c00249a58e4003a08001330285c0804207df7c002436b1cc00506fe17c012c0803f0b00169483de0800035045c40814e0692f4000e0801f85001e68807e088bc4b00001c804c08b95c005a080abc10074408062080191b0986cc80280800683026664800e1b4fd0002481c358009608000c5162dc481180800a930221ac821e9a01f000120228ac001e0806a75000b30802808000f108001750387010048080bd4100a9b080200800d2b001990800a0809ebd00072c80a208002cf05a3a8803010f9f8001e0858f870000e4808034961c01c0080061f1e242481be0412c000a6080036d007b84810808000892f742c802608007ed838bf880ac080006707bb40803827be100028080014b00ca80800c08004b101120880668d1074002c0d8b0c000c080095931c8ec8004080041b0e2c7480420800059080008b1de3e1002c,
  0x6b0974011e9738a8001e0800ce30014dc8012800e68008408000950d0d408002454f6c00281f104c008a84da2800200b289803a201b71c002a082661b00008080f40807603004fc880cc08038e1002700803c01c2d800143576a0002a02ed4401ae29e11000ec0800083080026502055902ac0801d53005380801e0808ecf000c5c80280838c6500036c804e09093e1000018800838e7a8001c1da0f000840e2ab800300800a85016428800c0801b2f00753080e608008bf5ec8c480160802ea30012a880240801ddb03387080180800d810031e080c808069d3008b30807e32e99c00c42fb73400bc0806d2b004cc481ce0aabe8045a09750c00180ebb2400d808009ef0ac85480cc080003d04020c80200a771c0018181d3c00280825939000a748054080283d0207cc8030080023b262cbc805a0800329305430801e0800481031d1c800e0810631004e68803c,
  0x5f59cc002a080eac50001b8806c1fc8a0000408004250158e88354080001f10a190809e0810ec10023ec801c0806d3f0007448036082e127000270801408086f5013b88802407f12000b4059a38003c080028d007300801208d12d300002c805e0a8f600008428a10001808004ff003920800605b414001608000290b92c8802608009d91f708480400800e5d23e32c8036080189d0015f080060801dc506eb448038080577700229c804008c629300002480380500b4001e0800595005668831008007cd345e888044080a511007f608006c70d8c00ae480448003a080f595005334800208000d3679240807001f56000e608011f503a16c803c060f5c024008093a700bcd480a8a41aac01180800a3900c9b480320624e800040808d3701101080060800b2305c034807408001f300a2ac802808028d507c1ac8018b0937c000e0803c11001420803a08000532d61bc803c08003fb1c490480303894840038,
  0x5adf84001c49251c000c87d944000c080063d00264c802a0804bbb005f58809e0802519020bcc8042040d4800220959ac900000c804e08011f50019c8801e34f1ac002a08021dd0f5e08802403fb70000c27f4980008078db800fc4db1b00090080137b004d90808208001f709303c800608001e7655a40801e080028d3628ec801233fde0000c080396b01e438807208008e9465ad4803208027a7000e8080280226b0007e3b6c1c0302acda50054a08003cb90227481260800407164b50806819838000241409c8000acdea1400240800aed0033fc80261de19000600800c0b00e030805e0883bc00380de80c0006054aa800300e27a8001e0801c8d0007c4802e08000a3dbca20802a0802329120c3c803206ea280022080061f2561048030047db4003001c854007801f734002c03367400ee08021c70312c083da,
  0x6a7f4009c02e98c011602166800481b6ae80082080268f059e5c80300804d9b0024fc800c080055d04a9ac82fa0bb0c8035416d4900074034c88002254e424002c040ce400100800cc7002e44803808071c9000dac8022030eb800b45a0510000e0801a870477ec8172042f3000540800eef457d588062081a0c50001548030080d711006fdc801049899c000e0815d490016e8806008017c90b7988801e167ce400a008158ed0010d4805648a94000120802629000acc804222eab800040808edb00f9f080380803ba500e260800a061b9c0014038a5c0010080107300173480300812ddf00015c801426da84004008009eb02bbb4800208e5045000038806408003d7d5d5f0808c08b8e0b0000588028080006549150880300801d7d0350b880b0133d980138080283d042068854001aff8007c080239500216081944fd7c8012c080008308001150a18a1004e,
  0x8100f1000a98836c08018a7073e60805c0800e3501aa3880942f724000680b38f0001c21fd98000c08002831588e0802622a3740012080051100d570802a0800cb50013e4802a086bd1f000058807829a3c80006080028d04f7a481ce01bc50003c08009c7995ed8801208003972ba71480d2358130001c080ea5f0004688038080144d17de68801e08a009300002c8040081af5300138c8020080007102be94800a084106f00025880cc0808563008b208018080003d08000470f0db1001408134050006f880661b754c017e080151126c04080026bd23c00580800139041db480980654d404020807fcd0045888252080064103b80c81c20807bc70004f08010069690001201f764006804993c007e0b966000160850aad00003c800c082d96d000144804e056040002608056890077cc803601f0e8001c135e700072080159716497c8018080103904008c8018080045d06aac480440802c0902588c8004,
  0x800a8100a9188006082f2db00017c80163801c0003c080044f1ab4e882e209180c0002080007f4af080802e08066e30195848084080594500af1480021499d80010080e00500031880240800abd01eb10800e0fe7d400241561dc014e0809c110089708348959a60000ec3769c006c2e331c00900809d31009a0c8090080f653003d6c80840800c31043634803009ad140016080121f001518800e10ddd4003c08027c500ed34804202314000ee08000c1095cac81fa0800a3d0123d0800a08001af0b2e5481280a14ba9000014800c02726c00420805ed900bbf0801608002a518b7e480180801acf00bc4c80120471f000260805f2700035c80180826a850000ec8006080006d03aef8801608013df086694800808146a1002d6481420e899800260801d4b002ddc816608002c5016830811405a9a800800657280024b70c20005e08017bf002cdc80120803a1501fa40807a0807c31011a8c82aa,
  0x800a3d00b928801802e4880008029ed8000c1a4800001c081101d000d688110043538000a08515f30001bc80f60ecdd80068107ba800300801cf31ba1d880067856fc000a082da430000a8801eaf0e84004a05f768015608b5a530000bc82da080007f2a05e883ba0ce66400a20801105001b3080180802275007740804408005adafc7f88016025fec001a08398e70003e880120800ec32340a4801808007bb005f6c804e5ef76800a8080302300cae88064080059904125080540872e800bc08002650911908036bdd0f4001817e9b40046cfadb80078080002f19e4c8c04a08001c9090db4800602cb580018026ab800300804d3300aa78805208003b300b4fc868408001c905c904801408112b700206c80dc08199070004ec806608b1e33000030801408006cd012178802a16112c00228b1490002008010b100721080300800293059cf080245b2b980078,
  0x803eef0018a88024080fb75000f9080600800c2f0241b081ca1d247400a608022ed027270807408018b900137880221c1184000c0802c23010a0480e00418f4047808001e706ddc4804a0816f6f000298800604afd401300808fad00033c80080829da300008c80180d3204000a08f928003208001cf08004ff014e950036080233500078880de080025f0326cc80040802fd10009848068b1dc3c000c080037702c524800a080160f00106880b41af6d00066084cb310003b48002080078b003f4080105e4ca0000c0907d0d00004880aa04a4dc0012080056507b250801c0562f8000626d08400740a35ac01b004cd2c01a2081466900384084b8141ad00106080fde500030c801e08007f7034968802a11d86400240953dc000208000950dd018801c08103f9001650801e0800407004794801e1a6b080042080161b00f3cc808006ab3400c00808af50037cc801e7055180010,
  0x8011ef04f1b080300808293012610800a08069d30017ac80c085539c000c08018d7013a94801208002ef436620802a080063d11832c803c080cf4d00662480380d7d340046080059f025ff88032090988500001480280800bb70185c4805c7583e401e6080026535afa08048080036d3e9590803a099d5c000c0347c40078080098f954e1c8086080150b001048852e140fb400de1cbef0000c08003b30859e8800a24006c00061b6e58004e080181d002004800c08001b107fb0c800c0801b3102efec801e08364fd0006f080a83364e00014081672f002eb8803a080166f0013a480b40806023001b0c800604d010004e3bcc4c00da122500006c07233800de0267dc00280800223269f1c802a0eadc80006052944004208006cd6eb788801a081596700033480700806d5d001f8c8050080299b001984807e37a91800820802a250010d480c00508d4006206afc00004,
  0xa5440001e3dd794003608004d5c41308801e211f3c003a31d32800360801c4500123c806e0800bfb009e6080100804285012c00800c0d123800c6082f2450006cc81ce0800eb105afc0802a0803cbf0003e4868a2ad308005608760c300005c80123fd5e8001e053dbc003006a504006608012af0179208010300000390cb00805c08006230bd628801208001b700b3b4800695cc180006080007f8c3e948040080151100375c8042028848002025ffb8005808011270398288032080015d1041f4803040331c004008001a5037be4801e30187800060816ab90003b4802408000bf0773f4811c0801e710022dc80700802cad059a2480a808000670385d4822283359800fe4cc1a400ac0801cf30c464486b60ba1b8004c08045050167408024081c771000ac8801406559000182a7d200006080c8b7000dfc8018084954f00013c801c08005cb04a16c805c1d90540012,
  0x807f4b0072f88048080006708001c9291d7900820800737005dfc82c608002c5013fd8805408011c309ed50808208065b900f87c8044037b4c003c12accc0046080017bb954a0811a08051f7001a648416080008902cb00803c100002f5bf1f8800a08000e911844c80200fa1e400520804b0d000ab08054080049d00397880143478c0003408021af000d98806c08016db001980801e93b334001476db4c00220d309800560800d0f086174801e1afc5000541b75e8002e08132cd00089480740de95c0088506f0400480801475000b1c804831977c002c5003cc002802d62402c648c82002fa16fd8c001e0802f4d00055080220800cfb08520c803c4996a4002c6a177c0126465110001008005173955508006025c5c00920850c8700014080b2080038f00939c8048080224b001be48098080a5fb0004fc805201bb5800683b831800640802a6500f3608050,
  0x100000d08000355de88100b008009eb018aa081780494d000aa822f1c005e08cdab30000608074080004f0800089413819006c4f8460007e0800c6d2d4c3c801e082aa4300006880d00803f7d01fea8802ab5254c0152080509300047080766d554c00b6080059307a03881200802519000a7880660826af10000748238080004308000ef038f05004e0980a00018198450006208000c718a89480580804307002dcc80180830cc100044480565b232000fcbd5fd8029208149db00084c8018092b86d00000c803008001375414c4800e08001610583a88024080067f004d30802a0655dc00120802593000898800408baa0f000030800e08ddd2500003480ba0800ffb000e80836a0218c4005c080221b013a248012080151128cff0804c66ff18004e08006173d92248084080006b0a221c80920804465001e50803667936c006a080100f013dd080180f5700001a70b2b4001208014d5003d88806008004e162b32880100800aab56cc288008,
  0x8a1b2c002a08004250650808208185e50018008005f3004ef0801a08020890047148010080652100729c8008a0294c0084080075507cc54802802ba3400a20b517000d4080386f00233880760954b4005c0805213009a1c803a080033b2e2c30808c0805da9001f78804208003d7005e0c80ac0a3aac01b064ed8c00740801b310013ac806a080981500036080aa0da89c001c08771fd0000fc808a080afa3000f00809e08011590174ac829a334a30010c08000bf080011b04db39001448ba5000060800f310f551c803c1a279c001e08006230043f08064080006b080048b032ce900060800511215f4c818008000b512dc148098080013708001af01421d006608002bd0130c08010087c60001a08055070079648022080230b001b18800e4d695c01fe3e2430002e080036d03738c812608b7c6b00001880c00c07f80042060dec006e08004631b500880662e9dcc00ca5f22a80018453168003c,
  0x971bc001208013810125008024084574900009880540813a410022f0800405fc2800600b9838009c08008dd2f7750808c0316e800b2098c3370000248012080033d110a30800808008290049a08022081014b00132c803208001df08008f50097590402b0ebdc004c081daf700015c804e2c958000380800a753e38f081600b5770001273d70c00500801d7100c2b4802e080116302b410804e11240400b6080025102dc98814e0807079000204805a0876ec700010880780f1c08016a080035f0e93a480828add10007a080013d08001b1044e0d00480808d0b00796c804c08001251d22fc8002080792b000f10809454a8a800bca249d002fe080062f336444810806e454003608b4b41000018800c080b5690033c080140197d8003c08144250018e080120802ccb002f74801627d830001e080033dab2cf480da08001f700dd6080c4025db8001e0806e45003114800e0802fc301a300801208005a70f87148084,
  0x8013ff00bf1c804a080016f0a8838801625254c00540800161012414801e2b1ef800440801619085f6081500800095039280814409321802560293c400180641ac008a2697a800240ab3c00060080035b0228008042091df6500003c808008065e3010afc8480080b06900042480280801f0f0c39248008081b593000434804208074b7014df8801c0804bbf017a60805008003012af2c0800c0801a6b003ec88022136fd4007808000b3020ab4809808348790001cc8072080095904f760800a080293f000a5c80320801949009cf8801c1dc61000240800281006a3880b60820897000b548112080214f02ecf8806e2547a401486747cc063c54e2a400cc080665b000b94801a4435d8000c0801345040f10803c0800709626e48805208094e70006848074080e19700217c805a080325d05e7788024056650000a142d34001a08001911be978805a1c40bc000ac13e00001807dd900056,
  0x8002230978e4806608001d3115e9080027c250c005a0824b8d000418803c0963a000b408a5a800300801421223be881c213694c01cc0800edb0214bc8048021edc01be34ab90046c0803f3d00133880cc081a9a100030080080802d7100079080060800827009b44803408001f7010554800c08025ab000da48014080690d00157480466db3f0001421e4e8000a080846500036c803e0800aa90028b8804c0806cfd00cc60803005d6000050033b2000840b0798002205187c002c256c9c002808008db2ac95480aaa4d0c8004c0800cb30a7e80803608021fb02ee84821e080092303f598828c0800d1300ef4080f8080038f00ca30803a0806fcb0064ec808408013430058d48126022668006c0806421008670806ec85f7c00880800d790213e48002064dc0010608001eb0a8aec80321f889000666091dc0018ba298400780a7804002e071478001e,
  0x81a551000a70805e0b892c02be174df8016263878400ce52d798017a0810a7500086c8030080048b0f001480520800a7501ce6080260802e3f0aa3fc800a279c00004a08018e500151c8036783d0001800806c7d001000803a08018c1001c5c813a08004930033988060083d65b0000c88018080018d00ed6880060807db701159480165d9c30001a08010a34a91bc8006db8d10000a24b76c0086845330004c080132d08ad088042298a4c008a08031670080a08042084014500026480180453cc0038080014b080032902914d009a16ac2800060800b990519e485ae080115f4848a080460804be5000e34807e08043390014888222081b95300074480cc08197cf0009e4801a0876b4f0000288012083d9c700064c800608008db024b788028080704f000378801808009770179b8803808019fd0010e8801c312a50005002ab5000a20801ead01a9848030da669c0046b6b0e0003c0812ae70027a88006,
  0x8001a300c3e48012080003b9e0f28861a080259705629c801e0802149000d58800619a6cc003c7ced7c00588429f400361301e8000c4d75a00008080f94f00011080b4172498017408010fd009dc0809c0800607005ca881a803049800180808f690001988072080374f06f804803008004a942cda4800e08009251509e88012ab72f400100800067677bec80060758e8002c080006104a000808808009432b58108044080143b005c188034081037f0012008042033504004ea0ab20001a08019a9016e64812a0988f8019a11e64c006a3a9b3000920847e400427248680258082190b00129880ae8872cc01cc72fb340144c99c540018080010fc1b00c804201ebe8004808037c900e268802601c1cc00ac08024410077c4801e02f508005408000d30270f080aa080023b0a6d5c80069edd1000040802f45005c888026080909d0041448006,
  0x1b4180030019d7800240ded70000474fad8007a080179f00161c805808004a300d35c812208001af023c008048859df0000408005ad004ae8807e0910f0f00003c8086c76e2001f8cae11005dc08014cb023038800cc1f16000524d03ac0012080011b319db8802a058bcc0012314ca0002a08b389f00002480a808001c101638c802c1acbfc000a162b70001810a0a00002024f2c001c0800cb3700524803e0800683005078805208009f5c396fc80560a326eb000008800c402400008e08130eb0001ec805018e2f4000a0801949001350802a80fc04002422842c0066080071f01a6e880620c5bfc001c08009a303aa4c803c08031910102e48006080109d12088880600b2638009608000670800283232045006c08040b700057c802c080bfe300169c808208a703b000018807aa49dac001008001915e8f6c801e9e4be8001e0e09340018,
  0x80787700223c802e08000c5080010109414101580804e4f010970802e0807835007944803208044bd0037108064031ba80080084a18500003881ae01ce3c012c086516100017480f026a7a405120826437000230803c080011506f4788018080438d01064880188dbd68001008009ebd087c88056080610f00b1bc8030080727f001fb480164e7e60003c2459280078080065531c248805408005173cb370809e026a2c001c06fc840008528e14000a042438005c024a400066121624001c08037a9006054809611a990009e0212840052080b215003390805c1142a801360d620c005ab04e2800a2081cc4f000a44804e0f20280288371dd800b60219740226080009506429080fc08005b300bef880e405e1100030080009701a6d0800e0fe08400120b933000d0080fed7000c308002110e24003009f16400540808ef7000c348006,
  0x800d214152e080242d3ea8003008345a70001d880640813d0b000150803808ed80006c5ad198004608026ad003bf4804e080038f61b48080620830ed700016480062b88900030080024b0bb1908096080483d005084800608000b508001190dbe790016043a1c0002085a53b000268803a08034010564b480360fbb680006084ebc500012c80200d56f400120800e2102127880462c67e4013a0800fd10072b8803008055a9005108805808185800de0804bbb03ebbc810a080071f143ed88052080138705ef7481acd6b96405b60800059080022d093d510048065640001408000ef0184588016080dccf00024c804405f044003c0481540028729aa40006080183b012bd0803e080076d0024f4802808002930e469c803e08008ad0027b88046080002b0e4a14811404602c001e08006d9180c48800c04bb40000e043744001208023f30087808024af65c8006426d870001e5ef674008c,
  0xda434012c08164f50002a4851c622b2c000a080031311e6088008080024b165118800408011c3003c308008080199702c9c0809408003771577b8801a942bfc010208011fb1b7fa0801c1427880014080061f6e1b808012378cf4000408636b3000084808408085eb00372c8042081002b0038b8800208006410d9ccc802a08000b308002b3018f71002808006f7014760805408018f5007a888054be65f000ba0847a4100015c81d608003c7071d7082320b3de403680b951c000a0801c27001878804801ab380012046ac400420800f0702a69080ce0803b1b0009d4800a0800a3d05c280801a0800e2752051c81300b91fc001a08003df0d7618804808ac8800a81c4788002a0801343003f1c800a08036e902b7708012227c34000208119e7004b88800c08000e9059c5080180804a39004400800a08008f9005a9c807808046130016a4800608142e100231081860802485001974855e0822df9000468810ea2fb1c0056,
  0x80238f0044bc80d80947af7000014800408009a35bd6ac800e2cfa280024080281b0020908010080dd17003930802c045fc8005409fc5000289783c00002171fec0018141c04004016359c0042080021d006af884a63d0eac02220db8080052063cb4001e08002f50800755007579000c080011546db80803808026f500e6f0804608000973c8994800c0f15840006386520001a0f92d4004c08008a5015c84803601b2e8002408078a10067208012a25ed4003610449000380247a000c401a5f8005009bd58000a08185810010ec801a0800dd50093d08016abae54001e406458001e05d6e4000808143690004c4804e08f6d7f00002080a0097320008419dd18004e088e51900006c803e0801d21018c4080040802a89003af880a40207d0005208087dd01395c803c08002650b985c80ae03673801fe50cebc00f8,
  0x19a24004808040f7008b0c80180806b57000b44800c080028106c14c80360801fff026140805a08000ef028a8480ea08018b30027e881aa1cdbc40382080bcd5002d60803c08d50170000188062080555100c3dc801c1814f4004808012b9000fb48032c2fa380028080011bd0b1c8803609303ff00000c819e02e0800158080481300053080340800d55004a28808c1c643001500802581016490801c0800de50562c8817608006a108d13c803c0801a0300a0e4800c0825fd900007c805407052c0070084ac4d00003c80e6080224b0250a8800a08029210691a4803c08003f512d11c804e08026150013808056c4a5b400282a366c00069b5848001e0800fb50403bc807a01ce98001608011833058bc806c08051e3013644847c0827b290008fc841e08033cb07b0f0800e08963a900004c80180a069c000a131fd0000c08008adb6a3d8806c0800257080033d0153c1001e20142c001410b464000c01f0fc003c,
  0x3e2d001c0080e851000ff0806c122aa8005413fb90003c771be800441f13f0002a0494d40034777a440068080100f0464548090049ff401ea0e7f30003001a4f0002019b4d000425a8a1c0040154a4c0014080021d4747dc800c019954005808044590200dc83c208018c70023f8805808052ab0004988048101718006c5b3b6000f60802c8701eedc80500820db5000af4803c0d2e0c002497eb3c005a080048b0085a0804c080683900b2988144135180001a080c32500394480040828bd700066c83480800511005bbc80180828de1000b34802c08064c9004ab48010080041b0121d4804a01da2800060ad234000602e3a0001c0800a6705a588800208020e70014248036080476f00fe18804208044f900282480ae04a54800180800ab515f1888012301f2400460800137058278803021a2d8003e0f0884000c,
  0x80103f0028a88022080006d4862048020b0073400b40803e33004d6c803a111018007a081228f0001f48016081328f00325880422a2f7c000c068394006c0852c3100005480fc026a8403ec3717dc005a05a790007c08009d903ca98803c85b000017c09da23300000881c802c72800460801f9d002eec80a458219c001e3f7bc800cab1a38c00300deccc0038082d69d0000d48042080003b08002cf084f81000408013570048188008b000d800280800acf003b58801e04728c00064827f0002c08030a30094a88006080025700f1248072084e9370001a8800a0a600a500000c80200808c9f00e5dc804e29361800a6126d8c009210ae58012c0803daf004b7081e40665880014080bd710001a08070080026528c800803e2de2dc0010080029300561c8084080015b00fa14800e0800c91002cc080a8034070004c01b0d800660800277080050b007315021e,
  0x800b890044348002b9f908004608468a1000144800c09a990900000c807208001750192c0823c36bed8024608010030033d4805a0801c0901d428801608023e301a8bc802402fa6c003c2819dc0002080292100198880060800df319fe9480880800a6707b504805001b514004696e7f0000607245c000c080001708001b1b5ebc50014080759d00049480b208016d903a020812255e40c00540d333c004c3bd59400c60692700114080157f0496988126053694003c0464dc000e38e958000a08059e900036c804408006470c3104800a57dde8004e10ca7c00e608014e3018e3081f8080045d18d00083cc05069800044fb660001408002ab0140a88004a4b710000808003ad00e420801642495c002402708400e00803bd10006d4805298f59800aa084144d00007480e40b9be1f0000048012085980f0000288034082b54f00012080240805633000b888038,
  0x42c108016e080251306203480480800493017f94809608000e9016f2080f08499c0000208000ad6a5bec804216ea18001208006f700659c807208726850000b08034080025f025bd8805a08222df000414806c01d78400f802e48c034c080092b03caec801e0d5fd8007808001bb041448823a080457f00fad4802408004c75ee4bc8002080c9410006f8801c0800cb3053f70802c081770d0000e880f40f88b0001e080050b091c8c8002a18f10000c0802ee7001198800c11b0600018097410100001080be070d040006080348102cc28808608002cf03457c80460385b00038129aa00072696d1c013655629002c67a147c0018080489b0006dc800a080058f05f580807a08260b900010c803a1cb3180110080068500bb2880180c192800ba080189b00154c814408098b1000c2c8262036918002a0803c970115bc803c120174000803ca24002408081a700038c804c,
  0x8009eb00ae48809608000470a4d24802077bc940096080139100f73080640800dc90016088008080032b12834882860834745000264801e0800745aceff0800e13b40c0022080d7a7001470808a067944003208000b508000c759d7d9004e08002b308005cb0083d500400800599046c5c802647dbf000a27fa2fc0136080067914c4c082d008004cd055fe082e42684f8001608052b100e034800608003d11919a0801e02e824002c4621cc0006080e1bb00320080160805d13014b148074510f4c008ebe5870008a08007db06d5b48032af91f8028618ff6c001402b33c006c08220ed000cd4802e13365000140804a0f000f98800c08032b300695080129e146c000408274c700009c80260813987002cd8816808090fd00d5988084cb60e003360800e270015bc8100080022d0800443009e3500080826d29000184805a0802fb30426508036080752500047c80520803fbf002e2080301761c000800819f5b0001408004,
  0x76f8b800300808a350003688016080109d00279c80c201c418026a0803941008924810254dd0000b20802861000a5c8054080264b0014348026080016f02a3c880280800551047298822e3607d4006608003290d2a5082e8087bcdf0000608024055cf80002babbc4002a08199390001c0803c080010d08001392b9529003626e264000c01eeec000c019d44003008013bb11dfdc80400800c0b4b7dac80369022e0008607fdbc0064080042700ef7c801221f138005c080044f15f4d080640aa928008a08002d70075e480bc082f2b10009d48384127324000c080015b4fd1ac801c5043b400384bb89402164f09b800c008020ff01673882be518084005a080484700522880ee0800347327c9c8030312bf4001805fcc40006046bc00078025b30002008005fb0077b080220800f47005d9c801a080d09f000c08800a08008cb3bed04801e08008150290b88030,
  0x80fbe3000ce080d20802429000a0481c6082960b000090804e0800f53301bb4805005b4b400180d8df400a008007611b9bac827005de34021c081a7e500224481140768e40036080374f000a68800208003013effe48054080030502228c80303eb33c002a08089270003f8804208c217f000014802a08a16ef000020804e318a6c0034021954004e080011502df00802c080194510c328806008002b3013588804608001af080056500d3a5006201f598002a1a71c4005a080d2170014f0800408125f50000d88080989db8000c0800a8100259080760804a5703888c811455f59c03a418239c009a08016ed004020847c080137b007a38802805dd0800261df18c001c0813f4900063c8038080006d044294801e0802bf9001c88806a0801ff304d3dc804a82670000101159e000620800a99001774800a080285b009618800c080305504e390800e08007f70031ac803a082358b00036080440873fc10000288078,
  0x184dec002e14faa800b408003fd01ff808014080524b00531881d201af7c003008033ad00108c81080a899c000208003f153bfc0800a08025930937a4806213e17800120800779015d9c803c122e24000a08001f71035d8808c08002e7018a6080161b11040006080071f0067f8803e0807dfb003fac803a08003f5016068802c02c02000160811d0d0004d480140825d3f00037c801223dc380082080038f1055348032094e4000881199d0002c092908006a073d1c004a563bd00448085260040a1be254001e802bd000060831f130003a4802a069eb000540e7d78009c080566b001450801c082234f00022880061a916c00300cc6e40042087132100004880240801069072ae08042023154002a34705800780801fe100091880ec969940007cbf27e800200543980006080033b0800517009525001c0ad6940032,
  0xba0cc002aaab8a800e408007551894808014065e78003a0569ac000208003051a9aa0803c11dd48001284cecc005a080427d001d908028080a8c70024c0801e0800107238d1c80480801df50ec4b4804801a91c0050084012100004c801208002590a38e0800c03c36800c6080006d194074805a080384b03a688800c0819025000530809c10221801ea29c7fc01940800445927fc4837c964e9c019473697c00460a9b30001a5a3cf40018027a5400280ffa5c00140e46440004084ff5700036c802a204a98000e080cbff00028c8016080058f92dc90800c0571f8003e08025810087a4801e08124cf002180800a08629ef00002480fe080a4f300d490800608035a1005dc480045f69f400660814f150000f080680802da90077c0803c083c8e10002d8803a03cda4004e0800b1500acf881520801aff1d13a484d2465b70001e0804a4100b3048038,
  0x8231000180801d4100568080460a647c002a0896a0010a80df2c00e408003b9040334804c0801aa704b39c8018039a74001ec726c00006080028d00cdec800eb9987800280800e6b0013c8808c0803bb9010fd0801038ffd0001208008c305435480d80802d1d0011dc8048080258d003e9480e00800e7d001ce4832a0c149802e2080011b3632e4819808086f50013248084084e7bd000034800c0cfbb4009a12ed30000215474400040801421042ce48006084ee3300007880660318fc00060368a000060802ab90006848036026f2800020800581003994805e031968001e9656dc008a0809a25007d5880380a28480126080935500dbf4802808000fb04235480247b6c9c010a1756d0006a0807b71002f9484da1188d800120800e710029048072080254f06af20804a07ca44001608007e1009060802605d7c40016080044300f9d88186,
  0x80042d016594802a02b580000c5966a8001808000d30117f88106083089b0000b4834a03c14800c6080071352777c80040835b2700006c803001a12400600806e8901e354803e080080f0b53d8805e076134001e08003130083d080920661fc01b626b1e002168ee59c0024084a0c00be081cf0f000f30806812fee0001604b35400420804735000690802008125ad0003b080460811e4b0007a480960a0e7800020423ac0088231e64000c0800133253a948012080006d0430f8805a0565a4011601caa802fa8aac3c006c080333502900c808808033d300324c804208000f108004b1016699000c08014750034b0802402ef980036023cf400c81e418400767153e00030082253b000240800e2185dc00160289f8002c080011b026fe0800c080cee300462883d80812a5b001be88382080096b06ebec8014021e14002e4e53100050,
  0x18160002d60808ddf000394828e03d3b800128e3f6400460804e9b006a68804803484800064a538c001e08502bb00021080180805ebb000480806e080fa99000284801e0a47be500000883840faba0001c01b738006208035dd004634802408947cf00001c800603c5f000280c51c0004e083df3700054c8002028be0009a080402501230c800608202a500096080840800101080016f0357d9000c0f144000300800b8d0563a080e4080022d0ed648800c080089b263e80802a25995c00ea0803fcd0005e88240198d08008a1484f4002a1ede9000360829dcd00057c80742143e4003ca145840006080002b080034712c3e9001e080c47300094c813072866400fe0800577011c0080a20801f9d001edc8070080410b00b39482f00cde640010606d14004e0800b5dafaf4080024de6e4001c080724300f1d4801e080d06f000fd8800c08005f30a3a70803e081574f000ddc8030,
  0x801e01000b4c80480dd9f400a808010c100edcc808c085f1c0048080178d0d3b1480e4223ec4024c8a6c2c018a0209280014023660000a0836f37000054801adb2ba8002a080a8e5000c2c804c37a1fc025408018b900169c80360800fb5002cf881e4080009743f050803811fe60000a0800fef129cb48002080008308004c70784d90012080115f00160c800a083ac7b00009080180800295830fa080660d79ac0074080d0210028b4805804aa8402523e347803620800239080040900e4ed00600b124400120805f5d00f1d0801c08014b10bb0f8803c084e2b30003c080200800101022f008046080087100f60c80420802a6d0093f081220807885000a0c8246080042508004430047e1000a08006830192e48020082c84500007c804c08645830001448072023970005c0800ac10025b880109b2e180014080312100221080400800e2103fbd0801808051070226e080560498940046080004f089cb88108046068002c,
  0x8020330adc88804408029030733c080fa2fff1c005a5d4788003c37686000180b75d0001201b09c003e6ce290004e033f1c00e401b74c006c0803a310015ec814e08034bb002b3884ee1143dc0108088a9c0016042360003608a5c40074083923b00008c801c080283d002cf4807419f9f400760819000006080214f09d23c801a080051505d140805808000530c1ef0804e080d82f00279c804e08009252f5fc880240800115313bf0805a0c2cac006c21db240002483d0000cc0ab00800ae0801e9505435c81fe0325d0035a03eecc00fa080038b0f27d881f22722bc008c6e2c3c00668958a0002a0bacbcd000004800601c7c00010080024b08005510087610018080024115a410808408013bb07d89880320800f6b08107480460800d796cef58803607a3ac000608346ff00078080540801ec50661c8806808005810728c88022,
  0x8a845100007c8030c30a9400340800b4700a3bc80427730d0005c0801a6b001a4881ae02948401220800377025b5880240811fed0002f0801808003f1080045500cbe100060809ac700284c8004080035f57ab54800608001910b1480801e081de79001104802a0801741010ef0802a30932400481b407404f2080009d0614b8800c0802ac5021990807408007c901a82881d8dbd2d801520801acf004eec8066088c48001208053470158d48006087c2a7000058800406831000020802e93005a14800c080da29000124801603f8e800f00a48980072080a9b1001a94804a064e500034080015b010db88006066e7c003e8bedc000ca04a30402060802969041c2083520803ca703c7a48002080e339000338803c080b111000980804002f40001460807b9b004cdc80f40aa9d2b00000c8006080004f4b9a80802c0803f3b0006888018080c0b30003b8806627d624001006381c008c08035410047cc8016,
  0x8150fd0001688078080018d08005b300f16900f808007570beda881b4055560018e0808bf700022c801e05b58800a20800d0326b564801208044f90015a0806a08013af005964803208021e90c150880e815d30800f220b70c003a021480000c871b78006c080616f0004b081ac08099170046a8814e0813265003a44803208039dd004d78801608009590f39cc803808000c502b714801c34ee940038200164009a08004cf006e40800611850c006e0279c8004008008c35471288108080080f0042d880f8080c6130004d881d408046790003b08252023404000a06f1c8003e0807415001ab4800a07b618006c10a7300002030644000630a48000360800acf0515ec801c13836c00440801421001d2481bc0800dc73380cc8262024fa80024080562f00555080209888d00028090e40002401b2e800900803263041808804850f05800740801f0d000be08252,
  0x3a725c000c093414100000c800833b7ac006a0809bc5001878813865047801ca305bcc00fc089af13000064827a0800167186408826a08025d90116f4804203e430000e05deec003a03a5c0004e0ac352d00000c805a0805527032430801e080002912f0e4805c080018d10f2d4802a6a8e78003c0802d65001cf080240716480004080316d00372080e47c51c800020802c3509a514808201cef00008080058f19a500801e74be7c007808ca3df00008c80ee08013ed1500a881b20800bdd002c84816e048b08000408000a7080011b023fd1402408009899409c8801a080232f0327ec804c05ce2c00d208012711376588036c038c4005638b120046805c450001671f64c003c4cf374005c06292c000c0806fbb0130f480040800be90013d4802a08003b9007440804e0824940036080024b0125b8800822e688001c080013d1251308036080010708001b7024175004e,
  0x800f9500272485f0034a6c00120801145064a38802a084cafb00008c8034080156707df94806608046c70005408054080030102755880360732b4008accf1c80018022ab8000e0a6a14002a082189900138880400802e3f00c6d88036080037715ec7c800e03be10008e0801d39000c24800e08f47a5000038804c0801609000ba08090058380003208012531e5914807e08001016161e0801010fe000110049d2000480887f8f000070816c23cf2801100247e8013e08bc31700004485ca26f5e800d6080025f61365c800608000652c1c30800e349cb4003a040200003c02afd800120dc8840008080352d00047c804c93309c00080492a4000a9abe58007a080161b028eac801c362eec005c8dfa4c000a08001191ae86080300678c0002439aa280018083d73500028880065fb9ec001a08ad28002208005ad002f048018,
  0x5ab980030080016f017bd88046080022d194c7c80181d4d8c000808001610800335062e55001c1893cc0014412b5c0030080033b01f13c80520809bcf000258803c0800167124da0801410001d302ba488034085d361000090800c080427d000f18808c080006b1bcfe08076563544005004918403040801ef701e33c82f6080906d002320820e080049301134c800e032768000a080ad3f0011dc8012080000d1bea90806204a7dc002208001510faea880080800a8b001928805408187d90003108064080089f466c68801a08027c500143c802a080155f0010a0806408500950002e88024080128f0189f080660bab94000e041098003a171da4000c0b5e24008001ea94000a09d29a9000018800808020ab1263f88034080022303951080080813b11000640804e711dfc00c008074fb01aa0480340831bc100014480080adcb4002a651e7800d06974b8012e49e574006c02e0cc00dc,
  0x1f92fc000808005930068e4800c0805c050005bc8076080bf7b0002b88044080cc1d0007d0803a06696c001e036840000e02e9ac002a60c0d000a0048930005606629c02be081b4f1001c188274080008901d8808002080149f1135c4802a080597b00d6a8801c081ee4d00075080080801727002260801e0800047070a44801e2d5e88000a0800e6b0b4b7c801208056ad02fd30805008010510193f0801e15f26c0046080147501cc98802026a818020201b7d4015c081f65700057c8062c399e80004080029302610080504996a000180800a3d1a8190802408dae80022080033502756480840806511000b0480c6082f6d7000150801e081f58f0000cc8024080374f003e7c8050081a3570001e48018049454004808020470c7c5480be08003010101d081200801367041f7083c208003713c99ac82346587bc019084fdec0072080d9b500558080184db5300002080218501ec148012,
  0x826dd0000802c74000280800397005eb0805a08023ef006144803e0b384000965a9a1c0006080045502f8d88450080729b000bf88574083219b000600800c0801d870025f880260802dc7001fac80a606e430001e32c034003c0801a35006c5480180800c77443cf480320801e950018b88018489fe8001008022210010c8802005b798000c083632f0000e08034080006b02a858809c0800371022ec0802c0d7278000a01d2d4000608041650023288026472bac001e08000d3080061f016341002e247a4c0030101244001e08062dd01831880b00a3918017408016ed012980808e080281300177c80320808c1d002900806a080881b0057b4805a080399b03af3880fe069a84000c12ec6c002408002a51ac85481480b21dc001e0801a21043a708092113d940028073c5c00360800fa302fa9080423146ac00f6081600033c08003df00aea88024080002f151a40805a,
  0x398928009802609800400820407000be883667e25ec02ee0887707000150802683cbcc00060b2c5af000008800c9377e00004082a1e700013880080cf9080012080ee67000104800a0805c6f007ad08020072c1000122d36ec0028080018d0497dc801808483a70000fc8042048918003c08048310089d0803002d57000661bd71c000e080050b01e838808808006d91c5b88805c062620002a0800f59012814801e09b91cd000010803cdaa9c8001283e4bc00580c042c0054260334035c77056c01f002e02c025a2f761001aa3a24b400340800137090e34800ca684740012067db8002c0808aa30050c0800a080006508005e702aec500960800ceb012d80800808010031cd17080243c9f680004080137b001f20801a08035e70035b4806031444c00245bc2dc00340800419027054804416754c002208d6f00030,
  0x803d37019b08819c080049d030720838c3c2948005202526c006e01aa5800ae0b449400160d89000014202768000c08016f90031408006080e40b000b3c80b8080a0750009548092080006d06d96080b8080082900411080f20a14c40120b5ad04007e08012d1002bf08022815e2c003808181db0002ec800a091ec5b00001880780800ec3001458800c08001252d0b40801258cb9c00c8111b54002e1fe210012808001a30105e084bc060508000a080a7950002ac804e08003f509a5d8800e080ada1000d7c8010154b54005a01cbd80030027798005404f5c0001e0808e69000c3c80f0082c43700005480028effa0004676158c001e0884ed7000048805a08012b300a3448062062360001e0818c9b0001848060368d2c000408020e3009dd482063e48b00012772564017814d03c00800802ba300ded480640800101032c648006,
  0x731e9c00240254d4001c0802ccb000aec80240830e510000e4801a080118d03cfe8801054a5d8012008ee9ff00001880540db090003c081823500046880081d490800363c82fc007e08001333e3140816808012b301fbd0808208001c900a17c82ac0822a0900135c801e081097f00112880123dadcc007808955d900005482e208000bf080014b031b01000826b670004808004bd01d7e0802808012fd03c69080440889d35000058800a4780d400247a109c0116623300000608d342100002c801808002e31fcd74800608019990079a88052080010f14463c800206c830000c08024c5028108810c085a61f00006081e80800c0b05ba9080a0081caff0000f0800e08fa67b00002c80280800c110019ec80185f4414004a7eae20001233c64c002a01cda800100ca9f80020863fa8001c176e5000320256f4001e08071ef001390802e08005d51e2f6480620800107050110803c,
  0x8000df02225482e208046010149588272080080f0ca5a480420441100018081740700056080240809053000b68800cb853400006,
]

theorem S0 : RSFrame.seg 52065254000000 52065254997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504514004510104504414010510500514414514114000404410510500114500514100114410114414010114110404414104004100414414404114010404004404500504514414114014504514004411515501144511155154544155154555545155545155555545155555555155555555555555555555555555555155555555555555555555555154515555545545555151555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555155555545545555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065253991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52065254000000 52065255000000 52065254997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504514004510104504414010510500514414514114000404410510500114500514100114410114414010114110404414104004100414414404114010404004404500504514414114014504514004411515501144511155154544155154555545155545155555545155555555155555555555555555555555555555155555555555555555555555154515555545545555151555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555155555545545555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065254 * 1000000 ≤ n → n < 52065255 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065254000000 52065253991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065254 <= b) (hhi : b < 52065255) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065254 52065255 RSData.cov b hb hlo hhi
