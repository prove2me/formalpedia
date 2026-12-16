-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065016
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:50.084862+00:00
-- url     : https://prove2.me/submissions/82818fb0-95df-4de3-a662-41fec321eea5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065016. Every even n in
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
  0x8000bf028380801408006bb008008805e0c97bc0002080046900e6c8806c9422c0002a08015410198ac800423a6240072072a80001e0895023000024805c0800925058e4480120800a81005b4880040806c7300042080b40807f63009d68800cc3af20001a081a6c900008c83fc0b1c7404c8196ab4000a2462d0001208028bb009234803008003b30371f4801e0805e9f0008708008a7e840005e0a41cc003cc180fc000c90ef1c000e080021d080026501c4190022cec13c003008003fb00459c8062088390000408013d5049b7880209fb4b8001c40401000c808013ed0020608042080af5700050c8016080014b01b990802601d9ec009a0801349015930800c2dfaf80006080a0e50002948068081201d00027480043e99f400140801d7104d0cc800a080123700a4e8802a080033501c0d4802a0d0cb0002a08040a304bd448026081310005208004d5011c34960a,
  0x46538000c08000df0162e0801821253001320800295008bcc800a0801843003af8809e080aea7000a7c800a0c8e08006e080cd0900064483f008006110213a482da080358d00f43880c25e75b401e6749bb8002802e6f8000e0802cff02896480120807fcd006208802e081e8ff001494800c08006410097a4807a08633f500007080460801ecb036d14803e17d4d8007608020b90457ec800c08026dd021e4c8042234060000e02da2400120800b2d008c60801031de80000608002cf08003cb0069cd000e056288000a08006bb2211e4800275314000405e9ec000ae1dd84c003c0806b23009b7c80a20805701022a8880d240f704042c08016f7001b848308081199b000e6c801c01dc9400f27bf6800030080b7d1000220807e0802c2f00063480160810f7b001068801e0802531070fbc8066193410008c0e9ee8001208020b100a94c801808052970015bc80540865e9d000094802e,
  0x1dd9800c4067050034408050a102d368813e038e7c03dc0801e890035ac8026058088007e0800c9d3aabb480540800d13276b44802e080e243002628804408033f10067a08034082740d00046880680801c8b01d5188018080094d3b3258800a083094003c56129400120810ed9000ac8805403a260000812ce300064293298001a040d24000c0809e6f00f62c800401c914009001b30c005c0800abd0027c4801e080006d080013d0332210004080089b1d8cf88018bb3698001408c24000dc080080576af2883bc36421000dc6e9988003c150c6000120801ba70d3f5c81223eae4800780807271000d58808e0800665017db480f608015f704a880805c082c135000298805a08048a1000574805a16a1a0008e20bbb4005408004070087e4802a0815b47000f78806209d334000608023bf000d288004020bb0007a081177d0046b4807608009d900b1f0802c,
  0x80295d041418819a2cfddc023e06bce80290080160f295c1881a408024b5019d308028080076103a9208006083b93500012c809e0800c07317db8800401e1b0003c08008f946b8b88078080346d000d0880240809221011be080205b81a0001e0603ec00280825a750000b48096082c0bd00007880180757c8009e08045d900034480785c36bc044a080546100e588815c080044f003680801629da7400120800eb7002f70801a0800371004edc80460803059000bd08012a10814007e081ec3d0000908048080166d006540801408000431ff2e8800c01ad8000a80261b0005808003fb6b2c80802c06a6b80034080824f00e640804e081cde90007d4803c0806d2b0060e4803c05e5b4000c0430d40038080833300ef9c800c087374002e082f16d0000a8802020dde80064080048b08589080540800f7f001a8880300c17b8004407a4e000960801db702150c8070080254b00ff54806e,
  0x807c930029f480360807b9b000660809c06de480356080210d006dcc80240b278c0022080018d00a2f080180802821006e40807e21c9b40014087aae50000948046a5ad10006e080394105df44800a080329903012080f858f55000a2080153d00189483640a092c002450502c0006080015bae7170801808009350031e0800608019cf0011f48026031e58006008011ef010f78800408000ad04200080240801c2b01c788800656691c006845f944005e080243d00432080440817d970001b880c0090d67b00003882820808b9100f7cc82629cd4d0004a08001e708004ff018eed000408008dd0478d4801a080065502548080640808341003918801810000290fb6e880200452a800962de2240004080008911be3c808c08cc77900001c8048485d14006604c2a0000a0a3a03b00000c802a0801da51271e8807e088ae150000b48126080050300d8f080560800c252e122480220804b3b004800800e080023b0b6d1c802e,
  0x800c77027f3c806809a9dc003008008bd0028b480220405180018036d9800140809bcb008aa0808801e450006008205ab0000f080720801e6d0017f480bc646d440028080008b0626348030080dab300021c804e08030370605288006185334001203d7b800b416df70004808001910ae90080bc080028d02cbb8800a0f4c74001e0809ff50001c88050080008308001eb027cc90052046074001408004c10e85ec806c14764c0076080fed70039a8800e12595c006a0812b23000348801e023eec007808031190068c480ea025bd800b0af3c28007c084d8310000c08086b9d2fc02ca0f9160018614cb2400480801b31021af4802208016db03ef40800624bab4006e09d7c97000008801c0800557027ea080020288a4006a08017b90224e8801208017bf00159c80d208007bb0187808020080006107c4c0802808279b50002d0802a0800ddb0024e4809c08dc6c000c,
  0x8067270060c8804604a49c03180800b0302699481ca1489b8000c1fab30001c0801ea103eb0880145232500088080013708002ab05f10100bc080649300e668800c095b700040080cb6300033080361e08dc0002080080fbdd780801c921a680006080032b03531c801422c1b4001008001df1f7ea4846eb2e228002a01d0c400482f5a4c003208193f10012d0800c0c2b5800063b30e400760800a3d031d408074080a3af000ff8801c083cd810002a0842e1005d4008201c4400038d6a630000a082155900147c803e08025e10157c080a808007e1002110800c080db3100255880182575a8003c188dd000120800cb3005bfc803408028670114848042080227300096080181ff2f0011c0806713007568805e080ae4d002004808c08b565100003480240828ae700007480162080500110080006b2205d082887e5cc0044a93a78c0040022cd40060,
  0x8014bd09e130803e08055b70159dc800a0800a75001860804408008bd01025880ae08016970c46b4801c100025f014a3c80200804d6b008a2c803c0801e010bb72c809c1730d4007208273430007f0809408000ef00eda8c0304738380086080018d039e0c804c0803b2d0073a4801808007ed3db6e48006048168002a08005ad0caf4480686337e401c20c9320002e6142d40054098004001807ee1c000e78aa9000100801b23036f90800e0800e5900287c802ec6aa8800902ecb78004e2db61c0002081654700054881f0080055d003dc881ec080000d5b5cc08138028fb000380800de70027a0808e08012af00137480140812db500035c80580807f79007a4c801a095338004608bcb2d000054801e080727f0082b0809609c0cd900000c83d208004ff015060808c04be9800060816f0f0010b480488cce7c00180800065078ebc801812d88c00104a0034000803c7c40042,
  0x4ff0d00066080008348e8248064241b84000e0555800078080149f001e1080040810b550004c8805054db88002e0800ce303312c801208003ad007278805c0d2770000608890dd000064800c080079fa694148136080735b003ea082c603ddb4004e58de280012080be6f006a6c80060828529000058802e080163d0120fc81f8080008bd43ae48320a3265c0012081ea9d0002c8802e08050c9000bac80140a438c00b4080d523003ac4804205a1a8003c083c4190000d08006080252700067c802808006d30b38bc805407e1a40072080ab9d002658801a0803ba5007a9c8006352708003008007c30488488028080283d06e388807a45982c0004131afc000e080067909cec0802a0805395001f7c80120248480022087780f00009c810a2dafd000282315a000243376f8001a0800d872726e480123dd680009a08aa1f7000054809e080326b00415082e808020e7000ec08388,
  0x8027190d3780805208003fb00b96480120804c5700a3c8802c372ce0002e128484000e0800649010708804e080103907f3dc80280808335003da48018080058f05edc48056080002b0df6608030080046300554086ea01a4bc019e04387000281f9c200006021a14005a0800e090016e0804808001eb008d908030088404f00009080fe081027d00025c803a0a5b40000208031a901267c803c01c564003408004e100324c804a59273800162a29ac000e080006109bf80803c080007f08001610aaa6900360801c2d0639dc811208001b70218888020039ae801180800e9500d3f88044336e80000c080064d48d7d8804c273d50008a03c1bc00960800a8100aa10852808064ab00054081e64c0164001808006a12702c4805008018850171a480640803517016bcc806e030a00000c094d18004804ee48003c35f72000160803145028bfc808a0ffba000300800cb501dc408008,
  0x38ba4007a08069d301df6080a208405590000c480c608006d30081b0802825bc00001203b97c012c09753d500002480c8080052924023c84020807dd5003df0818ab5b4140158080326f02cdd480340805c33001a4c8006028a28005c0800f43003b00803a08007e14e4044802a08006cd069c48809ec0aae400185c6c2c01da7b5f180040100007f801a9880300dced8005a05204400125dd6e0003e87f1cc00280800ce5011a6c807a0800b6f06d660803408035770027188038354aa800120800139080059f00d58d00040800c070462cc80302266a400ea10c398067a0801a7b00109c808a0800bcf00fbe0800c18c788001008009550020b8801e0800b230af164808c34990400d805bdd4001c080e7df002c7c802a01aef8009c08009a901fc20808a02b7ac004805d4bc006270e598000408118db0008d08008aac6200018085eb830001308018,
  0xd04d40006216e8000722e4c84000a08278cf0001f88038bea588001008024af062aa883980821c01001238837605f6f40008081f5b50000bc803c08002e3893344801002acb4005011ba2c001e19af68001c0800e2f014d60802a1371fc00141c6da400ee0801b911c4658808a080ddbf000d5c80e0897eb4006a05a960015c0eaf18002c4ad5f0000608178af00010c800a082e6190003f0802c084118001c0d7820003c40d2380008080061f00693880462dc45c002c7f919c002a0d082000040f22f800060a07f400360ccd2000aa0881b403fc0832d5900031482d45355540014d3667c0010af5b1c002c080016f04db3c80460800119077a00804833a530004259685c000e080a7e3002fb0800608001cf010144800a2384d0001e080d7b300029480080604940028,
  0x80d2fd00223480c012f2bc0162084931f0002e080e80803f3b001770800c080020b039c78806c080041913ede0801e08008c342bf1c80aa02d5f0002a0801c09000e5c80340d3ac4000602b09800780800f25006d38803c08000b308002d7022921000e0803c4300049480ee09570e100001881e8080d53100011880de083a37f00005c807e08033250197608016464cf4001408026b30188bc804608000e51bfa80803015d620000c08059e90007f8804e0801271324ce48024080095500555c8018081059d001d34802a0800097057c608012086ead100009c807a0a4d0800662836ac003a0806965002f58802a0800f4d0322148012084424f0004b080080858141000040807c5aa3f8000c0802231000e70801e11f85c008a08001011484a08030186000001228dc94001e08003fd0124e0802a04f2cc005a08002c504d05880da080ca3900634480b8080b3c500ba0c8012049a7001ca0800335024a94800a08001d3072618800e,
  0x8003b30cfeb880fe0222c4003008014590254ec80ba2cdfb8019c080007f1159e080f808005090a085080040266b8000c32c5b0000690935400c0080869900e1248020023ca4000a4685d0002627cf14009c08007510061ac81aa0b0dec100000880228f9fdc002a080004f08000d312fc01000e080fd6700281c803a28c65000660babf4016401f2ac00220e4828004e09f474001e08098e30015c0806e0808a5f00284c82880800b6f79f5a480d60804ea100400880ec081208b0028f08036080083f1a32fc800a4262d0002408002510a0c0880780809521003318800c0bfe800024442f68037e0800239194fdc8002080680900150880180804ee90192b880360ca76ef0000048066031bb0000a116d3c013a08000ad0599c880fc074ef00034080b66f000dc8801e0f9f0c00380801091001de480160645f0000208981a9000034803a08005572d0d98807a,
  0x19bf9c00120d7ef800f00809043001a8881e0084a2df0001088042a3527c000208012af1770508012080832d0065b4800608001cd917ec0800a08002e73d7c0480e40800b65074f34808c7ea53401c0088960300003c81bc08eb6bb000024800603e148006808089810037a8801003c618002008077b90056a880e4023230003a085fec003208043ed012878803c080016701228080068fe09c0012080080f048c508024080a4c500045882fa081276d00026c82920802e0d044190801408c518000a03b4b400360b6fe8006c0805a77002c108008081a43d0000e080461e810c02720803daf000c7080100800049078a50805c0801ec7059f4880940800805219b70809e0801a2f021d2480e809b1cc004e080541300031880180800a990039d88024086555500003080060ff024005040fb7c00120801565023600804205366c009025bd9c003c1b251c00e408000c5080011901750d02da,
  0x80036d054ccc80620327a0000a082d15d00066c80420828345000be88030080094f001e1880b4028ec00012081001b002274800c0455040008080fb0f000f6480043f14dc0096065dc0000e0818aff00025c8046080357d0154f8800e2c91dc000a0801a1702bc68806e0579dc003408008ad00ebbc82d03f31740054062784003c17807400c23d78a0008e080109100159c81080800a8b73b9e48002080263b00eab08018080015b036b8080881ab530010203faa401d0c64234005808001fd049df4802015daa4002e080018d021d8080981433900054292028002e8a00840084a6f0bc00145f0c9c00480871297000044807e080056507a8f0806c0801ad5004888802a08004bd007a44800c0803659002b6c803a0291a8012251a9b4019e08001a30099f8806a08000f10eed0480020800f2500aa8080ee081cc130000b480ea08001610a2e10814a,
  0x6e31b002e61eb33402a0a8674400540801e8f001524804a77f578004e0802a550030348018812e4c001808eb03100005c801e09c5c2b000010800610343c00102372c4003c2cd3b4001208000430800427045079003c08013ff00579080180802ab900e9a0808003f520000c08c7d95000038800c4837f000065c3ec40028086629b00003c80500803be100134c80660ff23800343d83000014080a6e70002188042038914002a834e00033c08008bd069a78801e04342c01f80800b575c585c84920802975000638802e0816811000924802a04cff8001e50487c004208000e310804880480801297035d18808a0ec06400020803c290515e0801808126590001708060083389500005080040e94180018080328d00f5588066080006b08000e9108a75002a0845ef90000a8803c080fa9d000ea0806c196ab8001e080d2830016bc8026080037700a700805a080cb9f000cdc8034,
  0x3e2f8c002608037ab0184c08036024e44004008002cf00561c800208000f108001cf1dba5100ac67bd980048080006d05a8b8800e1b9e9c005a4e0e48006a0ce39400740800b93030ee48214069534005002e6b400a208bdb950000708046080002f08000e364049500380eb30c03c40662dc01c2080003d03f0a88054042c60005017c98000160801d690214448032080157d13e4d0802826b1a00008057b90006413bee8000c0801cf9020fd0806801f460001010f2c0003e395824001058cf2c006e0a6e68005e06887400140829f2f00010c806a08000c125b2d0803e08000e5023d34800a100006502d000809611682c005a08012df0758a080961a241c003c0801733287e2c806c087d42b0000fc8014083782300028c80066a3070005808019fd0152408186071e1400e431106401b208030e500644880600801bef011378803c,
  0x813c1b0004bc80240800709005a0c800808002f90145fc8006079048006608027c501d54c80460210c0001208007c9135bc482a808018c101849c80ba080c2110011c8806a04293c001401f16c00460804dd700519080980802bbd00a12080b208001df008f34806e08001b10bc3e080185c7cb0007e9601cc0078080095508992c8004109c740006080329f082410803e08007cf00fc4c802808010c1003f548002080046303ede080a80a469c100001080280621c0020a081649b00152481aa0800b23010f688396080198100dcec8006099420011408028490029b88008082f6db0003b8800c0d2eb0003621b8240030783a4c004e08003fb2a39388094100001186b5c080e68cf2040018153b5400303e99b400360910d800769a2abc02c4080006d1a8704801e0801ab1005d48800808031ff001be880362b01fc001608000353cde60804a0801223001f1c80103798840030,
  0x279c7c009c268ae4003608000470db68080600811fed00094080160800071080008342b5bd000c0805d1301fb84801e048540007808006230028b08012c9db3c003e080076d08c450801227af4c002a0807e01000268801c034800000e08993890000c480f002e8ac00541acdd405b85700dc0096036d40001608004fd0a2a5c8044082e2050000f48010080187108c754800608002dd4cc9e080508c4340004201abe4005231de38003c2efe6000121213bc0002080114500dd4880660efe6c000a1746a800306f44580014364630009608004459cb324803c050fd401560800a670068c0805e09b6d5d00000c800608258d90001c8807208020ef1105d4801e03a518000c08000e3132cc08014089716b000028802808002e30064c8802a080033b04adb48030087ec4f00003c80665ec78800ec04d0f001240801e490bc1d8837808002bd0391c8801e,
  0x800a6301ece4801e7c2630004a08000c101618c80360a3096b00001080340800eb90331f8803e0800fbb03b12c80d00bb0bc0086081075d00088081de08011270b508c801208000b5034260806c08031730093d880c809d391b00000880ba336cf4038a0234100118080010f047b80800208fc0e300005c8016053f100012570edc00da080eea3001dd8800a080026510eec480a40197fc00189d1aa4004008009856b139c80bc0a04dff000014803a08001b72d9180801408001f300baf88006080a2af004d14800432febc006e5330d8003408005c901860080b6081e92300023c80be21c3a802f4640a100096d7c8d404f8321b1c00200802ce10061848042048010001e080066500a934807e0f201800060843a690000648046083b8000184588b000320810e49000a7c801e02a910001e080115900874c800ab16d20006c0576d8002601ba1c000c,
  0x800167035acc800608000e915c2d080140801f0f00cc28801e082b0e50002d480460b316000240800061029388802a081d75500039c81a6041188026a5179dc00d80336a4001007f614009202a35000460800dc900308480840802327000d448026041a500262080b0fb0001a4804a55eb98003a06bfc4006c3082d4004a08000e3047af8805a0800aa9001f0c80605cadb4008208039a7000d20803002cb80005c080166d001fb8802a08000ef203c3c803408006c502eb8480b00800e9b29917c804008002b300b36480e008052db004c34819640c5c0010a0809ebf00097481800800161011b04c06c200000d2251c4803a08000e5077e20803208001c9030fd48016080023908d3908030d4571001ce298bfc02e208001a54281f080300803055069c90802a080125303519c805c080055d00517480f608003713f5518800a08fab400560c8fa80064080006d08004810a98f100feaf7adc0034,
  0x8017d5009388803c08025bd001030800408002f904669880066418d400060801885001590806e136a8c0052589d1000085d386000181b5f9000960803cf1000b1480220800b5d0fb70080140800527bc4f88801e5221cc007e26e8e00036023c8c001021fc6c0008031a5c0088275afc001e625a88001e0314c400383f91b4018c0800067080006d0e8a6d0216a9caf800d01db7280002378cc400a011ef14002c0804cfd02e09481ba20e6f80036080800b0003b4802c080032964e92c800496e61c00060818f590000c0805c08005d5081e9882e20827deb00013480e2080026909b4008072080015100bcf48048b69c34005008007db00797c800a199038000c0800c61129b408012080138114e614803e4b7ae000fc058538034e03901c01e444823c00260801cf91b0d4880160800f7f00a6d4800e08004a3009cb0800a,
  0x80002b1fa370803608028310de5648032046ae000900a3c40009678f99400280800a1f2a5a848030080007f05a7bc803c080002908002410759cd003676ed800086082b31b0002cc8330080046300de1482b02b18140024080164f00719480cc080042700492c801201b21000a40800853003b4880180fa3a8000a03635400b0885c74003c08003550e63bc814a08019a90a6ca8804008004eb005ef8807e01ddcc004e0806ca90007e080020805cbf0143bc80460885f0000eaa9e7c000c6bb82c001201f178003408036b9004830802a0800a39674604808c084d7c00880800fd127c12c807408009f535957c80180800abd0021f4800a0211c8000c0c7830005a98270400620802a4f006bc880700218b8003e0819cdb001d2c847204549803fc080028700e6a081266a5f84001a738ca0007208008dd0120448022092a78000e0801b91103ef4802a,
  0x8000b3968b44802a134070001401ea78009a0800d010016ec8068087e01f0000ac8010080fe4100078c803c0800599008c34804289e0680090540b88002c0975a290000108040080132d2484f0806e49a3b400d8080258d0355cc81501091fc040e080031d411598802408010790644c08060080064d00298080c6080062f0045ac81141055b400225490d800da08087b30002e48004080061711de64805408a9741000054800608a5b80074beb4f0000a080a76f00021c80a2034c9800b44b8b50001208014210026ac8054332d2400903c5c340042414f0000423004bc00660803bf5057450801a3234c4000a0800b290ca7588020020e1800fa02df3c000c0800397305ba4809608009f70095d081ac1406680324614d500012080f9c008e08029ed000b108080096950002802fac00024385c68000c2fa4e00018,
  0x2f40c00a20800557003a20800c08021e502e69880b60b95f4007c1395e4000e0d538800c0080b3ed0032a88022025254003e0380180094080044516d1608006080143b019584809e032f480012314084003a0803ca704db80802a08003470388ec801287b178005410a0a000840827c9b0003a8803c0d062000380662b0002208003d701a1fc801a0833b450002f8804669cc24002a0318d800dabb6034018608bf8c100002883660801e6d0e036c800a0807c8b00a0c88018080092f0422588074b5342000221b6c9c001237e738002a08076db00d91480140beecf90000048072080963d0002488052489b94007208002cf3154b08014080195b0132388088398898000c0800b7b549e4081f20811213000654820c096c8c0018c940c4000a082ac7d000480802cb244c8001c080011953c55080360883251000024801e08003d11508588072,
  0x5151000140805d4102837880280801a4d001c08800819ca0800948f478000208cd5c0011801f3b0015c08000e902e788820a0800d3d053ebc808c24548c001e0804e3d004510800c08016af005d28800a08073e50038c48006080508300df38802408023ad0408f0800e07c25c014e05f41800020237c4023e080094931e348833040e19800080825a65000218802429d68000160c17dc001e080127d001428800220fc8c004e080059507f2888012080a40f0032d4809006ee1c002865f1fc007a01a390002808001eb057ea08032080b11d00037c8036080002f29b730801008008ad002130801208010a505a18c803808074b700043480220803a27006198814002381801e6099a54001e080881f00e0f084c82fd04000487da2b0002e0803341018204803c0820c7d00155480541b90fc005476e48c000618c000006c080180702ae888042,
  0x14aabc015608053e90095e8801e0d0b0c005408027ef00f984800c8c4f24001405ca440012080634f0047c08072088a13100009480120803c1f007cd8800c0806b9300d36080309c0f400018046ab0002e188f1c02a60807b4f00166882dc15bdf000200800a390071f08034096c780092080021d02303c808a0807d8f000950803c0fd29800060809ce900bcbc801c04c6a4003e0802afb06f5d8804e083d6a900004480160f58500026205e4400ca080074b003c3080380800a7b00208080180c3a70001eba882400c4080052701188c80121c7da8012e06269c00f4080247900773481b208001376b8ac0801e01d4ec004208021af002900802ed4b05c003ea52d9800c60b09b4003a4bfaf8012606914400560259700160040a1000a445bc1800c60800aab0139dc80e8a5cedc002486da44002a,
  0x802719007508801c080001108005ab0d6c2100c801a75000b8080156b06cea0802008059450011208018080015d00adf080822e81d4005c6b4694001c24a65c00181d0ba40060080013d0289bc8032081afbf00027881ce07cbdc008a49a998000c13c720004026fbe0002c0801607004c288016b0b314006c2e6f8c007e022c38003808000430b7278828008388af00007881e0080087101d17880e407a5b0022208002510b6d6c800e0800923061070800408a16810000d8805c0801835072b9080460801f510008048026080025f08002a1052dd90042080019905c494809a01d2200032db61dc004e08001f7013420804625b1ec002a0800bc3098f40804809d6b000300800377a37c7082b808000c10f6ba0801a15efa400420800515003278805a03a5d4002a0858b850001a0815401c15801560801c8b01086c8032089a8310000b880360802581033c7c8048080205107f24c819c,
  0x8005030124d0801e080a153005b548018040274000a0800d0f00b19080540878abb00004880064c7dfc006e1f0a6000409bf9a000360800c2f0048fc801208000f10df6b08018081ebbf0004e0808c080f5f9000148807e8aa444003608015490ffe20837864517003f409e7c4b00001881461d45d4001c080119b3f2afc802a0801159002df0803065f1f0001a08025cf0079dc80420800eb7009c688034080e135005a3080963093240006080038f01fc38803e08050ed000e2480a208158b10000e880240800b3f0208d0800c0800c0b002968801631abec002a080244d0022688062080394d0137bc802a085bbe3000040802e08001d3080024100d675000e6cd7380024080001d181f0080724f7cb400760806113003bd08048080c07d00072082ea0800e8f04982c803a0801a1101ea98842e0800fd307cf1c8022074b980042862a4c00c21a449000160815d1300015c802c08000b3080010f06531500280802eeb000d148002,
  0x80007f028e9c809e934ad8000c08007cd87d8408036088208d00001c803a0801aa7004f20804eb20c14000e080bc330008a88046554304014a0800241724e1880bc085fd0000a3f9144006e080165500112080521aaa44053c0860ff100007c81c0c37f2c0008080a2bb0014b48082080015d0b5d10804808f5a97000060808a08034e10016bc804e082ad010006f0805001ea70000c1876a800360803c29016b7c802276fc68000e09097e300004c800a0ac7e8009201c10c0048080e2bb00134c805a03223000400800c9500b9708026942fc4008e821b6800080806caf0060c880302cd698000c794540000a0806c2900060c80a80806ebf000294805c0edebc015c0801a2103bac48756080043f004340808206cc24001808025f70b50ec800c0999bc500000c80060865ee7000078808008003c70b54388036080037100aa44803a12d068002c51f5300060,
  0x9060ec00100985d400061049a0008c0c84f8009a180000d30506480eca89dac003a2f7dc80002080112d002b4c80542d967c00540804ee900199484260ae56800a6d9ddfc003c0801e4f002ea4801408020e70009c4814402c23c00a810ee6c010208000593529608012080244100061c80100a407c001e08098cf003c608030037e000030080091d1b2e20807808020c3068b508032066814001c080181300323480d8038154006008011c5000fb480ea08014d5057b1081b80800313039820805e0816cbb000d14802402774400a81541640042310d88005c11fcb00064080013d015d388032080052737346c802a11d43001aa08a094038a2b8cf8007c0c7f50001e08010792e82c4803608ac96100001880f8086dee5000028807c1813e0005608007370df3cc80de0803103025ce8804c2fcbe0003c080179500d158802a,
  0x5ae2ac00104ca784000219a28800ba080001d08acc480880801a4d0214d4801a083363b000460805a083cde50002e48022080683f023448803616bb1c02b4be29a4025c3f1bcc0038097414003626ac40005e0800e3502e524801a0908dc7000010803008010a5012eb081f20804289029edc825692ffa0000e0808ff90076cc802a080079f03f1d0800a0802975000864801e0b0fa000867472740016080230b023a788014551540001c0eb7b80036080084106504c80420805d0b02089880680804c990027088172080f7090033fc832a14ee90000c08000c54277e880500fbeb800226f62dc006e081219300018880360823f40012045da8003a22206c0006080d5b9000b88801e08017d50614ac806e02e5d001627f65c400a60806d2500fd8081e82887900058a6860000307c37a000061fff14001e08066d1002fe88026,
  0x283b18003201a7ec003c079ad4001002ab04004208a53710000a8802c5e0a00001808024f7000bf084b60806f9b00223c8168080118349d2dc802e2d5da8001a0577c400760851fe3000288800e04430c0016078330001403d348041a08020ed001dcc804008004c124ee1480020800b2d0073f0800c33563800120800c83001c0c8040080037101374c801208012230c76b080060809b8d00023480240800e8f0722ac807e0801b230d6ec0801813677000300801445003a5080120801ec100558c800c080026b38123480b40805e0d00618c8008081b7bb0001f4806408001f700d1c4827876fa6c002a07c390072a080080f00318c80ea0805107015fa8803008266210008e8802c06a07000100800fa7085e308014080771b0003988004d96ec0004a172cfc000a0fc7f8000c0800a6300348080180961b0001e091ddc0056080e339000118801c080036d11e0b0801a,
  0x8ba21500008c8012081907b0002e08048d830b002bc037488000c02ce80001e0a44bfd00000c8020080016778871c805419d2e400820a0548007408160250015b0818608397b70001c482b608079c9003c48804203de5400080e42d4003a0753f000369783540080bd619c0052025920006205af04008e08101f500120080b033e32000300d49c0000a02828400b608001b12deec0800c2b86b800700804879012dc8801208551050002f4806c080064906804c80a20801c4b05f658802a05c7fc004208027c503ec10802642a93400a00800925002034803c080b8750006fc82480807879005c3c808a410a28025c080059f11b0b0801266d29c006c0c248400860801639009a48802408013bb001400800a08006c527bd84803c08005810151bc805a08000f108001670738c1004aa8cb8c0036aa4d40001008203090002a0809008005990166808054,
  0x8018c106ea108012080059301726483a608022a306c300803629c8d4001a0803533005920803c08013af03a4c8807c0806c67017fd0808c080eccf0048c882aa0384b4017a08008590081f0802c3a24b800be08043e70032c480741b692c003c08002b300f85480540800d2d001c7c803a07a1c0000808029750012d0800408006c500370880480801433000e2880302f99b8003e01b434001808005ad1b6ea480dc08000f12a5a0c802002ad3c0028080018500f8348014da735c00165711d0003c08001a5009d988140080075505acb880d8080580f0073a88100080d4e1004bd8852e08047ed019e9c80c20800bdd00564880d808023a710fd3880220800b1100f00c80260804135001958803a080008b43fd64804a078a600046080015101722c8050082af7900016c808a08017630080e080280805e69002730802008501bf000310803a080434f0015e4807e658aa00018021150001a0252a4004806ddbc0294,
  0x1a22c000e6ba4c000120415b400040802c9f000d8c80cc081794b00059480140806d0f00442c80220a887000320801ae3001e74807808007cf938c8c803403f5c400a808018490060b480a208188090009c0801a08002818959f480540813b6b0000d4807201a480005a08000df08001df01078d002a08033a1000b18801c08136ab002340805a08007514d4f3c80540202bc004427608c00300801c8b003734802e080075506e5e0810222188c073a417208004c089cd6700003080320cab53d00000480160808981000f00800c080017f0a8e288012b2cf140048080e76700027c80440800805005c6c80525efb18000208069d30009bc80600801a030012ac80e829fcf4007e056ad8003803c4a80006174f44001e0804a5d0008c08012080a4ed0090f4807070425c008ca4603c000a0801c45005550802c08011d736a478802e0800bdd007044800808016e101150c801e0328300090,
  0x20add8008e0d122c002c2a1f1c001c84a0ec000c7a112c000e22f4a80018080183701b3888030984a1801f8080e5a3000148809a03c684003208001851d7140802acaef7c00ac0cd314003e7b30e80076aca004002608003b900d52086300800cb9461500801008006a3d82160802a28ea2c0012080015b17329880080801505024458800a379f8c0024095f433000024801ecd2840002608654fb00002c8034080562300d344803c900fe400b041ad3400160800c5f020d1880d208002f98a6d8c80062febd800147fdbd0009a02973c00080802fb30009ec80900246dc00600806ff100076c80f46926940006a83f1800080a6ba9300000880c408000a7080017b04488100420803d97043c748026086a56b0001d0806a3194c40014184d9c038808006ad002d548056081f9f90005f884840a4790000c09dbbdd000018807e,
  0x805897000d98803e042cf40048081bd1b000d5480e2285ca8002a2384ac00380800d79130384804811d88401f29f17000598080001f0847b080d408002a500dbc8801c080bdcd0031b08018080005308006ad0315c1003654c3fc000e08051170003288012028c6c002892a5f400140800949003f348022080016708001a506e719001808b76bb000018803e080ab73002c24809a3de0a80068080023b006da881925038cc000408001b108295c80a80863be9000024803003e97c002010864c004608000d3710a008006081bf4007a4907000082167a24012c1d0a9c00142ad514000c04e79400240805125002a04805e080f87b000ba0805cb349e8011e3931a4005a0803ffd001ba88450020cb8014408011fb001a1081260800ddb019eb48020080008905fbdc803605d5d8000678f9d40006bda880003a0809883004a7c80141f51b40096,
  0x6434bc003c0801feb163b2c804e8a9d30004208021b5001b5c80041ee61c002c315fbc0028b5c5b400060800c9d262a7080cc08010f14d1ca880500802e03007fb8801c3cbb800002078034000c08027a70502cc801814a2740082080169f0055b0803c080006502a1f8802c18d72000120800f0d001bbc801808007c302143c80360804a4100eb60802a7a469400180494ec0090080953900609480100800049080015d1735d500b012f0ac06a605ce50005c082157d000838804e096ddc001608069f7001b90802c8b09d8002a081eff100134c801608043cf0256c880500806b11007e08805208057a101cbfc80509f31e4001cd6d7fc00062e1970000e0ebe44004c080abfd0003e4808c779dec00b48cb4ec002a5b1be8004e0813b4900173c80160bcca000080811ba90000d0803c27a348002a09a41c900001480489a627c0076,
  0x6a584004463d24c001e0800a993851a880be2bef6c000c080022d013a64804e09be38000c08003350291f08024ad0b98000c080233301a310801204838400b00806439005ca4802e0805f5d014550802a13aa0c00060800f0b0576f0801e08004eb006114801a03ca400018080240b1077b0805208008db0023dc86480800a8b00513c808c08108a7000fd48160c3f38400fe08018b9001178800608000e901f414801e0800053080007f0cae41001808018ad00143080901b87b000a00800883008af080b0c0655000040801afb05b878800e31844c002808003fb7f17248062146158000c7d0080001c056568000210101400280800035042ffc801a05ecc000040800c733a906880080be118003009db68007884731801001fd5f8010208001510aa01c80241871ac06ea080074f009eb88032080305506ed1480220836f5f000090800c08000f1099eb8801a,
  0x29cb3c002404f23400182ad5bc00160800a9f00796880022868f4004e08026d5000a2880840933a51000010801c01abf80044087b50002a080006d6b213c80285425a400b473fc440014080474b000424800c09afdc001e01cbb800241c99c00004080007108001d30880c9003c1a5bc000320803ebd01e40c80840db41c004e58d27800300ee0e8007c08003df0f08a080260201c4000c08075b9004fe48082b6cb38000e038ad400900800a3d0025ac817808006cd1361c48182080006508000f10bb689001ed2a24c004c0817ed900281480504e3f7c01d44c361c03d80bcb0c010e09b7a000c048bc6000100801a2f01d4c08032d1cb6c001c0f426c006608062dd010ab8801807cd28004208025130cecac80200805615008e6480064ba9e800160801b4117a69c806c11b8b400980800c6d0217648124,
  0x803b030583fc8004088ae9300002480660808eaf0018f08026080038b008254801608050e3010ae8806e080263b029ccc8024080a7b10060f4800a0af3200138080007108002690a06b1010e06cb640386366da8002408005570094c080484d78f0001c080cc2b00895880b6082835d0007dc800c6057f400100801ddb0436d48266744b38010e080159101b78480060e2ea0001e3164ec001e0800fb502a2d8800c0213100012080121d01d0ec801e0800ad909dc10801c0f67f8001a01b70c00580800b6f002a3c80507f37ec001c0800ab500a4c4803608002e30124b0806222864401b40c270c000c08096c1007e5480307fbdbc000e08ff10d000010801c08022e5032c588018080ca6900112882acaefcf0036609b54c100000c805408013eb002154829401a67c008c1df594000608092e700c250802a08025f70011bc800a08057a90226c880080800a97a27cd880068c2ebc0018,
  0x76661c003408007d3029184802402f63400bcac73fc005a492fb000281ac0a00036080015b0700a4804e04d32801d49a2930018006147002d804858000160834d1b00023481ac080c4f1000ba480160801835023070803801cd200066080512300a8ac80a0133044004e0800347004ae880a40878899000070800c08030b900d26880121a17940070080089f00b1b48042080015d17c73080484368c00048086634d0000308038084a45f000140802a1189b400240816baf0004cc80780d34a400061c7408004c080103f000e1085f008b6f000580801e3d007380803e08392b700035c800402472c002408002e30068c480022e40b0008808000ef0240608032080cdd300054480060800649735290802808001b7022f20801208428ed00006c80c6085303f0002d0804e195aa400420803dbb05d7b0804acf7cc400ae0801231084e20804e0804b07015e8c8030,
  0x80037301d760802c08076b50019888054c120e0003c1dcde8004c1324b0001a199d5c00540800c9d948704815a38000034a9180803008000e503cea08368452ad0002408018a701ca48805a08003730d910c80040407ac02f6080dae70004a0816e08649f300021480340823f590006cc802a080091d001bd8800605b9a400182d3abc004e0800c77194790806e083fc970001cc801e0803c35005618809a02b314002408168d1001f2c80021966b8002804fb1800140801d350012a080bea8227400020d5260003c0801ef7000e78809408002ef006e4080600808e7500060082540803fbf045b4880b2080d4270046ec82460811c7100037883e636ac6400120800eb90f0e38800c08007c90ea0a080421441e4008e0800b99001a40801e080064704644c80320801087011120806c11beb800160809ce3009894800c0800f7f030a8c800208011471df80080960716fc000408324df00005480e0,
  0x89f6bf00003c808627986000d20dd36c01e4080009d6c6da4861e08dee8001408001b701c630806c0856b0f000058807008052c9003ca8805a09b544700000c802c01feac004209d4e4b000008801c222510000602fd9c00203cef74002a085819f0001d080120800d790029a4800a080810d003b8880440a09f00142100002f08000471cb2f5000e73805000060801e0b011fe48004080006d0258248012072ca8006c08000c7037c80817a0801a4d00c53481260800a67004440815c07f0080068303c88000602e5f4001208136330008188048083d6190000c8802a08001d302f3a48082080115f0395a08078080949f00d350804801dfa002a808001010800151015e91005e08006fd09017480b4060a14000208009c70782f880a8080011b035dc8802a08005bf0186648004080033b14b0d4808c0856aa30000a4802208002e3006f6081bc0347280014284200000c09e3e7d000008803642f214002e,
  0x7a7f00674080cf5500047880104aa768002a0803307009834803808090c10032e480184498e400c60800089019d48801e160954000a071ef800080807dfb0074c880460803b1b01b1bc803e038360002a2b2094007008ae1a90000cc802c08003a100d1fc801e080d873002ed88016082463d0004ec80a8081fa2d00078c80600769d400080837e11000274805a080010f080018d06fef900660199cc001208009850266a88006383a0407e409d1dc0158049474001e3d15d800160c5b8c0032083ba1700065880040648f000600800a1311613080382656600004260028001208045bb02553c80260800bfb02d2a880340803ebf002ac080246776280078080038f4a62c8800e080142f15e29c803a11b548003c0802aeb08868080080803e810006d0801008001f700ff908014b03a28003c080010f015890802408005e70141b88016080103900126c800c0801df91779b4809c,
  0x80149f1812b080e801eae00512080143b00e62482bc08012b509369c804808025f700f69c8024081888d00012c800e6298d00022202f14001e08000ad9d2810802017f57000184dae20000401d958008428ce900018040620000608000c115228c804ec100c8005c0809929003d4080dc081a8e1001428800809cc2800520801997000b048032080022320f5d08022100005918e8bc807403424c000a0afd70009e326ca400b408030bf0119d48126b93540053408009fd0085b88292b77a040014cb5b440012086b5070000c88004083dcaf0000608006080259301b6fc800c08562730001bc8084083408d000354800e080bde3000308801608005810096b480aa19886800a89c711800100820333000498800676bd4400200809203003754805a0806df7001fa8806c045830006408005cf09a6c88198025668002c08027c50061008048024d9000d0,
  0x8000833a78cc8042047c00001e0850da30000348052746ee0000e0800823016acc801206412000603467e000ac073848004e01c7c40068294ddc0058111f0c00146f56e400c00806e8900034c800c6f937400100800cb90026ac801403aad4008403115c0070083b5c00ba1e2f58002c01ebf005948fe568013e153394007208010910010d8803c0805f4702533080420801d0901fc0c800a0811a13000e88802c08021c1001100802208017e9001d7c807a0803b9b0014c8800a080986b000384801801c16400080818b9f000674800a0800989039360801208005ad026dcc800c08018c702fa9c80300805a0d000a1480cc080e7fb0030cc801401a83400220800043066cc0801809ce10002a1aa3b4005a080215f049ed88006058a3400260808b130004d080340800c0b27ee08804e1513440096080003d04d70080363b166c0032,
  0x8006470ea87c80060801ca500d398800610d214001808002230768fc8002d55a98008408024c5056980802a08001c9b4f5fc81960800047080015d450601002608002f9668114801802ab74001008098e300771c809608003590093d88002082e8cb00033481600800397d20d74831217b2f000d408015bb000a788028037578002601a45c00040809dc30004a48048278e8c00440802d4900111481320af0a8005a03b60c00160331080140082ac800d00804625025c0880ba08002e721f45c807408390bf00067c8034259c2c00b608000fb012da8809008027a7017248800a08000e9029724805a452970004a56eef402aa189888005a07824c030009b59f500000c80020804de103a8708010080002508000654d8b9100020f7834000ca2395c004c122a3c0032589288000c080249b07a980801eb28c94008808005db38766c810e1e3738000c0c9900003e,
  0x818e830000c0801e1a8b240038080bbcf002434802208032e90053d080bc08022db00e7b880a2080a3db00453481000802b7b00105c80069317b8003208041350061348024080658f004b6480b2c842e8016a081bd6f000154804e2c1b480042640324001c24d29c0038080008902b52c806a091564b000018807208010f300bd3c812c0800137011fac83566b34e0026e02d09c016e0801c8100f438800e3072ac00124d865800480803871000448801c08005ab0334208078080690b000b708002094474002e0800053080006b3619b1001408001af09f538805a08321650000dc80160823f09000108801436da2000606621e0001008004e118f180802408010731489f8802608039ef000af48006089be25000020803a106ee40080057e2c01600800e4b001434800208009ad014f3880580828dd5000a9880020800ad901fbf480ba08347630002808106060f9c0212080b7290008b0806c1b8a280052,
  0x102adc008408025d9001f6c806c080222500c6dc801c0800223042aa4801208085fd0151c8804208008bf0b7294801a080016709ac40805a0b0cd400120800761002168809a080790100cf8480740800301045bbc809608002a108002b3026261001008002a53ee80081d008004630e85e08276080186704fba483c601c888000a0801a050afdf4803008c45b9000024801e0800c61002538801a113864002e150d68003808878f9000028803415d2f000420809bbd000234806608067df001680806c823f08000c080061f0d9ad080020800c83040fac80e4080055d0040c480346e1ccc005a090a579000018800608121a5000b4c800e080217d103480805a0d59ac022e33c61000d00804417031410803e6fe8ac00fa08008e1342ba0804408308a70003b880220800c9511eb9c80847413cc0056246b2003ac7a1228002c080018500f97080dc26bc98008c080277707b1a080542cd9f8005208001af011e2c802a,
  0x8553480002107a34001e3d2e08001c027f90006008011f51131f08038080003b0f230081a40800d8b034a08800a0841a0d0001a48018bda0d4006808000650284b4804008c16e500002480420800a630509a08006080ca090001d480749b3ffc0064070a1c017c095408500001483c408968ff00009c81e8630d54009c0840a35000164800c04b97400161e03a800200e718800220806fd30074948014080079f022a3c8022080ed550063488024080064d329ca080147cd188000a08004fdb16b64801e6936a8008c0a3b877000010800c0254180052080078b4117bc8006c1ffc804b60844c7700009c802408001f700882c8026036f680024080012502f8c0804e03ec44007e0801147013e3880720800aab061b14804808001a37e482c801804c54c00e8080468d0152ac803208000170a8d90800cc3f338001208023b10af33480ee5bada800b408006b9009450800e,
  0x266d0005a08008ef3db7a480080e54bc004601a46000804bafa00082080017f03ad04800e0801c2b001a808046080078d007bcc80780800119d498d48042080002508000e90a0c8100120d5f24000e08015d7000ac080b40282280058218a18032a080b3270008ac824808005c9002bdc806c23e8f4003c5c05840012080099b01789080d26edfd400520800c070bad98801a0834d5100016c800417303400080800db701000480160800a3100baf080300805db9006bd0803c088e780078031c68006c0800101392d9080cc0556f80002028b34004e07d768010604b264011621e200016808028030b8450865a09fdb4000c08002dd01007c803c100002bac1b4c801e080119b26b3d08028036ba0002c01fef800420836479000514800a1e00f0000c0d1508003c08019490017a0802008036000400b75a0000cc076c80030,
  0x218ab40026089b88021011f648016c4f6e000012464244003c080055d6b298c80300800e2102f364803608adcf30000188006080026900729c803c0863c3d0001a480902e3d34002c08002650539b4809a080063d08006fb002a490014080100f004dc082b00800c89017ca08014259b58004601feb4001808001390234e4801e247440020408003dfcb8ba88032223e2c008e14c358001a082855300022480420e8780001261fafc00480e0564004c08008c302ac9c800e128af80036080125f00c73c801e469fd0013008001b108001b70a281100440800c7712d1a880160800b470090e480060803fbf01f2f083fe1013b402b6026fb8005408f0400068028c9000244eeb58002408014bd000ee080c408000a301d538802c01fa0000040801b250033a880ea0a4888100000c80080c605c00540a636c0054b3afa40024d8cb3c0046,
  0x8713c004208003e50217f0801c080413500a368804808030d70a2288803c0b24d0006e0800095186adc802808002b301451480900806e93004b548078301cd40042065c70000222a37400482cf02c008808001cd07092c80ae080008b4bce708044093699300003880420813b1d00011c80421b7ee0019608964990000b480082fb59400100802ec100aa34800808007db00398c802a0522200090082e28b0001c0809c122ae800c6080a43b00019c80a80802fed009614821608010af060d00816c080b98d0035b8821e173644005e0386700014080006b08001f302105900186b53a8002808003e5009558804a088f5b5000034800a6b3ca0004408002655e1488800a0802da1005eec800c06dbe4000c080064100890480080243f4001608766570000d880f6035afc020608c3e004e6080422f03bbac80307fa4a4003608001eb0e3ee8801c0800d8b1c3c50803e05f69c0028,
  0x803703001f84804208000c508001bb149e71001c3e797800500801ff300506880220800ad9002784800c0800107020dfc80b48d1974004eb4dde80032cf45dc00c60801d1b0ca05880360801835000a9c80a0496e6c003004ba44004440a63c00180933ac007e0800e7d0020a880a2080175d0028cc8288c342a401060800049032d188236066ac4000408332870003248030080236300d76480980802d0702cb34800c080434f01825c8022b994d80042adb13400140805399000304807c280a04001e080413b0440588038040658004c08005bf453c60802a08002c50b1dec80322642680034100029507c980803c94d7a800ba08033f10008ac804e0805e31007ed882de0801b3b000e14803c0c145c000608019ed001cb88024056ed0004c2a7e4800623827fc020e355e78000e08019fd0044cc8006080010f0be330800a37a91c04a4080029308007550059950020,
  0x9b058700001480400800cf700cb7c8044080094d117a1c808e119a4800a40801ec7018490843e15237400120ac9f0000a08009f5bb9584801e0800af1004320800688533c00560800649075778806a0834ca90001a4806e08008bd0359f88004081fcd5000ed0801a0c7fc4028e0800025080046909f46100e20800b9900416480f202199800b456989001840f3e58006c08901000420a09440012025d58000608041ef00069c80a20af2a8000e0801bd10014bc8024504934000401ccd4005647d6a0009601e0140004080013725131c80060801d7d001fe08030082124d0000c08068080026b03389080580ac440007229808c00740802cb703230c805a16a6c000fc080266900230881c808006b9004dc8806a0a101c000608222c1000528805034e9280054094210005808014b12705a081b6cb1bdc03e60801951003448808806b2080032,
  0x5fe3c00180293bc005e0810c5b00094880f010930804c408207df0006a082640800d2b0020c880400803127001578803c08158e10007e0803808011e700df9080360bb42b3000004800408016690957fc80500a3a3c008e0802ce1000a80808008003df267f80800a49928400321ebcf8001608019c70062c4803c01eda4004ed6cff80012080421f0295a48026080050b0ed808803608085d5003664802e0800443c4fe30800207a1ac00040802ff9000534804208003a9b3c400806201c76c0150366a4c015a0802f8303a45880080ae668007c0809d2d002820828a080eabb0009d48076082af5b0005a08048bf1db000060801fe10a5c248024cdae4400446c8174002e08235f3000108808c0e0c00012c056218021408002590a9380801208008e900cec4800e173ec0003a054a74005c0800c0704939c804c0802c9f00138c810401b9bc004622d4d800b6,
  0x9d5198006c0801093019590800219e25400c04f7a640012050168005801d598009608006b91b8acc800c03465c0020048dc400280804f3f001c2c800c49d64c00a408038e1023bc4808e1860780032080432500754480be0423d8000c01e5d000aa53ea74002a0ba088000408001df01f9e0807e0224c400d2a9b0c002600801b9d046880833a080235311e5e480380824b690000bc802e0800ad9001a4082520806997009b0480f608035bf0062708012080094900c66c8068080732b00a6348066081c1ad000cb08036085cd8b0000a48006080fb1b005548804c02b3e0000226107c00120864675000028800c08021fb1429a0800c0cdb280082080031305340c803606a99800020800bb7006fa4804007d61c0012b654700048680520003808008cb015950801e04b71c00ae084fe0b000088800608008150028dc808a3440c80042,
  0x2442c000801da3400840801a2d0044ec802e373ea8004808011c50030a88008041ca8001e0843bb30002bc8070080025f402d8c80c6057210026c0981bcb0000288028412ff8002c084366f0001f08054082f11700005880f46a8780000c03eef8005a08012af3a1b5c80320804bad00247080400800b930a6dd080720807eeb0008948014080044928894c805a052a50031e01f7fc00760811999001758802403f1200036036dec001a080031369e000821606fba4021c080099b0524d481260801147001c10800a0817add00230480320800fa70f2f68807008003cb045078803608037f7021d4480140800df36b08fc80101f6fd400060800e4b001e78800209c0c0700001c801c190d34000c080049d00f81c800c0819c93001704800608000c708001fd022ec1008c08001a3130bc8808e145f7400e62d4f40031802bbd0004c0801541004c688054080009d099ab08012030aa40012,
  0x80cf6100407080a00800c41023a30826a47c4cc00bc080fdc900044c807622bc4800420852b73000054803c3d9044001827e97c001a08001a3080027700e6f9005a08003b91c42948022080024101f740800e08023bf001ad4804e080582b025558801c5bcb30002c0802c9f001318804c08000c7b8cb608002080002b0706ac808e154bc0001a080139d0024dc800c0837a6b0001548004080acab0079d48036080023b0b9b80824808063b300043082264d4f8400de08006c51cb0a88008032018002e07fdc4007e08003c7003d808074484fb8024c08001910e0e0080340801c4b051888802a1e827400120806641024ea0804408010f10ae36880360376c401ae08000970515d080500a02667000010805808050ed0016808008080060d009d10800c0803d6f001018802208a853b00002480425514f000480803c6b01920080480800071027990800e080005308002a10b268502e8021b44017265ece00008080d4270048d08022,
  0x8000c12528d0802a32102400248cb2240038080033b08003550078750040234b1c002a080da050002d0812e0386cc00946e175c00080800b031559cc80ac08b49bb0000b4808434172400425d0888004a1cc084001608502bd000198803808047fb000cf8805e08001b101077c80124ca2f800300802f570019c8802c0800137070f70802808004432c38e08038338dd0011803d680007a081dae90007ac83940bfea40014c6b1ec0006080049301ff1080940800d3f06f37880500a7e7802f8a1e608016a33daa400d00804c6100429c803008005cb02b1c480500802b6d009a2480180811ed90039648072469990002e0658d4000e08004fd06edb8802265b974003013c2fc002a19c68000020800f670364f480280808771000c0c807e1cb330004408003d7042b4880220801633035244806e31406803b8080017b263f88c09c08012c10010e08068,
  0x808d910091b880040814167003b4080b408008db001ae8803c080beb50029a08006675fb4001e501648000808025010015288006331dec01541981d4001e077fe8007a08000e51cc9248030080061705800480060804b3b0010a880cc0804115000e20802a0800287065194805e08005e701413085a60800dbd03000c8032080970f000460805808022910041d0801808000bf080085d01ce01006203d5a4001e0d0700002a13e79c006460285c00600800c890012e48002080047f00f82081021706140046638d3000741f64a800d03283980078d696c8002a080953900570c80080711640006276e7800820b17a4001805ba1c00149f5ec400120805273006bf880180805c4b00b1e880400801607002ec88060080635f003c488026080035b9b65fc80d0574d4c00864a47c0007c0840ded000198800208006f1007f1c82fa0803565004090817a0802aeb00634c8226,
  0x80006503d80080d2089a1db00009c801e8998e0000208010b1000f1480640801a93000a1480181ed7ac00ea08003b9239eb0800608002f501a55c801e09e1480006080015b150b9480c608010a3076230800208005b3090d1c801e0281900174080f8dd0009c88364034080011a082856d0006b4824e08029870a0970804608068d700039c801a08002b3055250800c081745f000c58801e080013939d0b480ee08038410027c0803806c59000400853500068109c00007e039dfc002248e4c000ce01e0ec001008279f5000144804208001757429808008080006508001cd13133100240ca4d8004c0804e0500c5d0807a0800101080011504caed001c8733cc00c607c638010a082575300052c806a01cc5002a03b1db000a808005f31c1a60819a5be1cc0190080247f0c572480b62c986000065090b40048a1908c004e0800a850024c8806a0803c89000864806c08033cb04d6dc807a,
  0x83091f0000b480fc08021d7019b0c814008dce6100004c806c0c5c74003a08000bf2481a882ae08007b5355d44805e0422400020080002b0800293273d010030222b20006a080248501e2048006080011b015cc0803609254400ec073d0c001c0800c25001d7c809608006df00496880746133d002747eeb980026af2a6c003007b86c001608000bf56e2308008488ba00010080ff7f0008408024aa96280080047c0800160800b3f00bd2480a2db8178003202598400ca2e3ef0001a126d94003c080d4b1000dfc80a0030714001e0809e6f00106880440800337047f60843803d0f001e6080297501324482ee1b8fa8001c08037c90009f0803e0c0cf550000048004081a3090000fc8006100001108000973e0701001808095b1000b708048082f69b0003c0806c0800265063b5880060807b0100060c800e99af40003670adbc001c684b4c0036081e36d0002708018,
  0x8018e50011588012080035508005ad00564d006853909c01000800f59381ccc804a0837e7d0000e082862a5fc402a208006df7572d080161f7c4c00600e0d6c001e080119b00ccd88012083fdf300009c802a0801b25122190809e08003d1020164802a08381bb0000a0801608001cf05d7448044bf1634014208003b901bdf8816a04f84c00060803379001ce8806408001a3059100804429a778003c8fd8000046080169f00b04c808c0e497c000c08435370001f4807008046cf02a8948006080232f02e9f8802c080082900b50080641b1d28005a0802f0900171c800c08010030554f483000801da710904482880800755176484815808009eb0177ec808a24e4b8001614d6e400a408000c51f1e6c8046047b38002422c11000a401a5280018296bb8006c0800bb90640008028080094d0069f0806c2585e8000e10df6c000c0cb4d8d000004800a62571000686409400052,
  0x80037303cc30805a0e685c0020063a9400120880a9500002880b208ad5a3000054802008093e5000794801808011690035ec80103044f4002c08005650293d480180800281009274800c0801e2f000e24807827905c0022081a56900045080c608000a31036748006048b58001408003ad010cf08048202e20001206e8f40010080011b113304804e0800b4700fc0080921305d4046e0dae00003c07fb6800580ad4a8033202a4e4000c0754cc00180803f5900f19c80040560940014080052fbec0f4800a0803f8b000cd8802a08001df02f27480500826c930000dc80040801ca30212c48006037e600098845a500016d27af4006c367cec007e0ae270000e1b83a4003408027e3004ddc8032604778004c731c70003c08007cf003e58803008015c1010848804a080195b00695c806a08129b5000390801a080018504d084805808030e50009cc8012,
  0x8013d9098ebc804208001b7053a60802a08b81ad0000b480a8087992b000174810a4f0c8802440832c05000060800e0c75b79000004800c08003a98ffc8c805e190890001a07a74c00180806f1f00410c801c3f7aac005c0b05c40004635fac00fe27f478022208012470c0c9481ce0737f801560800313029d1c802848a4640008389c44003a03c4c8006603d2fc002c9b72d401080803d430160fc803c0800fb50011d4805204cd88001401ce80001c08028bb013b488018080024b0627a8801a06130400400801c8b00e4e4801a0292100010080410b00135080f62fc04c008c080038f004c0480220861d290000488026088d20f00002c80be0830f8b0006008074084ee0f000038805e08030c702e3a48030080065b3f5c6480c21c10680010929f28082e190c14000e135f20000a054b1c000e190bd000600970700070,
  0x8000a708000ad039d3900c60800bc3034d7c8026081392d000d7080284a22c0001e02e644000e080035902ecb88040080611b001908800e12cf7c001e0317f0000c080039703a328803c436a800030040de0006c08007c901dc18827008124090001288012b337dc02da403b30003208006835647fc807e17017000ba0834b8300040c81aa1d003800ea0800cf169799c803608010851052c880220824877000fe4807408988930000ec802e080296500372080429831540020081cbc7000e8c800a08000650629888012080011533edfc801208017a5000d80807808002a500d59080021a287c00847d81a4003408004d500450c803c1637340006080062b13a8088090034a28007808072d7000588801e0807edf001104832a08003df0b83c882b808002ab478308804e6be68c000e08106c9001d508006081948f0007ac8096074d580004080831b0083d080201664f0001208013df01e1248064,
  0x80055113050c80a8352f8c003c08000a7080025102c40d0008d8f5b4001e080022308010880f00800841059de8801e12e5cc005a0957c80084019e1000ee0d3e6c00f20800347007c1080d00800107011130806e58c3cc00600800de5002a8c83600800233080048b00dfb500340ba5f400140caf6c00a0bab88c00e0080051100f92c80220800c0705cb80802403bb98007808340e7000048801e0801c81002ba4806e080867d00ddf080e408a9627000088803c0af1300172081c6c00ba1914d8004804c42800260800745006e24805205f98800201e56d8009c080a85f0004a0819c0804fcf000ac8802a080686300045c8002080576d0003d0800610c0fc001e03fcc80046cd84bc002a080132d072c788150725a7800f2c790ac0022cca7a000629ff994006a08077ad0077b880d208021f101e1d483420226e00026080156506994c80d6,
  0x5c3924000c080294706850c801e084a5af000070802a493ba400300802d430b3e2482e6080058108f1f08006080142100ef4c803260c520023e01dcdc00680800bdd001f84853e087e88009e080553d002204800439e4cc000811f6fc002808024410026ac8012080023901ad30801a080058f256d84807c08005d504d064803808028bb06a76c801233ad90002e60b064000201b670008a100003b16b374803608003a13a9750807e1742fc000c083e60b0003d480120800527002f1880280801a8900157880180800e8f051318805610c54c002844ef2c000608029d50056d0814008077b90004f08132080b8bd004aec8048c5c0cc003c08010c1006de4801c08004554592dc81d404f9a4034a653fb0022008006d90319b0803025fa10002a3883ec00085ee0f400100800a970166a4801a6ba688001e111e8c0028bf448c00aeb6ccd000ea,
  0x1c02b400124cea80003802ab30003008002930f83f0808a06c30403cc08264a90004f4822eb3a4e8001c026cd000180800595012540802a01b5c40018080158f12cb1c80840a5d5c001e01c1880012082b67b00015c809c2f39ac0054036ce4020a08000ad0193208072084c42100026480240800a7b69ec04800c9c2ba400500f5c5c004202ac98001808009250024c88006080d8e9001bf4803c08113390004fc80b44d9584011808001330f261c803e0802e0d02cbf080167b678c000208020ed094300808208023950068f4806e08055510013a082920802267125904821e68d7c0029208652f300005481a4080038f12ec1c8012080050b276870801e0840a3b00003c80080801a6b0180ac803620fcf8003c061a0000580800035578910803c042978000e084cebb0000348064080240b02ba7c809008005110043148056046588001e31e9740024,
  0x808939002ed881261e4aa400a0098b9b300000c802a0800dff02869880ea084b4df0000fc841a080013d3a488083920807439000ebc800608000b5699710800a080b141001adc807e34be4000360886ec00560cd018002e081357d00300c8030080007f080041b03dc75000e080d4930021d080129fdae400222feed8005a0805a2f0006fc800e080dda1001c58802a08003b301507c80f41bfce4000608001b7008610802605dc74002a080c1330070d0801ec19abc0030080cf9d000a4c80ac0801fbb09467481ac0ca7dc300000480364d3a880052082c3db00024c83e4080280d095574813e08005b303c570810e080061708a75c8282080001d12fed0800c023ec8001408010f31926108028080599f0093608060080753b010e608038080074b05653080121f082c0030475bbc0046080006508000a705dde1002604acfc0052068d30005c0800935001da880a826cbb80054081bf29000100801e08055790183f48010,
  0x80792b000294803c080017f1038e4804a0805b3d000638800441f49000e6087b46900013c8018b87d44004c38126400140887a2500010c8016036fd80002082ddc3000b248012080240b001d60816201d08400043c0dbc003208067c1009ef0804c449a48001808000e308001f7015c79001a78fa940024080040f0547cc80522a14b8002a57f5ac00360800ad9063be8800c080085101ec308002243c5c010e0318b0027c080ca9d000128821671f03c03ae080121f011510803609e3bc00160800f07004128802c087475900002080281312b000ae01c80c00360201d800060a0e73300000c8006080f48b000390804e043704008a080002f447b40802a0869e1100006c800808000e50800805013f250036081e4c1000350802208012b5056574801e08042850038d08038080033b18e3008022081183d000144801e0801e2b005880806008009f5008940800e0801343005cd4800608008bd0037e88018,
  0x5060a400c00a3d24007e6a8050006008211c10002f0803a102d14005608012b304f0d0818a08600b900026484a421b40c001e2b9b48002602bd44000c080006708000bf027de500543ad0ec001802db0c00180e2eac000a038fe8005a08017b32581148006d9f12800380801d7500297880047fb12000d408c1d650000288078087ac2d0000288046080572300bf0481a60802861000f7080120805f2700d00c80a8023cfc00480ee6c400760801741000c00806601c32c00aa088633b0000a08052813c840020080a4d500037c803003ccd4004808001c1080022d0086fd01c008071fb00465c807409fb9c000409c51c001a4d7fb800c0082c5a5000118800402b320003838cb1000fa08000ef01889480200e1c7c00160820cdb00015080500b7770001008008ad227130854e08002f500a87c819008002230800257057ded0222086acf90000908006,
  0x8008db00236c802e080002908000a3a8bd0100363439440014080c50900052c801601c740000e0800443006a0c80de0800e6b02dd48809408001d300e7c0807a25ccf400540a847c009cc9f2fc0028086d8130001a4803c08c520300003c805a0802881002c1080320248740144b9941400180804ffd00065c806a080ef95000300809c080205f003228814a080004f08004070da6c5005435e23c000608002f5232080805c080501b00cec8821a1c55ac06420803ec90323108008080010108001b71c3901002a0804c5702855c800c0814bf300020c8022080096b679a708024122f88002608593f500005c802a346478003c08002d708003b301a651001c925698001408001a3b92bd0800a087da40008080dfc3000ab4806609720b100002080060800a85075e5c802a79cac000fa08000e90ebbcc804407b9740010538104000e6fc4480010080019101d0e88012080d34300806480c803233c010c0cd88400c8,
  0x80016f08003a9033971004c0808fe1009c48802c437fe0002408010930010d880304ff388000c0802a65076960805e0a55ac001e05e728000c0800029080004340c771006208012c104a99c8010080010f01736480ce08059990048d080300805e4901277083b20801639005c7c80067d6b80006c09dde8001a0800e2f01fd448006080e423003bd880b40800071200800808e0af83c05006580e400161e97f8002409a8300008086e803000020804208046cf001654800411931c000c0814f53001464811a5bdc5800080800a6f0efdf880120e4f7c000a0800ed101ddc080920800c0b0499ac80420801b5904b5788120ab2a2800ae67040c004e5b216000460bef8c0030bcff4c000c0738fc000c08001c139801c807e080021d03a5a8801e080010d0e56bc80ce0af7f000dc11ca1804a00ab44800c40a9e30016893546000420800241018bdc8020,
  0x80024b080029500b085007e0801fd303fa288018080076d01b338808219586402000ac5bc02700c4a140010282d1400180801ce1000a5c809c08045bb03de3c805a08c3e8000e1251f4009608025130007008168940310002e168d5c00ae080521b000378806e0801b6b00368c80221833d8000e080759700133c801608030d7001fb080180802089027de08060078a20005a0474fc00b4082802b00009c807e08009a90084a8800c080ae610003f08080cb525000f0080092b3b79508064080048b08c028800c08000b5031110805602efe400de0a5cf8000c904b5000c0098fddb000010801204b344006408012310a9bfc8078080096b051c6c83500952483000014809a313c8000060766740048082153500024c817c0b4cac001c90e6c400083c155c0082777d20000202272c00900cfca4009008104bf0002cc818a4820b801dc,
  0x49f5c00080806fbf00ecfc800c23e18c007804c2d400d008016cf004eb48146179a9805d00801d230f8948802a1692a4002e0803a15016c388014080003b100006510d0b1002a08089b90024ec802808032f9004fa4801a05eb38002a08001af06069480820803ea1021de080440800bf5089b18806a08076b7000354801e0387a8013208001e7009b64801e0806157000348801408014a114ce408058080e61b000570802402a168001e0800d85021b7c806c3865ec002a0c1560007e08c4c0d00003c801e641388002c08018b303e1508040085f5f700015080562ef5d4020e94810800e00808c7b008c488208080bf87000a0880383c14c800d00ef9580090347778009c0802f5100d1d080d240c704000e01fb70001e0e31f400420b1290004c080021d08d468804a1527a400f408005a709c83481d613d330003c0800b8900aad880340865011000090800e,
  0x82227300100c800408951400143004cc000c8b0ed4005808050d5000804801a036950006408860e1000048800e08220e50008e480b44a547402aa080fd0f000a508108315f0000560806bdb01d36c801609a9de5000018803809f2f8004008002bd00607880d2080010d080013703c1150084080283100fd8c81325d4788005c082f6bf0000b080065796740052c993c0000e2809840012072e800024080115f307c88802a0800283080064100724d00b80801c99005de48212080046300619081cc303e5800080426c8000608001a3038d648066086330000c080019902ccd8808e09804c0062c8d75800520271bc0036a8133801ec080101f12f1b080500803925002f30804e0ee34c000c0432ec002808039b303af5c800e08000d32bde3080222281a400ea08001f701f84880440801c2b0d5f7080120f20fc000a04a9b800540815ad50003f08012,
  0x5c0500001008003b31b2ee0803006a980000c080018d0459d8801808038e104f1e8804212ba6c0012080166f01a0108038050fe00124081886b00070882000803be30004e88210089828021608010a301b51480400907bc00721555f80030080010701f3388018dac6e8001e080139302dd1480864332b00016080146f070ecc800808217df000674800a0803bff01f500803c8faa38008c08018fd06dbb0800a0a127f500000c80380c114c9000004803a20c0b8012028c2d800da08001b713df5c800c346f34001e080008b284a10800a080031d00990c80900804c1500897c81160800cb300595080ac0800d2101960880081593f80010080c51d000ee881ce080952700f8ac81100d6ef4007e06f730004c080040900aea88006092a13500003c80200803b390008ec806c08000c504685c807c0800293080035f008acd01140800d4f3750b483180804c5500642c8032080041b0c45a08024080fa97000908807e,
  0x800313321c78802008000d3080041b01aba900220803f0b000a5c803c069774002c0801e07011cfc8108052a9c00940801cc9069f3c8030025884001e081e7930000c0805a081d503000abc800c0f9bdc00321913b000720808fef001024809a06340801320800e5700815482fc0bd0049000004807e08000591f2fa080060ab07c0040080085f026d6c801808006838b542c80481b392400480800119260a9c815e08018e5000b088042084364f000284805208005cb006ae080d42f76e8006c518ba0012c0801d0900174881b6080b8c10013b480cc08004b1005f0c802e08023f3001d588006081a6b900084c80540800f9545f77480021d399000ac05a3d8008c08001e701870081d2080f5b7002e8c80240846bcd0000fc800e021f280004b51d30004808002f500e2208060080006711a12080360801d230124d4800e01d0780036058574008402dc8c015c0788cc006a0808e79000648808c,
  0x80050b75a0f88062080b21f00082480060a0630f00000880120e87a4002a296a5000721bfc34001807334c002a074be801680703a8009a0805fe7002574807406228400e40860b4700022c8028092b5c00600d93d400f208001f762d400801e080014b01642c801241d5e0001008061b50004808014c5cf68005e0befd401fe0620a000140bb6a8000408023d5009090802608073c100ff14800c031edc00940811a91000bf480180800d8b354bc48006034c38005c2572100010080dc930006f0804ab7a6dc0172067d8804b80343280004704ca0001830000035f56f08020080170f01fe508028080059532dde0806807cbd0002e08000c103d02c8002080058f7da47080d002ffd000022f63b40048083fa8b0001e4807806075401d255c4b800a409858c90000208024078938000a082bf6d000a14804e,
  0x3d660002a080f88d0030348028043d64010e080017b0b54a08020080039700c0a080100802bf90045c080668c34e4001e0800fb300142880ae08011390a3f1481322e63c8036e08017d51889fc816208035990092f8806c334f00005408ead8003a2cdd5c000608005fb004fc8803e4068ac003c083a1d500049c807c08039dd048744804a08007bb0022e880280681a80018042ac80044080b7550004108030027c500048be0be0007608000530b5bb481040837493000694806a08043e100f8288038082f8570000c8803a0d3ddc001a038c800022080205f0119ac8002080127d00dd68827a93d224007401ab1c001c080025f05853c801e02fb08007801af580114082466b000090803602445c000c09decc000e08003df00bff080601684100370019f5000fc08018f50095b880140800e571046f080840800b65002158801e04d884006a,
  0x5adbf4006c18bad40238058c8c003608062ad024468800e1176c4013c02760c00ba08000c70537f08020420ad0020a0800bcf1f277c80940803037003f24818806409c0022080032b112e60802c322628001299a304001c0979bc003c08031c30306fc80180801727288054801e02d4c800260802c2300166c8046054e70009808019ab0031c080100c4b60004a08000fb021bcc807e26eb50006a16260c013a30d5f804500802e2d00506880a8080014b00d6d8801c080095f1f812080184188300012080008b03b13c803236cbf8000418b8e00012080504500c7148014080010f1b43848100028d4c00a40607c40082080be5b0021788134080fa6d000460802202364c006005715c0036214bf0004a07236400040802d49001ca4802676d798001802a8a80058127548006c08002411af31080f8,
  0x8499e800100800959001b7880741d5b80009008019930010a0809008f379f000040800c0c77d8001c0806703010a10801ea0716c00024d35900036116b3c0040c9c984003208000fb0142a080120800119080017f04612d002201b798006e5aefb400226d9f6800e0bb797800f6080184901586c8054080098f216e44800615d168000c08025f70006e080780801acf00aff080161bef94003c08039ef055b84806c080008b08000b5680b15001208385b1000090812e0802fab00ab7c858007ee7c007e1423080054080349d00ff9080381e536000a608000c50157d48066080f0bb000c78801a0804c61001f24802202dab0001e0386dc00986f1e8c004cd078d400267f7a80000c080478702bc28803402b50000500800b03016060801e13a594001e025d48006c08031c7000550800a08a182500003c812e08014590842e080a008005a706c360807a,
  0x800a8500348c805626b600007808013432aa0d080786324a0019008002abb199008836081eb2f00064480280832d9500024c801a0805c0900a3d0800608144770039f48010080061f003e1c803008002777f176c801a031e10005a0804c670002fc8028050004002c215ac4001e90cc58000c073960004020c5200032028894003605e030002e080668b014c34800805f7dc00100804a4502724c80020800059099340802a0d4804007802d754002a020188001c08007cd0032d080120840bf700003c802a9bea2800480856f8001402f0c0002411e4780072084e277000164804c0dabec03a20845c35000078806e52be44004808002a1217cdc80700800577002bec805008008a500a34c80460803121000fc080060800853010af4857c15df5c000608070c301d790809eb7eec4000a08000b3080029303d62100020800bb7004cf4801608067310002708014,
  0x4ad87c000c0292d401881e470c009601c0880442d9329c0074254404006610f4f0000a08003290ff3848018080903100027c8032080075713e478804608193ff00009c80441b366400a80800f310010548070092c62300000c802a080016708001cf00f151002c08019810dadc88010110f280060048be8000c03d440003808005f30800859002771002808009253c018080060d72ec0024198354005a10bcd8001808010a30d30c880540800067050a60810a229574009c8a0bec02ee08003f503f728848c045d60003a187164003c0803d1f0045fc803c080bc6f00048c801207c128001e0803ad50029f4803c57501c0044051f4400220685080042029afc00067d02c800080801f0d000748801608002efc85ecc8042080007108000830c2bc9001e092dcf300003c80080807907019274803c0abcc4002480800c000ad2bc58001e,
  0x42c1800060a5d2c0056080007f064c3080180365e00096083d4bf0000a4803614819800700817383001ba8803005aa0800200800137120ae8800496bac0005657cb14012c08008e10040c481eac554b8005c0cde70003c085c88001c08001615af7808012049074003e080177b071f20805a080009d06780480040800dbd06045c808073feac004c05682c0038088628700002c8010084a1890003848044537afc054a080de3b00306080060810d8900093c80683588d400a6034848006e507e240084711e8401385a9f1c019c0387cc00380800dcd082f3c801880060c00120806ef3000838803c08042050020508016080013700e364801e8f9fe800603341b8002a0755dc002608009ef009b7880340240c0004208011c3003aa480aa33f1d8000a31ce9c002a523c80000c0f7a880006,
  0xd4e34001e08045c7004ee08078030eb00010080094f8a88b080a411f9a80166080358d00a5fc8116080011934643081120802195008c04804e02055001f408001d302826882c80800e5900352880804fb03800100801f0f0c2b68808408000472436f080300d81b00024080149f03f798804a080d1710045ac80d20804a81002fb0801e3963c400180aa2b4003c1dd154006001cc94003c08013ed00cc5c80b40803d73018eb4801604326000143378b80016342fe401020804f870018d8801e080472f01622480320800a7f0198e880520800071625d34802a04f6b0002c09ac88005a6be084005e398ad800e4041fa001da0804285009abc800e44a95000182da4e00024080013335a66880900e723801ba0b1e4c036c08001cf18b334800e083b3cf0000d08078081f4bd0003a080240800011210c2880c00818af90005388042080db8f0035bc8046,
  0x8005b302239480a817b294004808e1ccd000014805216a2c8032a048b4c00f06087e40260080238f01fdec8078080325d00a8d480840823ced00011c8016082da0000808050c9001e70801e080032b00d724801205dc50005a89a5bc002a0276880012100005304c1e4802a080010704b7f08058080003d071700800e01af9c00109ce85c002611cb180028024f48002a08000e99967a4803e097e08006a0807e29017274820c22975c00ba0807211003898816c08000e30d36e0811008000c101d800833a0800a973faf5c811a250848003216f574008e0811f05000b28803001a1180008035cc80028049db8004e068dcc00320bedf80054080080f006890805808002b3062ac08002088bab700010c8024080112701bd7c8022081f111000210809202b2a400060b7100006402bde8003257c61c000a0802329015e408032,
  0xb5af4001403faac0036086d10006c083597d0000f880b424a3d000ee20b5fc00500800a31066cc4858e0801421011de8801c4c2fc00036080092b029604804e08034630031c8800616422c00681a93b40048080063d06d73c820e08002dd0183308018074880001808000bf1adff0801808000ef0172e08024080ea430004f880422002a4004a08000fb8bc340802a080aced006e8c80340800fa1018edc80740803b450006948018044504002a1ac7080040080012500fdf880b60801843001acc826405140c02ec019adc002008008830a67bc801c20ced4006208011ab188f90805a08005110a7f9c824a08012fd09e0b880420800d69008f3480260800097080015b23625900280805d65024ca8807a03e6840018039a7c0022080003509cf0080aa08045ad0170ec807e0544d0001c083c88003c08001af038a00801e4bf0fc000608100a30001c880200800821014438801e,
  0x1373d000860fa88c0046080218500a458803c080201b177840808a08042b50263f4803c08004ff009eac819810000f10255b4806806207400280a15ec003c0327840012081df80002025c6400340630cc009608001391d973080d288e06c0012a7ff2800202b30a800540800ed500250080360688cc0010039d74001a08005ad04fdc080240806d39000668804e0800eef0259c48036a2f5f000fa049ddc00c0080066569f36c8044080a59d000224809609b92f50000088412235fa400ec999ddc0342025c2800760802d3b016cd480120805e490065b88018080b6e1000fd8803c080029508007cf0091b1001a24e08c00520800347018618801201ac340050043c9c00120948100018087a785000020801608185cb0002648062080089f007f70800c0800a672250f8803a094844d00000c808a68079000180548a000248cbe78005a,
  0x80303b00079c800608048e5001790802202154c0002080607900b518801608009a310c8fc80a8081297f000d5c800808008bf01bd0c802a0806e170077388004080007f048ea0806808350770002b080400800a670016b080060b19fc0066080011b02c17880480800dc7002b68803c132ff0000c0800fd9113d78806008071c30008e880cc080021d081a8080380801cc90023f084540802cdb0013988006a411bc007803f474000608002ef1031a0801e105054004a408fb0004c0804705030408806201c52c001001e2dc001e080002b0b0ad8800e0801393004c1c804c039bc400bc080048b005dc480d0300d2c004e481a100078080cb09005580803e080d4630008d48018080aefd000ca4805e522a68004a03133c00282486f400da080002f0800059765e8101ec098d6800600800481050458809c02ced0017a38713402be40ea400042080051bd25cbc803a0d1238003c,
  0x80003d08001f70f2c35025a0800cfb014f78807c5bb780001a0805b79012b2480520817e5b00226880140800511018c80800655f3cc000402928c0014239ec40012225920007608017e1021c9c806e22ff5800d2080011504640c81a81dfff4006e084ba8001c08007c3061710804a08eb19b00005c821a1126380140070f7800ac081d5670003f08242080a207008644807010eabc00a808391c003008097b10013ec80a20800827274848801408078830009d080120a2ddc000a112d5800260817d97000184800c0804be90003ac802808013f902592c800c08067810027b4801406f4e400160797280014080c457000dd0804e35ecfc00ee080def1000348803c855fc0002608049190336d4811a01ff40019225739c03fc081387d000ecc825e08000fb00f998800a08007730072548042080dfd50008d080188a9de00020a90ba0008a0805eaf007fcc8078,
  0x9861d80096080092b0388ec80c8080b58d00655480700804937003d8c80141abfc400580a0f140044080474d00269c807e080baf10058d0807617130c006c08029e30013ec80c6064740000e086238300007c808e08001b1473aa8805008059f3010058809c5a3f7003b808399f50000c08008084e90003604519c013c080031d01c764802a0c04f8000608053f500057c806808000f101f174801e073a20005a0275fc017208015c51dd9d880c0080735700316881d008018850025d8802a08011ab0024a480b80800b9301157480cc0802e9d013c1480140818a87001654802a08000c145b69080649807d8004408000e502540080340800e090fd368808a08024790117cc81820800b471ca78080c67a4ac400b238000038084f0801e08012af017ebc801e08027af001338803203cbcc009a08010f1081480800e08008697a3eb4800c45093401ba33fe5800b6033c2c00fa08112910004088126,
  0x2b5b0007803568000480624d0000408099e50002b8802608dd17300001c80120804021002968800a08038d504d01c80b6080013701080880105356f8004a0885140498161824018608dea8000a73a31c0090042f6c00060800c110018a88006a36f5c001eb89080006e50cc2c010e080bfb90028d881a20785340008080021d02d62c805a081f499000280800c0802b99029e58810c0815a990000f080180801079020fa080180800e590209d0801e23dd8c002c0d5b2c006408028bb052fa480121099b0003209905c008ed7a990001e08016972660f4803801fa44001608000b308001670305e900020807a4b0001dc80100805f770033b4802a080011b22dee0802a97c0bc0066076680004e08bd20f000054815c15048c00a20802fed02f538811402c04001d0080394d0219a0809c08204290001788028dadfa8002c0800cf10014c0801c,
  0x808a190002dc800808030c700076c81da081358900366882a405a3c004fab294e4003c043da400be0ea618001e080334103b004804208015d703a818800202e15c00300800c7700148c80220800e9b020310803208056d500167c80181c894400040815b410005ac80300802ecd04679480180d1b4400081ec3c40010072f84002408013eb01056c807449fad40076080025f080045d010399025a0802abb002f44808a0802db50019108010082b93100063080600800a39014cd0802aa80234000c0818b99001d7c80f8023aac0282080398302851080040800119108ac880685469b8000a73c41c000c4041e400680802b3d0052f48036080ad5d005570801c08073850075a880aa1b1cb400900803ee101c114801001e99c013a1c10f0000a08061130213e4801876655400d24c7838003c08007f70203d080ba080157f00cda4833c08003350049ec8012080276b0ee9808008,
  0x8000ef05f76c801833a614001408052db0004348018080526100038c80a6080385300060080380803d910068b08058080094f0793e08036080030106873c80980f727c00040d7c3400de0810ca3005280801208051f5028b6c80200891d40082080356f000bb880020f96ac002e671568000e080141b0548d4804808052ff02b334806a0800823027c18802a8453040014369af4003408144c10002f4801408099410001fc80ea08000ad08f9d8806a080298f006b0485f6080017f0d2398827608013370012d480220800527003df8803c080281b00bd9080420807db700288c805401dab4000805cc0c00c0080305900b41c802e03d42800320804f75001414800a0b2020000e09208e700001c803c1d9b8400100765fc000e080015b01e970800a082739d000d44804e08008dd04dfa08002080e25b00041c807669747000320dfb0400100803749022adc80020355e8001608007db0022a48078,
  0x686aec00d0083497900036c802008002ab0207048058790e5400060801949006b40808c08002c50c2ae88084a5a96001b008002d77b9c408046080800f0018cc851208009ad35dd10801c19e348000608007e141fb448018021a7401467a58100018081762700206080340800abd0134e880120d0ca4009008010a300144c804e080048bacea688008020e280018081710d000dd880102ef938000c8138a0000c08043f1000f1880600ff5b8001a050d2c005408b5e1100007481d208008710048d8801e080316d0010d48078084776700009c80126ef1d8003808015490010d8802a7ff1fc000a0802a55001fe0801408008e103ae58800a080010708001b71819ed0036b31f4800720d1c1c000c08072f500dee48018080202903bf94808a08034ff002ef880020a839401860b481800a8080735b00644885f80800ac10025f88062081c7cf000d6c809a195090000c9724980042,
  0x802345077290800a080201102a6fc802608006d36bfa70802e08036310043a481a4080049d00cb048338208e34002a06d448002a0d264c004208008a558d93080220800e21005f4c8026080071f05e420801801d4b000280801183005220801808003cb4e12f0800c0821e89000168801e8a492c004a0800c777f50c8807e0800071218fcc801e3c1bd000f0033d10005408008ad180b68803c2560d0001818eba0005a085970700030480289caa4c00840801ea1000f3c802a080493d03ba00804e82116c00680899ea100004c80e21102b000680800d2d030a00804ebb08ac005a080109d02c63081780802975000e40829002966002f2080013308002590528e5002414ef5c009208015bb00235080e845cd800020061dc0006a0842ded00003c80180803805033bdc80900800eb9544374802a0824d61000078806e080504701a98c8078023924003a7ef9d8000201b7240054,
  0x80006508006cd039595000e096f88005e087f63f00006c808c0800fbb00b59c82a4080a355004ecc801208003c700757880481356a80008080ea190001a88012080d46900094c800a080083f024540801e684e9400804a48b40022080474d00f9c0806c0800e7d5ed6e88020154108003c6f5c5000460801efd004674802408003b30078cc801880856c00560800ae5250f0081120800097080020b018d7503900834a8700084c8146080010f01e190801c0da238001a0a2e84012615f1b8000a1e0864000e06e1c80012080055d004574801837eddc0010080008b080045501a96500f21b25f000280801cb500d9e0829408009ad001b18805c0801499003440803c08967c70000388004080222b024b40801a08044bf000fec801e08285c5000c10801008068ef005730802601b1dc000a8238f000140803daf001588804c1ab0b0007e068b8c00120800a63015e7081ec08013d9070a588090ae78a80074,
  0x79954004c08037010099fc81880802f4002a080044f9932c880300abed8003c06c170009c51d058019608002c502756481508a602401700801bbf004c0c810e68b31003480db40000187afd700028084cf2d000180802a1e564c0024080059503591c800c45042c001ed77c9000205cd01000640242580126080174101779c800c08002330a8a5c802a259fb00032053c24001c086c75d00003c807a4b50c0003c0b8228005a0803f0b0041d480780432a400120804b0d00af008066023464004242d390004808050710217a0807061c4400060a4838000480ac71000c8cf90e000160e1cfc01a008004eb03514484f00808bbb008634802601db780018301d18003008486710000b88016556ac40008080123703df0c803a0890d39000078800e08074b100296c8100214b84003c,
  0x8032ad000df48082223590004a217abc003a089bf2f000078805008013ed0377a88004080010f1a40c080183ddeb000200809841004010805208088d3000d74805608000250b480080420812ea7002dc480826fceb800180800b5100b358801a4a8804000446794c00181b4fec002a9d22e8000e413b54004c080100300f7ec8168080554f000b64809e080980900ed6880120813f0700010480700806f9b005484801a0c71b0011a07c93400fa080055d5993b8841c4d91700006080af4300974c805a08024f700101080162cc16c0008080ef6b0003c4813887d19c01d8081212500072c80ba0800fef001020804a080364d002974801c02a24c002a08005ab806b8080840800623687e58803c080002947280080080800b9b00331080480968499000020802e080078d04e2dc802a54549000020be33c0004098004006e080024b2f610880060bc32a70000048112080025905c3e8801a,
  0x8002b302fc34809c2e91ac00aa478d9000243a6d68000407e5a00032081c39d0000d48018080091d03395c80ba6a1bd800242e795000760801a6b00ad1c80200800bdd08dc1c8046094d88005609b861700001481ba0e0238000801b41800cc080008b69af3085e63df164007809528ab00000c800e31ef380016080b70d00201c80363ee560002408001eb080038b01e079001e08184fd001e3c806e9ab140006c0804fdb002e288022080149f00258c80080801da5146b94800a0804a4500e10080080944d6d0000108072080199300a52c805a74a008001e0801475000b4480460816c0f00093081b00807051004ef0806e057d040022080718700045080360f0d2c0020be882400060800089080017b02a009005a0518ec000c080191b0044cc806410aae4017026b75400c009956c047e0802a2f00178880560805fbd000ca480b47a7d6400a00ee4f40050,
  0xd9292400181885d400541efc3c003e889d60004c080025757ae18802a030d74000208189dd0000d08058080ca9d004800809808064850041308054338eb8004808006853554a8800408002811d0430808a08117d10014f480b080a2cc009a0be69800aa34f1a400a0080244d0048cc804208efc2d000030800c0802f4d00bb08804405e21000ac058f9802a208d364052c080004308000ad05ff95003808490bd00005c801236cea800e4080d5df005d2080522dfb6400500801f4b0939bc800a08021d70006a8800808027b3001ec8801e080384b00067c805acd9e9800ca08001cd0277448014080040900703480160801609028c2080180800f250a5750800620ca0c0036080010f08004a301be59000c080013708002dd010fe10018069db0032a0807b3b000f0c825e08000e508001750b6ee1002008002cf03586080ee8eacc4018008058c100423c803c09936c001208122ad001038808008031430204688016,
  0x81b1810002508192774b9c0406080011b04c2c0818e080f977000404815a0800e4b148f5080241710d8003e080066502a3ec802408010a5017e4c800a8a62d000540e6298003208a8b350000bc801e09b5b80010293a78002003e738001808079d500df58804c0808d23000960800c01e9a8002a080143300ac2c806c0811ed900231c802a163a580150080a64b008688803c080cd57004fb081a6203b84022608029e9000e2881ac080010f010cc0800a08044ad0004ec802c082292d00016480469bd88800560804f190023148034080195b0fec4c800608006d312a6f8806608005db0150cc80020adea7f0000088006080927d00bdd480061c0640001e08005a700f734818c080905300193c830a05acd801e2080050303abec80d01df34c000e08111b3000428807e69bc740006075970003c1795e8000404daf00074080a7ed008f78801c0805e2b00da10808a79890c0054,
  0x80007f01bd80809c08017410516a8802a08002651354748020bdb83c0024080024b00691483960800e9510b640802e07172400120800655017f408014080101f004b88802e08072d9000534804208005b3010758800608060230225248012080033b14b548801a16fa14002808088fd01290c80060808c390017e8802a0c31140048076ddc003608000e308000e9052db9001819f5d8000608012373a2d7480420972a80074080013d080017b05b9010018aea0700078089b4a70000208042025f6c05fe080008308001d301e0610030056700001a080b5a300136c80060807d750077c0805a0be45c00400802627077bbc81fa01d4f8002208000a3120a44801e0809b6f0093d880180861b730000d8801a080006d080009740eba5001eda50d8008e0805243015edc80180809b2f00c72c8036394ec0000e0249a4003c01ef4c003c08002ef0869cc80b20d7eb0006c0800c89458838803e44569c00220815d730013f880a4,
  0x8007bb8968a4808008520e500002c808e0800065080026b102d6900bc08005c903e6f080a00800c830021f0807207f44c01340803b3902920c804e08007db3f1f5880fab446bc0218ba4ae4008a08003fd00743080586de48000800803835002180801608036d1005dfc804808003f13a419c80e408031c3008afc80500804639034abc803a1086480032080016723e9c480400801d3915d944803e08014a101a558801e0365e4003a08002e310af8880200a7da9300000884c02e123802000929f80016080bd9d00642c805a0800e6b04db3880e608001bb456e0c803a0800c1100cc488026033a5400700ad8ec00660800853128d00805020bf60009c0800e711239c8801c0f9c3000020808a41001e64801e08a3dd5000050800a0802e030006cc800c08008ef0154ec80481927d4002608022210053a880601044e8007e08069b500113c80427802f8004010000e50a9ae880309bb908005a025af4002a,
  0x81082f00027c801e081e239000fc080380805197001ab0808808005bf0a62c0803eba60a400160803e29000eb880e6050bc400367b1ca0007008006cd01a40080540763f8001e0807e2f0004bc808a080fcb50022c880b6080002b08000e30aa045018a0592f801c408004a9003200822e082beeb00018483b201974000060ca56c000e08075a7005ab88024080753b0028f0800c0a97c8001e080145900ca24801608013490043b0802608003e50149d4800a01aeb000064516bc00180807079003e0480b408000490514ec801a0804f8102c0f880e202d6e40030080ff490001ec801e01996800f60800ffd06c57c803808015b502e4cc856e0490800006652b24002a2c3fa0007a2793ac006a08000c701add8804a442bd40022080006508002a104ae8101d052a5a0003a0830c610001a480680e014c00a608395390000f0804408079af001d9880040d29c00044080169700c058800a,
  0x80022d222cbc83a208016d30097f0803a08664c00260232d0000a08001e708002bd00fbf500726feb38003006217800120d7c1c0030080a6cf00015c802a08004ff0a2a8080080813c910009d080340800fef06bd78810408000f1080024b0f7301030408106450001c8801a8658a4000a080a44d0007b0803e080d867000884800c0800955005e64800a6e6448002a0ab51c00120e8650000c972f18001e08014bd001ddc801250f418001a0828fcf00050c806a44d690004a0e10f4000a080238f00172880780227580036083f3a700017480021f0bb8003608061c700ef0c8010082e6e5000204800e0800eef06a8a080220c0b7c002a080035bcea5e8803c38b2f00036080958f003c6c801e0800f470189188042080fee90038ac8054526ddc002a08001070541c8846a08003df03979c8052021450008c08beb8017a01ef8c00300800d4f1ad424805a0803ec3000c50800a,
  0x8000ad08001bb025691001c8a9be80086080045d0f5984801804259c00a008002ab07922483c211b8b800a009742800440801741093b90800a08004c10800773002f7d00240803af301e5c4805a0fb34000120800eef00144c8038080b23f001e0480040824cc100048c803e0344f80012080223103f344802a08008e90693b0800a08006cd036d5c803208072b3001858802e06fc8400860800e3507a8d0800608da8af000014802a08000c50800239023b3100160805f3500ecdc800e08b83803ba071b9401fc08012b90021fc8096080095f057030800e0247e4004617bc9800ba080006108000c119f26d00540800dd3001a348074080085f8b072c817208000ef00f00080500801b9d04c360804007a160001ec668f4002c0800c0b00220480100803ec501da3c808a08055f3003bb88006080a31f000cfc80141d9f4400040fd194006226d428006c2297c0004c0801a6b000fd880860290fc01621f59580192,
  0x32fc74003c080612d007f7c800608011a7036440809c0863fad0000288030067508002408010bb0094a080280800a3d01c050800802ea80004221a6fc000608607690000d0804004ec90000c0801e1300d9088026080201d00104c803403546c004a021010005eaa94b4007420647c00c608006a10028608066080189d01c67c8006068b7800a008016e50059888014080011509ae20801e0809cbb0008848084080043f42c454809c080037300ce74802401e38c01c2b61fc800d20fa15c003a080002b08000358520c1016e6b964c022a10000a7038a1080b208b45990000b4802693dde0006001eda0011808214970001b0800608432df000294802a065f10001208005116cc99c801808ffffb00002480426e1b58006e054664004608050fb000a508014200cd800120802da100c30480840805dc1004a7481e42e54bc02b808000c708001f30148d500263e88f80054,
  0x801b47079d6480120802665021ca8801a0828ed9000544802408118a900109c861c6c72b4002a0805c0f00087080080801aab1fa92080100804b31011e80801aaa0f1400181b1f24001208d1689000038801c33c840000c09b0d010000188006080092f051a14801e6da22000240802a5f08a828809e08007ed107d4480f0a559d4018618f170000601dfa400160801a8714c14880bc08011c51b614082948e08b8000c08004a3078a0080047cf8d8003c080059f013680802c0803383002348807c08edd6d0000308062080103d1f007c803a0800dff0510d88032082a7490009f480343af94400a801d73c00480801183013074807807f1ac02ee499f80000c08004ff006a9880d4080023313fb4080b80800cb3020610807e08004fd0036fc8050646b8c0030080298700070c8030c0c43400e801ed4404083ee76400260374180016223af40026063b900006,
  0x802ddf003be88044084338b000130802408007cd0033c8801008019b10017888090ac381801ee080eedf0001c4831c080009d080024b01769501bc080035902df54801a080183b2933988016aa8e6c00441b19240018043114006c0817429002314804e080476f0054d0802a0806b1100526c8184083abef0002f48006080f06b0004f8805008013430558f88040534df80138080621d005208808a1631dc004a08011ef0029b0805208005b302109c800e63d1f000600800259099fd08118039d20022a08008dd0f06dc8006080096b12cd40804c0803e810047b8802c080606b002f50804687bf9400da080041927f53081b45d7e78003c08c65d7000090807a42bb840112032808018208a655f0000dc800a0800329076200800e0897fe100001c80a60a0c0800c808001d30f8048806c08000c1028930804619dd0c002ac30870000209d1a0900001c8070080198106e454831a0805d470005d880040800047080060d07e3f1002a,
  0x399498000c0557d0005a01fa040018086047f000144809008001bb0c48cc802a0b542800080802fb3000608803c080429d0004d0801e0809cd7009604806008022250016348042086fdd50001908094080276b0320b88032469bbc003c060e6c001608008ad04e4808012081097500453c806007836c006008009ef02b05c80480818f6b000b1c80d4044d1401ae3ac128001246644c000c6ec4fc00600283d40020080199700f0f481ce038f5001da48d5f4015408053150164dc80200801bef03749c8012083a079000250800a0805c1d017964802a03acc8019a01cafc02525d2770001008102230000f08072084f8e500006c8036080017b0800641014401001807c9b000142d17d8001608000c1072c84800e051fa0002e0b85e4010208001f3b811008066080665b0008dc808a0734a00008080065b00a190806c0800ddb06b0488004041a90000c,
  0x2668000c4024a980006084cd890000b4802a08001fd01b7f8802a081462900042c803c08102fd003e048036080041b19e120802a933b7c005a1a57e8000e023f9c000a08f6e8001e0802185064cec801e08003a9751dd0804408002410227388012092b94001c0565d4003e487d300036080303b00626c801c032bbc01680bc634009e084c5050000a080d60800af105b1dc83e408008e921599481ee0803b001189287a000d81a3790000808001f30376a08060080042d2fe2e0802208985c002403d0ec0018080034700bb5c801409c014000c0b5784001c0a45bc00b408419b1000234800e08001b106675880666b84b4003c0800f9500358c8012080154108d88080e208031270074dc801a22a228001c080009504a910803e082be1900038c8024080044f08007b50047a50186082734700028081b0080d0690008e0829408018c70ea7a8810ed84a0c015a,
  0x806b3900e55c803ca135d4003019b5f400020801ebb0060a08006080a1ab003a3c800c994c2400164541d0003c085d58034808005cb0028088282a07b74006e12cf9800405d154801800800e2100f9788008071048001e02b6c4005a08001fd024dd8804e8e8704000608002b3012bc080300803121001ca0803008044bf005000804808028d9073990801ea0cf54002a023b6000a65b93d4000e274418001208103bb0004548042438ad00046080f6370010d4800c45afec00080800e9b10b46c802408265990000bc803a080083f128ca0801408001cd08007130084b9007890e5a8008a08002410064648022080049d0048f0801a080042d01cf848036081267f000d9080760800b9903aa4c809208dd3890000408174180000b6e8b38800a08001b1014604800803ce3c002478461c015a080079f00d548837417f0b0021c0806e770004b88090080015b937738803c,
  0x800fa73f2c08806c36e6c000be020e440092019b2000402386e0001e08392e30005c4805608013f300a678800a19d4fc0218028fb4001843717c00180800a61020d2c802430b9e400122c27c800be0800cfb3082448008a1aa04005a080032b0891e880a2080e1cb000d7c802808024df0163a4808a080052f9d7c4080121447d4000e08006bb2b6700804c0800ae7557778803c080011b22d790810a046afc001e0a1de000fa08013df001134845e08001f300b4b080480801591000e208094082422d000eb8805c08891010000808022082ca8f000114803e080008902d8c0802a01d264012a3c9df80108084f48002c270f50005406fc080028081273900109880140800a85003650807008e9500030086713b0000908026080017f00b02c808e0f40080006080493d029604804a087a8bb0000f88024080d6550008008064080003d050358818ccf91200012,
  0x4350ec00cc053cfc00220805d0b001de8801a0801345122f2480fc080c15b00035c8018080158f00169c807808003a10618ac801c080b40d000e1c8012593d00000e01d14c001e0800449c8dc3882800800101080042d035269002c08000df0800125044211001e08052bb014894804203af90009007d2f00018080031d00574080ac894dc8006c083850015208021c1013fc48442080d891004308806208078fb00a7148028080021d312d2c800e080052f60c5a880760878c9700003c800c09f0e400f80818d150003d480702145cc01404cb1dc00784931d4006c080074b00fa648018081ab9d00183480401705ec003c3e6b8c003e1e9218000a08001cf01386c803208008bd01108080b206ede400c0025ecc00680c6efc006a08008150970688008bf7de801f60805551004ca4828e080057770e2a0809c08001f7052e1880500801d9f01f658801e0889dc003c083617f0003ac801e,
  0x4da74400f008008e900414c800e08004b11774e8802a0802a6d0008a480220803095000d50805a2e9fec031808007db05ce2c80e01f4c240088080abf1003444804a08116f5002c4880122281dc003c080d01f00016c801e038b10001e04b7ac004e081d3930001b8801e08000471ee7a4808e080018d41bb00808a080094d008ebc802608009350084a0802a548d8c0018082c1bb00066480600471bc005408108b30020d4808a070ca0002857e97000380800b29004de081da1683ec008e08022bd00c0f0800608005dbcf8d848044050b4c008e0800a31019aa0800c01db680006085144900006c801e08001e7304b00801e040be4012c080085d004f2c84980800f0706222c81aa081ec4f000168800808010c90b72688022080cc89000174801424eddc001e08002e313e3508006080c0f10025dc804602c4a80056b04cd4002e0801777016e9080503f467000342383f80002,
  0x8afd2c004a0804be300f8608022180000bb45a9c803c0803a2700c21c809c0326ac00960897c0000e080241903a07c801e0801ec5001a48805402af40004606960c013e08003293e695880440802681004b70800617a5ec003604fe2801802763880096036464005269cac8003653ef2c0014080bc45001a44800c0ea39400c6090a1ef0000108040082916500009080980893899000080806a08098e30005dc801e080013d02193080080800d554219a0800a08032a7005fc4825208150b90031c883a4c4966000cc11e71800c48733c001400801cc9000ec08010080032b5e506080bc0dec5800043712e00062019ce400120b20887000008802403a6d0001e081180d00021480041af93400244bf354003c0800a67007a34802675c320003a08006d30914c480120803ae1002928801a04f43c013608003e500f738821008024670adf288132,
  0x1a310001208001b100ab6c80d201acb8004802c268006202e55c0022080001d7adb108008080435701d920805a02f954003a1f0b78000c074d6000266bf66c002802dedc014c14f44c01de356c70002c26be380010080386f0027a8807a080038b03b89481d802b6d4004e08009f7143c288008080023b0068c8803c085220d0001d080340800dfd016c3880a4513400010e080071301560481fe0b8ac800fa04638c00dab1fa4000120812ac7002b84800a0201480066080b00500147c805608001f701ff108046bfe764005a080017b08006d900d05100203dab30002803174000540803ee1000c1880148ebbf0047e0800d1300219c8030a28784001a02bc60005e44d45c00069b0088005a129bc400140281bc0018080b26d0022548052080082306793881a00800aed00c3c88282081fd2100022c8058,
  0x15d6ec005a133ec00044080481d0041f88028112a28002014d5a80148067a280024121e90001808001e70208e0803c080018508002330548b900240802011009ae082cc08014cb0010288018080624100029880d645fe1c01a423610c02dc1f4c34008a08008710272e8804882a448002608002d76f29748064081bb090006b4803008001d305e52480140800e3b0092a4800c01e31c00662ab158003008000bf08000ef1049a9004801ca68005a235b5c004618a638004408018770011b0801006159000028c5424005e0800581003f30800e083182f00005c817e0800cb90048a881080800ed51062488056096dac000c08004a3006754816e0ae1615000008819c0fab9000f218000111e24ac807e0800c41009c70831039b490004442c638000c0802da10110f0801c080017b02cad8810836f2e8001808080a5000fa8803e12c1f400221acec80024,
  0x80386500176483920800c83004bb0803c081490f001558801c01d2e000140921b710000288012080094f09037c80540805873000284803410883400f005ae3400740803623071ffc803a081c5e90003d880320819c930003dc805208024f50102c0803c08004810151f8804a4be8dc0072082f3bd0003d0803c266ae8001e083dcaf000044801e080010f07a020801e02503c00ac08092a100029480c001a67c002a0b08c80024080075104605080660595a4001208fac0005c08000b501a878806008002e70061d8800a86333400a20804ea1015bd0802c08819df0001288042080f02f003034808a08014e3008c80825208011d72a896c811abedee8003008001bb0e8258808409ecc0025c41005801820801ce107534c80366d1af8000408016e1002b50801a0f1994002a08000e3a79e28805a5d07b4006c14ceac0010080080f080ab4801e17bda0000608004eb01abbc8090,
  0x803ff102da7480244735d4002008001670308cc800a0800043080021d06e281005c080c2a70009b880d205e4440106121fc8010e4aac6c00920804417020a0880702b4838015e3b2de400160800f0b002eb080140a600a10000088022024534000208186290000a08090039e8000244c0f18003a080080516523480422739c00018081222f0009f0803c0807d77004ff8812208001e700e584806410db2c0038026abc00ba0800dd30fc418820808008270af93881a4080002baeb730810801f4400014771f0800960b36e401900800821018f5480ce08058ab000550803c08001c101b23880480ccc980058243fd800360800c732786f4801e06b910001a52c31c00a20860d5700005880c402e4d0000c729f4800aa033f2c003a0800fa102fa9080180804cfd000cc0804e37071c00360800a4900565880260800a935f8c9c801e01e61002fe,
  0x6035c40054080024b01599c80080800f0b023bc4803a08004cd00a2a880203664e80030199e9800280822da50009d8804809955800c603f534002a080008b1bd278804e0906e5500003c80667f6e000042080121f153cfc800c0c687c00262733f8002a080021d2cb7e4806608064f90096f8804803dbe8001c01b450002ab6bcd4010e08017cb0009c082ae081b89f00085c805e08001510800175132e59026060c02800840806b390059e080ba4647a401fe081165d0014f0802808008c30616208044bace18000a529854001e08006a104489880563c5114012008007c90192a480c008183a900028c802e080085da336808030080014b00ebe0800c6310c80012080125f003bf480960800b3f001ed8800c08005570050a0800808020ab0253908018039fa0000a246a8c00243fb25c0024080017b09d3bc808c080040f30b69c818c0ae77c00d00bdbf402e8,
  0x3e619c00500bab44001831d5b4000a17a3000062088ab4001c08025810251ac804e0843e8500004880360317940014080317f07d9bc850208007f701575084281a3a80005e026fc4000608a378000c025260000c0806d39003a088008050ed8004631f2cc001808deac0026273c7000340ac48800440892021000080801cd9e3d80002080059500d6cc800c0a1404001c075324003806f86c000a080470500381080201759300004179cb80062052994004c06ca440020081694900053c809008090950065d48042518d5800300807bf1007c1880100800277a9c8a8806c080008908003550a98f100b408022db02bc08803227b944005808036070753b480802fc06c03880800b5d64d4b48014080101f0ab1dc8046187650002a080227505004c80f61871d0002004dff000a80809a9100ed808046,
  0x9616cb000010804209a5da7000014800408004eb3f077480300e0904003c44ccdc00020800ab509ce6884a4080080f033e80802a06eaa4001c08056f30203ac802035b32400220804541003150800608002d7005634806e0803367000f98803a030f54002a080078b005ac0806896a3d00040a816b0003008202af0004b0801207032c00020c77180004080052f0247e080b008004252ed3808034080136d011d48826008000e302762881f6080393d0062c4801402c32c0016262c38002c0804b850412c080160818d310017ac802c0801f390874ac8166080568902559080981b704003be09b48400200251cc0028089f34000e07b238001608691b500003c803008006793ad31c805426bd3400121e294000080800b8901a0b0809008032f30004d0803a0803cf1002b5c8086080055700f130804208c515b000064801c9bb88400c03b1e4c0050100003556584c8028,
  0x288c000a289a9fc000608019a300a29080180800c91014040801206b79c0026ad3cf0000a080044919148485ba227f08009a0513cc00fc080385f001194802003bc5c002e080085100b280801a08002f9004b1c8004094b84003c080c11500015c800c080049332913c802608018e50a682880180800815a08f28801008079ff003ee8801415b15000340800175080017f020329000c08007ed0030f080021bbc84009a0f75d802b4080213502c51080540623980082080346300c66c802c4c855c001608023270ccba080320834c3100008c801c13a724003808024430314ec804c080139d00c06c8018080352d004b6c811608000d3080011503e4a1003c0305a80148080071f1ba788805c3326e000060811f0b0000d4805e0e8b18003008005cf214e1880360856e0d00014480ce8c87f000780805f950166c0801208e743f00002c846c080408700b8ec80260add0800220e36640002,
  0x4ac6a00050080026538c24080100d6da0006e08076330042d4800a02df90007408003fb011918800408002f904af4080600801147000f00800c0801c3305aaf88002080c48700527c807c08003f5058c74800608004a9004620800601c3a40086080611b000328801c5bc410004216b48c00ba3676380032080080f007b448042080110004853e720002408082810007b880d608001cf0099248102081f7bf00025881ee3a9694001c092761500000c8092080037771d4108252085e4c02c40809b5900a65480f008006a102bda48028080147100db24801e080d169001d88800208015670011ec80241cbfac00be01edb000240800905048498808a0802c35002f348012080023901aa90800c82ea980060039708007452c9d0001208027af019da480100811a23002fdc80380b00ec00a008003b32630c480c80e990c02400804c070006a4800a08000b30999a8801e08020b104c284801e,
  0x4cdd1c0004083aea90002dc8006026bb00050080553d000550800408000891928b8803c208a7000543fd938000e696a6c006c027c7c000a08008ef66c24080440df98800f40803cc700063080060804409004a0480020800af30481c0805290933c0042080230b004ae880024699ac002208093110023d0803c0817d730019088024080004f047310807a08009eb00190c855008003e51a15648008080085f007fe4801e080116f016df0809413d6280084080026939210081b80800b29028af0800c029bb8003a11d03c00a83f8cf40060080b05300033c80262c55f8000c01e310002e8feecc0096088800d000078800e04192c001e1028300072071554000a06a5480084205e900018ae798000120807d8d00150c802008137e3001d44800a1161a8001a81fefc0052030c30003801c24001fe08024d70475848532,
  0xa8e1f30000088018080a7fb00839880120e8454002808a7b3f00003c806844cefc000a6632a000140804d8d0003c880540a3b2fd000010804608005f3028a34801a08029e3000a908030080006da3e730803a080ff4d000ce4801e08002dd008ac0805008004bd0fc3a081360802b7b0469ec80c617a708001408040f9010280801e0a2be400d8bc658402b802388403a619d05801ee0806601003224801e08005e700e5c0803408006d900c828803008000f1762af88018080078b011a78801e08d7adf00006c8014080006d7dc584802a080049d031250802e080001708000297bb845004a080315d005060801c080031d03ab48800801f0b8001c08008dd4b6f60801a01e4f400ee208ef00014310fa8000a08039af01d73c800c080233300a56c804e08000a79de42083020804dcf00220c814804860c006801cb0400103765cc00540800251028c74806e1172f802c4b211b0011a51f334009c,
  0x4ce928001005c8c8004862fbc800c0080f8ef0002e8803841d868047844eab8001206719400147f2d040012080a937000b18806c21efc0001e281a1c00160801b47056dd8800c0800755021e40804e080067f00657c8002080b131000e2080060e7dcc00780800c77001fe480fc08013af0052e4840801cfe4008e18bd0000300880c930000608012082c9db000b7c8012378a3800240800dcd0021f08014080b4dd001678801808029e90b4f9881f008001c904192880307a08f800b05f724800342cff100078080036d4b12c0803c0a78c8000c061050001401f3480006080071f3841b4802eb16c600006080028700d41c801808001cf0be344801e0800a57001698800811cbd800a208009e304fdfc80284657140132080019111efe08036081683d00024c838a077a600030080022305c4c080ea023e5c017004f18c0012,
  0x410974009008fd640072080025910f000837c08000ad018d088134c5a6a00004080008308003df073429004803faf80042085da1f00003c8036080211305cbc880680804b3b022228801608009f72f4a2c804a203a5800400804de1011d188104084c66100010080521115ac005008002d7006f04803c0fca6c001e0800527002be8804018f9d801da080010f02e6d480e608001eb2c73f88072081199b002f0c801285e80000160a9eb4000c0800265aa3964800e100009519c5a0836c082777b0000e881303de558011035eaa80016080442900569480620830b4d000488800c71f8c0006a0800b99003dd480021f1ff8000a24f5f4001e0802cef04927881b20d310c00e40817abf0003a4817808001510d84bc80480800449013d9480f80800c835386dc800607c4f0003a1098cc004e08049e700276080124f047c00427fc428003c10e24000060813ceb000294800e,
  0x25a0a000b6081348100193484780801afb05933480f00800eb111ed1c80cc48e1540008087125b0000dc8054058d1401260805a1700d478820a08039eb000ab4801654f258005c080c41f0003b0802e0827487000a8c802a08f4ebf000060800208015cd12e9bc806a0804e79014f28803c2858700008089ca0d000040803c08a4341000038800a0e7abc003808008e107d7ec80b20802af101bea0801a87f98c0018080610f004a0c800a080c0f10015788218038ff802500800b5d315858812208197830002bc8012af34b00042080d2bf00047c8006080060d0d93a0801c0808e25000858806e0800ec303d9348064065de400840ab48c005a08026f5008a48803008016e1000c48805408011630148808056080090510d884802e0804c550097f881340800337927290805808086d1011b2081f424fa18001202da54007e1023c80040080044900cc188068080233305df388058080e8330061f88072090e4c0038,
  0x8007bb04cfe0806605ac24007e08a95190000188024a49010000e310c3c00040a713c006002325c000e86b250000c0800f250097a8803017091800a8080033b1f60a8800a080077300821480da0b92000330080187100a2e083f61021fc00b403457c004c0813bb3003d74800ea0ae48004008008330059e88006080a85f0007a4802a080bbf70001688012083156700006c80060e19a800aa3f3e0c0054080977f0001e48132080b729000178800a14735400069dad78004e0bc81400480800e9b097dc4800c0800c0b0db6e48032031760000c8359d8000608005a70134d4800408002ab03fa2c801808047fb046734802a080021d07b9308018080161b16bd80808a03684c00066376e0001e08000df0800233044e5d0014d52074002211c658004208166bd0000cc807e04b3a8004e0678b4010a08000e50c044880ac1030b00048,
  0x80274d0342788044080016700f5508016092304001208086ef00ec4080480fed90006208075a700f76c801c35a594005c08011ab029734803c0a9a2400d0365bd401be65f468000601a3ec00960802c2300aa50807608007370038ac80480250bc005c8847740010080b11d0004a4805c4ed39c000a080019908004e100ad71004e080b4e5003a1480200804b1f0249148070080062b01095c80a208007eb03033080bc080907300059882c8080743f000318809c0812e27003ed0805003f4d0001e080394d0010048018082f64700010c80b402e064006c0853e1f0001c4800c080e2bb001ffc803a08000950882d88012080001f1bcf248014037154001c080567100bd0c80240803275019944802c080144d000df48016081c2c700025880f2022f64009408015b505940c835617e39000b2080035b0953c483d40801625003a4c8030080ace100620c804008000952daf5c80e61de98800284167a80024,
  0x48f30004a01a52400041a4d740002037550004008002d7019a108018081574900312080740a1d98000619f064001e08030d1072650804805872000520800a7f1317cc80380800f9501282c81fe08028bb04015081360803f4101944c800c41a81c002a0809a75004698847c02d1c0001e08001e700b0fc80103b5c74001a0a5770003c080cdd900095880b84d617800020813fed00080c803c08797990000dc80ac167eec00066487080104080018520c12080220239ac00060826dd9000c908032089d88900002c804c819684003208373c10001d0812c0800d850038f881ea1f53fc003c03caa4004a058e2800d20918f400520800017185f10800833d960009c08089d1000d58800a08036e9000eac804ea198f800b4034dd000500800b031606d083840805d6d0005f8812408000e908001190e48a10038080017f040ab0802a080022308004270114650082,
  0x34dae8000408047cb026100800223efac000408007d30be02c8036214f380032019e2c002e0810f190005b880500823687000908802a080038b051e8c8270028d6c004c080029304f524802008009c702dcf4800c080384101b334807285432000e208036b901d12480a4080684d00040c801e8f0c380048078c0801da8cb844007e080059f00d22881180816123000ca8802c0802735010e10802808002a13ee8c0800e0352e400164b27d8003008001cd3b4af880420807f1900bb2c801a0800259013a60803a08024cb01880480060800a7b0db96080c608003555fad14821001c50c02100800d0300240c800208003b3221a5080540243e80004080029505d1e0802a081399700092480140803bc3050834803402d02400422eb40800a401e9d000280800bc30f1f2080b008001cf0800355008e0102440800133026dd880d408043250007d080225e8fb4005043616c003606f38000e8,
  0x891187000048805608038cf0033f48034023814002409689f500000c809c10326c00380800a49007c9c801208040250054408064210b28000208025e101d5c4801c3d1f4c0090155afc00022801c8004c08000970800239017e81005a080824300281480b408007136a9794817a0800199080050900975101e64721ac044a08099bf00171080020a2734004208038c500318880280800af31c91e8813e0800eef012d7480380516140094080366107fadc80020803b030153a0802408003470167d880460801a8900c9cc803e05cc30003006383000300806b750080908036041c5c000c08003fd2bfc0c80180801997063904802a316f2800180803ec3003008810008006471adfd88002080022d04105480841251a4000608008511b4540801c0800139a4b9c8800e080c2d500023c80584acbbc006e0800199016c6080a20800779034f4c80425376580106020d3c02d20800c2f0372988316080161900be44801a,
  0x80ed6b00024480220819e8b0001808068be05d0000c09af88000c0800347928b8080125b570c001e1e4f60000c670cb8006408908410000c0801e07fdc4000c0800e3b00447c8042054b280014080026b08003010080c1001608023b1006954818608000d3080038b01ffc902900804a5d00d2f881000801e1306b56880140801693029bc081d4453d58000c08002ab0d7300800a048a2c006002b32c00180801f9d17673c80066a707000500800e2f00bb30800408000c108001a3093a9901d6080230301046c80ee08001cf722ac0803c080addb0031c8800802af0800360801b830f46fc8024080685d011bfc801ca03f4400ce1ba73000120b4f4c001606e22000ae17a48c0002080327509470080700800aed0c6ba0807a0800d030163848684080443b00038c801e0800329b135f881e608177c7000274800c32b0cc00120875b8d00002080b80587700012080277701737c8012087ae9d0000a88060,
  0xd188c002c12ca2401c61c37b801e0081152d0000d880382f1d78000a0319a4000208004ff00a64080460811cb3000834800e0ead78002e080f751002544800264ea5801ae0813a810011dc840e0801ec1002940800e080187f047104800a01d490001a08010c1006e148016025a1000082efae0004823dd70001c387e58006e43448c002a08002c5277228802e0800d8100777c805008abfc000408005931c1874800810d1dc001208135230012b0802ad2b89c00ea01b448001008001f301cea8804ab4a684000650e3a80004080007108000bf08730100140825b29000d288088515838000e85568c016808199bb00106c83764b40b003682780e000ee0801349036894800c43b1d4001a0cfa78002808084af003a6880025bcc64003a1af1900002080051590a6b4807c060d5c001808008710079148020,
  0x76d2a00112103cbc000808001fd01237c801c08019c70cdac4804a08037f700c920804c080042d004d2880660edc9c010808083650004d4801e0eecb0018602bcbc001208002dd1746008206abfc34002a0800859199fa0801e080dcc700244c800ccbb9cc00b20807e35000588804eb043840030bfb9d4001aa94e2800f0091a3801002a8c5800da4070fc019c117aec000e0803167015df08018080bbed0012e080100800013080006146ea81004408021b500a9a880c408008e100987080e09635f00190080005302c1908030020c10000c082c0890000d8803002aaf8000e01bc44000a2c9838009e080385706a85c800a08004490479e8810a4bc7ac03fc073b340004668274001208041cb049200808007550000c4080019936082880da0651c4001c080d5230001a480140a756c002aa378d00030b586500022,
  0x80dac9003e108024a3b19800d80800107080028d038389008008741e3000058811a2579d40136080023b9a7b08809008008bf0021a8805009e6f8004e0826d250000ac80a808010a30430e4806c0d63fc002e681a3800e4d0fad000d8100003507f320800c080011505944880800809c9d000718800608066cd000b24807284f2a8007204f73c00c40c59c40048080004f080007f2b481501860805d95005af08008080006502b000804c0414480038053f9800a80ac9a8006608002c50051a4839c080109d010bf481860802c57018bd88018080332b003838802e1565c400540801583244bfc802408001bb00a0448008392da4000a0804e5f001938803c080013313e1808032080065b026c4480a608e11000d408002cf02262882342866c0004c08025ab08815880080806947000d88802813e498000e080040901b6a4803a0801ab1075dc8804846a9b8006c08005150046508012255ce400e6,
  0xfd87400040804e67000fcc804208001d30611408024080004f09f6d8805a23be240060283d04000806b5cc016c0465e40386081bfa100025082ca143e2400a003b79c004269c61800260801f490106b4803a51e8980014080103f45ba50800a2a042c0032080074b1196f8802208466c0030080028d05169c801e0805efd001308804208082930009e4802c0811c030001b480161359f0004202fcc4003c0319d4000c5f3634007a07f8b80010128298002008244030000b8806c080125f08a070821c0e7248004e0800b7b0014a481fe08a90cf000020801003684000120800b990057b4800c08002e70069fc804208001990800257071e81002008000c1039dc080280807a4b0147f0801202079c008a05695800ce51775c012a080023303c018821201e76400ee1933680062084669300028c802a086bf0001e0800685002d6480b2,
  0x1b2e4028e081ee93000fb0842c03a138022e08010a500e1348022080404500c1c8807801dfb80002bd21ec00280345b4001e08021e9001698801808001eb09c9a880de0d08cc002a08030d1027cd880060802a8900687c80320207e800a20827b8f0006a4801c08003a10339cc80020811ce900020880cc080fda9005710803a1b408c001e14b380003008009e30628e080f00800a39004740802a080172307c83c800208000fb080042d021f290046080394d02693480b40802c4103e37c8068080660700fc64811a031f10003c173ba80456081963700008c807208000b3047fd88166081f2e5000864801206fc4800c808d8d8000a0b1b3400200805bf100a7b480100b52b400a227e9d0001808001c91e8280800808008c320e750803a080009501ee4c805a1d86980008080427d001d78802e17694c01643a6cf4000407842c0060081d80f00030c80620a7dc19000008801e,
  0x31c8c0080081719d001144804e03e078001e080089f0da7d4800408064c900081c804ea54e4800b4b7eee000441eba5800480800089080013305084900846cf2c0004c06f198004a0800bb70014e4800c0800cfb052f3c8030061afc001e08059030039a0804e024be4001e0c8ca802bc0c0b70002c08003c7887018863a08001c988205480240eafcc005408000c503dcbc8006080c99d000408804e080035585fac480020e3158004e080312d000dcc803c08009770200ec80460800cb500841880380800b29ad4e9880640801147000cf0803233a5bc009a04fa28000c152460001808002cf021e10801408016f92944588042080043f005d7c80045a696c002408001511fb57c802c019994002a08046d3005a288016267c84002a139a880072080f961002cdc805c08012730952cc80660843e000060800bcf02863c80420815bab00011080940810ec100028880ce,
  0x8aeff5000024800611f400001a08002950375348010080021d03f4bc803608020b90b5bc08072043a640078080e1590005f480480801091019f14802ad3144800020f7b44002413db8400306df5ac008e0800133014dc080140802abb01911880045cbb30066808053db0028c08018576ad0006a77fd9c001a9db3b8000a08003d1101ae4801408001c103e42c8016080052f00fea0800c080298f0211c8803004fff800241b6d20000c080059f611ef8801208003b900d8e480d208004630b1d808002692cec006c083620b00014c802271d7e0002608067c10002bc809a080022d0095a0803814ed3001a817eaa00024080206900ca0880080a9778000605768c00125c495800120800e87001874801c090655b000024801813e6e400020a9419100000882920e033400fc0819085001bfc82104f110c01ce08b89001440809953003a388072,
  0x814f47002df880281002d8000218a40c00221c4af0001208008c30940a48024080090503ed2480022265a000ae53a4c400060801b05070f588048080a2950019a8803c08018a7017bf080160802c590029dc802608031610164d8804608008419e4654805c085a64100016c80120870aa70000b080480a3580004c08012b50550c880f008001fd40cab8801ea06af40026042f800006081533b00091c807e0af25800480222e8000608017b903bd64800c023a8c005495d85c01e69056500552729934001e1c64f000e20806b1100059480200e83640016d098c00074080010102e628802803a1e8001801d028002657718c00d008018f5007aac8032068cf8002269a7640038094fb400224b24f0008c0800cf70011c88070080039704f2788012bf6154002a080030523d1208006080076d9e8284806c0615cc0018,
  0x842f5f00004c816020e50c01ee081b8ed0010e8803c512350006a1d508c00262ec310001c833808001808000b3080013d05ebd900240801807000d20801889d750018c080001308003f5332e09002608005270082548018231f94002e0800329060e408056261c640022080af5d00675080843d8d0800680ecdf8001e0471ec00220866563000108804205ce8c0024080856f000ec481ca779678024063ce6804d4063dd0000a300000532dec4800eb4a94000400829aad000240800e07a1bc000aa9389000420800bb907062c8078021e0400660804a0f000a5080720813d9b000b4c800e083721d000430804008001f7030d50805c13b968001802588800700801367002148801408000ef0800185040061001e08000a701dac4802808017e924426c8036080356f021c1880962f80d4014408038cf004e548072080014b08001df0192f1006c0800035093828873832aaf80050,
  0x4fed8003e080a793004204803a0800ed500cd688020041848003a457ecc0060080070906e934802c0b328402260a3b9004161114240024975bbc000c080240b0187b481000801c8d01db2c807e05959800a4126c80021408005bf02ccb8802a080343700b97c800c4f07ac00622252a8001e1b0cf4000c06776c00040801ca50027b480060800a7f08b5c080444dd088000a0800e4b00dcd480142373c4000a02ca18001a0801ae308387c802a080018d039b2081b008025010f560080a008018d111cac080440806571005398803c080001f08000e91d9841001c1cfd2800780801645175b1880740803dc1013e50836006a7300010088c50007208016e500662482d2c7463800fc0d0a50006408000fb0800377020ef9000207e2a4001c080acf90009fc802459691c0056080c1e700027880040805c47001cb0800c084ae3d00034880480800b290151988032,
  0x3bba180070080061f2025d8800e0800239425b04801803757c000437da6c007408000a308001011b1c9d00060800167033800801c3752e80078080b443000c78803c08008f903cf60806e080018556cbfc801e07a6a800340384600006498b940012080037308003770196b100960d457400506c0dfc000a047d9000060800e0900132c80380800df30896d480e87a355c001e080023902ff28801208071830005648044080028d019acc80100197ac014003621400ee849f6003c00803aa5008e2080240b41c8003e06a50400161206300038089140009a080029500d014803808000e51c0e7c819e576e20007006348000fe078e1400c4083dbcd0000fc802c057a04002e04bb58003653313c007a0800c0702636880660bec20700000480343a761c006c080b93b00036c801e08000ad04dd6080140800a6701b728800c080050943a4a08004,
  0x800161080020905f4410084087915100002880e808001075cbe78807e080161303411c801808009f706c0b4807808006470473f48042080bd9d001848823c0863a1b000050855e080c8e70001dc8072080924100853080ba037a54012008008290076e48012019898000a080013708002810363e5002c703d9c001c035c9400480801f39062394801408056ff000614800434ce6c005a0800b3f4308c08090080badd002520801e0cd85400660818707000d68801202c67c00f60801105042528800e0842f2f0001dc802e080095905e590802421fc1800240294000030080044f0034e0804803ec10000c0846ad10001088048080028708007c90098e90054021cc0006608061b5006fcc80f80249ec00fc0800fb302e84c8546080576d00a78082280805e27002870805834f080003c19a6b8005c279e90001c073de8000cc54c0000060807cdb0107c4800610288800428be3cc003c0801b37001af48062,
  0x800335005478843a0620440006b36e880022038ba4002c0800a97001ea480e808000950e667c80200803a3100202c8042080001324b548801e3e21d4000a080946300cca880784e4668008403c000001e080bdeb0015548012080004f1d9be0802c20c6180006080139d003d84801608002872ec6b080ae0803dab00114c81fe02f1a8000e080022302bdbc805e082ea710002a080380784900084933c58005a08001eb08002cf03820d001608001675bb048801416cb20006a92658c00320800ffd1df4b883060804eaf00397c815a02d6780156219d8c005408005090081fc800e064fd8009a080058108007cf003fb5003c036a5c00780800c6123d0e4804468b6cc00120800ae51b719080060800d792b04b480120802395000b80800c061078004c08063670019508008,
]

theorem S0 : RSFrame.seg 52065016000000 52065016997632 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114104104155555055144555145504155544155154555441554505545505154155455140545145551415545145514155555555555145455555515555555555555155155555555555515555555555545555155554155155555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555554555555555555555555554555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065015991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065016000000 52065017000000 52065016997632 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114104104155555055144555145504155544155154555441554505545505154155455140545145551415545145514155555555555145455555515555555555555155155555555555515555555555545555155554155155555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555554555555555555555555554555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065016 * 1000000 ≤ n → n < 52065017 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065016000000 52065015991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065016 <= b) (hhi : b < 52065017) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065016 52065017 RSData.cov b hb hlo hhi
