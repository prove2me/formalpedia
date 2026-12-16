-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999592
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:42.376026+00:00
-- url     : https://prove2.me/submissions/81814c8c-7620-4f40-8622-dcf94659aee3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999592. Every even n in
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
  0x1454fc003608009076ce588803c080358f001030802808006cd7eb0a0800c07c3680050080f605000d788004052920001e062cc4002c080247d0007fc808a056d88001e08030ef086e84801808006170e099c803a0800a7f0a573880620800a8b00240480b808022850051b48072046a40002a084a90f00003c802c08005b3005cd4842008000bf128d4c84f6ac0e18000c0800ce3009bd08002186d9c002e0800e17061ad0800e08021af0015d480041aee3c002c080be7f007cfc808809d3d4000203fb60000446612800500901ecf000038802e597414000804b754001e0807a4b002a7080520804c6100a01480120ea228007a08216230001f4803a08470b70002a0801a037084001269faa8001609e3dc00ae222c0000360803d7501f314801ab28da000b8080259d085f508042080bf8d008b448048080003b2f7bdc80126ff7f8002c0575201634,
  0x80296f01b4288004080269b06b5b0807208027e300150c80080833e5100026c80164611f0002a08184c90014048102835cc800f608005f30f20dc81100800d132748f4812c081423d0000dc801e0808d79002648805409d090004c07bd680206ac568c000c01ff040064080095f00b784805a080b9030017e88008999cc800063a59d40046080035f0046b08038090e200082528c6c002ca6382c01121e95a0013883a63000440779d800d20ae9c401da10e5300028080092f0a3440809c7f0e78003608053150008f4801e1b16e00098080ddab002e70806409c358900001880740801d690014008064086a9cf0000788030143a18033008206fb000b2880380802e5b000578800c080064d05a830800c080004f140798809a080023b0076ec803e49ea58005833bf88000603f7bc01b202e708036a3fa4040006080045509fc4880aa,
  0x803eff01269c803e086dc9d0000e8801608004fd0255b48024108a7400500800cbb007f1c802a5c9410007090ae9000aa080dc61000544800455bbac002c0813cdf00331c801e285ca00006080040902cffc81240c02c4040e08036ad001c50800608000e30146ac834268c820015608004cd0472d480020800511c40bb08094080295d00241880140805989009ce080780805045009290801c028ba8001a019fe4002801deec0038080040f053584803002a31c007c0807b3b010044801407c714005a5f08900010080118d0074d0801a0800989004ef4800405598c0002036f1000780878635000140800c0803277004af880c008000e30dd4888078616c58001c080029502808080ce08001f3027d2480060808e6300054881142a5e90019818ec8001600803cbf0003c08020080020900dd80806008031c3001b408022c51c2400c8080162502d9a4829208078590010688068,
  0x80014b0668c48014080049d63898c80d23a768000f645e19400040801a7b1a7d5c86122b8fa8002a081372900024c8030464dcc001abc0d80001608005d50800a670026ad003201e5f00004358b480030023ec8000808032350133a880460816c67000654817602270000043bfb68007a6588440030bc9464003c0bf1aa7000004800c080015102df8c800c67ef7c001e084159d0001c0802e08036cd0018b480060a02d800082eb08800780595e8003a0800d3d00f12c803c84df8c006e080007f34ec70807c07bbe800428dc26400303f4f5c001a0800223025d80800608dcac003c613294001e08029030d304087020805455029f3c823abcc5e800049884400002081bda9000104802a0802d43013f788028081c70b0000a8801e100004f0443948060322bcc00060801c19000cf08030092c0a100003080240810cb70001c8802a,
  0x1d014001c080d1e30002f480300800f53033b1c8008096ee4003c0ab4cc008401b6d400540c674eb00000480224cf9f8002a183684019201f38001fe08013bb00156c80de09a4b8001a333a9c043c080413b0007a4801808011a5001494803808083330110cc8040196f74000e7065e00084082db030000b88012044894000c084f58900029c800608000a308006d301c251002a0731240070080f99d000dec80141096fc00360800cb906020880c005c918004ec61a54001e02fa70004608005db9013ec8098091cd5f00001480460801105315858804408001e7069ce08040082def3000060800804c130001c0804aef003dc8805a3106d400200800c0b017c1480660241880064c58d10007a91e2240118132474002c0801073166e7480343b4ffc00661193a0008c080448f00332880a2080514700d7d48022aa8500005a,
  0x35fd000980800ed10044c080a0080023900ca8084f48db27800104cd68800080272a8004c0800557003f90800e108eb4008a25c42000700801ba704d640801206327c009e08003a9266fe080cc08596d500030880160803c0104065c8006080089b0fe97080680800fa311e6c080060c38fc00580801327003d5c80144b821c0006080025f0076308030032dd00034094d88008a0801e4f00a89c80620212f00054080010101b6b8801008000df080078d0144d9004aad64bc00ea4800002cf06dcc04c01df5804c220ddbc030008002ef09a95c800e0590f8004275d0b4002808013af014ba4803e08e768000602c56400460800167026be0804a080e08f00016c80120801b5906e0c88028bdb3e80072097980700000c8060080018d8b7d9c801808009770172ec80540807e730009b4800c081165900012c800808002ab011c5480a208005a70180b080541fc208001e,
  0x800b03003eac807e0f88380072084aec300018c801e0803e2901b7f8800824fa18001e0802047000a64806403b4fc01440803367011034809204b84800160b75640026080017b08006b900b36100526c7554000c2abd0c0032643640002808001150ec5b080080809887000220801e01cf94004e0e08a800181c43680042172c94010808009d900410c803a08aef2f000030855a08013d5000c74817eb40720001406378800180801b05004b3880340803fd3005460805c03f1b8000a080d1d7007074809808000ef03eaa4802813feb4003c82175400362b5690000c08002a50a0de88030531348000e08010fd11d68c801e09b41e3000020803c08000e50edc288012080062f041a8c8004082227d00057c807e08007515f7e4080c634866c001408226bd00034c801e0802113001d508006cb15d4005a38d050005402f428002a0436ac0292,
  0x800071105dec8002081191b00018880661712d400e20e91d8011004374800783448b8013c339f9001a0080100f001b70801e080dd870008b480c44cffa4017a08bd66100001883260820ee70006948006d9ed600040080031300cde0804419713800a60b38d400240e65ec00060404e8003c08004ff006180803c08007272e5e2880080fdcb8003402e590002008002b3143590800a33d9a4003824ec140028080035fb8d94c81102a4b440142023e9800260800fbb05a104803a081d41f000108804215ea84001408141370005fc82580800dc901139c80ea9faca80040080019110d8688030080534b01213880120801c3d0243e4804a080244d0110508348080280d0bf8c080b226d75c012e0ef000001208006cd0026d48004080a4630020f4808a01df400012080844f003a5c8084882edc008a08000950afc80804e0800287080048b011a0d0018,
  0x1eb0c004c080020b1bb37c81ac084c8d10001b480fa4a1fa800a40ab52007501b2500001c0803bb9002118800c085abd5000150801e0800281009c3c800eb3096800040800d2b1b2c70802412730800140f41e00090081f80d0013c08010080503f004fe0800e080b56900a3e4800c080035f01970c804c08005810040ec8066085d880032092e94000608003fb0503f88024080e33b004910800408012df058698800c1cb150000c01ee280002082955b00097c80040801a6b1bd194815608008cb104460811a0805c33004bcc8012080c15b00016880302972880048071958000c01b6000020080016108001fd08404101aea9a4cc036e08738801900849a0f0001f8806008009fd00d5d88014026180000608088ed000fc4806c082bafb000b6c800a1815a8000c0813aed000bd0800e080017f3b7254800608032cf003a58803608f8cc500004c8040080027708d8f4803c08016cf09aa04806c,
  0x80183b11edf080600800f59000e90806a0805ddd000b348144080377f06717c80200806a8d00026c81e40800e7d00c74481ee25f4b000600800bc30053908010080067914bef08012c9816c005015f8fc00520a3db80054c06cc001440c8e9800fecf0e3c024604b77000240269a8002208009f5002b8c80060a5ac8002a2b779c00265cf4b80004080321d0016b080300920149000030803c0802359064338801409fb59b000010801210497400760abf60002a08115cf00279c8026080009708001f303e241012608daecd00002c81c00800a3900adac8302173d1002ce080183501d0948018b30b2c00060acc98002c0807e2f009940806a0800eb11a199c800c08327e30005dc803c5def1c001e080166f036ba0805004fd800028049a7000080800407013660802e047a8400326c72a0003a080100f0c236480080800c7758a8f480ae28e580005a,
  0x602f9c018008018a7001274801e0804c4b000bb0802e174294001808008e100699c802007c87400d60800b4701201880060800239006c6c8012bf9ad80048083f34700004880aa08009ef00610480060846c3d0000c8800a090772900003c802a08b09cf000030801270cd1c003c08004c12eff2c802c73313c0102042c58008e08006170044f480060800fa33a6a1080fe3a67e4001e0800c3109aaa881eac49af4000808168bb00019c85be0803d850006f8800a909744004e3a7c5800363a56cc008a020dd80030080045d00d818800201dee4000a071f100038081afed0001c0802808026d503d410804ad12b04009c085355500025c8040080062f0046d4803e08014e701d9a8810c60ae900120080629f0013b0803c385f6800080803841002a2880040800be10018c0801e02e47c0008091cc2f000014803a1bc480003e32b3c4000408004cf00996c8026,
  0x14bc2c00ba1223a000360324fc006e019fe8021c08003cb048020823e046e840098080a153001ed4801c08000c708001e7028a35002a01bd080062080241702140480704fb4a400360cbb98002c8948c0003c0801f39028738802408000e502c300802208000ef3d63d4804e0801c8d170520804812a0b000020bcfd8d000004801e0801d75000e90808208038990009cc810e080058f024570839e0801ec50072ec8070095029b000024802405d984004a080039700fd18803c14b240002a08038d500089c805409b86c004608005db15b62883ce22501c001008006fdbd0594808c08009eb35392c803408058ab00cf6c80020802b7b000908804c090720003e079d24002208052ff00b46080a408339290004a880780448d800b40e1d0001ae0803379044ed480a4080028d3ff10c80340800dfd058fec80122dac5000083019c0001e0828e610001cc80beb19c48045e,
  0x8013eb002e688002139c9400240801e3d0076cc80b408061f100214c805a031ac000100801e2509e6a0807208002393e025c800208130450001b88012080aed10004ac8172273270003e024b6c000a100002f25fda0805408092ad00049880363f20ac005608012530637a081180800107160290800625a1fc00120805e39002b80806867e9d000960606c4003a042db0012208035510021ac808e1fdf7002780946c0004c080090701afb8806801ed28003008005ad0072f8803a09039f100003c81340ad9140004080615500a4f480022e4e300022080fc5900069c801a0803023009c88805802170800ce0802e5b0269748004084bdc0066029f88006855262804024f2a4c0012269680001c0825ef50001688012a8a7ac0048c20574006e082d59900011880041e1110000e080062f49805c80340802c6902673c800c4659840060,
  0x7ff380060295788001821ded800e62f639c0052080046901ace8801807b3a8000e08067810249a4806a080085912fe88808608016af01abfc801e09c7ea500001081ec0266d80670080086901cab88098cfbae8002808008230162d8800e0803805001444802e080001d0c4e00806c08023450068e880380866a69000088802e080564d01881c805a080040713c42880260801f4900f70c800c22883c00720264a0004e090aaeb000034801602cc880014080aa95001390801065d330002a105a5c004808024cb02096482120621580006081f4c000c10fffc0010078bc4012808021dd004d9c822c080ba6500288c8044080074b1a46748006080152900a978801c047c10000c0706f8008a74efbc00420800a490a25a0802c047a08001006898804a60382dc00a25a7dc8000a0800d0f1ef4ec8030080177b055194805419a724008a,
  0x825ac9000344802a4b390800187225280024040d30005808001370124208018097410003844f80000780800db7003790805a29059c000a080385f019ae8802c02f2d0004689b65c01f208000e901ab8081e22997d400480e3df401fc3e74a401dc632444008208008a5006ee8801a04268c00a610fe78003e08e5d1100005c800a08242e70012a88032080110b0122cc807e0808b070003288040081581d0000a880c61b4a7c0002134c48000a02dc0c007e6063a800960ee9a400140d7b3400660801ce1003a488156180000ba7e9e4804808004a3006db4801008008e90f84e4801e02085004da09339c004408000a708000df0173a5000c0814d370000bc810c01a61c008416ee94009ca8dd04001408107a1000194806008000ad080025f0609ad004208016090012e880180876e8002e080082710faf4805c2ba48c002e,
  0x4957800020970ac004608001fd2bc24880b4ba5a0000cc08033a100127880500822ecd00015880342ccd600086048284001208022030034f0846c0811aa10026588024080003b08000df2dc031002a080010d04029c8024787cbc00020839a1500005080fa080009508001c90250450138983904015ed8631000280800f170d050080b008024f5054fe08016080061f0151bc80140802e97005834801e08002cf013ab0802a559b4c004e058ca0003cd66ca800780801d9f006d88801e0800239610184805a0472e8003c32d8900052080062300429c80021ad32801182e4d78001e2c6e2c002603265000a008004451818f0805a127374005c0e76ec00be0800223bc8a8881220803dc1053f1480b8080004f0800059700d1d00b403ca7400420848629000408816808012c100f04884ce080158f0010bc803c40fe24013a0801eef000dd0800401d688001408000f1080011b0109610042,
  0x80074b005898805a0800e17020bd480ea0802add007980811cb85e08019e0800185024b7480de08f623b00001080d608007d300ce4c80c80801d530d8f5c804c08670d30000e480061d7630000c0804c330008588008080025901ad38801208075d1000b4480360377c80030248948004810e158006c0831f7b000050802803a3e0016804cef002c00800a750411b0804608000ad027d8c809c06c08400c00236dc0132080005908002930fbb3900f01d707800fe080169700962c802e6daaf000380800c9d003e0080d2080280d0cf8cc806008e4a27000064800a080047f08f95880144002e0001e08046010036ec8018080ec69000d7c800a0801ac91d2560806201a44400a203cb48011e08043ed007ecc80b61cd65002a00b8c10001008002ab080031300d89100024d027c003cb03c5c0012081120d001bd08012092925900001c81180807e7d0094a480140a4714004008002330093fc801e,
  0x80065b05c29c802202ed28004254900c005a080041b004290800e9b1e5400540808095004fdc80ea0802773057178802e08018e51bfda4803249dcf8046c080002f0800035278d010008051f7000ac08001c90139988054b3b6b0006208004a900a724802e22d9100090080021d009210806e080556700029c800c5a5c0c001c08016330014ac803004ebc4001481040c007208413d1000038804208075eb000514808202ffd0004408033d3005378802a0939c3d000014804608000652c887880a8b3da68035c47e4e0024a0624cc013e080007f17eb30806e08056f300037c805a08000b3080031d033581001c080011502a468806c022d70001a0800d690028ac80b20b6bc800b608003f108005cf006c45002e59655000f8080007f0a6fa0802a08039fb042c5c801808b30bd00002c813e08000970246a0804c05e398001408000a329d8208022024354004e3f2280002008000590d0cc0801c,
  0x938650003c58a34800100816705000138825a08f72d7000014801c080011b080013708a1bd04a601ba00003621295400160801319080bc8809e080058f00308c802408055e70034fc807e080089f008ba88004c7c6e0000c0806785002d788002081542b0000c4804601b0780048081d0930004f880184e68e800c8326af800640f7f20012e0804aed001b1c80166e6ad8003206490400761430e8000e080c34900031c80d008000fb01f5e4808a0800fe9002148811a04bf5400480800a570038dc81ee080036d0ca7f8826e08008bf23661c81706624ec00a0037a7c000e080022d008bc0801e0fe62c008a300e3001480f1620001808bb30008008a0597000050801296a13c00160f6ea0002a08021f106201c80f236785800880800779065838804a72a0f401de13e58800d8080263f00085880540e8890005a11d4a40008,
  0x806511014dfc803208590d70000c8800408005f3047a608042087242b00003c80120800e3500b5988068825418000c080036d006dd0807c0eff58003e65f3ec0364080149f000e04817408043af003534803608063c50064808032080103f003fa4803003ab2c001c08016970220748002080028d01138080b49261c80006080b71d000b9c82044b16c400b80800aab004e3c8018406f74001ed8265800140800397027400807e355ce4014e0b5b18005008054190135f8803a0801b91032eec8020082103500133c80520a56f0005608017b9000adc817409cca8100001c8186042fd000760824583001194812608028df008b6881280530480012022fcc003c08008db003c448022174498003c080155f0d0f5080061da234001a08002834324f0808299e57401c208033c1032508812205516c00126328c000064ae5a400040814111001584804e0204900020,
  0xbbecc00265da880007008000e504c0e08020081f0f30005e081c8bb261001bc07a908004c0800265a428c0802c04cb68000c01f4300040089361f00003080900823b000020804243006ba48010082ccd5000834801e08001f303fcf0801803e6a0008a081b0b300114c80ba02b5a800060811ce90000cc80b005452400a002e6bc000e01e350009408007279c9858834a02446c00fa0801b9d013320801809f690003c08007570047888018080855d000288801e08001e700e544806207f6e8001e0913ac003a083d06f0000d8801a080621d00047c8022080096b007560800628389c008c2391bc00721f4288022808003290157488046100002b59d1d4815c081715300015c82a816c0640004081c4a5000204804439f544000408059450114fc800608001cf2dfa5080aa08a124000c0800a1fb8328c800a44d39000bc0800335748d088046,
  0x4777c0066080473904a94883820841d050000cc827808160550005b4800c0812ac1001d3c803401e4d40006080011b266e9880500f2e18001821d448006a027b640008080c6650008b4801e08012fd00fbc8801802c198001006f348004ace3e9c000c06ca4c009c178aa4001608006833fa938800608002cf00d68c8042080ad53005e08803808003ad08008bf003ef90030137378004c080010f0800313024b1102b2023b44041a2d98b8000608000f1080047f012a5d004a022688000603faac00464a6fa000c28af964006cd3ba4c006c0c911c00be08000890a8930801808001c10276c0804e0801db70866ac8056049268000469dad0001e080012509ede4801401c61c004217be68002a0a346c006c0f8c84006425b06c00380803341093004807808052150021ec814a04d2a00132080179f11c4d4812c080040700420481cc,
  0x800a8b5643388028044808004e01fadc000208005150049b8807c08002510068d080b008456e300049080ae08027550010948054068dc40300336a9405aa55ab6800bc0811ff9000ca080160802be70005dc802a022320000c66a9380012080129700150c800c29820c001a0a9448004008443ff0002888038080063d09fad880040800649202fe0803619149c001e08001070c0138803c0805d650108008006080026502e6748068085894000a080003b052950803272c72400040888c2b00006c8002de1420003a080011937596c8030080008b080010d2132ad004a0805a95021c3880ae0851aab00003480fa05bc08003e554aec01080803463001e5c803a6f9b580008080059f0254188090023c98001e08840c006a2907480138091a8801c20802dc70020f4808401bc0c003c32694c003c113d24003825dbcc008a08074b70011c8805a,
  0x8005db13a5a8801e1f7c240012080b1070001d8804c08000bf08000e90eac310098c653e0009a043e6c015c080b609001974807818792c01820800bfb21ef0081ce3ea97c003003f5e401860a263800061179bc004608f5b030000608012640fbc0006670590007e06fbac00620800d01001430800a0fac5c00420800305690b88805408003352f1db08008170f2000ac081f7410004c8800625b03c002a037b1800a808ac6eb000048802c08025ab00224080d20814ccf0007f480100fd02c000e06bf60004e0801445025c4c80b2154ce004e65a27b4001418ebb4003a232968001e09252c011a0803a1f023418806e0544b400fc0fe3fc00120808351000ad0808e12117c003c05007c0038d657f4005449ac74000608000df014c08805408030bf0007f080127a0f5400242bc3640006,
  0x80006b08000ef693c8d0004967c5c002408006b912c8ac80020a94f77000008807e080980900c37c800c08104a1000a6480220800eed001410803c0212b801d608013d5004f0c80420800241011fa8801e372c4c00be080123709213080180802f4b000720808c08006fb0020488024031c4000d00804f870163e080cc083648100004880ec01df50003405ce680134023b60005208163c90021fc803c0bdb64000c080aea700078c825e080080f9349b080b00800623007ff08010100001d080004911c3d1000208011d700466c8042080202704ea2880160800c5b0047048162084cb9b00022882e808018b31229e8801e12402c0002080246700dfe88046c3adac008608015000060232e40012169c6000ac08133730004388008401db80096080ffa9002fcc807005f0dc00021567b8001e080f4af006524801008002bd06b0c4800e8fb61000a80420e0006607519c00accffdd4019a,
  0x8001511cdcb8805603ebc400420308f8007c0813711000270809c84f408002c080aa47000e00800438c268005a0801d5300596480620651800016097dac00aa080006b080013904b701003c10bf8800760b8d9400e402b80c028a4527400016d5d0a4000e08002bd0800337007e29005808000e537bd6880140800dff0580a0814a08055f300048482a408001612b6f2c803e08030fb004178803403efa0000c082498b0000a8802c7462d0002a377e0400280814d4005ac9c5e8000e5cd914004c452a54000c028a1c0012080062312b9e8801e080004f03933c80862498e000d8080d93900019080720802ec300bc5484cc080128f00cf0c81ca8cb5e00066151e14022870a32c0004080bbb1007b6c80180881f7d00002480300800f6b0039e4802a0800bdd042498801e4749fc001207ff080026187c6400342b15740014,
  0x8067130003f08042080203300164480720f97c8000e0c28b2b000004801010ff44008c03cd54003c7d3f8c00cc0909fc900002c83f604e838047a01e74c00ba0805dad000a70802247585400240802527006114803208001cd01c1c0801c08009fd0055f8801e044d24007e0806ceb003f30801e080013301314c80362455c8001ead30dc003206ff3800160837d2700009c8006080602f0002d080360806b2701dbbc80085d67c4005201cb90003807db40000408060f500a158801a082b30700035c80ca0b0cd00048080739300036080060329c40014081342900292c80be67101000c20811d35000904809406ac7400380800c5b0021dc802e08008dd18c2b8815c08000c508001f3055801004848f390011403f6d802e21d56d4014c2dc6ac003c2ecf0c00a20811d31003bf0800c0805053018ba88036088560d00003481c2170c0800b8,
  0xa0a57c0054080490300f484800a0802ce30009c080203f25000046080189b003d2c803c080005308000bf3a9a1d00c257d9b8005a153a6c07803ef9d401b608010e723ad88801008064a3002c2880061630ec000808d704006a0bcb980098550c58001608039dd00048c800c0821fb3000d1480245548bc005008017d5045a9c80040bd6240030080f94100023480660800b2d001bd88030080366b008208801a0c8880f00000480220801fe70721e0801e0801a030016748008b6e5f4008e181428000c0802267002460801a08029110da17480160a5c00010a080438d003eb4861c36192c0030080663b0005dc8018080c6eb001614801e0800593074808806223e7bc00160809bbd008b08801203e754000c2da584001a08069d30002a8807c3537900080080004f080013d0d80d10094083898f00007880140800b29010cc080160800a751688948006020ce8002c01b5f00070,
  0x8000a308004190433c90008b925b8004c39a560004a201d64001802ded4002ed557c00006086fe89000024800e031ef800345066d001220801ea10037b4802a080aca9000328802402381000160800fa300506480a81b52a400964f7208000205e27c003c0802581019a14802a15a76800120c9d9c00040831f450001448012080e6b70054a8802016cfa80010025a5800c2140f540180081aa5b0002a4833a020310027e278f84001c080175d000dd4806e0800a810170208174080cc230027b88030083e2800180803d910009b88004af8f600066104d8400080818b9f00036480340813e0d000a14806608000490321f0805a0800e870089dc80440800f0b0aebb480460c8a7800720800bb78d1284804a082eec10008f0808808184f90006c08024c1c2a800480801a89004b18800c4c7fd0001808035770223e080200800ad902e3608072,
  0x800b650030fc801e080022d0089d080140800139057c88803408007cd1224008038139370003608007cf16f3f48052080db3100018080ae082434d0000cc8024144564008602b190022008006b91b3b10848618315c009066e28c0068149414004203ccb0000a1932840038080020908005ab010145001c0801c810ae78c801a05e8e0001201fb74003408068ff0014048092080153d0b9a5080180703c0009c167498004e080259f0128fc80160803001025440810208005e729b884800c88f55400140800aed176efc802a294da8000a15a3a4003e90b2d8001e08047bf00095c800a0814263000408800818f2c8004c080051b003420806e08016b516103c800608096d100c818809631a7d4004008229210001ec800601fc8000e0081c41500124082d4d7b668055a20c42c002e080127d07d7788002c22d7400463dace8004a3e1af4002e,
  0x8057010009ec812c154a14020a29be200064080cc4d004158804408006f70064f080be08170d500047480180803707003c54805413e894001802418c009e0802b8d0007d0805408045d9003f5881ea08008ad024ce48248084f2c500007c807e02df580028024768001e080317300230480720293b8002c080016708001f700a6c100280804219034b30803e044fbc001c0e7abc000608009eb0ade50802a0808a5b005d0c802a08043bd00079880747984a0001613a7cc000c33bcf4001e611d60001a03662c002a093f58003008014b7003d2881120803b59001aac80300806db100614480e00806e890010b4866c0565fc001e080114507be2080285699d00054080015b01e82880240800b23004aa0800e08068570026e4805225e2a0008a026bd40002086a5b50000e881200808c6f001678803c08001750a5bb0816e22ad5c00100800c25082b0c80060480a8001e,
  0xefa780056133394005249a2c800140810bd7000500804e084b1e7000284801e04e0080018186008000c080059301d660800a06189c00081c381c000c22df0c001c1d8374003c08002b300597c805c080446f0031f480883e943c006c080045d007824802a080002f1fe000806c4f8a98001a06d3cc006c080524301a1048006079b70004808005a7646b8080e4998a98020e08001610a5b648164488f14006c0800f530507ac8450080507103001c803c28a074000c330b5c001031a8bc0036080050925cbc08006080062b03276c805009144c900001480780800e6b04575480220800097080092301ec610012c374ac001208000a708000c516f0f9000206328400120f5a50000409e0b80024080033b278760802c080434f000da88088da01d80072cd554c007e0801e9518ee08801ed50e1c005408115250005ac806c0822bbf0001148008,
  0xd350400fa09786000f8080179500211081503fb350006a080092b15561c80120802eeb00d128804a0a54cc000c5727d400220804115000a68801e0805e4900081c8060081e84b001584815239bb48002822c308005c08005e701fd80800634d1a4003a08000e308001bb02a6010024a0051800180800b65004608802008007db391e5880280800ef903d9c8802c28c960003a0801ab10295bc80240802f57035b8c82fc0261d404f208016970092d8800a031bcc000c03fffc001808382db0000fc807e04b0f0001208070c300609c810a0ece88001808000df08001f3036cf90066080335f00067c80a201da58008408003fd0ca0f0806055cb70003418a458001e79b66c003008052b10005dc80180213b400085556ec002ecfe73000384ba66000307af6000024a1f228002a08016e10c5864810c0810f1b0001d484080644c40462,
  0x800d0300dc208030080fd9f000d80803e08078fb0007f4804026750400921440200088080031d0d17908078025260002a073f5c002011828c00401440fc002c080048b060de4802e08000470735488042081af5f0003b4801ab077a000728f011c018408023090013d480500403f400a60800f7f01bc788050161e2802ee088f7710000c480220733c8008481e940006e0804e0b004e74800a11b2300006080044949fd7c806e2d07a802bc0800d5501db5080bc08064090007188010082ce0f00040880b00f75080022080648d00624c801e08005db0099a8803208002690064f480580800f1700810c812c0805d79002424801208118cf001d88800c5eb93000080808a5f0058c0803c100658003a0800565003204c006080047f8fab58802c3187f0002401bcb8009a080115f1c10f48114021d7400bc5a5804009c087d1fb00003483184de70c012c,
  0x4d008002808032ed0007f88072034d4c001a0800b6f0049c080160802089004df48048080de3b00384c8006080095f07d988803e035adc00c40829ec700009c850ca6241c003c0990ac0070080050b02a45c800c02559c0008298cb400a0080055700e64c8026080108700163081fc01be58011a080044518a074803604915800440aa2900028088b93d000060804408019790010b880180abbf4f00000880242b7e600028091b90000c01f30800d4080481302f6f0801202e81c001e080576d00083083f0082d7cd0004108048c863000052d27bcc00380808ad700611c801c671a3c004208387c70003f080180800ce50ae300801e0444cc000257f1c000280800fa7013bf0800e0801253351e54802408002f90531ec80180808a770041248078a8bb5400400800805c7ce2480027cba28004003181800260d4c6c033c08009890065a48022,
  0x5de250000208005d515971c8058080297508c52c80027f8e38004016e528002c0813d330001c0809a3ed114002a02827800362fcf1c001e080d7090009308060449eb000120813d930005ac804210000532f1438833022f608018c1c6fb0002a080065302ad44800608032f30009f0805a08009ad001e0c8024080474b0005ac80740801615009b3c807222de7800060806997001414801c08021f500d3ec805608030ef052e3880f40809d31000210809808007270d958080360fe38c000a072000003209becc0270080247d052b1481e0032674003c080074517ff5480a2080370707d3c080280d5930003201ddbc0166a34340001e2744f40018080156700e7b4803c0804ea10022bc8272080055724afd8801eb26cdc002e01c560003008012df002100807e080540d00093c804808541c0020080444b0524b4806c2fea2c0058081101d0003248002,
  0xadefc00300804a6b001d74805204f8c00078048a500084084804f0003d8801e0802a01019a1c801e080421f012f30801876fe6000140801dc506158880164144d400080801a2d08dc4c800a080135d050ec8806001a868000608001850116ac800c07d64c009e08060e9003bd8801c0801af3002430800c080025f0d9878801405af50001c080141b09f138805c0253a0000a247f5c006618f3c000320803a870008bc800c0809a61002a7c80420802f5700104080583dca100018080a9bb008e2084a67f3b9404f8b9b39400544084dc006003afb400040801d4b005784805c080595d0003d480042611d4000601ed9800620e399c002a080f1fd00055080160344940042b1ab60001e9a719c002030c80c004608003a102fe688008080b15b008df8802a2a8014002808003d7003e94803c0819c390005dc802a0ac2180024,
  0x3a53380082080044941676c801a8ff44000460aacdc000c080031d00a8fc806e080099b328fc08004233b0801087303f8002008001e703ad68801e08024d700409c805a41309800a207acd4007e0bef8800660804847015f7c83e2080cb6300013883602089f8003609329b500000c800208254c90005d8805e0804f6d00057c801e08001c900d5008032080353300811c8006080356f00a6108018080009708a860801e084815b0000ac80100800ceb065f4c801e02473800600ca4b8006e31cacc00121bd0e8005408004632a0a608066080be5b00028c80220358b0004808021c701b6c0800c08048ef000e28807408002e715d6c080165854bc00260808f53000308804c0801f85009db0806e0803c85001a24821006bedc01fe080b69f00035884e00800b5d003958801c1be1c0000e02b8440028080199709ca44801a0a1d20002e0a2c6c900000c804e06e6e80032,
  0x802a97000668804e089215b00004c80360ca3d000062983ac00280800b291440b4800c0cf24c0048047d6c000c05d024002401a00400180a80ae900000c8096081205f00075082e808006f129d8a081e601bf24008c080538f00781c8196080b2150004b08002080042700b13483e8080b2c3000d2c800cbd0d14000e6431c8000a0832c3300042c800c157df4000e0800e3b11140080580805bb100eaf0801a0827a270000f4800c080048b003ebc806c0cafcc00365ea5c0004c0cebc8000e0805c870099ec80880800dd314856c8006630db0001408021a10741c88060b7e55800900a5bf800b210cefc036208002c504a440808201dcac0050029a34001e0802335036d608048080023b732df0809a081c68700053480c208004c13bb508828c080062f03f480801808630b3000030801a0801697001edc804604bff0002a02175c006c0801b371a96f480b6,
  0x800a6f00d1fc8088080ca09000ce480980803bcb00827c808e080004308058080a8246c900494080020b74e1c88154023ca0009e06e78c00160801247007818802629362c001e0836e810000b0804c08018fd04a3b880c0080496d0003488180060738000808000f1080031d0260c900126e87b4000a0ed7b00014bb66d8000aababe400c663f6d800841377c0000e1eaef400101192d4001e0cc768002c20de30003c42855800a815b7b8011808026cb0131b8817a688b0c016a08067c10024b0817808000970bed408042039cb4009c08008ad2bf50c80026a910003185bd390004e080055715bfa480765041c800800804faf000538803c08011390de230800a04292400026fe4380028080010d762618802a04fb54002a07824000a80801655009930803c08001df9df1588066080026b010dac8014080121d0026748006,
  0x910c3f000048801801bfd8004208013c31ab62c803842020c005808009490062dc803c081c735000ffc80060baa20001808b222b0000908024080092f010d28800e080080f6d83ac800a32a13800c0080008902d168810e91e27c0086cb053000cc08828a90000988010091d8ef000018801a304cc4017460bedc005aa4414804445b078001800f42800016165d8c0014063d1c0016031200002a091674001e0ff6f00036057bc400aa0827b000180800b1500c68080104667a0002402ac48005ad12d9400606fc084003208000717a68408004080035b00f768803c0804d2f020ac0806c08001cf04141880120e34cc000209b5c001182bdd9000b0bd9b500010048870002408000e30aac5880ae03b8ec000e08028310cfbf080160800eb919d73c8026082479700008880660800a570286cc8018,
  0x80004335ca00800e3de0ec00400805f65005cc48036a3f488008c0800029080008327e6e1013e08319402fa0a11025000010800c0802fd10060888468025b380028b82738003c0800c6100144080300b36a0004a080116f2ed10480b20801ad7000c48800c0805afb00ac5080680c8180002e0800a6100c9e480120800fe9038a0080306c822000321dddb4001663da70004408004b10e5d0880340800e0956c0a080124d5fbc0018080619d00216c80060800c73006cc0802ac2358c000c0800c9d00267c80240800af1001a7c80b6d91c200070080020b3738c080fe0266e400280811e990023348006217f6800da0800829009424805808099af0001a480903bbf2c00e0080041b028d6c81fe06437804080800503059c68800a08157c1001d4c80361c321800389581980036080044f01c10c80460800b23009210812808004d5004a60829e451014002c21902c000a,
  0x82591f000564806c0802f8300081c8006080f2db002d90805609d7359000014801c08041b701ffec803279f898004c2bf2300078080076104a520802c0217d8003408031730817e080da7cc03c0022039e580038035ca8001642138c00501c39b4001201ad2800043b238000069ff60c003c027474025405da1c00960800d3d2b29c8801c0800a490525f080080801b3b003f20807605234400180801bbf0bb9448006b904a8000c08007edbff220803201bd64003608033d30120b0806408019991285388374ad4aa0026e08016db0567fc8048080065501d43c801e0808225000318808c0273e0006c0800b8d0123688022a262ac0038080217d039f94800a080146f11f1c0801431d5a80004067a1000181bb2e000ce9d447400420b054000125be004000c080016f080025901c8a5001c2881bc00203a622c0046,
  0x933ea100002880041ebca000c608546010000cc8030987f24010e08001510223f880de020ed401aa0816ecd00040881aa0800d2d005094846e77f0e8001e08904c006e152800002a199024000a029ce8000e0faf1c0076083dea90001b08012085f44f0000b48026080008b01d4e080720810b89002e0c8012080f8dd006568801e0c06ac0058080330705ddbc800e08001bb02e5d0805a080254b00ec148064c194c400d44b719c00f402ba640002080908b00f50080520b05740048273aec009601bae0009e0814da30009bc828801b63400300772ac00160833b230007f8802a08036d100df44800808048ef00116c801c0800e211b11f48104080044f05760480c00e8b340462080101f1a9360803a024d74001408002a5025954803c023bf4000408314db00014480080fbd44008e0801951002bc88024866eb001b60800ffd009b348048,
  0x748ec01380802d9d036d1484860801843122898801e080159b001734802c08020c5001bac80100478740002080724300b890800c8a9e980018d3d3c800360c4b5d9000004801201b8c8003408001cf035c708006080267b02d9e480540800b5120715c805c8e38bc0148080f0d900066c80620807f15000550802a08481450004ac801c080032900c2c4800805929c001608016af00a39880260e7d3c007c45042c003008004432059a4800c01a1cc0038a56934006408048310142d4807a08012290845808028080006b409a70816acb3aac04d401b8e4002809abe40024080025f08847c80368890b00042080032b00621c80140483d4003c08052ff00091c803c085264f000214800a3ef400008627a49c001e087251d00015880160800511077a9c801e5e8b7000126434c4008602efa0008e08ace40060080082900e0c480140803a2b004cf4805a,
  0x89f98007e18c89c001c080064d067cbc802a0a2b700050281950003c0dc708000a08018f500aadc801209d6e000180802b7b001350802013c5d000640802b3d000648801e0800fa7008d6c803c08000ad024ffc803614cdd80032080160721f4c4800a0804b590015f0805a080290502f42480320800b15004058803405505000a808573970002408048080043f0964b080b6080067f0389448028080793f00195c8078433ee4070a1fa7b000d8717dc000b808003fd008c70805a1e5ea4002401af7c001208003e5dd97f0803205326c003c0819ec500191c8054081e50b0004e480247442a40024086177500002c800a0d1a18001a08006d30026fc80040813af300224480364aade0005608061c900103c801c1a3d9c004e080014b08001c1022ce100260712ac0070080571300030c8044d3663c00785c6f2400e208022bd0ed078822e04eaa4015c,
  0x80614b016b24810808208a30006e4809c08068ef00e034800e059f00001008025bd001620801a0496c4003608059750016c080043b1c18000208098c90059ec80a80805ae500097c80c002a74c0012080cca7002cc08034072df800200800f250188d88808080254b06bf28808408004a90322808014080034754edb880040800a8501005080140804bb30006288010080006d08006a1030319004a0806f4d0017cc801008055e70069b4805408000df026484806e01a6500028d4bc800038c305f0004e080023908005090098b500160801dc500b38880360807e3500537c802c0800b9b0013e480180702f400de4f0f78001c08141af001320803802f090000c08038ff003278807608131e300015c804201a5080140050b8800cc094130038a039ebc041a830f38004cbd2c70005a080037112404480361a0b5000420593940012080050b592038800208ce47f000014801e080be7f0070a88018,
  0xba9a802723252bc001812110c003002d524001003cb34000206eff00076081984f0019bc800c081a7400020803a6d0003f8801c08069e3000c30804a0ba97c001c02256c002608003a1a8b038802a0311e4002a080170905c59080242bff48019c02f8b000de7e02640332b871b001200800b2d1117f0807208563b100004c804e3956f0003408059e3000678801e080857b0152dc80540808891002c64801a08007d306bf508004080244d0829f88038080161902a608821a3f7be4001265cca0004e08000a32257ec8032080151f001e20804208e965700001c8010080012508001af01287d0008080051103ccec8054080ede30004ac804e0801b25004b288094080007f08000c509a5c101745d9eb80426080c3e9003dbc8032281a08001c02283000665a3f24006e08173110002d8819275055400760800335080044f0120d90012080009d6019a48008908f240010,
  0x80015101c1b8806625a814003005bb84000c0806e0300ee5c807808004cf03096c80f80800515069bec80f4080097101b5c48026883c40001e0801ce103ac3c8016082da930000d8801208005fb02f814800c121c140014082b5d70001b480ba054080009a080132d3dc80c807a0800f0d0d79c880a00800425660b2882840801693005650849e0800e9505b7d4800a01be4000480802d3b00ee508062080127d0fe6b4800a92b2d8002c08002953d0100807e08004c100422c802801ff2c0054082e3c00800801b2f003c44807e080043f007d90800c08db57b000028805208001bb030b7c80082672e4000a0800b4702ffd0803c082cef90005288044bc96b0001608006170266c4809e0801de1003448802a595f9c000a080127101bc608030080006d08000830993010018080009d0695d08060081ebc9000db080ae07b0e40048080ace1000c84834408001cd07450480ee6b85c000960801ebb02cbec801805a8c400de,
  0x81fc0900007480100839ab1000234800c0800c8907b4bc804402959400520800371305c28804408006f1080092b002411028c081fc49001158813e2c925c002a3fe058006ca98510002a08000fb080014b0f963d0012100002fa0f51880020800a9900b2348016211fc80056a140a4000c0c583c003c13ec64005e08e3851000030808008006474f021083000801e7100cad0801e2301a4006608003e5252aa88210080033b0476f8803009d108002833cac8002408023350288f0808a0241ec001e08100b5000360803e02c0d4001c048ec4002408007eb001d64802a0801bd1000ff080ae0a1e74003227a0d000225ba274007a349b580012080059300325c805eaa72b80044063bf005f408187d9000d78816208001a5080040f00af550010080b58d00156c800e1efe680016082604700012c801209946800180802d610053888056080047f6fff4c802e6e70c00054,
  0x800c2f00e3cc80760941adf0000188048123e58005a082a6ad0000848024055cbc000804f23400885ac5c4000e08006cd1e1ff0800c080109d0049488048145798001c57ce7000d2080075717fdcc804a119288003608029d50a62a481ba0802d6500e718800e2ad574002e08000c124d92080260800083bf0bb4800c0800fe90035fc803c08003e501c78c80b2080016f11b6e0823a08195d1000a5c8488066cf4000c08018b300f514801e08005ab00d2c8805e07755c001a080958100cf58803c08018b90044208036200554009008002f901b37c8052080f60b004650800c08000710ab918800c0c9000000617127c007208007ed0065d080a409d2d45000008800a08024dd06e7b480486ab2c4003602a6d8000608008dd001fa4804808057d10038ac807460283c0016081248b002238802c2b18f0000603f58400040802c81002fdc806002187c00120801073003888800e,
  0xb5a0404380404ac011a0800295066540824608000a3080014b0251dd00c61d0c88000c09027000140a8d28001e1cdd8c000608005775268e080180b2c70003c038a2800061a4bcc000455370400387e55cc00120835e870000b080160803e65002bd4803e080f5990013488024adf4a000061354f400900804e190285a480607cafbc00762c6fb801e6084137b0000fc81f418d2a400062679b8004e2daf7c002408000d301577c80f68f376800a606e0dc00960800095080026b025081005c1c1378012c08fc9eb00001081c80b07a00006050714004c08000970a31c48014066bfc00180801421000bb48006068588005808002e300a6c88066080004924723c80120802659000a08801a08007130021dc804010632c000608019790553c8804e2df66c014a08095b900c3a8826a08617450000b482c608fa3fd0000288072,
  0x311f8003008003a900b7e882500add7800060800c2f073b3c803608003e500abf0801a08032cb0019ac80220800c6d07126880420806c7d000c24805a2f1c600024075ac8001e0801e4d01335c803202984800180801ead004838803408005291103a080aa08087a10072ec803608001a500fe20811808030df04d250804408015b5000b98856a0800355181054800c0d276c002a0801c1900218880ac080276b0675f0806c53f5380014080059fa87030805a0800aab02e5dc8070080480b00177c809208328670000c880281415b8001408006832d96a0802a8e1a1c005808007130a2c2480ea02f98800240800043610080801e045dbc0018086a181000114803008004e131137c801eba1ed8005c08042e30040c0801c0801c1300fb588026259004002a08015c100c2f88076049d04005c1a4f7c001c080006d1201ec80800275fc005a381c280072c5bd2400a808007bb12d1e480a0,
  0x8010510186988048080e177000238809c0803f37034c10804e7226b40066518218007c095218b0000308266094244000cbf8e3400c608000a302a9a0801008269bd000c0080560f904c001e01ca98005a0804a0f036b3c802217952000428ef56c001208043c70020b8800e083ffd70002fc804c0800c9d00603c8348b77fa4012211e6f0000a0b67e400741d5a14002e080006b46282880a80802e0700055882a219010c0154080032b0c1d6480f0080bc3300465c8008713234001e08000ad089ad08022080003d08003cb0d78bd00503f9dac00240800977088144804604b7f80008ac4f780024081e8870001a0806a43614c00d28674c8003c0d9ad000123ef67c00744013ec000a371eb0001a08007d301bddc802206ea48001a27dd8c0012080368b00c64081f608010210e0c7c814c080115f001f9c803c0802047000c0483de,
  0xe0778018208041ef0086d4804c080023300d41c800808ccc3700002c801608003778246a0804804bd50003c083b5d900010880321c19b400644fc0bc018c080ae4d000204843208041f903be5081be03787400041beb5c00b608004bd008540804c0800cb50021488018082c380054080279b062970803274a1f4000a08009f52f6b988014474e3000662cc57c00180806553007874807e5032280054080a79500223080541131c8000c0ec1d000dc0814b5b000528808604fc640006567200003c080554f0014c8801ccdbff0003e6dc16c001843168400ba080018509f290810e07f904009a080509300042080d8080015d080052f00b3110108080b30900126083740d2448006a08026830147b480800804b250004cc81b403d0d400ea0ce328003008042550008e88008052ef8004808001d3019d48801c08001cd0513308054478e1800c8,
  0x4bf254033408004cf02613c800803533c006a0801877000dc882041b4710001a627bcc00580800ae72c0a0c8048080f425002ae48020083a07b0004ac800c083b8db000044802403479c001c0809299011c3480020800b89151b20805208032350031bc806e0803413013de0802401b6c800105653680008207fb8001c080080f5f2e9080180db18000540a4ce800023d1594006606e308001c0800017080046324225100322143dc0022b9b548006208610e700003485d40590f4003037bcb4033c5b011c000208010030221e08006080029508004e100971d004008037f300d46480300800853002cc480140a01a400c608016bd00d24080283070b0001a080016f00af6c80540800a6f009fd4800408002f502ebb480500e1194001208bd26500002880360803c7100106c80062561b0001e64a474001608002a10102a8801a2956dc004208000e9029350807c,
  0x80042d04a58080200828ba70005c08042080041908007cd00391d00e8081453900048c801411da24003a08009772724f0800c08c9a7f00001880560801ac90166dc80060805083000580808a40b57402da01b04800e64d87a401ea0802353019038815e01e01c003a083648d00034880480800bfb1cb198801a080188f2323fc82500817983001b6c805a0803c9700951080aa5bc46c0022505f080014080152b105eb08006080a17d00aa8c808a314ad000ba04263400101ab56c00500e824c001637bc90017a0800071023424801801c74c013409154c025608007d300c0a880f80801d7b0031b8801008031f709df38805608023c900247c804818173c000608002bd02fe0080100b5da00024026fe8004449d170001008000a70338d080180803f0b002dc0802c0805afd00c5988034080008314ac00805a0800bcf0037d4805008004d505acdc802402577400580812c530010148218,
  0x80279b02a7c480280800cf100d32c8066080048b097ce0800c0800119080078b010b1900b40d806000120cde540074080b1f100196c8004082f3e300081c804e2867700048088ff21000060805c08080a500c0b8800a08b26c700009c804a01ab00000a1ea7dc0006080013308007790114610042080001311ac9c803008004d5037ca48018080023b02b7f4802a08045110294d8803016510800380803dcf0006f8802e081ff6f000084801408005cb00a4e48018080d0ab000764802a7044a0005a04315c008e0275d0014608021d70048a4801e0814b49000278801647430c00320809841002cd880720800b9b032e948166cae37802dc0800167084270809c0802cef04a80882c4d8cc3000683c0e800010080040f08004c1003f6100d4081961f001d3880a804f7780054080008b080067903bcc1000c0872a39000058801c0800851009810800808057d101cde0801c0800d136c6c78801a15731c001e08079930135e88012068c44000a,
  0x8005db0087c0803e080081501409c808a0800a810256f080820843e37000414800c080043f02d7ec80443c0554007e0896233000070804c03bf28020cba2260058c0c8658000c080010f4efed08020080164503a0108082c490a4008c0cad5c00660800a971eb3788028080430f000a68802c08001b709052080040fb5c800320800bdd037d7480663742d80012080276d09668c80060258f800606d8ec8012a1a8884003c08066eb00228c80c0085e39700005480423bfad800020803a15000ff4804608002ab03bbf8809ccee9e000503aeb000016080001182bdec808c342d940072080e96900080880ea46bddc0082080358d0192008006a5b94c00322bbdf00028080094f0072c0806c03f1f8002a08003b3080040f006fe5001a14b360002a0cbeb9900000480062aa28000a602e71c002c080d103004a3c802a040948001c080045d08005cb003c31070a,
  0x7e6594005c611a1c00be08002830595c88152183a1c014e0800511004158814008009ad044c68803a09a45ad00000c802008048f700129480180800da3001b2c80100802e010082448006080204d00070880cc08002b308c1c080720810799001ac482b8080002b12dac481940807c490013b4805466ab7c00460802051009b708014081c8350002c880c608008ef4004fc803412123c00ba0814c63000180805a0811e1b0001148002080844f0002088118080076d686f2881a60800b65056d2c801003252c00900a00e6900000c8038a720ac003607e9d0006049a0b0002a080033d0c484c80344afebc00920800ef9001b1080a608029ab0d90ec84b8080121f157dd4811870680c00085c79ac006c039fec00160818ebf0002d0803e080059f00b44c8046032e9800480c8538001a0801c8b0017d48034080247d0b80bc8096081d8bb000090800c0801b83000b28801e08002ab661f44800e08108430003408040,
  0x800fd30432a8803203c6bc00280f2a8400b4080059308e8cc800693ed60002a081cdcb0001ec8096080019908003d10125a100240800337013b488006086050b000084807e913e300018080417b01ae20801a08003a10394f480a80806c970077d4803c08039a10070fc801008016af0298d4802c08012531068948070080038f09333c85761d532000420801cf30012cc802cae3acc00060800059047b188018080dd87000838800408001a30800355018e410062082012b0001cc807008026ad019aac804e080013915888080aaa5a8ac00b2082605d0002e88006368e440026080017f2aca90800a0ac8cc0048b5f2240038082825f0003ac819e04fde001020800bb792e9dc801c080374900bacc80c6080453100e3b880c21d812c027c080038b080051700eb4d009a08012b501d95880aa25cbec006c0808dcb001dec801808001eb43fde48046746340003c3d42c8001e080004908f814808a720048001208018b9168294803c,
  0x5f0dfc000c080003b2be504801e867af8008c14ac10006631b0040042080017f07bd408066080051b002e3c80300d5fd40072080122901f030804e0808f2d0003ec804808008bf002bdc803c08017630165648018080071f0ee9848004080016f0287dc80140dd4ac00461fbde000560873427000034808e0825aef000348808c080003b08001bb126c41006c08001c9011d9881f86d467802503e42580018080314b01c788803202431c01f608000e308001af03b8f9002a080a8c100087c80241bd6ec00561457f0002808006df01c2c0806c081093d000198800808056d5004fd8801c080013700ba60800c0230280008080f7bb004978800c08002bd00c9e0810c08080ab0015d880363c08f400080398b4002aa64278000c01e020005808002d701809081f40803d790530c8824c081ee1b00109084380801a870274c080040800a7f00fa68800e08027a701d1f4803408005810c06fc802008020770028348016,
  0x46a4c00620800293080036d00d841000c0322d8004208aae3900001c804608001a33e93b8800e045794001e01c4c0001e0420dc0046080015b17c3b8802634f3640004a3304400867ffb88003c027760002a085ed89000064803652b62001260804ecd0129d482ac080654b00073c814808332bd0000b48186b3c5e0008c0824be10005c8806c4858100028028c20000e102a5400a8119b94012a48d560000e05e34c000c080108500335c801001af7c008a12f70800ae08845770000248002080074f005d58800a08039b303fc0c80180366e401d608016db009ab8802ab3c6bc000404260c001e0b7db0005a0806bbd009abc8210080f02f001ddc8012280668001408000b304a6f08094080008b02278883e408009efaa1b40819e985944000608041210010f88038082c909000a78800c0c40f0002a08073e50113248010,
  0x4983d8000808f42800063259dc0054031ff40306d6cac8003401ff2001581bd850014a0800e2707c37c805e080317f0037208012080007f08003d70cd71d00500800049080006503b18d40b4080201d08a05c801601f5d800207c09b80024149b00005e0800859a1580c8026081003f00180881029d94140012080b7a90002908016bc44a4008408063d900168c8012037de800c8b7a4a8021a13689c011c0808717001a9c811808000e508001b10cc0e5006c08001d3080034700c42d0036081e925000af8826a08000c10201cc815c083f03500003c800c02f3f40002087792100002080220800a57d20d14807808010f32e8b04810408011f50af26480baa641d0003a031ee4003e4228c00012019f4c000a0b9418003806eb480006053ec4003608006d3051520804808002d70879b080fa4369bc035a0806b230164e8801808006fb031c08801208028810019148048,
  0x6bd3c00660816c6300297080300a023000540807e470012a8804e22560c00140d337c03c00805a1702828c80842d3f8c000438000030800017a194fd4024c40e5400bc66545c001c080094f35b164812e0801459000e008028194e50003eaa19ec004252b070001872c280004008038a701440080d20819bb90000cc810413da4c012c08022e102d46c8006315170003a487df4001e080fd2b002f40801207aea4007201da4800140801d350277d0802408ada5b000028801c55bd5000ba08030fd00399c804e0d66800048064bf003a80800049039c6081f80839925000270801e032d240018081900700143480500800abd117d5480a008030010a851c801805910c003e0800161048268803c0f50c0002403eb48007c020100013203ac1400b60800137019130809c335e48002a3eda64003a5ed1f0000c,
  0x27a5c000608000df112a10805a08065f3001eb4806c1e2ff4003608026d500cee88030083235d0004388012025584003c33993c007a080048b00e6c8800408004d50037e0800e27c13400280800329004c8c805ca7eaa4001601b4b0001e08006bb3e430c8024080432700708c803e8ca5f0001c08005990c742880180809733000fd8801e08189dd0010ec80420824e950005e880b4080028d006300801a0221d400880800043045eac806c08009a3011064803808176f5001034807c298e240006080008b0266708062081e25700013c80161de6800080469e80016e082261f0006ec836c080092b672e3c80f608176930000a082ee080021d01b094800a04e930002004e730003416a6b80012138504006031512c000e0ca9d80070088b71b0000d88012080057700ec1c8002081f7690007c08046075a8c00080577f4001c0804645000d5c803006f72c0048,
  0x8293b70001b48016038388006e08012b30d253c822008c045500005484ce0813405000630802c0da378002e0800a61044e1480087d49dc00060800833022a8080163e2b3c000e08092410005a880643f4d70001a08cc725000014801e0800a3d004600804608003df341bec804446d30c0004066c6c009e080033508004a3006479001806e678004ebd13c4001c080038b13e3cc801e08003d108005cb0090d9000c25ab5000b0479530005a0e72ec001605c2b0003e08000d30800191020445001c08009070a143c80080803c8501f8448052084593d000078809816f3d8001c08002e301be40804408d15df00008880a008078070077b8805c083b09f000140802808004cf00dc508050089e135000050805a080763d016b34800c1b73cc01e03dee3c012c0800d8100133483a86a31fc00f00278b4004ca2b63400060802b8d0150188018026ec8007408000610e9c0080fc08038c9000b788016,
  0x800293012fa0818601eb84003608003f50fb828801609c204d00000c804208001750800199086bc900f208001a3034ad4802404f964002e080007f0800449021a510018026a000048173310011005341000d244353c01f20803085013358826e0801d5d000954807a08001cf0cdfb8806c0ba0a0001e08020a100e0fc8028c810e40048262fd400180cdd7c0038342ae4002e08000fb16e108800208010b1001dfc802e27c168000604398c006802b42400240cc3021000004806a08000a301e2d0800e0801a8700088c817801b6fc00a4074d1c000a16c33800905aad8806c61b990c006e08003a10679c0801220bf0c001208110870002388018069038000c0804bbf001870804014c1f0001a51ba8c001c18a44c00440800745005d34800408331c30001d48050080015b01e694802e15fa6800845d2e5001866d2ec40038,
  0x750c3000060939c130000248014080464303e72c80347b260400b4086574015c051dd401ce0805fbd00151882ee0813ceb003e1c80a44941dc004c080122b00210c80440867c7b00007c800628d39800240802eb1000640809008017f30b5660809a0800d030138b480f008033ad008c34803c0800a7f04944c803e047428005a4ac9b4000a08076df006f908002080e2d300013c806608009597b6800802808009070a1bb08056023b54004008010210119dc804a0802ccf000790802a22fc5401740801a69015994826e0b9ce80596083331700043c8054044fe400340801709002364800e0800199079e80802e0800025080025f5d2a3d00080800565028a748018080c6b9000454800a0806b11000cf0801a0310b4004608006df002190801801b6600026080092fb8fcf480ca08000d3080044301e60100440801ecb02feb8801c08002410357c0800e080022d08002870307cd001e08727800708bab08009c1ad33000f8,
  0xb43760008208005990350dc80540822f030012b480421dab100030080189b0099308008353540003a0344940048080033d075d14800c0aa79ab00000c804e7ecf48000e39d18c002208030370058c880241f7e200006081de810000b4804a3199400018080038f036eb0801e0805e2700151c80060801fd306f638804c080118d00ad70801e08001eb027e34801e0800d13009ee88026081e43100018480700803fcd00b3c480140802ea300489480de0807e790018e88016080116f0011dc807e080074b05b6808012080149f00207c806061cdf40266080092304877083c008f3dbb00001080e84f4e800080275c80001008000a30b53e0824c6009d80060053628001e083131b00015c800c039864000208024cb0afa90801c0805413001f68803220658400720815f850008b080120800fb50033ec800c080010102546c801214c1b00076074acc00a4088b21f00005c805a0f61e8001c,
  0xde23c00160808a0b000438800c0800409009a8080307c2ea00026601da40006713378007c0800611002f70802a02e464002c04ac84004602eed8001401df30001805224000ca7d52e401b008005b301ce3c810403c25c005a080bcff002570827404111801700802309004f5880460800b2300d7f480ba0806341003eb881f80800e592c608880740ce5d0005a833714001202da5800640802a6b060a508002080028159ce4c80540daf2c000408107e7000414802a0801c1904ae0880440a9cc0004e080011b0800377015005003c02964400460c5b20006e89411c004007493400c241c5c001f60800223015edc833e080023308002d700cd290030080050301638880060800241ccbe84800608000e9830ae080400850eff00036080060339b4002611d8f800be0800823001e84807408198c0036080c15b000158806608001c901246c8306,
  0x80170f035b6880120c3654004401f0ac000608061090015b0801c080132d0062b8816a02708c0024488a1400160270900030080001108002ef146c7100020808f53002584801e09bcb000a6080007f08000bfc0282d00141139bc00dc3a9d9401a0200e34007cc2b944002a198e580032080166f3061dc800c7e10ac00d20c1df8002a07a71c0058087505500006c8024081045d0000fc800e0800397664550801e08168e3000bbc83483417ac0088075c0c00900808acd0001ec80266b29e800e803d698006e190694000a085ac9d0000a88014080148d01858080880800cc700bfd080423d29fc002c046e8c005e03b2080008080fcfb001a6881a4080199902558082982d2d9000063995f40054080049d63e67c801e04e360006008091bd004920804408555a30000388060105548004c08280570003c080ea081247500135c8194,
  0x179688007408672ad0000408058d23ff0003808b382700002080cc08005d10542d8806c0451f0004e080020b01b8bc805e39fe580014080089f0080b0802a080d8cd0006c480360802383004ff080180800bdd002140803008b7dc30000a080540802cb70027e88022080010d01a13c804a081ee1100022080480800e75009c70821c080031d0e676881de0800029080003bae70d5006e3b078000e2063ef4000e080024b067be0803a023c1c000208005270043e8808a081b9f7000c1c8018080045d004a8c8004044c7c002a08015cd0b8d5880c6044244001802c124000c0805567007374808a555de0004808008f50079b0804a85cbac005e080032b0b2bc082120803b21004bec81c202b238004c0800167080018d0e6b810024080134503691880248d54f000180800d550018c0801e0fc294000e9f831800180807e0500bcc88012080071f0046dc805a03ade00076082662f00090c811a080077924f54084bc,
  0x8011470043ac800a083e1e50005e8803c0af3e000f0080010d0800239013981003208079b100047c80f02fd83c022c0801855006ad4802408018430021fc805c08249e9000674808e0eab5804b809fc7c50000088154085150f00003080080803c89002c60802208008cb01dae48024081731b0000b4801e0804e1d0057a880140801b31006130807808004434586c0802808001c91d3850800e08005db00ea5c80280805c0f0006fc803c08029e300069c80060800125142f80803e0802c41003fa4800a08019cf0026108030255d50003c03d338007a5eeb4400061fd5a8004808000ef04490880283359280126046a7c006809120400b45bb9bc009c0c80caf00000480060800449014050805e5c730c00ea0a4520054c3b1c78022e080ba2900054c80020891d3b0000388012080455500059c800c080035f133c84801008000a707344c808a0861f1500013880d402bcf000280cfa80000e059464005e,
  0x8011fb1ad66880060825807000d24809a208e78010e0299c403a887a3bc0066c4e1e000484ad810003202572c003028288c001c08058d500a8cc801808030e50034d4813208003055dccc080023df61c010e080013300c7608018060710001808005650100c0805a9a2dac00180802bf900c88480240800c77009454805408001b70f94c4800a1677d8001a058edc00100803457003d8c803608000e9015b28804a844b7400a208001190834408022955a7c00ae07d160037a08a210f00005c813e02acb002b208387bf000064803008026dd02e9ac80100800515038f1c80060807a150003c0800c09198df0000488024080958100b7608048054330004e080e7910005f4808c0800f0d014a1c800450388c00027a173000640477d8001e0a40dc0050083a8890000bc8046080977f004da0809e0b3b04002808001d34374e480300800dd500df5c8044,
  0x1c9d4001408002f909aa84803a08000bf15c57080aa0800955008cb485be0801e4f003340809007ff60004c08000c7080015115bf590078080013308001a3011e69006c94c440001a02c39c00966834200030154a8000343d6ea8003608001df74b4c4807408006411534dc801c0b44a400062bfc800072080041900ac7480303881dc000e0809d2d00026080100800595024900801238dec4003c18000079f165cc00c19959c011a08001bb008538802604202c000a06ff180012058c44000e0803dbb0019b880341cdb50000808005110c9b00802802d9f0004e080031d50f06481761da658000a069624004e0802629077d1883da105e54008eb704f80212083c8b700024480360b97b8002e0a772400020f4c58000a08016750078cc802a0800b93258cf080066d158c000864c48c000612edb8007608360430001d48032,
  0x3371c003c0800481007c948004080dbeb000174808c4fa50c004608000c1080015b45336100543a7808003808047a500e1588034085b6000540800c6d401838811c08092c500034080840860f47000028801209a107f00001c80460800d1f00439880720802173000b348032058040006408001f7008aa8814a0800b57002e5c81be0c554801120800bc300d4ac80125078a0003c0800269158ad8806c087309300003080506beab00048080001708002091ae1e1000acdc8b4002a3800280002090fc0100004c801e29877800460836c3d00039c807e08001673b6550819408008ad003b6881a22daaac002a080008b058d10800804d5a00028895e3001be080280700182c805405d824005810b6fc003e080384b05bd00802a03309400040800083080029502efbd00900804505001494802608408c700011880040cba90001a08050a100049c80120f4028002e0803e4100b2bc805003e6540058,
  0x8006ad00638480da02b0c004067e9654000808407c900016c801e0d6f5800480800151027268809a08015cd0030b480080e10c4002a08003c70136c08004093eb1b000018807e07c35c0036202410010808005b300a5c080e4400b78004a08019310054dc8054083cfd300005c800a08080c900037880200800cb900aac880300803fd3047f38801006472801760800f7f00a4e482620802cff006ca881280938a8006a08009fd0a116c80500a13ec00120802ea50049f0808e66ed9c000e713578003a080c8ef00543c81e8922ebc000c080afab00040c817e080060d0582c081082aa4d000240802f830367f88008084516f00047880e2102d140014118c54002286c23800060800065080033503104500202ed2f4000c08006fb1ee79480480800d4f00274480645dbbd401ca08026530006f88514080649300135080081ffae0001e08000df01183c8028488d0c0068,
  0x929ca900001c80580800d850081248080087e6050000448066080002908000c742e78100040800f7f384a9880500804f3f000b38802e080006d05150480202b6ff4002810b84c001e0201f0000c5f25180080080898101296880165bb354004e08013df00657080620806aa3004de48034080131901779c8012080001d080006b2b8181009604aa24001208009f5109cb08066020904001e0800b236c8928805a050c1c00621cf91001120839a790003b4800608009eb00468080de07c3bc0044082ba4500075480663009d00208085bad70001e082420b7bb0f0000048066642c10001848d2e000400800be10019e0801a1a120c0216080336b0067008126080588d0032d4801605365800120727d4001e0802f2700ca68801e08005ad004aac80600800209086bd480420801aa700c2e88050245278001e085c68d00002c806a03a45800301d8e48003c08010fd502b60802a09095d300003c81ec,
  0x8007730065c480d23c92e800087319c8003c02b570000cd15e0800060bde87d0000048078086060700003480400811767000324803c0882be90000848012080804b00df20800e08105a1003d24801208026ef03b8a0801e082653300011c804c0807e790009e4800208014bd002648806c08004194a7610803405e1280036080013d05565c8038093851500001480a203fcb800f0ba960806ea080c27b00434c81565df2380036bb045c00460800727007d70802008000e32aa5d080365d0c4400220802b4f000de0803626f184007e217ab8001a0808af10051ec804608019a902605880060801db3002724804e080059900b670802a08010f10249b4801e02f580000c0800047080028d1e41b9003c08059b1000330802a080f45500014480ea04879800380d08280058081280b001368801a46bfac001608004e12e6d28800208002510081ac801c085836f00003c803c0240cc012208004550086b087aa,
  0x8000df03370c800c0801ca5002d44800c081a8570005a4805439927400181214e40052518e08005617aafc01ae3b0c4006cc080011b1c171880260c313e30000048070080006708000f1178c5d004808013d90017648038080015d08004930271cd00240811d4d00012480360800773001ee8801008001df0d98a8803002b60800024de9e4002408001eb009cf480660948751000010807004a0d00008dc9fc000460800083080008b2a8fad00083784940028073794004404091c00240800a9900163c80120800335677c60804c5b0e180066c52704012203c0c80018059a080012cf3d040082080006108001670356a102be08017cb040fbc801a0800d130d72d085ac9e7e180016080472300db8480260800647009fa0801208018b9008084801e1f7480000c04db28001c080003b08000610a3a71001e080022d0f756c801208169a500027080060bd264000eb31d58008495c7200052,
  0x802ec304fc00801096ea600002095ef40070088a10700002480540831cc30004bc80988ab8e400183912a400300802149000f5c80461d4948005a0800fb50013d480c6277d8800ead30a94009e08027e301883880c03507e800f629613400d2085841b0002088022080305909dd04804208028d502fb2080360867c630000e4808a080146f057d20802a032f1c00083a57c4001c5100cc000e080bb43003e68800408003fb009ae080d4080006508000e31d3009003608b475100001c8004080136700480c808405597400320800ae506416880300801a2f0d2338805e08041090007a482d637e9300092148c7c005808bb3ed0000548258080119b02031c81d6080201b03b6e0806c0832b1b000208807201d84c000a08039410052b080440802a1d04c76880466a4d6c00480800d2b0344648108084d9a100009c800c0800295007404802a080083f0c54f08012081598f002f94804a4a85b80042,
  0x8003cb075f088018baac78000401ba2000660233ac00180805975019764803808069bb00a834801c1418dc00320800b470f2d68801e080050927dfac8006248050003a08015d70b6a3c802603ef30003c04ec2800180800923080a28807c0805b67002610800e0801609001c1c8012073ff000481ff3a00070080112d06fc0080621a0bb4001605bcb0002c044b18016c27ae6002f608001df008c3c8022375150004a03e024001ed2a3600108021fd00010897b10003c080013900de18803815fef8013002ce68017c47fed0022c04141800060801af305f9c4806e5845300022ca12ec0026080017f08004a3016be10028080031d7df670801e033864007a080055d002ce080100fc300000249e124000608013af000d3080060800e8701ad2c801e1ea798002808074b9007c9880cc0804ad50023408560,
  0xc7bf400181eb77400523a0b90002602714c003408000a30be344807408007ed00373c8090085d053000254848601b0e801ce11dca40114159dac008208001cd0826e0804404d2a8002808051f70045788002036c2c00661d5a68003467c1700108080135d0032408020080003d2a6200803a0ec31c000e358d30003408019b500fcd88054059d60002402d64800900ce268002a08001bb54cfcc80a801b35400cc0800a5700d4dc81100821ad50001e4811e08001df0d74608044080be5b001ca8802e36297c00300919d4009c08397c016e08000a338050882d6086051b0000b48008034874000617efc000c611bfc400300a0a3c0012080357b001370800a08026ef008574802016510c000a0800277a20eb882760800133024b948008089514f00001c802a08005cf01bd28803604fa3c007e0800f0b0dc910803c,
  0x800223006f0c80120802737001f20805a4c8c0c000c1a040c00140858cf7000034803acbdb28000c12ca2000782917500018080010707de80800c3e6b38003609c4bc00322e9b080006081be290000dc803c08002f9080057700d0fd000a080015b078f00800c0800c3107e3488006081adf5000dec80840d488c00020e5e100046191e4400600800f25000f24800c0812c95000e4c80307b075c0056d5d460003a080049d02ec4480ce0a0fa7f000010802e08047890158ac803c0800175012204811408018d10830f48084d70394005a08022e100364886f008039a1002778800c8d8e20003e080259f0008bc804c1c0be4000e0805d9500353080600501100034080098901d448801808015c5046a88804208005a72be33c80200800d3d018fdc80282d4cec00740802345092ee4802a080e1ad0003e880540801297001fa0801e36ac0c0024023b7c002a31cac80042,
  0x800397081eac802005cf8c004608139d5000d80808a0800685006c0c8012327ee800b6080263501426c80b2082920f0002e880a4080d8370005908006339764005e080036d08003fd00c589003008001cf4b72d8803e0812bd1001dfc8052080328006808022630048b880b80801b830008b880920ddd5c00460be7e800ae13aab400b40802303002eec802a05efe00026131254026a08005d50413c082200807967014e808198022ad00006081095d000684803ea9d0080004105840002c0ec63800701bbef8003208005997938bc805a0803ba50686f0803601b44c003c020354001e029e90006c08161fb0013a880fc5e2c8000460843d5700017480120839eb1000330800c5a3c180068067808000a0cdcec007e11e6380060080083f0052f881d6080170f003214853408008530fc5cc812c080021d016ce48016080003b963d8080144dce88000a,
  0x371dc003c1e8d9c002008c042100001481c21490b0018a08003f106c57c802c080fa9900010c805e08000ef012588803803215802520baed400065e62380064081be8f0004e0800c0803f0b00142880480801c990031988060aad76800329174c4002201de5000500209b0000a4c4574004231f0c8002a0ee8540314aa2604011433682c013c080f1070007bc80440801a0300824c80060c7b98001c02685000840b7ac800440801cf30308208034023778007e0813f6d001a7c8030521a6c005007a204014e0800e5d0065a080080800209bc5d9080400803a5100bcd08074080137b02ba48800c08b6d00028080dcd30015c0800c083350f00064880d20604d400da5ee71002be0802abb000cf4837e080139d07bd58809608015c5000de48018033a94001026aedc001e0800167052320800e08002ef01c9f4801c,
  0x800955048804806e080eadf00056080e443569803820a79ac0056080006108000670556e9007204ac1400045d939c002a122538002c0800ec30a36d08010080047f01fe9080426e5e24005a04ec78002a0a7154001e0801ca3153b88830826d218022c069cc000085d235000120852ca3000064800a0216d8002c08007f72d9b60801e080032b0f2744800608013910c4b0880160800b2903ba6c806e953a50006023c8d0001e202bec007ea23bf80196080e0350003fc801e08053ab005af0804e137d54002a0800137124800802a08b37400922288d8015608006fb005104813e01a3e000161ab134002a081fd870002a080ba08003df01152c806e080375d00925081260800823004b74808e081a465000c4882060801591002024808408055390097c4804008f0115000024800c5ed814004e3617a0001e63d88400020800f4f1bce20803a,
  0x8014b70073a4803e083c827000050803454e1a8006202c614000a06eeb000265d8654006a08001e70ed330806808006fb01b8608006080132d001b14801c08072770013148014023074001e08067370031e88024296ed001a808055ed004020840808024df005c7080540800e35015f48834e09a4f4002c0819a1b00040c809032f98400064c3e380006ae094c00040800a8b00f15c800e123f98001208012970039bc804e0c48080028082190b00013880ea083d3af00009c8008500884003c0800a7b025d14801c0800097080022d0ee5550038a8ed4c000a086194b00003080240451c8045008bd7b5000048801e5fa5040012023ad8001ad7695c003c080078d054b5480ae62392003b20601d4001a158d3800400800a3dcda1a8800c080108703147080020800a490030a480281cb05400140b80e4004e08176f3000938805a08024af00c1348034,
  0x800a1f010cd4808a0800e1d49b6d88014080051108b4b081ba100002b1275b4803e042e60021c08001750189b882622817e4016e08103e1000f188068080eee10049588034023a30001a02cbdc001e96c760000a0800283080033b00b78500120800493010e488074243e0000420a585c004032660400324e56f800220800f595b569c804226b11001ee48e35400844ea82c001608de40000201ccac003a08165650000a88048b1b2080146091a1400ee07d01001a0082450b00047080d0ca197001e80800a8b68d26082380800851142470800c755058000808001510702b8801e08015b50051ec807002a24c001208002570bc35880140800c9d001be08042080ac9d0099dc800a080429d0005b8801e082411f00018c802c0802d610b47ac807c5a91ec006008097d30047ac80c20802c2300fd88834608005770793ec80020800c2f0230a8802a0b123c0004,
  0x8000890930fc8006bbc818000c0823a5b0000f08026168704005e02725801a075f6680004080682d0194a080bc080223900b4288082080970d00021c81e2081824d001120803c080160f0af828806408011f500f0608026055b040012270850001686b35c0014082d845000064801ca80aec001a080394d008530802839c2a0001e08005650140348062080004304e3a080a638946c004a08014d51b4a80844e623bd40006023898005c142d2000460e99040002080011914273080640bd16800b008012af025f58812606fa24029415cd840004080d26100447c80366cc180008c085cb8002a08608bd00002c802403f304008e0803d9d007fb08008080025902f9e080223a581c003c025a64000e2f70680010d58868000618a344000808020c301a08480220800b57001e18801e080276d00bdcc804408008150091dc80dc,
  0x2a1500164071c0800900800fad002ed8817408070ff003760807c05dc48001808022850352f880060a8d44018208732e5000068803608051a10075ec80820800db705e4b880c808013d91f5278801608016070134ac803c0800aab005b2c800c08017cb0055a4805a19dc58008a2c2a0400020800955008aa08228073990000408005811fa4a88054029760005c0804b0b00cb788022081a1970000cc800c08002dd06048c803608010f10331e080e6080ad5300146c804e08013bb09c9e8806615f23c00100816789000294801e0339f0005a08005db0043bc800c0a75a400c608001a30163c881740ccf9000ba01ba8c000e0e6d40004201ecc4005e100007f356d008038d615100036080132700a96c801086a714003c14ec4400a2080011b03a728802a0c1c74007406a0240046209e8004460365bc00fc0ba59c00241082cc0070,
  0x2e57980008373e38001609036c00804b8554000c08010f1040ccc80163b8a28004808013ed00439880500800565094c588010080064d05e6c88036080035b1a2e84801e08197830000c08056351e0c00460800f47070968802a06f804007a059440000608d6f9f00001480900868f3900004c81d4b80244044a08159130000c880a06c15d8025a0403fc003c08640400880ad58eb00000c8074168ee4000a08006f125a8e080060fe934004e08028810238c8800601c4dc002c02ecf4002204e5d0001208003fd04d364801208042050003a880540801a89062220801a1d38f400ba025298002201e57c003e98d0c8001c080010f254100800205116c0016081331f0001508030080049d6b00d081340ebdf8008808000c501540881760800b112187c48174106d8c007045393c001a150bb000c0080013309f4708070,
  0x612cd8000e1fedcc007e07457000069f3f7c0042080040700af00803a080150b0022bc809611f2e000240b1498004208018fd001a0480208a296c006a05dd800018081bae7000090801e0801871130dac8258080156b018dd481349681c402e208957800d80801279104608807c08107a5001a70828e0800e270056ac800c55fa7c0018080990d001ddc800c09ec64000803cb44003408000c508003cb05d3cd004a01a218001c0fa3500024118ab8000e08001eb05c9b4809608054f7005d40804230f4dc005a08002691b48b8800615bec4006003210401080801e6d0029e48088021ffc006c03269400141d74e400281faa9c003208006a1008de880160800469112e0c8036080010d080010f01a0d106680481000060080260f00c440803a2c385c002a03f04800140807825001bd0803a0579b4001408002a100d2f4817e,
  0x80f0e90003f480243567bc010c0b8be4005a082b6e1000b1080de080122b00bb2c80da36760000420474c401aa081631f00177880765268b4006005ec74000e0c03200034080003d3bede880c64c6e6c022e0802e93002a308234080038b00a1e8800808016f70102b880dc28dfa0000c8bb7c800060803127040fec800e1b30e0001c14eff8000208266890000a480e205ffa0000c08001b737984880202bf738003c080b963000dd080820800a490043a4802c0256b4000c0a8e44003002875c00ba08091bd00120880b20213fc01400800083027dc4805208000b5021900882a0801f3906d3ac801e08001fd254050800601dd1c00040489e4007e557760002c0800ffb065a58802e0ae7a400120801d990014e8800208029650006a48046080d727000e88801408018eb015e5080280801feb001680802c44544800105748d80030,
  0x800cb905d910805a5418ec008e0800139048c6080780829fff0000f080120800301009a2c805034f11400ba0806fcb009938802e08001bb01bfe4841c0801763009adc80460f5fe800120808587000294806e64a9380028080006d0215e880360800b110162b4809c080e2c900074480120200400024080020b013278800e08006075c165c804824796c001c08003b9008ed4801a0818d9d0000e0801c080065501e4f8800c08202810016b0808a0807e4700aa0480240800de72f951480540805111000e6480482189ac0012095661700001880b6082ce8700005c8012036208000a080017b0944dc80840803b5f00195c806e476570006c0800ffd56de78807608003a905e1dc83c808061090149e481b00800fd12a826c8036580f1000220802f75001584800e064150002e04b60c0020081aeb5000a6480280803a63000564802a0801237001410807ec4a454003c10000952ae154800e0803f7900908080280ec7f00056,
  0x1d2bc000e106fe8000c08006b9869600808201d79c000802606c00242ee8cc014ecf5598000c0800443090810801808037f101a340807408000e9080017b027f9900be4bea6c00f823be7c0042019f58002a23c0e4000408074fb00105c808608002f940a080802a080006702b71480481e98a400480801eef0011fc84d80800f470296ac80240801d7b038f04800c16cfbc001e0800d3f0930c0800c0803541031f688056091010d000014802a082888002e08035bd000e7c80202cd9a400dc82ebdc027608004a3007788808408001bb01c92080da0803103004b64803a963468004a14bfc400520807b7700e700800e0800f6700c6f4801e08001d3307a6880480802abb0894b8809608235c70003d4801208080db0001e8801e0800d8532e6cc804011346c001208079930076988002082bad700029c80be08006417dab58807a024034004008063c100b484803208025f900edb082d0,
  0x17916c0048080158f0f378c802a01a1780012080dc7b003c3c803c0801fd3002c4c8048080078d7f608c800c08003970b583c80bc0800fbb00379c805808001b10800277050335010e0801a2d029d6081161cd56c00c40800265036cb4805408013ed0039cc807e08ceca10000488090080011b17eb18805c05ba900016080768b000cb4808a0801ec5020850800e119674012008041bd00074c8042030910002a0b4d0c005408002dd00943c802801d9940104080229103202c8012080061f00a7488198274e58017a4c240400a63566b8005008006530ee7f8801c080003d06def080780803ec50307e080328665c4001c080030500675c8018115fa4001e08016390983e8810808010390664c881260d9e84029c06e21c0016080f743003a68801e080137b002a0c8048082d56b0001448018080b4e300098480b4c89a5400f208719000b20803feb015954801e080029303b2508014025898000a,
  0x806ff5008950800408022ed0040f8802008036ad0006b8807c08083e9001230804208092cb00369c801408007551c2e74808a0808fb70054d081a4080024102fb888034888d8000980809a750003d080420804e67000b2480363f602000160931bc007208002a5046a10816208152b70002dc8050085ad4500013480d008003d11123bc81ee11be70021010597000160801ff3001a64810a08001b141c17080460800ddb020454804e0814791001ed8800e0807d3b017824801c353cac005a08001070c6a2080300839bef00018080321a31d4000a01d838000c26f070001808019cf001d40803c023a48016401a68001a2913be4007ac2d87800220964fd5000024803008006bb01a1fc800608002a1116508800e0e45ec00d002423400621747a80018189d28003c0800d21015bf084f808058bd00ab80818608008152ed494803a080018500bd008026080012500e3bc801e310da80076,
  0x8002cf005924801e080013708002a101f5b900120800fd90114bc805e08061390049f8805008b8a4100005880060802b4b0013648010080003b970a34805a0ca4880068099578004c080063d80bd10854e080071f1f7324805a0802141059ea0800c032d88001c78c69000440832f510001b88048080158f02db4880128d1724005a7fc4200096080a6c100399480700971c8900000c804208004c7005a30802408001cf0142688026080371b000afc801c08013af00102c807a02917000941b4068017a02e3d400aa2f8ba0007008001c900ce408014b556f80018080001f3f3ad8801c0b2bf0001e5eaea401b0082538b00024c822e042b28012c5cf0a0006221ada4006408000ad080045d046015000e4262f8000601a914006408224a5000b7c8068080223900713c80420802fe703d31081423a1db4006e0800059039e30802808061f10067e08014081b181000128805a055b44002a,
  0x815ffb0002b8803c0fe40001269a9bfc002012a7bc005422bdc400f62ca460002202751c000e080078d00238080065fdcec00160807f5b00a2a88068080aee30002c88022056b2c000e1ba3880024417430009c0213c800b21ec96c016808029d700a94481d6080035b05235883a8ae68780016080048b004434802a07ab08002025a9a800420813a5900010480045bd61c004208005570453a8803c080037303b6a080183443d0003018d830001208006d91fc944800e0800cf101ce50802e080064d0d8cfc804ad8ce60013c086f77b000168807a098917b00001c80b20801c99004a1080320800c6104fa2480720e0db80054080ff5b000c2081ce633d640094085daa90000548122080102b0262d880f408010f30ee41082d608003f137f6ec80600805e27026a2480ba080003b08000c50ef9710012080133703f9248014110dd400463a9a280002,
  0x8002b305453480260262b8003c08022630d7620809c570c9800fc369d90000c07a5d800e2026e8c001a0d366000a013c1a0028ed94f340246080002908001910a3bd90026081e1bb00068c8078164cec0010081be690009cc8030164fdc002a5ee01800260800409004184801e0e9960002808008a5174ab0802001c130004e0cc11c003c0803775008f6c8334080002b05c96481020800c73154230800c06e35800440800269066530800c08436490002c8801e23bb4c00240874a4900003480fc44195c00dc19fc440126c1f068018c08002a50074408050080092f0a69a0804eb2ee0c004208017951fa48080040800a6f063048803804be98002436664001c60a38fc0144075b4c00e608b1e001420802a6b01ded480a2985db80056639ea400060804b31013ea080120829e9700007c8010080999b00161480d2,
  0x73048c001c03306c00781ff05c01280806c5500061482bc0801ad500fc9c80d801d1cc009e1300a8020483183000e264aff4005008028c10104e480044499ac0002030980003408012bf036048807e080023b016b3c800e5000002941314c08e33b42401da3ba1b0001acd1a44001229bcb80024080010d35fff08006080007f1605a48004080235900d2cc802008f9e40070080008b02b7ac80300874c8f00012c80b40c00e4005403a4dc001a08067df00084880644ff470052a08203db001294807808010af003d9480e2085d6b30000d880540e154000a808052e50002d0805c3c74780012051734002830069c000e0532b80024080033d0e6e60808a70769c00720374a800b2080017f08002f502c40d002a01c41001284c5da0001608002bda67bec804403026c00100810ff700011480aa087ac17000188800a,
  0x801f39007c7480180b14bc003c16afdc00960270a8001408000a3080026b02d7c1013c080017f8a79388062039e5c000423433c001e080217d004a40803c09766db000018800c08015cd06b8b080bc106178005a2f7d84006a1c1df000b008017f50e7a1081260800b931880fc80ac12d6bc00c60a30e0001829eb3000202c1170003c080556f001d0880d809a94801b01192280258084905b000338801c0804b0b014dc08048044550003c090c72700001880d20524dc002a080856f004d4080540bbbd8003202e27c02dc08001191db654801c085fc4500009c805003ffbc0004080103f028af4802a05fd78007e0801297016c74801e30ca50003208f56b9000014802808009f717ada4809608001674931d0802009134ef000010805808004ff1226408050190d2000120801f75000bb4802a4e0db80034020ac0003c0800d2b007038807a,
  0x801a17052c20824c0218b80008080385f00060880160fb16c002a112a28003e086927500022c803a2553480048d0b888002c0264e000180802267001670803002fe90001e0801b650041b4806c06310c003486b80c0020080b8f900177481e608005d501c1c880640809505000540826c04383800341800007080003d212281404a080079d24e1ac808a0800f5b0024e880163664d404c41455bc002208002dd004f20803608019cf24af8c804408008c3004c04801e08223f9000190809a671ebc0012063bb8000608003b90077ac8002080003b0b9bb8802a08153910000c4802e0801a6919450881b2059fbc0010657114001a190f60001c142db8000208003fd02f414806a454a70005a080006598b0d4802a1830780006082103500017481820a9568000608001c9080051700fc9500e85068bc009e080a729000320810e08043b5033b6c83f008027350f33748034,
  0x8004070b10d8806e1203940076080009501f3e08368080bf93000bb08054141e48000a0801da50deb04800c080976f004e84802a1ad9780024080033b02a1e0802008b816b0000a0801e02fa940030036bbc001008091f3000534804e3d01b800ce03e354008e080048b007ad0823c08003e50125f8832a1c64bc000a01a670001e0c0294003c02ae64000c080395b03f054800e080092f0baa2880044f2f00008008001856e00008018053810001807a1a0007c2f4e8800200800f59588c68809c0e85d0007cd91928003608070cf017a3c800601c4400006909b4c0008080cbd5000a84805a04c850008297131c001808a83402b425ba6c0010080fe9f000b04804e080017f05e458800c18000350f7f80803c02bae8008c08009fdcd2c1080481c1fe000ac080036d63ba48807e081500d000a1482d80809d550008e4805e,
  0x80006b08000e318ba3100560800cc706cde4803489b94400300800407015dbc801e085ab230000c080680f5cf0001c0800083080011b01b289002c135b20007e0806ccb0027ec80846120bc0030080b08d000f14802a04d10800d8080185506285880a0080046960d158801ebfe8cc00560800e3b00229080b80953a000ba01b87c030201f3e8002808024a1001de8804448ac30001c1a0dd800e40dbcf00248040f00003a080161519044c807a103ce80042080122b00301c80f62e4e5800420819f7b000dac80280800ed10ac6d4801e26cc58000e7274cc00a6080003b08000e91b30f1006608199f90001bc8032080360700358080580a54b0007202fe14005629d740000a132144002a040ed801281431f800ea7586ec004e0800293af32c881301362180290080009d21efa88012085017f0001ac80220800fef39b5b08078297540000c,
  0x809b1d000efc800a0822e3b0004c8801e08002e73320c4816403f104005e0dd718002a0800199017afc80307be37c007408396cb000454804c0830d6900012c8012a9c4400018023610006e08006b914557c802a0800e270121a0801c080002b0a2df8807403a240001e0a3814006a11f5b000740808bff00179880dc09f8d0016a08001bb1c6a5480de08059b1001d0080a82beeb000b2080012508001df02fdb502a801b3dc00ae0800851004960805a01c18c00e208002cf00a75881bc08bd7000a45a0178000408008dd42906080480801b5503c810802c08024c50018b8800a080018d015c9c8018b623140020081012f00096480420800ae5014c30803623f674004001ca1c035c18141401780de99c01220800f070094d881360802aeb00318c807408077f900080c803a080007108000b528887100500275f000540807a2700060880240802239000d4080ca1d093400de,
  0x8000c5a18d6480022680400012618b44000408028c105e1c4808cc81c4c002a0809e270002d880220808f7100aefc802419704c006e0801a8900aac0802208006b94322648192084af805541e0df0012054697000100803bc3002f70804a32f6fc001c080058f006e6480262279f8000c080af57000460804806fe30006647b19c002408001d3064a8c800a0800e8708716880200800b8d02ce28802808007555ce2d880020c97640030080c4730016ac817a064780003c08012bf011ff8800a080040905b64480900e9ed4003c08000a712e43c808a0806d25003c18802a0d3044000e08054d100cbf8801002a1f800120804dd70009e4804e080022d0106f8802a03543c0014080029550ea0c821a0335b8051214f7dc00240801693014954806008032090006f48084257314003a460aa0006c0800071258d388038084d49700017880280406f8000e,
  0x38fc34000c080836f00080480240804c1b0017c48048080004761a1fcc0c202ae2002d0161180010c0800cb94a0508800c067dd0003c08026b3001c08803c0800277010f20807408000ad080097701772904f81e4478003a0801d5d018b648026d309480018cd7df8001c04b1e0000e02018c001c0a62b40038080c3e90004f4804008011ef001fd4800cbfc6dc002408002d71229c480860248f001b60953ec034e0ea47800040810f190046e0801e0800be1004584809c01fbb4001e085215f0001b08042080016700a3ec801e48a0b0003808070f9018c40800a95ca54000c0fbfc400600800641203fac8078080b5010031bc80420800de500eee082668975d400ac08022e1020d3c802a26e0c8004208006df28ec6c801a080cf790011b0803c0fdb5800060805e2d00553c8036080166f0d16c080460739140096081d6f30000a881020801813119fc48060,
  0x8000e30509388048180000db576788030c31748001627e22c00060800ec300a680806614f67c000c080191b01dd84808405cfdc00180803a670088d4807a08004ff70f0d080340809851002d188006080166f002a9c808c08018c711995c80400cb69400b40800c41062394800608753a700003083bc4ffdd800ae080022d032e3c80060235d0008209ba9c001a08018df00a528802208004c1008d3c8030081f1ab0002ac800801ac0c005e0812e77000138806008001a535419880c80675e800340800ae70bf3708044421648003a0801e0b01bbf480c20b881004ea08002ef2f81048002087448004e202204001621ecd0002008fab8300001081f2080007f03431c80d0092b49b00003c80b60823a8b000560802a06b6a4000a080102b12b1d88014a014b0003608058ab00043c802e491508003c08045a3005490800808020ab010780801c080222b07e2e8801204cdac0048,
  0x1a20dc0042080684b0020a8810c3a68900050036fd0004808a34b30000a080548e2208009a08015bb009b1c8162080006d080010744394101460802a5f00676c804030f7d4000c08ac919000024803c18501c004a0801c8d003ad080180801a8700c3e08094ba9bb800980801bc5002df880061ecff40052080010f1107d880502de7b8002a8fc95c0024080669b000b3c80460800ed5031ad0805c08005d1691fb8807cb722200086b34cec011e08008dd824b08833092191800200805b870010a880121afeb4002a02ce00001c080071370aaa8801408001bb00d160807837f2d002b6080504500c6cc80729f7920002a080082100ec048090080058f05879480bc2ef624003a0800e3b002d0080800412000024080021d00c4a8801808016b50d96888042088be0b0000a480820829807000c00800e080010d01bdfc800a1eb670007e28967403b00f31640066,
  0x807211016898801608006ad0a82048032090ab8003608000b31334fc804041cfac000604cb0000728660ac005a5271d80002019f4c004c0801cb70016bc802015ab8c0016408de000180800443044fd08036080eaeb000324802061e97c00c6bde0d80096083ed2900013480100800a570092c48078082b0c100036c801803c72c003c5165f4003e4e7f88009c0800269080029503e261000a0802485009bdc826608005ab00358083dccf67080096153a2c00f00fc66c0002080018d291ea8804c0801acf00852080364fe5dc002608233830004e880a20808dc50049648006080cfd1001108801808030550745888036a4cb24000a0804369013bd8808c64b29000900800313006dd08028080123102142080060820c1b00156c800c2155d400d4080025100b70480d00482c4012008001cd31b51c8138080122b00a8fc80ea080103d01a91080b0080fb1b003e308072,
  0x800283005b50803008001fd024090802c0818f6b0002d8822c0800fd30012c0803208000c105fd34800a08001b78ce038800e080ef63000c5c800608017090bbc6080040801d1b003768805610c03400040800209114174808608004091a0ff8804c0800c2f2b5cc0805408078d9008bf881260801b5507f32c854c0862ec00d8080017b268c1480149de08c0006595d30001e0800653003ebc80660ab3f8012a0e45ac00180801efd002b8c8042080edc50003c0800e0b63a400d80801d3501c1ec808208035ef000c30800808006bb029da08018080015104abd080820800175024b4c801408008510032fc801208b21f30000a0800a92843400020801381198038800c0802afb000710805808006f7004e0081320800a8b19755c803216467800700831667000618804a07099400a608095800260f30c401ae08002e3102c9084a6080004710d20c82ca0801537032450805801eb4000300800053394020802a2150ac0002,
  0x8000ad40872081140803277001e18884cca97a0001208032750015cc8014100158f000eec803c031f9c005202a10800140440b0001602601c004201ffe00026081f325000074802408986690000448010080016719e18c8026080019104dae08018083705d0000b0801e080028d029804801213dcb0000a34d6f40002ae9758003a080002922ceb4802c0b9e84007c0800481003e6480720805fbd000b108020080055714df50800408007ed08b54880540804db300bfa08002036a1c008a3483b8001e08006850578bc81140809bbd0023248048021cdc005408065a5000fa48030020464011e08077e90061b0803e06c55c01f2047e70046e0c955c000c059b4c00249c8ccc000a08000530668a0800c081e209000198802008004550516c8806402a600000e080060d00908c804202e52000280809ef90006f08006080886700387c805a0801b7f00159080c0,
  0x8000b502718c80620802fdb00bc188036463004000a08017ff00157880120356c4000c08002ef00671480e608007ed57833081ba8bd64c008005e57c003a08003f5004e48802a08009e30098dc801e026bf8001413d4b0006608606f10000c480104d64e400c2080156b041ae080120804bf700589c806a0800167703458810e0814a13000bac8032b633c8002a29fedc00960a24b8000a08001cdca8ec4802a025740043e0b97fc026c0a1834004208014a1001558801e08001cd00cf74805403505400060800089087598801c08062a501dac08026341674007262aef00028080006b08000c751114100383fdf90000a2387dc004a0800fe919b89880ae0e73ac002405209c003609ad3800220b66f4002a0802e6f00858080420349a4003e08002e74a1380802e0800821007e2480200800f3124df9c801825e70400100804bdf01bbac811a,
  0x804e1d001b4c803c080398b00271c804e080065b02b7f0801e58573c0022be3a100006064f1400c6110448007414c2f000180800049080007f133dc1007c080399100d1e882c427f24000080800175031e108066081006f002ddc803c083ac1300060480d008006650162cc800e080112700a6d0801608003cb008454800e1e6c08004669c93c0104774f4c00603d750404420800043080004f0d30b1408c08002570461a8800a0802897070f14800e0810003001468806a2e09ec00120803f0b001a7080240801e17011e088002023a64003c0841b7b00015480c670b080000a08030b900165c80b6023500000a086145100003c802a0800a4947bcc8800c030d80014a04c86c00380d672c015c081dec10000ac800c0802b33007c24810c0801da703761480a408006f70057ec8156b894e001cc080015b035b9882c0080cd510006f8801685b7a400306c48840032080127101a128808e,
  0x8062510023e08052080044f013d1c80800a7bf4000a080051100e958805c080d085002710810608138b3000d7480440800e2771389c803c081f2c100053c801c23d204001a05a7e80058080a56d00a4288272080005911a7b482d6c275c800120803a6d0013dc800a0803be302cb8080243932b8001a042494000a080022d0832b08006085d4db00003c8012087cc00024080b999001b788036092d84000e08002cf01c6d0800ccbc048000a080cd5b000b4c81b8036cc400fa2a6120024008029a1006720800e080227300eddc809a080056501ef90800208814f9000104800c16db34006608009ef004198801202f1a4003a08004c7017f70804a06f93400dc08019a300543c807814a81c001a08000bf08001f711206100a8242bf000c00820a2500023080700800287024d5080f0085a54d00003081820411c4034c080006505d15c8192aca4f000060800259158e5c800e08030cb06aad88012,
  0x1d2cc0058440e8c003e08000b30b860080a80801c4f0018d083d60800e35597f54801808032e90007ec80084159dc00160800c115bd838806e030014015404db44001a2bd720004846ecb000e2cfb3dc010e080085d0533708090080df2b005850805a08005c9b3a7448134c0ea04003a0807efb000cc0804208000e904df34801e0da100004408000670bb4a880060c9ecc000a0742680018080045d013d28800c062490002611b1bc000c0801c8d01c2d48006080037100b4a080a278f38c003a023a7803e06147380028053dd800500804fa90135c880600500d800161984bc0002080404502d128808808026050007c8804a39721c002a01f970004c040e4800320802e3700076c82a6080aaef00195880f60800a7b1114fc804008002932be89480480a51a400020267e800a0080036d180fa88012081595b000ec48062,
  0x80064d02cd9480ee08002e3160ed880244129500206743ef406ac08000ad08007510285b500680800419081e8c800a7d2038000e081101500091480100804e1701a904807408015c1064b2c800aca1bb0000c039768001a0800b2d1ac4348028080737f00d56c802001e85c0018498844001208022e5116cc0800a092c03d00000c801e081181f00099080029b888c007c08004c1041f1c802c0800599d10e6480600800407016964805208005cf01b0a8802608008e10515b48018080374f01f1b480a608000ad51b010806e080092536a15c80f40825caf00015c83f0080026901f20c82c4847c14004a08127fd0001108118093780003208004ff00fd1c803408005511215b480240816669000834808004d074005208039e50009d880140800527010d60810211be5c00721800011167f78800608016eb0040ac80400800fb5003eac801a08038e1046bf8800408050b700ced0800208044510011cc803603cf80001801ebb00012,
  0x80a28300769c805e0801b25000e708042080443f010884800608002951a6580802c0838a470001288010059448002a08000bf0465fc800c08001990289bc802679bf1000302055d00028081d81300096080860801a1101c12c802e08002cf11df78809603834c001204630800024d5f6c005a0800167014410803c0a04d800820bb0bc005a081a737000f0080121ec93c017c0800c2f001afc80040845dd30002ac813e080098f8c8b6080180a4fd0001a0892c4001e08108c7000140806636967c053e080551b001ae88186794afc00060809b1d009ba080320800463003d7c8102674bd8000c082100d0000a0801210000831b2b4c8028080007f05583c800e08030b9055f9080300800b47085b10800408009d900e658806e08017e900214c8010080004f08005ab07f0bd005a0800dc901dcb880962c2374003c080187700a71c803e08001f7009058800c080014b38bf0080040803fad03a338803ecd173400b4,
  0x82bd6b00006c8032420a7800281a662800360818d75000ccc807a0812521000a7880220800ae52676e4801208006bb1292a080d808017c900a35080665ba2d4001e08000f12b1da8807830e8c8010408cc04d00005080188dc940003a0800dcd28f59c806e0648d0005808347cb0003c080080323b00052080058f0110948062138bd8013205330c02ec0800a31ad9a8480aa01c528027c044e40000408070a50114488084081721b000f3080b0080a3ff005e10817a0800a6714d68c801008003470a476c80180850a0100006c802a2da668001e0d7a3c00140a2754b00001480d208058d3001db0800404bbe8001208006fb006d44800622546800680800337584a888024080063d00e3608016080022d080033503c65500440800e5d01252480280800c0b071d0c8024024abc010a032c8000220872e6300002481b6080055d00abf0811401b2e80056080038b03f014861608003b31e14108002,
  0xa163fb00000880d809f83800be1029b4003e0803a51064730801c08013d91a5f088018080006d1cf7b8801e1cb504002019b3dc006a09184800300ac9980002100006d0e011480160cf6a800480829a0d0004f8801a2f600c002808017d50038f48144080597b0008dc821808006f7055f3c8172064578003e6c6b9c001009944eb00000c801e3c68a0000e0800a3d00b7c480460816a410003a884bc025140006008002e701770080140802c2f0ab298804e06b39c00467a5410003c09674ad0000188038052d48001208037f700bad48012080062b01a180800a08053f500092480081248ec007201e4e8000c080848b002920818c080302904c1a8801604b3b4001e0800f5962fb20805008000e308001af05c741002408151e500102882ee034de400662f57b000520809809001fd4806643b42002cc080089b004df8801c02d3900090080189d00b550802a,
  0x81444100029c80063e46b0003c0afb159000008803a0807bb3004044810208e260019a08013370eb76c80180d205c0268080144d009aec806808ac1e700005c800a493128001e0800ce506d1f480260801bef00f80080060802a01001a9c8010080130700965480a8080f4bd00066c8030080be750026ac805c3327bc005a2190e8001608000fb961b2480a40800305015364803c081450700140c807c18fef400120800d870d2e1081c408069c5006898843008044a10007c8801a4362dc0016023358001408021c700164080d2076f6c003402f3f400140800c070d0dd48006052d00008e08001a510bb9480080afa8c002208f9100024414a38005008005659aa76880b408001cd93364081ea080501b01c9bc80f808002ef1c04248022040728002a080079f003aa4803608005db004cc8800c0813c150001e0806808010a507bdd082c20d866c004a0fe8e8001024d5d80200,
  0x8008330169a8807e080319f009aac800a080044f00475880d20804cf1004cec801e082f19b0004988260479df800d00800101013c688026422d3400280800b57032a54806623f280003c08003f1006a6881b84274a8007c0800313d21e60806c37600800740800133a70660809c0800d85052d08801c08102710005d0810e2abd3c00b00c2605b000004804c098e70d00000c802c01d75c00a6576fd8014608003b3cf803c806c0801871000c4c80162503c800680804a1d000958840e1325d401b4080345700720c8042555ab000180800427178ce0802a081173b0003fc800e041ab0001008019ed01761080200533f00028080004f056100802a080023300d6a4801a0800337008228800a0916b8100003c801408006a34fa4d4805e0d03800006bcd5f4006c08003e502cf94801a0a1f613000008802e0823bb700021c802a1d79d8019a2aeb04015a0840f001882a97c00012,
  0x80539900aca4803e08051cb001388801608027b301347c8002026bb8011e720f240018080f925003dd4806c082a63d000114801208005db12b100800e41755c046803b8ac00480288c400060ba0b80022080062b0c09e4809e080ce51000188802e0e0a0c001808013ed00342c807e08004fd0166508018278c400084080010f6c39d8801208028bb04d1e480140c028400160800d1320d840801208002d71000d4807802280c000ca58b8c009e0c5278002e42f6fc02f40640d4009218bf50003408005f3011808803c1fd850001abe3a3c007e10346000360814b3900304480640803ee100cdbc800e27de700028085d1d9000240808008006070094c080d2080045509d0e4831605bd10008408000df080026509a09900a8230898002a08017951c43ac8098422ec4006c5fba840024beaaac000a7f8a200006029244000e,
  0x8edd63000020800c0d7cf8005e08f1df300002480120855d0f0001f880420b8b24023a1d9fd001ee0803b5302eb64803c05917c001c08046c9001554802c080091d005024806a0803afd00043880d208217c000218000133c5b10808a2157dc00540805cdd001684801e0a68b8002408000c7080020b162b510172083de7100003c802010643c00d00907a4002cc73214001843137400b8080029301689c8096032778017408000470800935039001002c0800151014db880540bcb0000461ade9400da39ddc0031e0d3244001e08013930051088024082bed3000200803008b1287000020800a5bdf6400a208dd035000048810e03417c00140801a7b005e3480b2143ee0003c092500b00001880440818ca10015e080d003ae0000b4080230900532880201eb6f8003a080b0ed000d2c8020080023b01bb0c805a02bd9000b808000e936eb8080061241ac0030,
  0x37125801920801a89037f3c80640800047080006b12f175003608000491631d08056082803d00006480180806037000574800403240c0018020d9c00560800e75002450801008001b72aa83080420801b6b00594c805a07177800840c5610003e037ff400a678511802f008003a11511c8802e0819345000c24802a566d78011608018d1045fa4802408003710dea7c80220801e8903a6e08036080006d08003cb0379bd0024092c6fb000024802a080574d0021488030163338006608011e700da34803c1700ac008ca1fc0c004648e310001808000b308002511094a1005a021f3c008a0905557000018802603cab40012091558002252ba14006208000c108001c914212100f416d628003c07f680002608006c52d7b0480161e6cd8002401af4002be033c9c0012080048b22f1a0803202b264004008001df08002c500eebd010a2ca4e8003a073854001408027ef08254c8096,
  0x253df802d6080218500e284809c67b3f4000a0814e490001208012080093507131c807e02dd80000215b1d403dc04065c0002285dc000a0080017f088680800c2a3b58000c08017d50027908042080149f018bdc803c61a81400966cb62800081ef83800162bd784002c088b0670000ac801c080135700c834800c080b9d100771c80420800293069b408030081b7cd001da080564f0bc400a63dd2680008488648001e01a24c0028082aaed0000cc8138080013308001cd069835006608002ab4c9c508032081a7590007f4803c08001e7485e3c80580239c400300ac2b9b00000c803208006d308b540800608018df0019cc81081dae5400d206028001d8028410001807392000080a6730002408ed5ef000068806a05ff94003264421001620801231019ebc8004082b11d00059480200805f5d0024c480102a68f401940c9bec02ca,
  0x65e02c001a0802f83000b90805e0800829027dec8042080038ba304d0811640c8a4025208007cd004580800a080260b004c8c800c080011b1b462c8026430bb800640801d350093c0800618000490fcf0c80020800d03016fd0804008000fb20d93080380800ec300fdc0801c08005ab00e7a88122085942b0000ec80047c436401a05dc01c03b80800a8501575c804e292dd00024d560a8009202536400400800eb7008ed480321e646000120819259001a8481de08003010297c0807202b89c010808002bd1666448020040c7c004608000bf064c80800e056ce40012084b9110003408070425760003802b750002208043f900995480088ec12c00120801169017ea8803c0800083080083302300100c6080064101033c802893b76c004a08001c9343ab080e808007797161c080543e87b8000c040b0000123c4224003e08175810019a08018080257308dd7080b40804fcf00d8c88198,
  0x29b01801240a22d002e20807f5b007a7c80ba080375d031ab883ec08bec8d000040801e080009708001511c748d00060e7988001008005cf006588800608013df1b383480140802c59001f5480189101fc001c089bf2f000054802010be24003a091c23700001880200825d110005a88010326658005c0802f4b030ad080249b81a801d2329454009c074d24023002e324000a08009eb057af880180806c7d005178800e084e0ef0000bc80285ca0cc007234189800480809fa300199880960800277014844807201f098039e085cc59000134803003f1b40024080062f264074804602e788001a0255ac0028082d85300008480aa028e7000100802a8900069080fc08052ff0057488044080148d167dd083ba0b517400120805d4f003cf88046080f9370039548056080577d023b00802a03410c0058080249b00075c8054080337f00330c80080801ddb010acc800a8af7500036,
  0x140c04024c5f369400a2080c7cf005b3880740800125053980802a0b38cc0034080016f080019116f1c5002c084b5e900004c802434dcb4001e58f3d800283ac3f80024080112d014af0802c307af80004268890002c08019a30053a8801209dfb0d00001480180804a7d001f4c801208000a302066080340800df30833e8802c27eea00018080247d04343080420803afd00f32c802a0b2c78000c0800e5d2e6f40804c1e3e2800203130580034080034707d70080b008008cb00b62085b80805ced000490824621bfcc0114085cb1f00017c800a1ef078005408022730a5840801208000e319220480081222940016472e60002608005cf04a45c80180630dc006a080005325b1b0808a08003d103eb8c8024d2114c00060806ae7008b38801211463c001a609a1000183720e0003401ff680054080059f007830801e0ebc8c001e0802e190127f88080,
  0x52a5400e208002a11460b88002080130d02b0cc80a80804c8d000cbc837005c79c0018080006502eb24801aa54a60008e028f44001208001cf013920802a0a1c040092080653f0003c880542d7dc00006147e6c001603f0480068029678001c080032b104d00814c03665800d8236a680052324a8c02e271ab100008080281f00a1c0802425bed8001808005cf01fcb88018059bb8007608760df0000b4815808004cf0480a4852210cb6800101befe800080801cf9028198805a08005bf00928c801608002ab13ea688006121e8400321bff5800040800137011d3080140800bcb00bd68801208052c700047c800a0c2310008c08197e10013488066208d2c003a08026f500d0c880441800007080005367dd110058023940003604359c001206ccf0004a0cd934004e080b46b000680801c0800cb300d728833608000ad080016102057503cc,
  0x80413501e9c080a208019330473648024120a5c002a08009f7be57e080420800c73023e148048080050b006edc802a02b008001202b41c001e080bb090008e880300800a3901eb58800e346dfc00823f93a8001e0929d7900000c800c08012bf004c748018081948100009c802c0808995004d9c804c5a0bdc00aa08000bf065cb08016080001308001eb343cbd01b20854d750001c081da080569b01361c8004087e0610000e4803c08041f90004148030294d5c0032beb658012a080345500b304802a0299a0028e0c5d2400500c50d4002861fe24003608004c704ea68801405038000105bb960000e080116f001894804c0686ac0014081449d000c0480be5ebbe800740759e0000a107b7400320801867181f788094035280000e080071f012c0481d8080131902ebfc82c602934800224d301c001a080177700ab5080060800c5b5b9fdc80162e1a78003e,
  0x80264b0e3fd0803008f3d510000308036798294021208001750139608160080060d23d12083060800f1706bed4812c080024b13538480861b3e9000160802309036f54801e0803d6f000c78800e08005f3002d2c80ba1aa028005e080009708000a704926d003e465a0000280843d1b0004b08054129f48006002401800a886497800565dc28c00060800eef3055c0804e038fec001e0803071008c9880520800779032604800c474234001208000e908003a901cf99003c089431b0000f0802008005ad04fdf080120800ef9009f74808a5beb48000c52828000900800a9716582080be08000671d86ec801a0800a490018b080a2080060d06a9f481f20803dbb01c0e880641539c0021e20f12c03e40804a8900f11c8006080003599eed0804094fad00006080110b00108c804e08003df080041b008f2900060857331000084801a080458f0049a8803c891a100046080038f06c2ac806eaa6e18007e0495340016,
  0x2756c000be9e9994035455b89400380800233096dfc803c08002c5005fb4801e0801af3001b0880040816127000510806e0c4803f000004803008005170815cc806c0828c3d000064805a6924b8001203c64c003408004c1037884800c08531910001148012080007fb98b60801e080072705c274800808001a501409cc00601ab480028124ba800440a04c19000010801008000610ada9081a629fa2c013e081352f000598831808063800223b02bc002c08002a504d444800449c3bc003062c2440054080006102d36c80ce0881adb00005080cc08013f30036e8816e08014d50f99ac80820800cf1004218803ecdba1c001c0800de700cf6c80620427600024080f755000368804208248f50008fc802a1f9940001008010870c6420801e29508c002050187400340800283013284804e09ff6000144b57f8004e0800c07007de4804cc0b76c008a2e91d00030,
  0xd023c01b0080247901151482f41136ac001408016bd002a0480180b83fef000004802e333bb800566b9524018a0211980006080cd3d00171c800e080064103ffb0802a02bbc400460800b5d015630805c89f8e801062a6b34027e3b9b300028080015d08002bd08bbc1000808dc9d90000508048080b91500202080280821d490002708038080004f0662e0805a0813ccd0023bc802a08027b9007a08807222d104004e08011a7001648801c08000bf02a8a0806610aed401380800277051534831e080bf9300373880c008b96870000488032080606b002f0c805e77fb98011008051a702a7d8801c0710d0002a080095f008214800858759c0024080037300ead48096080073728191880c404533002460802159001dac80922562e0008e080010d283c148002700000001e99a0e4000a0234f0001406801800840810a03000580805a701fbc003c083bdb90000bc808a,
  0x8006b905ed9480aa404d40002a08007370254ec800a080f2ff002d18808408001671fd730806c2f6568000c080025f0a1be08014051998009604dd74002e080006108000f12ae4f1021215557c0018991dd400789a83ac0076082badb0003008014080195b0037e880960464b400824221a80006080612d01fcbc800e080fd6d006080801e5677ac001e06e3c8000a08056d50327cc8348080a51100177c81ac04fe5c01300806c55000594806e30f790001e080085122f334801004e264004a093c093000020806a031efc0048040cbc015e080aceb0037c0813e080e4550006f48004ca25ac00549f6954000c080263f00e754800e0800c9d00a3a080d8080330700145080844d78980016d73a3c006e01a3e00042080003d591424800c076f24004c0f948c015803151c00240800a9753b6348034080017b08001f700eb8d00260fb1400016,
  0x8027b30065fc805208000e9a88ec8800e76eb14001809e53c000a06067800380f317800d84f2b080058557898002008024b502dc58802a1e30dc00340801c27000abc808c0800175cbccb480761b1ab801045282c000240803c850125c8800c0800be113c9a0804e27becc000408004cf0f3edc80380801a210085dc802208000e310012880660324b401040802e79000e8c807c08077d5010df4835c08ac207000044830c643754000608041650031a080a6534864008c080652f000884805e07fa40001861a010000e06be4c00160802f4b045648800819b368002a080064d1a59e4800413b174001e0607e0000c08000c5029ec880780235c800020c77d401c00800665002634808a16398000ae0907b1300002480080800a13003afc801608b075f000018803818f6e80024080621d00caf080c40843787000078826c0823bd5000550829e,
  0x827e8d00010880080a76a8001e080040902e3f4800608014e7067db0803c080076d1336d880e88793a8002c081b569001e10815c740c1805fa0811f2d004b94813e1027280030d267580010c4b4f8001808003975651e880060803bad002b8c80a4130c2400de033568003408095f900024080082f14d0000a035d5400ae080002f0800071b0f4c1000824187000100f0030001e080100f04dc7c807209c330001208b434002a08016390093d88078beddd8005029996800b4086c800076080033d0c89c4802a06d5c0004e080334701557c80fe0800e1d0075e8803a080305500077480087d84e4007608af49b00004880020801cf91989bc800c08008a5053dd48016080023b8747708012080064d66db0c82f4081b7c10000fc853c08003b308004070099450064083b4eb0002ac806608000c10af488800c02ba4000062018ac003805a46c00245e036c0030,
  0x80052f00a24c800a080020901df28801a08017cb1ad1dc800a04f290002a739014000c0832bc007e43a6e8004e3a9e9c000c080006d525fe4802c0801a8901c114809a080e035001038800c0805a770002d081440272580068228b38002a60e35c00044da5ac001e9a78e00276095f8f50000248014019f94001c08073610024e48038097481500002c802a08d1eaf000050803c080025904e45880520817b31000804807404049c00100800377008dfc80381750840078080650b02407c826e080035502b9b0817a3a18bc00140800d1f002bac80c0060d6400241745540052080021d08005db009949002c0800f0b014510808a59ce0c0006829570002a0805e57012304808e369e40007e081f4630001148054080413302bfbc801a08075e501a7f8801608001a500b34c80488ea16c00200801ba701e944806a0809f9500052880fc3f0ba000082adaf00004,
  0xd0cf000ae03c0f4005408002870800443008aa5006a0802a6d0cbfb8824206eca400460801367001c388002080558500037c803a080017f009870800c0721f8007e0b520c000e0800f430021a0804e08032cf000f4480120800ceb0af46080764f713c00241bc96c00300518dc00ec080cd1f00023c800a0ab1e0002a243dbc005408011d7000f6c840e4f2be8001203cfb4005a087c95b0000f08008146920002408093730024f880100802c9300d368808618757400043c1f5c00a441847400240d61cc000a08001f708005cb00ccc1002a0800a310a9e84802c8317540036082dfbf0006c880de0801945001a2c809422a96400f21dc860005408007d3006c8880303029480168080f637000d8881ce0802287000c4c80280801271025a04806229a6980438845158003c082e76900067080121dfe3400520800125055c98803008005657dad98800e,
  0x56b7b8006c02094000361285d400fe031d480216080b1f1000214801c0806785000ec4806c105bf400a20801f010a2288801e3b05ec002a080348b051048822ecdc83c0018084bcd1000054806c0806f7d00522c801e080208000295ff440018080bd8b001dcc80aec44ea8002408016190175f0813016e5d00164081167d00030880d808224a500015880363e824c029ea9ca100192080009d07821c80483d3c5c006221c7a8000411d6f00056080337900085c803603b2e8002461477000481f4360011e4b441c00d84d14d4004eb72bf80128085d2bd0001d8800a08001391abaac801a08015110016c0807e0800083083d4c80043084e4006cc9aecc00c808180490001e48084558fec001208000bf01a198806c2831b0061c0845845000048802408040a3039d50801e04734c002c6007240006,
  0x817aa30003e88016353ea400660519c0001e0800f2900321c8042039a8000020800df3088814821a130b7800e608082fd00035c801e0862c3b000140808402d508008808004cd00a3088060080022d0169c880180800bb9481518801e28be340050036af400ba5eab48019608001374fa8bc8012082c4ad000318807819c3f80036080025100dfec801a3156080006276074021c044c44007877eef40010054c5400a2080002908000b50a03510114a3330800d406b120008408003050295a8804c080038f00ed00809010aee0001e04f4f4008c76b6ac008e080148d3662708044080afa3009c888210080595d0002a880580623e8009008002a100f4f8801a09f5d4003408001510800257066a45001e080a1ab005fa0802a23b2540056080d51f003d6083120526240012080b4dd00bdb8800a0806f8f00294c800c08003f100386480860321200004,
  0x83226d000894806005de1c002c08001f365b1e480ae0800e35163e508016dc82dc005ac333900054082c6800ec080092f0dead0801c080011b072468803e68da1c002a0800d2b03e638802a0801db702644c808808007cf01073480300800b5d00de3c80180805297000d74808a0800043080022d1c16a100a208000e508002690296dd0014b08bec0012081aaad000190809a08000e98e2e64837a565048005808975910000a881c4080060d0171d0812c3368d800ccb6d34002580800fa71f439080180a02a0001c38f0b8002a08098c90071c48006080036d080055d007e79000e026fe4007608000c10279c080120829dcd00039c800608006d9466a70801428e5f800128dbec4002e0800ac1004d88800e082fd4f00020c801c08002f500b1e4805a67ff20003e11c39c00960d76d800b40800293023db0807e08004550152ec80109778d4001e591df8024277de0c01a40811e2b0004dc817a,
  0x8025cd000634801207d25801fc03d710027c08000b3083ef881fea7f7e40012870678001a0a5c74003c01f67c0018080011b010514806c88c00c00543d931c005a01f948002e254004002a55c9c8001a2b41bc00180801d3f00a88c803a7bdfe002ca3a22dc000e0577f0000c3cbba80096081348d00125c801252cca8000408001bb0800449012cc100920a08dc019e0800c25001be0819244fe34001c287b2c009e06dc18002a7c15f4000a080002f0f2a608006081f62500008480961edf08009008000c141074880200801105002428801c081f493000cf0801e08130eb0000e4812e0f76d801145f221000161b531c0014a305940016025e30003c081ffc30000a880140803335000f70801208004c7066d6c80100a6872100000c80c224564802143e49c001ee368aec01f0,
  0xbc69c008a080749b003ad08006022f84003a8f1b70001e0629f4000c4e471c004a0805a1f006f288004080096b608a008014080087101d398801c06a4a000b4034f08001808000c7330618803c080980b00def08042080e1ef00378c803017c0ac003c2379fc00980853e070002bc815403fd2c005008002a113d6d4820202c1d8002c080c2bd0026e081781b8250012606a44c015604c338008a080cca300039c80500b313400a2080008b049e8080840812afd000478801e0266840006021530000a0800f4f007d04815008006a1008a24806c0801d0910d09480140cfe9c0012080439301e2f8802a3c10dc000c19231c0060925e6400580800b8d1f749c80240d431c014406a83c01286c2efc00b403097400240800ae76435ac8016082234f000180806c082a280020080008303d868800c0800191353c308012,
  0x8045d900257c808a0815787001ec8801e0e464c00406b4ef40006080adf9005640800e2e2974002e63d7880104dcdd4000340802a1d008fb880380803491006f58825c056a3002940805e39000fd88132200d8401be27489800280800a81721218808adc1a0c008435114400741353bc00460801ad500bce8803e068c6c00061fc9400016a318bc005408079a3000cfc80720800cf12ca348801444d020003601c7bc00f00803e5700455c801213f15000b8081616900018080140802c410402e88018adebb80052a6da9c002a08176f30010b0808a1f172400140800ec315fb448004080e5930009e480140342d400f00801dd700d9fc8046080492b0005e8814009fd280294080007108002ab071651004c08007570054d883fe09b624006c34815400b2080018508003df0388e10020080032b006c2080527cc2b4006c6c267c0050,
  0x4cb62003fc0800f430147f88016ddd47400303a866c001e73866000180801c3d041f708038080008983c480805e0998f6d0000248032069f2000760ac52400c608018b90eb398802a1dabc40020097cb40040dbed9c0066677028010e0ff56400447c7bdc000a080017b060b70811c039a8800100738d80014080410903aff08028080011908004b100d381017408b1ded000078802c07f640002208002f50e19fc806808002bd02f8e480160800493270f00806e08001e708004c10210dd0076080c6dd00556880126f4c44002604e608000c08071fb00023080221ef6b401e841162c01240800a6f017dfc83d80812a8500252c80140804fcf004084801008021dd01c28480140803a4b024ac48046b1fa98003015f82800aa08007bb65f1dc801208018d7001a908070125e50000c27190800080800283009518804808002410069b8803c15c1c00012,
  0x8023f305f0f8811e0800ec3005d24801213a14802241fd7e0001e080008b51575c800c080df3d0001ac80300803cf70623cc807802227c005825af64002c0aa7c4006c03514c00702d72fc002a6940f800440800469341ea0804808011270097d0805a01cab40024080011b3cec5480121bb5f0004c1c1f580030080ad65000a38803c0800443003e40804e7c734c01bc45960c00689794e400ac7ab6ec002a0801855000b70801405ae98002e080040f004aac83ce095710002a08001750273dc8006159eb0001810de00003a55c3d40030386544000c04e1a40008080759100134c801208013ff00d960804608014cb003984800208002411143108040055710006e063c44005e081bb5d000c188024080025f17db1080420801a89000ce4803c08000291dbe24800208004ff004c30804e08011a700265c816208014bd023a1080d8,
  0x15ce08000a088c50300003c80120c79b001d00800101138dd08532080203300084c800c080417700ae6c800e212e7800346bfa30000208040db00a2a4800ca57114002403e3b400ac08005bf01f32c806c57ab840032080481d001fb8817e0800eb704db7480d4109c0c0006aa1338001608919c0024b1c4a40002080b0690005f0804601bbac00e0090adc0054346f04022208041bf013a488144d24390028e535e74003008004250085ac8016080aa71000888805030cab80010080c1ff001098807208004cf50c5748012080038f0d8ae0800836d0f0009a08093110007ec8030080082100740480140813027000f8c8046080003507852880502b284800220504b402b208000ada6560083ce1c05440018081c28900091c801c0d751400080800c2f0042d4800a0800a57007848801408000c103931080285cee60000c24cd680080,
  0x9e6690011e08781c900006c839218431003cc08004690208e8801c087600001a08003b9327ba4802867197c0002081f9bd000c08801e02326c00160800b3f002250801e4425e4002a0bc28000360c3ef40018292eb40020080016108006a1010685002237d9a0003608008230041f4800c08000e5bdebbc804ea20fc000921174b400363b923000a00800b030015f080260823f0900015483040800595007efc818e080010f43760080dc081c5c70005288036080059f0e03648014b9ae8c004ed8e048005a0803d3f007da480420802363008ae0805e0249e4002a263f70003208002b300af84800617d4a0004608005ad07d6048086b61e78002e02781c00120808c2701255880720821e29000abc80d40e0ffc0114bfd93401da0e1ca00028082b28b000090803c0801505026d7880140db3b00058080020b2b80c080a24eb364001a,
  0x117190006c082e0c10004888030148648007208001eb009c1c80103f7254005c0800c6d140b5480180809f9500031c80220340680002080046939bee4802a08eb8dd0000108024d7a0f8002a0935d7900001480a80801a1702c49480220800047080007f2e1fa140380802a8300cc70805e115dc4002002afd40006080048b006b08801c418050003e56881c0036097ef800306240e8004c08020e7002970831208006d90dd37c82f46dc98c000e0801d210fce38800673b5a400340801a0307e7a4805608044db018898803672db1c0024031124003c1fe13c001037119c038c01abc40124086483b00002480300773ac001e0c4f8000120812a630003fc800212c838000c087a4bb000040803c02f9080028019f98002401dd30002008004cf049990801207b6c4001e0810c69000b908034080022d1f32a88062084c4c011a,
  0x805975000e3c80049e59ec00060804b59000a688060174a08001e3e72f4057203f298002225acdc000c4ea76400e4035db4001e02f628002a080684b0022ec8032653920001c19474800360800b470043a480240804a87000774802408027c500b424800e082060b0004d0800a082ec2b0005048048080035baf986c800e113cb001320800be9016e04820a08c038001e5153b4007e08029bf000d60809c0804bf100fdd8806c0801085159290809606c57400300800c31018c0480161042680006080033d303564800c028b5400982e940c003a40a010001e148aac001208029a700099080900800137c62130810e02d96c04941d959c0268a8fc3c00d26e7eb800660800fa15f4684800c0921840072080016100fab080020291bc006c08025e10366c480103480540044080206906ee8480128bc568000c,
  0x8027b301246880aa080e8db001e1c804c08544c001857cbc4000c076584002c01ddec00060800d8b00370080463e001c00540800185024834800608003c7210fc0800208005db00958c801c0890b1500003c804a0800a3d010cd0803c1713c8001e08005cb02e204804e080139316106080420804553030ff4804c27258c00c808a8673000044818c1ccd5c00908dfb2402081bb1fc04ca54b348006c08092a10023c0801008c93a9000060803608086d70034ec803c08006412511cc805a0801b410009488020a0a938007cd4b6500026080049d168fac800a0800fad2c2170802408612190000a8802a9ab30c00961d26f80018080111501bf48804406c730001c08039950034f8802624d51c0060080019902368c8024080050b0e8a6c826401e8e4000c57d64c00366de698001ead4604002e17730000140802c09003a18806a0320dc002c,
  0x6199800500800f9501bab8824005a7d800300800a210082e880240805ae50079f08034080b989003e58801e080122b145d3480120e1eb8003601b11400301c6704002c08c1ec00b810b08400e0138e6c03ca0800acf3ccea0800c1156c800900805b010004f880427a1fcc003801d63c0018082e84f0002d4803c0b08ac009411724c006c0c867c002a0c8c88003c08006490350408020cc7a0000ba08007db0069dc80960b5d60001c08006f123bcc8802c0c64900028082de53000a80806602796c002c0805ffb00095c80cc0804fdb004cac83f47c2894000e0398c000061157e4001008975cb00003c802cc0cea4004c01d0c40036080b6090004c8801e9a136400960800907299670804a08001b70505c480843f82ac00582cf55c001813f5b400025648f0006418244801f8,
  0x8239d70000a8829c137270001e080092f0cc074801e06957800120803dab0004fc804608b5e6b000018803e080298300a0b4806c080b2f9000fd4802208258a300009080240840ca500028880180810097002d1880963b9ae4003201f0a800c4080040908005d5008e2100060809af7000504810209a710007e81ca74001e,
]

theorem S0 : RSFrame.seg 52999592000000 52999592998552 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100414104004105505005154145545505555144155555545455154545155105155555155455515055551145155545555555155555545555554555155505555555155555515555555155515145155555545555545555155555555555555555154555555555555155555515155555555555555155555555555555555555555555555555555505555555555555555555555555555555555555555555555555555555515555555555155554555555555555555555555555555554555555555555155555555555555555555555555555555155555555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999591991808 0x0 D0 7662 = true := by decide +kernel

theorem F : RSFrame.finOK 52999592000000 52999593000000 52999592998552 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100414104004105505005154145545505555144155555545455154545155105155555155455515055551145155545555555155555545555554555155505555555155555515555555155515145155555545555545555155555555555555555154555555555555155555515155555555555555155555555555555555555555555555555555505555555555555555555555555555555555555555555555555555555515555555555155554555555555555555555555555555554555555555555155555555555555555555555555555555155555555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999592 * 1000000 ≤ n → n < 52999593 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999592000000 52999591991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999592 <= b) (hhi : b < 52999593) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999592 52999593 RSData.cov b hb hlo hhi
