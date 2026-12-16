-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065072
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:52.342036+00:00
-- url     : https://prove2.me/submissions/994c2dc5-b018-405e-af97-edc01bbbf219

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065072. Every even n in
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
  0x811d31003ac8800e61436c0028080878500a14c801a080fa3f001b98809608286af0000a48064080ec51001944801a03a16000480800a8b04e490801c08004430423d8800e0343f4004c081593b00012c800e03219801660800d4f4784648060080ed1f000aa480740802e330075a480e208011d7001d10804825ce0000082c19b0000c0ac9e2500000880a608003b3006ce4804805409c004408009d903422c820204d3d003e60ec23400be08510b500016880021b1324000608000fb083728804808128dd00011880040804aef00cd8081802f8380002c082674f000178806408009ef035a608002193fb4003c08001af011adc80360824e33000218805401a830006c0800d8d0453f88004463050004208004c73fed3c80260f6da0002e0ec79c003c02004c001e0808447000210801a08000e304ca2c807208031d5006fe8805808017b9003978800608000d3626d3cc07401a3a4152e,
  0x32e38000020801b5505247480d064ea7400360800b030b1450808c0801cb50238188088080118319a02880083b790800460805df10008f48032080d51300515880be089c8ad0000e4805a0800b1500cca8807408297670003d080c603e6bc027406cc3c008a04d118001abe7b5403a8080008b131e248084080153d0737d480121b1d68000a08072170015cc8036996e880018080011517e998801e0815daf00096c8024080098900d2848024080042d043fbc802a1ed758001e082663f00006c80201e1ccc00220801549003c488066086758b00003c800c080ba650094a48002080021d234c80801c0ce9b800660a6c07100000c801208014a1006f4880aa08000c703be248060a4d7ac0018080d4f9003724814a0800151362080824408008a5002c2881d6565cf401964837e001100800095080094301cc01001c0ae43800380800cf10180b8807824ec680064084ba1300006080241a57e80018,
  0x82961100040482440800abd009834800201fee0009ad46b4400ea0801edd0105d880c004966803442e7390000406ac6800500e85980036080801500101c801808007130067cc801c0800edb019bcc80305c1e4c00ce3ee8080132080e5cf005924800ca43ce4001c08069a3001734800813ba94003443db2c0032080a6490001b880fc0801ff30b70b0804e0810f7300157c819c080020b00b9ac8024267cb400020802e2d00ccb0802a0801e7101b8fc800a080c739006dc8805c08005e706c3d08040740b50001808003a121f360807e0802cef000a2c80422b1460009e0f9b24046008000ef0b3964800608bc9800240274b0009c080006d298e48805451a110002608005510268b480100800cf7049314809c0a2edc000e08300f5000290806001c15000a80800251018fe0800608006cd008c84817438839400d6080011589d9c08014080010d34d548804c,
  0x81267d0002bc80646b8f8c0032665990004e08002f903b12c816008006d9005c1c805c087e0df0000c48064080092b62876480089c1e7c000a08727510000f080b4100002910759880625faf04037c080017b1bffe4800c4b96cc005a0c99c000085d7c300078138bc000282f5350008008508f10001f0810808fd8a100002080060800dfd0afe948268080392500165c80180802ba5099c5480360c112800023c71440028830a9c0006080574700eda880080809007000628808ed011b40050964f4c0016080077900603080fc053208017c0800fa709aae082c4080295d07b7488060080019904b3388046238b54007a080637d000578800c08881dd000040802408068ed00bbb8805204f1640014565cfc006607f420003a1f307400186408cc001a089f5cb0000288016058b3c000c089c6400189af884007e7626d80116,
  0x8008ef0054fc803e08000971b9298806c08e6e930000108064080144d00cdf880a2080dcdf003444802c349ebc00a6177780000c0800dff0209e88006080139d1628ac800c0800ffb00120c800e04be48004665a4a40018080986b00066c80200804253039404802a08040a301cdc8803408083e900d83080bc08748850000b883340802b4f0005d0836e03625400120809b35009490803c08007b506e04880340800161016170802a70c11c0006080120d0262b080322fafd400246dbcac004e0277580012832e4400360800bc3007e38803a081a501001fbc80744537640022020d180030080014b08001b700ab19001e080028703bde4800c080a9bb0088448002074260004eb5a40400b20800b9b00d7a080500800469057f8080cc08005db174458803a0866d9f00008480120803a510031b08014080016f0ae0388064080bf6b00276080a8037b3001fe1ee97c0014211e1400040358440044,
  0x3e921c001803c7640078080a10500061c803c0800eb701c9f480340627b40020080068586e70c801e384040003c59d3f8002e713574002a0806ac1014e3880660800137080026b01ee7d00120803b9f00e718804808003e5004878804e080de290001a480620fe648001e08004eb052cb48042080d2fb003c6880240824c530004108058b511000234085e9af0000a8808c0e42800292321f5400020b4900700000880c645ecb400de0802905000f70804822508001980805d4101ea3080242243a8005e08052a50212ac81640804dd7006514800c080ca8d00411480280807969006054803c69c51c000c0802e070551648002081280500054880460b6d2400420800191080021d0095890012adf94c001e01a268023c8d3a60001208203650004fc8016080009d0168f0805008017cb01c7508070704970032608001cf2cf3a4813c1c275c00e60802605005e4080220801a8703b5a4803c,
  0x20dd80198060ca80228129ca80014087fd000040801615000f188036c8520c00740f2f24005208015650ccab0800c080491900c528817c100001708000fb2d800100120823ff900080c804e080001f080025125b1c100be11dfcc000c08094b5002d3c802c0803feb0461ec805e0971ebd000018809808079f3000578800a0800e4b2580b4804a9cafc00006025ae4002a4e956000a237ca8400182bf6b40240080c95f005b9c804072a64400d80807b9b01160480308172e40044022c04008e08b1e800da08001d3007bd483ac08103490001a4803008254cf0003e4803c0265140072419a900038080f0bf000100800407c8d80056085558b000124809c080132702ca3480180800223117ee4802e1ee2f80050107438001e08001c908001df08826500c60801b410010608142068cc4004e6a1100002a08041110371ac80d22de38800ae08199610002048038,
  0x800b5710f0c4800c0816123001a2c802a2d3a6000280804751007a7080a2a9b72c00560806511003160809002b780001208006c50071e48012080511700039880b20800265521c7c803e888e98023802185800606e8668005402dd80011008d22004140b96d8001805f8d8000408001339e8800802acd047c0006026ca0000e026ac40046080059574c89880061ece04000e0800e2177995080b8080134900702080382de110004c0800185059268802a08053db001df48032080080500c5608048401650004c08122ad000708811c0800281080037701afc10040080e7c50050408020080f86f001180818a081e3ad00080480120596b8001a09cf8c004608000710a71a881da8a462c02dc080051103101481340249f400420d2c50002a041b5400180642a400040802803001bfc802c080061f0f73f4801e10123000a008047cb003450800c,
  0x807f5b011cf48042080002f064e6080682d69700012189344007e3d7990000a080939500a1ac80060311700030087450d00003080800802c39001090802208001c1023b8c80bc0799c400b208003b305aa50824c08000b3056d4883ec09f3a0000a080051b468d5c80a803aaac00ae021720005608001e7080026b009cf50072342f50006018f5b0002a090c8b500001c800608008ef0123b0800a0bb77c006e346240005e0359c400300300fc002c69f65c0046080016101f740802c080358d00068880180e97080016ad7c3c001e29c310000ed9f41400cc05e61c00060913c5900001080840804043008c7880b404d8a000dc02596807a60a03940046080103d01e8d080021e8fd400161448a0003008029ed0b4000803c08004ff0038b880020297bc001601df58001e081b7bb0010148050bda4cc0018,
  0x3d467003140841e8005a0800ddb007e2c800c0be193d000004802a0803b8900c42880100197580002989764000608032cb020d08802e473ebc0026019c7000240806d610013e8803408027170079e080d40802b31003bc8801c08003a1006540800e2ab5940082080035f013c20801208001390187148026ae56f0000a080334100558c8078b2b5c4011071a65c034e080032b0e1d9080c0080220900f730804808065ff0002e0801242ba94000a154848005008dd6810000288004080e2ff001080802408000e30145c88012592df4004808005fb1c2294802613b4e80010299268008a0800c77013adc8024080016f8d42248018193974003cafd424015e0322e801ae73236c000c01b564001a023870002208000d36618b4806e080179f05155080280414c0000e08d50df00001c8042080a111002a20800405b2d8002008010c9008e58809a,
  0x8315cb00018c805aac94700024280bd8001a0805a110063f48028080084100510c80ba1bbd90002a05d75c001e4f0b600024080089f1e95b8806609be74005a082d0ef00025880203a7f68008208022e50162548030074784003c180000752a904808008af55b0000348048080010f02056c801c62199c000c08001cd0199ec801e080037314bc20800e08088a500023c80be44962800623a89a400e2268380010e08076f10072e482224c3c20023a046efc01080801159004d4c806608012290d02f08002db8b3c0028127fa4001a2b20f800540800053244d6080fc92a7d8001262b1ec002408908b10000bc8006080033700f2f0805a23b5440010080012501836c806808007b565b1e4804c3dce6c002c33c0f40040ae54e40032080013321ac488034085929d0000f084aa08000290da58c801a08155f3000a288040080008b6a36f8806c,
  0x801c3301052480ba795a80000c0800cb501d718800e08a2a1f000074802408520510001f48040080003d08007cf03f325007e0324d80084080e453000180800c0800083391788806201f33c00100808fb9006354806002804400a8080a5970007d480080824f9b0009ec806c08e2a0b00001c80364485a0005a1a2934001608006bb0057c080383c3c5000040800c8901f6388042080008302ee3c823c0800043080067f0648ed028808001c901aa04806408007eb52973480026787100028058fe0004e0801f7b0012fc801208003d1198060801e080ab7100027c80602fab4c00540800db7013764801e0851ea700030080540e39580020080b6330034788096080aa57000f94802ed89c3000c208004550045d480ea1763d8004608004693443f4804802c04c011c07b1b4003c0800d81015cdc80182c1d64004608002e311c370805c08003cba5458883f008005ad0897f881a408003a10075b080c008062fb0011308016,
  0xc0eac001e080bedb002e20804e08003fb003a2c809e0825367000c08802a080070903da7480d00816ceb000bf4802a01e9000062080006b080013332c15d00a20803307065738800c080019108002e701f0a1003a080077901374c8012080009d46da4880bc0837c6d0001108150081816700013080540800935007798812405a3c0015205509c025cb355fc0174080a6e700513c801408001e708001eb058865002408009f7726e9c80402b8ec40036080229d002160800c19ca58005c07e290004e0801181007184801c073494007e30d5000230185ae00018598c90004208027ef0206a48030085606900029c802408006790bddc4800a081d7fd0017d0800e080a8b500662c802a29a940006008008530cf800808408002f904d338800a1bf5340024080031d21af74801e08e3200018a09c500014080394d00276880880617e802900805c0f00267884020268f40004080637f0003cc804408fb6d100002c8028,
  0x800509084d6880b608072550023a480120800cf15c9a988052080035f3c6e34801a26ed50003c06051800340801fbb154e30803853bfa00004763ae8000c08207f50000c0801e4664f40006080ca9d00052880960800a570124bc800c0d3ddc0212037c70035408002cf00c2c8813608098f50003b481040800c7703448c8004b1da04002c08030550017a48030081514f00076c800a0bbda00048085a5c9000030802a08027730f4a94808608155f50001108022080074b025e6c800810000175742ac80120913e07000038804c281e20005408007eb0da028803c080548f0004808074087d1610001888072080015d0515d4807c025ac4004208073f3003cd88078063e58006007156803ba080be9f000f24828a0803bcb03cb008022083610d0000e480080809f3b00321480180a25d400240d75dc0034082fd4900006c807a0803c430005688018080083f00f9f8802a03a3f4005408545bd0000748028,
  0x81e9250000a880560801cb702cc5c8028081091b001ddc8006080276b0051308014082abff0000688094066180001a080831b00082480102891c4011c245584004208087dd000350804e0800199093efc804212b7d0043e081f2bf0013848010b84dcc000c0800a75016d94805008001a305df9480660a3630003a330ef4003008010f30096b480020801b7f05496880c40c1d70003c076c68006e0801357001c6c81302fe974008004318400dc082ecbd0008ac8030ba39b4000208016a9009100802a7163fc000a48ba7800b408006490030f080560801e3d14d2d48052080903b012660805c080109100990885140835603000300816a080020b04582c800a0804ecd011b688014025af000466dbd440042164d60003e0800a8b029c148012c01ac0000408044d7003288806229a0bc008e08015f701a598801e080830b00797480680cce2c0078080556f00cdcc8022,
  0x633e94004e080050300a740801238f0f4006e080028701b940808408003053baf688024d69ff00330080305b00151082e21d70bc024609ddc000cc08000979bf13880060808ac70019e4800a08039dd004548803808ae839000028801e0800907365d1c800a08002cf06a6f8801208002ddd09c2c802458aa6c00f608033ad0276f080680803fbf000c20800408097510016988018080092b002f8880121e738c00200e0e04000a05dc90000c080f65b0025688006d28214000c1eb0940042080002b58b6308020100009d01ccf08028082ae4b0001e0801269e28c003c0801eef0c591c8002d6ba00005a08021f5000974804608000893f69c08018080074f001e308042080031d03be5c82760800059761a6082284fd1300282087e40900005480560515e0004e0bb8bc00180ba2e890000048006080011908001df0139d900060273c40018080782500e47c80820e5068000e0cd3cc5000004800a,
  0x822d8d000818803a08001c1028b0c8042085b8d10002408024080036d0ca4e880320800f4f0016dc822c085423f00003c803e0805999000f40803c08013af00365883701ccc98019808002b3049ea8803e47a32c003c087724000c08cfa8b00001c808a08446770002c8801008121e10005e880360800dd314ff1c802a09f889b0000188012080894500143480800e1dfc00be080007f080011b09364900129f9ef4002a777360000c08001370111a8803c08025bd000b10801a0808f650003a4807801ab34010e07333000280837000626d338ac001608011a10d4988800671a17400a808031a9095ea48068080062f0039ec800a08018d701378880200516c8001e5de9fc003a05ede80002080c55f0001e480129dc0d00046082e19f00018c80f20800871247dc0800a567c2400260803a790013a08012080010f01174c80180800905428804802e0e3fd0005408006d98eabc8808a080191500171c800c,
  0x261c8401aa156c1800f01f8c4800680808bbb005db88006080089b14aaf4801608001a50e30d08018498d200026089ec2900007c801c706c8c006208231af0000688016080317300c06c8002080433300b2a88034084afdb0000c08012080149f09ed0c80780d2f6c0048025d1c0240081846f001fa480860804f0900b2d080040801639000e28801a0800119a24174802208b71630000908060080856f00039080389fe660001ed9646c00520800d4f01db8080a8c5c3d00356080dbf7006dcc80300801f510044548012080004f05780080a8080602f001ff08048080285b00082080400859f6b000120800808002a102eed0804e08395fb0000dc801e0801993007b9880280800a93cd72388012297414003208004193129e0802a0800cb53518e480460800cb9928b00808037ea00006408015370627a8816408dcd53000010801c080059300691880e60800617121a5c809c06709c003c080661d00d5f48010023ed40032,
  0x8f8a6000460802e2500168c800cbc42c400120938bc9000018803c13cda00032080046904611480181241ec008a097941900002880040800061080006d025f51008a10000256c22ec8050080010d01454c801010000674973c4807e08005b337e120803008000c713410080440800265005fc8802a09e8fc0058775e0c00841c251c00142dc6ec00d20800c2f4fdc20805a02d29c001e04e2300064080089b02461880306588a8003606729c00d80849fcd00003c81040809535000e7481c0033c54006e0812ee7003f88801610d13c002a08000ad08000c1063e89000604128c000e0823ea30005e08016080df090013a480b00d1eac0064080244d0b994c828a1f6148020a3ebb5c00c008025ab00778480280816d770002ac805a0855111000120808c056768009c0802aeb02b7f0800a080f99d000ec4800e08001bb080059f014121009c51ecf8003a0800049a778ac8006a5af98004e,
  0x84594003c0819bdd001dc48096215ac000440812db5000458802286a414007808009e311fb2c801e30f3a80020080006708008050372c9001824f71800ca0c687c0026242788002a08008150e2c8480b4cf0f1c003c080005904ec64814208034630327c0814c0803fcd002758801e0800a8b08bdb4803608010af003b00802208aa44f000024821c0a8564008008010731f912c8046080085305f5c88044080eb5b00133080903ffd10002408001a3015bc880160800af1abd86c805c54ba4c002e0508c8000c08016cf1ce3f0800e03312400820800089080052705e3b1000e398374000a0811db50002a0800e0806caf004034803a080b11d00429080961d264400ae668478007e08002cf00fd5c81a60800a93008f0082040357e80168085a1df000038809c03cd90002e55977c005c0800d1f001b0480a6080b7550093908024085da63000228804a08031b102f54c812c112b1c001e,
  0x8ac9670000b4813402ab5400100cc9e4004e080128f068238840e080044f037dac80a2080013d080048100cd99002008033cb00122880641b9ff0001a1691bc000c0e0cd4003001b224004e78ad38000c0803d0d001db08090a6b4d000300800dc718d810805208019ed01c3ec808a0801b3711c6e8804808220030000d88026080195b00254c8060084402300003480fa03a158032001a488009c08010790101b0804c080e401002c88804e08545770000fc800c080028d0116ac80320813b95000dc08004080099b002778808065a4d800a80592b8001207431400c424045c00240800d8b00173480020be3f000240807e47003748809002d54800660a7d7c006c082ae5d0000d480e40e01dc00700801a23189c5481e61d95b0020a031efc025a08013c302ea9880a6080a8e50008c4804a0562880016080134301536c8014519124003ad70880004e,
  0x80da15003fb4801405195c002e753618000e09490b7000034804008068d700089480780802c09010c4480780961c2900000c802a0800db71ee268800c55a3a0001e0afb3c003e03f15800640816ae300012080d80800139121dd08186080016f00f4ec803e030358001601ce24005608018e5027dd080360801709059c84800a0804c99010bf08074ae9b380090180002b10d60881f802d36801360802fdb0178448056080283d056e4081a2080946d00c6cc80d4080605301b35c80c4027f24006e08073e7000550800408071870035588054084f15d000240802a0803217052314810408004630cc164812408ffdff000024806008228c500009c80140807621010394802a08005d5004f60801608001370a3d1c80bc07a6d4001e080015b5dac00802a080500300083c804c08047710057fc80860806191004138800a0818d450015fc81640806803006a94819c24dbb4002a0810a410008a0800217ec3c005a02d0e800a6,
  0x800641002bac80520816f690024a880066a4de400240801a7b03231c80740800cbb04c75c81482d081c00ba0800dc717d64881580a2ba1300000882c2080b3110002dc803001a5bc01e60805c4d0196f8800c0813d2d0000f0802a0800061087da480123e2d5800540baf30006e0800a1f001f2480120801807001390801e084fcd900023c80062c03d80084a24b800094080025700e3e88020051b08003408009250520508042080a71500276c80384b6e6c00ea0805cbd0170d8817408001910f2800809602a56c020a08000ad08001190472410046020fac002404dd5400500f8f54002a08389dd000118802a08001f7077d74800a26e470003c08088a500049880060801391001854803c1a88cc00840fc15c003c0831327000384805c09bda9500001c8070c99684020603131002f41ac1b8008e3be674000e1f6730006c080136d193d4880060801d63000eb48010,
  0x8021f506d958802a02018c010218c9d00114080c659000128829a08001a305414c82ac01f45c00b4081be5d0000d480340ce874001e3923d0003c080024b00ff788018092e08000e07127c005e08001855c3f1080020cd7fd1000004800403471c00240800eef0494ac8026021370000a1383840042a13ef8004a080075501c964800a231b1000300200d0012e082a28900034c803a0801159236d608050598580003a08007eb90b484800c08006ad028d3480180a5e6400b4042684059601d750014a08028bb0bf54c80886d7f04003005cc6400360802b6d058ec0800c17d0a8001e08002c54454ac802c3d97240004058e0c00069e3a000014573d18007208fa279000034804e0802753000e38800c7d0a40001601b8340042080004f08000c529d33100200308b0007008012b90225908018896940007a,
  0x8018490147d88062180734007e08006a301f4988034036240002a0209640030093c9c00c84338d4015408000431bdbcc803c08bfc5d00003c80c6080e76b00039080c0802230002603015400240c39f4004e2f692000e2080088305856c814a50f9580050727f88000a5cd624004a0800029080006d27d18100060802755003db48082068bb00038080534702f600801e0855855000094800649be48001e0b0414004e080c91f0064608088070ef000c658c5e401220804121003800812401f69801a407c770007e080061704c0a4804a08065e30099e0801e1909f4003652559800ba09ca4c001c5f289c00d2080c7a50006d880da07579c00ae08005d55f0bd8807c063ae000d4080135d228788809a082ba05000084801813a5bc001e0932bb1000018800c0808c3b005280803c234d08000820c1580018,
  0x8009350064148066080023b32e410802a77f3f4001808009f70126fc8072600d68000808000a3080016f072f39001218728c00180af7cc006a08240fd0002108006063b1c0012080043f066600802a02f994002c18089c00160800167063948811c080010d18ea508088082b14d0001e082067eabf4004c0801d870181a4807e0806f7d0030c0802a1137cc00f20752c802740260a0004264aa9c000208288850005c880400805aef001a88800e080457d00299c8006097f8cf0000108132080a44d000dac80ac080017f016dc480c00eaabc028a8488a000a8080085f0074f080160803b11059d8480d8086f5e700003c80120659d0003e08108430001f4804e1814c80024080016f00fdd080060800fd100134c80822800005663de080360804297028fd48068080b26d007d2c8016080566b02e428803016354800aa080621d001d84807e38ce28007808038d700d1c881480b794801b0,
  0x8002c508004c700994100de0801ce111edec802ab34d3000340802ea3000a68804a0a220c024a08000d30800151274561017008002572333c08174080c22f009dd8818008008330545c88168080031d00a68880240806ebd0004c08054080051500780880a008011e70d4718800c0bc340006608001e700a07480660800f5300ffd88018080031300da88801808008ad03ab488014080b7f50016a0806614204c00040f660c00660313800036086bf230001d4801e080011501b5b8803c132c60006c080014b1be898800280107c004235570000521e636c00420881c71000048809808030a9025eb88184080003d03a9208038080ec5d002450836024b33000ea0310e4022c07c5fc0060080089f00231c801e0800859006df880b408000830800823023ee10014b2d7f800460801369002424806008766b100003c80261b5aa00084080359b00075880360804be3007394801c024ffc0038108e6c001e389ff80016,
  0x832e09000090801208007ed1caf94807a080c019000a18804c3f750000f2080396b0037c480ee1a2d40028e1c2fe40030080006b11a714809808008151fe554803a0f5ca00026035f8400640810601000654803c080001f0800049265d7d000ec7d3d800180ac6d17000008802a080260b01741c8036080d837008378800a657ef4003055884c00500207d40120b57c3c0040081bb830000fc810299cc900302052c0c003008036e900a60480660801307102b80806419ad1802641fda9002049c78180014288d400016080044f08aedc8014080092f01423c80100801a210179dc8032081dce1000188800c0e7c70003a080120d0071dc801e232aa0002c08372bf0001a88006094e25300003480460e7ff0003805dc40000456f2080068082183f000f08806c08003131a49b080120805c6f005e7c801806cbfc001c08004cf004164805c08028310af2648006,
  0x1a368011802a228000e03f1e4000aa69cc8005605eb2c002a86733800280800511003a98800c080ded100033080620800455004484806c08004cd0f4e7c802e4aab88006c08039ef002340806c3d15f8006608000c10160d4800c0a006ad00000c808008016b500e824800a18063000260803a510015048072080019100f34082c2080018500ee5c804e4124a002d06b5b00004a0201ec002e027210001808009f70035a080080865141000050804808003cb006ec0804e085196d00008c80640a170c00de89e7a0005a20214c00740807a9b001fc480480800191046d5c800c024bfc00100e118c0002088146f000118800c080753b000260802a271054009c0800ad9029cd4803c080706300139c80ae080031d17a4c0830601b7cc01320806e89000430802e0e62bc00182d9234001a080156700d7f0810c0855d800026f002c0022,
  0x2d75c001e0800065028bf080062a837c0062081b27b000a60803c07f9a800a62be5f4000c08000974a0cf4805a08018b901b9908026080c06d0007fc8004080015b059afc800831c87400581d14bc003c28ba5c009801d614001808052bb03481c80b2979f800170d5322001bc0f2038003c0800a758b8eb083e408001af116138801e1414b40046080520005c08007130026388016082fed300009c80300802d3b056ea4815009529e100000c801e48060000540820a4f0001f88026080061751f2848064080187d0013ec801e08003f18fd2e88026080166d01bacc800a5c87b80042841cec001249fb00008c0417c800120801c8d0027c480340f64440030a17da400c608020e3001b9080fecbfe0400486592c4001c08282970000e481a40807b5f00b4fc81645eced400ac2a5e2c0050741fbc021a0858a8f000030808c,
  0x10641400605caf7402f80809a61000ad4806001a8bc00681cf1cc002a1047f800300808105008b288048080094d008638800c08002ef00fc50801008000df036db0800208009253be91c800c9db97c0016098bf53000018805a0c53ac003655f0f8012e565d740022093d0b900001880540801d1b000c6080ae250164003c08006790ffc9c806008001b1010fbc80500800ddb0020ec8060080074f0039ec820e0800c89001b30805c0811a1f00137881561e325c013c6c11dc008c080112d004574800c76436c004e0804a3902ee28800c08557b90000b080e28a1944004208071c9000a988054027d2000741fece800220800061080048b02b5cd00f21eaff0008e32eee400a20800d01007b30808c08059b100405880d80800af3002008826e08017b300b1fc812e8006f002160800ac10028e4812408016af000a8c804e080cac3000420800e0805539000374801615a2780036,
  0x801aff1113bc80123c4c780034024cf00014080059f561f38803c0801bf7000c1080364c159c002a08002cf060a90804807cfa001241aec980014080c1e100017080220b98bc0048140d84001e0466e0005404fbd800180803edb003468807808000c508001f703fb5900b00802947019408803a08021a105223c800808002dd035b4c809008006790246dc805e080031d09220880fe08001b700f56c84264318100004080018d00a9f880b608007c356b8648156036cb00030063dd0014e06c15c004e2521680026377f4400ac08004c7413274805a08122f90008408066080026b007dac80260f06080010080040f0470e8803e0800125012d7c802a080187d051998803a035b74000eba0d280004089651d00006080140df10800400234780006080d45f00048c8132080032b080062b0059e901440802acd021000828409ee6fb000008803c08069430005808034080078d37de388026,
  0xd780c00701cfe8401709c7da404000b90340006050118001408000e50126b0801611d0840020080690b0075dc801e0858a0b000058809409012000020800e4b0018648018782834009a089d32b00004880780cd188007e172a1c002a9665b801a636952c00840820c4500041c802208003010fbbe0802a38610c00265a6ec0005a03045400c404791c0402080023b03de0080fc773fb8002a09624ab00000c808636eca800100801faf0025c88038044458004e03a15c00425c1208007608005d106f63c8062045718002a0800977a62404800a08002f50580e0806e091434300004c80160800239044028804e08005770072fc802a080095f0e0e68804e08003a9006cb4801a080c9d90037b88042080091d00af1c8054080215f015d0480060804109001a608040080c6130002a0842622dc4c00140805fb3001f5482da0800bcb007698800e,
  0xa300c0007208001df028c3c812a08005f3041a48802408004250d2540807e5e1f3401800c4854017492f874006c3ba5dc007a0803805002710835e08006b95af36c806003d6a4002a5841c0008404f548000616efe4000e5806300066041fcc00181a3384003c080154301325c801e08005b30b03e0800c0830a2700011880660801087050414801608000b5051150806802ef00000c08002a5005a28807c08001cd080020b02e831006e15fafc00280349d400620828b8f00020080584a9250026c080037108005cb00ae39002a02381c007899358401baca0140005a08041cb00042c801e09ced000261d6954003c13535c011408008232a85848106b5ccc800a4080050900be30800a01fa34002c080452b00d52c808261fc200036080037100d4c4802a0803c71001f2080260810a330000f480300f22c400e80800a1300a5cc8080,
  0x4f4c800120812f2b0001ac812c080888500046c800c43ff5404660800115029bf880980804f19000428805a0baf9b5000004818c0808ba900cf3480ea3f5fc800460227340062100006507848880220a2c6c00060800eb90887e8800e080a1c5001a84806a0808785000258802008033fd071fa8805280bbe4005a0800455206fa080121ebe5c003215b998001c0800043080013d258961004804881000d2374ae40092080178d280bc880040750c00080ad804000e8080015d00fbd0822408000e3084d2881723407c4001813e48c00740801ab100413c80d06b64cc002a0506b8000809de805000008804c179b50001e080004f080010705dcfd0042242250004a0a6334008a56e838001e08001e710e4348078080b3f9000214811a08002a12a0f98806ab58984002a047ee0005c08012790148a880a80994e80030086beaf0001b880120801433027034802a,
  0x8019a913201880d208017e10a13c4802a0897465000030808c08000671b24388010069468002c0802e3708ffe08042080125f00a91c803408000650800125040075003208004077463f080ee47e6d401b0080f01d00021c803e06c1e800880cb26800aed63e3c003208054eb00b94880420ad324002a08039a7000550834c08034af00367883120800469307dac800e3aa018000a092afbd00000c803204c5a00024080027700e498805e3d91dc001e085048f000120800e08004fd039cd4800c08002e302b034807803a28c001608055c900f8d080080801c8103e6c080043c98e800061b64bc008670c960003c080037300b638804208043bd001c348022080821f000f608012096ca9b00000c805a08007610ce77880562cb864002a0800133080018506632901442207000012023a7c00a00b5044001208195df000618802a1c06d4000208003551a782080600801139002c6080180803fd3008b30803c,
  0x8040a30012a0803c082fd4f0002c8805208000fb081eac804a04e5f0002208000293986c48024084853b0002c4801a1e3a70002aaab0dc0078085cc17000074807e0800745007270813803250004180800bfb00b2b0801a276c7c004e080de590020008042080d0cd002bdc8060320dbc00a0088868b0001448060679ddc001e080002f080007115b5810036c5a93c0038089df63000064804602992800200801d8900bea8804608000df0800209093bf500060800665026f40806008007d302ad80806808007cd00289081b008058a3003f708030093841500001080e8052da0001208046df008364804208208210000a880180826ab9000648801e56108400062cbe0002f629744c039408000e908bf5c800208006f150c788800c13b7f000a20811dad0001e4804008015d7006954801a0730a80064022b300026080059f634e04801e080322900e438800c420170000a080138100e7e480ae390000000c,
  0x633e4026a01ce000048089df0004ea2fb4c000270fa30001e080015d0119a4803408037ab0041048020080628300032c80061299e0003608046a90014548040331c44000208005e7072b5080123b600c0024042dfc008208006c5ace480800e373664002433c34c00460800283056af081341c8958004e0800119101594802a10cc180048072868006c11f3b000940800a492136a8825a04497400580800b9300af8c803e06e45800584ee32801620b838c0012080037108003df004231003806d840006403bb9802640c49500216083b0f300006c800ebad048001e08004555813748028086bdc500009c80140801f99101ac4802a06c520005a04179401060a0020005cb2862800a008007eb04c99881d40f8280000c08018ad0179e8801a19981c001208004b10397708036a96afc0042,
  0x81a9a700150480540859a9b00029c80f608003292e63f0803a18bd6c017c0800fa302bd9c81c209b980000a08003fb0044c48074353f9c004e08005fb010fe88010ae24480060bd83e8000e08141a30001dc804845aa9c003491923c00124d5350001895c0a0006e08042c5001bec808207284000c60802ce9064164821208003550800377007af101ec0bda7800100802b310007088050100001dce7548800a02dbf40048023454001e08010390033d8800c0854a1b000180801e08000a708003350382bd0006334de8005c570c800088080043f00453080380807a27000d00802e08001af020184804418bb94002e0a34400008087770002e1a1504003608937610000d880080800c311d3a08803428e63000c008006ad1d9f10809c080002b23d31883741841f0006c0837bcd0003c8802e08000a701de2c805416e3b400fc0803ad500cffc802408004bd7c626c80f0,
  0x27daf000040800c9d006b88800e25989400060807a69000a60804017b9e0016a0dbe3c017a08002b30065788214081c1b70010b080085aa760000a2eeabc001a2dca7800220800d01029dcc801e08025ab1040588048080096b234be88140080158f001cd88178080163d05d8b882960801a3f00b9d480125322080040351e5800145601e000108b290000c004ae80000805ed3000e801c86000b008059e30004c080520288fc002a02c058001208005c9002904800e352ec8005e1344840068088811b0000ac80b40806c8f00036481aa080275f05fbc0803c08005db0745a880100232c8007209696c003c0801c5502211c8144080095f185ba48032080048101b820813e0d7a14003403cabc00660804087000c908254bc879800dc0800f7f003b1080181e702000140811fdd0006e8801c08001cd699e408080080154300b2c0801e,
  0x80c1810002f880a80801c7300579880a208004070a0c9481a8080030149eaa4804a03b2d00034080074f399018801e08007610690b4804a081890d001cb8800408002e703a1d08096080035f701eec8032d5fe00001008016c30284a0801a080011506d45c806c81eca4000a268ec000060d170c009e080035b19e908803a0aff14008404251c01a40802f11002a9c8330449ed4002a034800005a6876e400b610000b5034be0804218953c00640838cdd00006c805608007cd072f28808a08007cf00f49480165faf48001a08004fd007a44802a0803d91001160802a04213400186ded1c00ca080079f0081d883ae0801127000eac80480a2339300000c80ec0805db900067c8016080243d01dc28800808150b5000488800cacbb50001c0c1278002608009a30078d4801008002ab0800455011dcd0030021d5c00080fb98c003007d0fc003c08010af3f68b4804c1a3eec006e,
  0x8319d50000708004080039700c0d8805c0b6fb00012a82bc400c00c54c400fa0805ca7001f3880080800c07002a68800a0800b9b142efc803e8fb618007c08aaa7f000060801e0800de5008de480980815d6900080c81ba085e327000240805c02421800ee080055703b5d480fc027564005a0f9f0004200801345011940800208029ab00a72c80a008018c700d62c801a135e18008408001fd1d2f40800c0805917009aa880603965d800360e12fc00582957ac0018080055d01113c804e058680003809b33000360620bc00a60800f0d000f188002036a9c004e9fbcd8004208029d507217c800a3d18200080080410b0003a080280a0cb000c61f9a640102021e40030608000e938ce2c80ec206234004c205e3c006208018a7003e00804c11d4f8000202c9d400040800649132e04806e084aaaf000380807e812324001e,
  0x1c5cc000e0a012000e40800b5d072cb8816005e84800420801337113184802c080594500064480101ac16c02c6519bb002b2080059983b38480c40771240012080cad9002e80806611ed7c002664799800460800d81004adc807e0837583000420802c296368005a08030010024d48060d19f44002835559c000c080074b038d24801e080170909b730803c081050500070880148a0d90002208032f902136c8044080b377003464800a6cb610002a01b1bc0078113bec00720802ee703139880d82dba4800b0081ce7f0013888030033e08002808f0f31000018803c080011b721710802a0384b401860800aa9005eb083200811f59001810803443dbf8002402ff40003e7779dc004e0a361e500000880e8080007108002ab047bf9002a08004b103042c803808113db00025480541c81b4000c14363c005a0800ab50915e080880802ea508d2708080,
  0x4dca5800ba080036d006164803606a0e80004024510006c399e28003c08004bd02c10080fc0803feb03a99881d40800e3507332080cc8fc9580068389e18001e0801b4701fa84811e03ac800068083af810002908060102530001808000d303e2c0806601be540090216974012c04ef74002808010c10b39f4804e0801145004b30801208007edd429d4808608068690123a0801204a8f400301a002c002201e2b8009c080015b0cc42080e61a363c00f408015c1002994803036a2b40026c10c00001c6184680002186a640016a72878003c168720062402ef0800540380d00068262ca0004c261438001a49b1fc0004aa1f24002a34c6c8003208086cf00265c802804ffec003e035668000c1e56f0003a080238f01c82480020800de5032db880360256940028,
  0x80425b00049c80ac83dd14008c0c87d4029a095b880208972018000c580e300096080050b9ba7448008081669f00034c801656f658002a0828ba70000e4805a4d0100000c234cd8001e3d56fc0014b3fbe4001e053a2800280822e7d000df88006080014b08005db00c865004e08004eb0048f0803e08004c10035fc801c07ac34009603bd90003606c9540002080440900470080241375b800548bfd9000240869a9d000118800a08013070012fc803c080595d01c32c80200801e010015bc82040cc69402162c99c8014807672801206fc9d8007a080028708003cb015e8d00ea0800b1515c3b080ee0800337006b64805a08005510cf9608060080008901c0e080ec146bb800121534b4000c3d439c004c08018fd000d5c802a08062170241e0800c181ae8002c0867d5d0000d081f00800f0b083cd08014080e780010045df80008,
  0x809d9f0010bc805a080050b0a8cd88096a1768400360800167013c5080d208211ed0000fc835608011ab004fa0813e0855f7b00017c81d40807f310003ec800a02074800020c8f14000c0ae01400940378fc0084035a3c00d81b705c000201f108002ab8fffc0016074da8008a09e5cb300000c80c809023c00340800f53004f4480a8094615500000c80060800d1300bac08018080075100d350808a0800ae5c4a70c804808016150433ec8012b9e7b8002c05c9f00022082480f0009e480f60800469009b4081220806f0d009df480100803f410061bc80301962cc004a0800a93001d18802e0814f5d001fbc802a08001330fb838802620be2c00180c751c00f0034f84004c3c203400248985cc0012083e080098405578000a08068090053dc801809600c006e080012501bc5880be080016f0594cc8318080280700b70c803e172f600012,
  0x972ec000a4672980044083a9ed000050802804fce000020b914400b2080045d113028800290ac9c000a0805a9d008e2080bc080004704328881260f928404920816a510005688120080044f218458803c60000027ba870c0f6760634002a08004fd03c14080404f2b400060080009707c38080140803533077588803c08069a3012ca0802232c85c00240333240014083815f00053c802a0800685304898801008013eb038268800c08016331393e0801208033670036b480382d259c00a64f434000120823a2f000504804240702801140812f77003ed081b80800cf74f67808406069294004a557ae0000608c948b00001480be080094d04e228805a080038f02be6c800c2f36c400b4080235100204c801a0c2710009a4a988c00c808043250009ac80243760b40046080215f0451f88068024548008e045f54001a080398b008318800c4cd6200052,
  0x80071f00da70800c08b90b70000a880980849bb90000b8801e080081500798480040383f4000e4b10d800241df00000060800bfb0048648024080e449001964801201de880066339dfc002a080a56d003938802a0804e170020848076080123703ef88800206412400121f1b000006080125300236c80469f7728001ea7115c00680815d2500122c801608002b3008910800808025970155608030d78ac0002a110cb400520801b37009fa880385af1b800180aaf0bb00000880120806d730013ac80420801d7d143d80800c06fec8005a2879cc00a00836ae1000294805408147d100192c808c0e5234047a080023b0a6cc080045126b80024080017f00fe1080a27c76c400920ac92800c40800a9f1345808092816014007c0987b9500000c809e080f8ab000128803c60ccd000300697300052dc10c4000663f4e0003621d8fc0014,
  0x8fcdc8009c080be27000640808a0800061046db48016080012508002ab0124810014339de8001c080116f0161a0800c080025f080060d0065b9008c08003370050f08022080011b0e550c80301b2a3c0006080017f02dfc080860840787000094801e1d3c18003a08004fd004efc8026077a28066408190a3000270828a08134bf00023c80360808ed3002a7080644ea308001808008710187f88014080187101217080b2b0f34c003003fbac003e080024b19e3d0801e0303a4002829e88400020816ab1000700800c0808d9b0014188022080249b01d10c8084523bcc004e08000ad03bd008018055e3000380804807001420800a30531c002c031e4c002e0800095be14d88078c807180024080210d000f60806c08016130076c880420934657000024800e328a7800460260f400060809113007d70800e34f87c00602f2454004208004cf11b730808203e33406a2080051703f588815c,
  0x557ac0060080195b0925d4801432615c0006080003b3892d0801c08002950f6528803ebca64c0034a975bc000606e7780006100006b937b6c801e2000007534060803062388001646e3a0800725051bc000a08505f900024080669faecc001e080930100733880260ca5f40006036aa002700824fcb000080821c08092c30015c880ee0800655002bd4802a01bd38004208008ef016fec8036080258100fb58807e08007c308700c80ecb31e3c001e08de9d700003881f8080050b03ae9880040800665069360803823d5b0004c08000d30320b880120247bc000612fac8005007a0d8006a8c3fdc0032080928300a1b0801c0d2a380084080009d0460b080e401d29801c4022a80006c0937a8002e0800f5909f39c81fe080015108001c906afb1015e0266b400100804bcb00bbd4803814e36c0052080d4590003608024080146f01e5b88290,
  0x347a50005408007e100fe68801808175f3000478803c080020900a9c0808a08008f931d8dc8004080045501238480186ec664001a083745d000040801c0801d2100e0e8802403e340008604cef400240828ebb00034c802a7f23f800180372b80012080013d0587d4817452280c0184080010704361480b6076e98056208001bb54a53c80120800107025800804e08a9855000054802008022e100107c800a08001a501c4d0806608528c700020480141760cc0066cbebd0007c080d3fd0004f880200800713005078800a824574001e03fc780014a335e0000a08188750000b4802c08004a9003664800608043a9001ec8803408001b1088ec08008080009508001cd05e33140a809982000dc055f3800a41214e003a2237dfc03e436a67c00b493b1640028080067905160c80f013f464000c0878d330000b4801247bc80000608002590487d480080805c1d006c2c8010,
  0x1c07003f037c3300156c6631c00460801625002b9880263e9614001012969c00180801d5d00a9a480561b16f0000a89f49c006008000971b8e748066080004903a7d080020803eb9000494800a07a47800600462a800120800bf50079bc802c08022030007ac800c080095f032f2c80fa226d100030591ab0000c08036f7001b4880e01168d8008e62b07400c2080008903cc68806a081085f0026ac81340926d4003407236c000e096f88000603bc2c00220e37a8001a613d84003c08000ef1ac264826e08337db00042083144f8d28003a0804d5100267c801412cbb4002e080016f1b318080303b38e0002008002ef00c6e0800408170630000a88092080184d004ebc80780802f2701498c800611a3c800f40800aab0019b0806824f70001120803f3b00081c80fc01c59c00320806c31001a80802e08033470033cc804a,
  0x806fd7001188806c063f600086d7c4ac00460800371011c288014082c8d90008e080280803d1b0123f08030080085f07f6b0809e0803259002e7c81bc0819ecb00077c821a3191280020020f48000608009a900466480220800139045a088018082b780014064360006a08012971a0a84806208002ef008a08803a08000df052ecc815c080064d04b33c81da093f7a5000018801408219790004c080421243ac008e2012a00138080115f1c93b0802a08000590386648026082179d0013d080160724bc00724699800020082c909000140803438d258008c08000530800089a88e41003c0888f800348704e000748a45f8000c08780c70000e080ca0aa4840086246a4000180806295009d9080700836f85000390802c080395b015208809c31c160016e08003e500a0dc80b406908c0082084c8df000258802c080e18900110080460804b13002994806c080358f065d0c805c01cf3c00ba,
  0x809f370003b8802808067cd00139880300823927000648808402d030000ecd3ba400840a15945000014802a0c4fe802140857e7500003080320800f0700523c80180bc3840028081b833000264807a08269f90005788004080005931a370806e080067f0b440c8028080b989000f6c804a080006d0800517078b3100b4cb2eb800cc08001af0466f081f008006d900ab30825a3933d400b21d10a8005408000b508000c70345f1001a0811ca5000584801e080264b0011608046080bbf9005c4c801e0800043080014b079729001408003f109a5d0804208003471accec800a080009704c668808a466fec00420803277011880800608007c300872480f028f3ec001808a63c0086292e28003408031a9000bd08014080658f000f6880b220b2fc000c08003f50405fc808c081186d000214802809642b700000c807208003a1003f00806e0803c970016248304080040908c94c80620801ddb00225880de57a634004008026ad004be4800e1e1d000004,
  0x48b094007e08007131303c880743c799000480826add00010080d8080013703391080e8d2bb80005c080a9fd00062882641f840000820800a317c911c801a0a692800160800b930a665c801e0800bdd056ca08048080e593005c708050058b7001080801e170009e080881f2e70010a08bcdb900001482380800f4304dfdc82162272e0001ea1f2740014649ea400240807d9f00408480181b0764000ca609e4004c01dc040008b2df6c002e1936f8001801b018003e442b7c01d80801d3f05fcac802608001750233c0817a278c2c00d608362150007e080020802f0500296c808a0800125015c08800c080e35f00047080a00801e25000810800603f3540020080266f00b45c80fa1aa6f000bc6c9d2800c6082832d0001ac8052080042730c9d88468d00ed8004808000974a053880200226d8001002e668009808395ff0000c88018,
  0x80227501222880301d29080024135750003208035bd002cfc80d608002f5080051b004fe10018080013713f8f08006080033d00dfa4800c080364f03fb4c80a43f41740024085f83f0002448012093848000a03b55c001414c66c00ac3c470400f0080351d00d7dc80360800ac1001ea88608080033b05ae488016246ef4000e0802a010bd46080549f6db80060080122b3c7438803c38a4c000cc6a05c8006431f3e000cc566a7800140810a7100016080580a1c70000276dc8c000c08041ef0011ec80281caf1c001402d46c0006023a50002202be9c00180800083080015d065155005409c4a4000205d4f000947957c800d88c78e8000e09fc9400280800d1301e93c80a8080184d0077c4800eb6e700002278fd1400200713a40058560a0c00369bdae0000208001e708002c5016a25001c231da400d8,
  0x8032ed001efc805a0800061080017f131e690002080259706988c8022082dd000720800265011ed4808a37057800540474300054080019119cf3880061aa78c002c97e01c0018052064005806ba6c000e0800bdd003b788076086890b00002480741280ec0022bf32b001fe08006df0275348186080f1750001c881100d68e801ae05078402a8527764004cd7850c0012517e60005603c83c00240856f7b000244800408029830032f480088e550c005801a5a400140800935061544805a08002f5018da8800c032cf0001c080037100fbb8803c0396c000023fd184006a0911839000018813a022fcc031208080c900863080ae08006b9003c7480300800b4700b2fc800a0bd600001e0800e95002274806665e30800141980b0004e0815c3100026c803a7f23c00042080690d00045c80620800209285f6881e63c158c00ca,
  0x932000004043f6800360807a0500b064800208006170e95d8800ace5ddc00240802eb10168b4808a0800a6f11eb18802a52542c00a20801159467880801e0e6f9400bcaba6e4002a0800eed02b6e880ca081d34b00035480aa2f9990004601f5e4049808004490800529008e45000819374400660836e810000c88154080001d158f1080c00850eed0001b0804e3a53cc002a1129e0002408028c102afd88056080051706cfc480060803fe9000e60800c080035b0800371007899004209a261300001c802e0c706800b4026280004a5fd26c00540843cb700004c80060804973001ef8800c02b660001809c51b1000010804025f470006e08031a900719c81ce02d39804380d4f08007602ae34006008008591c3a9480243874bc015e02d2a800a20800419010cb4804208155b1001df08052080549100b964800e0800257c1b7f08022c681fc00240802f83007bb4806c,
  0x80009701ea8c803008025cf02df0c810a081792d002b90800a0960f5100000c802c080092f005194805e60f7f8001a10e094004008002b3ab9c8480420800d03016470801e060264000ca5c51c004e080ade7000720803cb3be480296080002b07f904803408007eb003eac829c02b5d400ea024238007e07ba3401060800713af1640805c0800a61001628818008522b30001788024040840001e08315d90005fc80120cd9a000640eaac8005a08001af4b82ec802408000b5522d74800608000df02f9108006080271700f3848018080b1bf000714802436bc1c01201c1e1400181546d40012080099b290748802c08025e10061a080c403e05800b4080f2330020d08212298a9c024c01a99c0052113190000204fab40052b84d780008362e180060aebfd8014e080283d003e04818e02dbe0000c0800f590828f880521675a40032,
  0x80179f0a5258806686817c075e46a920002208006ad00bb14804e0b9dc000140803daf00a7a880184bc0680010b03448000c08016070163b0803e08002e71b04948022080033d030210802c0fa588010c067200004421f088009c037240001893725000a2080f2bd00024480160800061080006d04cf21001201ca3400b40289ec00203d4dc40094080202902018480140800b1b001414802a08000e30f62308012082929700035c803c0800115080045d044df5007c10e02401201e878401c8080127d1e141c80020cee78004e08244bb0004cc815a64e5b8009e01a96c002a080042d00a7d882fe16623c0036031f800006081d51b000654803eb82ae8003a0821d850004748098080128f07075c801c049494007a8f30d800480c8e18000408016e5029af081400800f6b03113080240ded480088080079d02c358811608df8c0034,
  0x8058550046588144080017f019f70825c080050b005c88811008022ed0bca3881200810ca9001ca881a40816e170019d0812a0b1684012c9d191c003c2147c4000e08014e336d610801eb1afc400281dbcd4000eb5aae8002812e838001a7cbe5c00120800ed5009bc08006080402b00944c800a01c320002a92a0cc000208000b30ee94880280cad88001212cd5c002a179b80014c08041cb02c7e881c204c62403e80801db701dc94806205b1b000e238d57c000e08001510485f080644651980014080026908008e1007c01002a8da78c00240818c070002bc802808002d70c885c800208006f1003bf0802a080398b002dd480040253bc000e2cdd88006a174414000e080ac090017f8801e703d240006080a9df0001608070080110b318a808066083db3b00006c8042080357104b81080320800f0b01a8b48004080089f3a6c1480020801d9f0287c0804c,
  0x4512000d4080917b007948802e0801b470af1f480141445ec000c23d2240012080004308000c5309969001c08002dd00e7008006030bac000e32c5480016079194006ca69314005a08192590019208002080019908001cf086a75000a080170f1d2248804a08022db0284e4804208012790352f080a0081345d00195080b458d47802461af244034e3e66a0028208001a3651abc806e01acc000220800b9900bf64801808003a901602c802c02b6e400164f24f8000835bbb800602dc8a8000c084ff9f0000a0804e0bb0b3d000004801e09c56e9000008800608035170004f48072083d6f70003f88028065e08000e0800eb10018ac8048080ba0d00014c8006080014b03dbd08052338ab40008161b24001e0801253013e2080340742c8001a0812173000efc8070034cec003c08005cf049df4803e33dcf0007008060530136b0801408013d50083c8803c080c763001550803c,
  0x4d8570000408000e508001b1038239006c08001eb08002e3042091001e09782400440800b6f012ff4805a08003ad092fd88040086a0ab0000a8802a01cdac003808016eb007d3c8022080410b0495f080120806f83003dbc80c6437a6000860800f470c4cdc8012acbcd000e8043f20022208051b9008304836008092ab0029ac80ea080065b064c38800e085ead700002c803acdd4a8001e66da64001e08000b5050dc0803603fec400066bc9e8001408000430e2720804808018b908cbd0808e080254b000d44802408004e14e0a5c8002081f9f70000e880164327bc007408042e3000f14803089129c00f002ff7400340801a7b005d84806e08008dd1bc47080540806ee90080388060080006d1bc178808e02703c001208005e708008230028c902420bc48c02bc8b599c021e0803b0300e83081620801a6b0012a48036050600002a0801ad709b884800a05c14800680886677000058807c08728a10000308018,
  0x169f0c004e0197980102080006b08000716d6b2d026e137a780038080266f0097d8803408011390020d082b430efd8006004763800240801337005e408040063b40005a2800003b63e1c800c0cef7c00b62e8e180034080af6d003ea080060809b9f00146480020845d6d000070804208184eb001d548064098cb9f00000c8108080292101fe9c80120726f0000c080346d0377b8802404aa9000200800b29004510800470e0a80006080025f08819480a2021198007e5d4fd4000613aa3000180816055000de0800e0801a4d027d0480c41e8f04000208004eb185038812c0a9ba000a008000890e6fa0800c08000e30ad358807a08190d300029c801c02fb2c018808f08c0184114c9c029607b75800dc080032900fde080361bbde4000e08004a37e4508804208000ad052dbc801e0727a8001e0d04d40018087256300016c802e080058f0dd1908050,
  0x160228038a08005650cb14c822e0801bef0008f880360802f83000ee4808408006bb090e2c80a608001e7156288800e08399dd0003f4808208032cf010038805408138a70009c0808c0800f6706b998809ad5f93c002409b97c000c0800cb93c5e74802a0a4f40004e0800fef00576c8032080052f11abc0801e08c2ced000014802808006474c0a04803e0e97880016080028107091480305c9c940012200000b6378d880542d5d60004eafd844003e051ea8019e0804b1300378482ac0800313d51ffc832a0807b3b0023e080102cea400018893d30005c01af780060080201b0080488034080032b058ad080a807bde000c00800fe901566080121bf2c4009622b690001834dca0000e04195400060801b470ee6e8801c08028d9001380800605636400960800eb904c3f88018084962d000378805c0801ad5001460804008004930037e0803203a0cc005e0800acf0306c0821e,
  0x8002cf021a3c8058085bf330001d4802a17466006a8083cb030003f080fc080038b9c3b28800eab66f4000608eff23000050807c0808e010073988018080a67300049880d208007577bef6480924e9f4000364caac4002208001159454b0803208002870293e4800c082e7c300011c80600804e9b01965480122fa65000060822f9f0002d480540800265892684804644c07000142e9808000a080431f007104800c145f1400320800959001bf8805471e39000181baea00304080136700f43882d22aea9400100808c53008484803e413bd8006c08014b701e4c0800a08036f70054b4801834143c0042080109d187a288060080029504ab0880a8080028d006af8804208003c7102054801e08040b700046880740d58c00054033d28000a08032290039b4806e085675b0000e88004080007f0e09a08012080e7c5002454800e9352a0008a080824300d0e480640801b0517e17c80f8080002b0b75fc80ae,
  0x80118d009e448018081c11700065c809408001371e3ffc800e08233c30003688054080314b00527080c4084b7910002888014080028308002a1007a61007e08002690f13c480180801da50c0aac804208228c5000910815cb029b8025c080013d7c3e0080981c3790001e0801e251272a4800a0800269019f80804e08005e70abe34804e080037702dbb88036081395d000114800608048cd003cf0807208008db00600c806008000a308005510221dd003208003e502163880120803b21000fac8042024e6000e40ec69801861fe5d401d4080a283008d2c829e034e1802600818bad000da88048080041b01899880120955ac001676dbf8002a4de29c004e049908006c95df00001804e8d000262639b400400800f0701df648018a15f5c0006739248002428a280005c080ace7000d78808a020a1c0040080474b01cecc803808032ad0009ec801208011690183a080540808a5f0002d8801c0800709c3bf40800e,
  0x80008b4a163c800608006118849d080b00c3f500016080074b009f6c80440920540082080026900dbd88140b63ac805dc66742000482d9cb00012080065300341c801c0805215003f2480c8bf5c240010080402102b56c80aa0816a77000a10801c0800125015c788044087d70004608003d10d3fa480120819769001140806667ec9c000c17f67c0006079b90006608000c7300bc480360802db308de8880140800191080022d013f71000a080dfab0015fc805003ad8c001c07824c000218bd800040c60f00001803d8300024052548001e0d248c00660800047063d808054080120d003dc8809c08028df04236081ce274cbc000c04344c00420804f4902569880c619dd3c005408008ef19055482e208000972c9d9080c00800815002190805008a1ee50000b0801249249c00040c3534005608001c922cce8808405a77000060831e0d00005c803c,
  0x802f41054be4802a0813d9b00020880ac08010e73495f0801e2a2b5c028ac7aaa003a808006d32aa75080105ab4900042da604c00020808ad700c778803a081a53300021c803008073e5001e0c802a080172704d580802608010730a1264802a08001f30f6d6080a858661000160804d0f01dd6c806c0801625006cb4802c1dc74c0016052b780006c7c5cc001e0803835001a4080540ba7f8004208005c900729c8026414b98000a080064d002d0c8002080059f006c708034081ee110000a88030080023328a5c8805408008bf0045c0800e080161b012b2c8016199218005a080094f00d0d480182ed124004e0808f4b009c7880021c00f4012c08bcde900004c802808003ad080055d004d4d004408010f10044cc800a0fc510000608045bb00879c802a08023bf110df0801808004c702c160802c08002f535caf88004019a4000060800e5d01eedc8092080015d01e3b080dc01af5800540825513000750805a,
  0x8000a708000d3a0781500ea7e6a5000260802ce3000d4c801208001a5023000800c080025900c65880100800b230069a8803c080021d08006f100c571002408446b30004c880060805a9d0008ac8002080033706fae880520829dfd000a44801808697810000548054080007f02730c817c02c24c015c01f8c40184023e2c00a208086750043808032babc9c0030080260f000b5c806a18e748003818f128002a081bf7300011c805808011c5008124804e0801c8b023aa88006080563900f504802608080d7002480806a080017f24b6c48146436e20006408042dd0008b883ba080010d122544801409a5bc000c08032cf001d9c8046080052f04d5f880960b2b9c0050080029506a1e4801e0800d85019e10802808012b5003fc080200800047080004f22af81000c081e20500021880820f7bcc00268c6e1800580800aa900a488805478f54002ae080096b00404c804e19b0380022080127d3c0b4c804808069490031a4802601c1f80006,
  0x901e6100003c81d00800c250088fc808a083ac3d00049080420b80aaf00000480be0800d3f0c1f50807408005b3006a58808801d71800f20a39b4003a080001d080015b399ae1003621f8940038080016700a94c80163ddce8005c07e3a000280813aad000210800e080206905405c802e0800ae70055f8806c0807b1d002c4080a23d88dc007e0800989007800819208004550533dc810a0800443004be881600806c83000d988144029280002c8a854800825a62040006080101f06cfd880180233880074082012b0001008094dc060800500a8f98b0000088024080017b713e108006cb0d4c01201c525c013806103c00d8080e9a1001b1c82ee08018ad02a1e88016053514000808f251b000064800408009fd00374480da062290007e08000f1014714802a08004b10231e080b4ac8848016c02106000360800fad0021cc80480c11c40048bdd9ec000c0801e3d053844809c,
  0x810d2d0018bc801e3e6a10001208020fb010aec802e08029e900d0b08018080051101a640802608003a108003e5010ded000c50b034002841f5bc0002080015108001f700e009004c22a5b000a259af84001a047dc8000c080ebb1000460805e0803745001adc813a082bac90000d0800c10000250b83a8c62a081234d00014c8114084039f00004c80301ff56400460ff510004808046030031e080120802f7d0014348006080038b78579080184eb7c0001a1399ac000a080a231001c388090082ab030001c880c6080383300657c80140de4040082020ee0000c05a858003c0800a8b002970800808000a75c558080be080028308003f50218f500d224bb20004408304af0005d8804608003e511304c8024080024b080028100f36d003608012cd04f938809008e5d8000c08020ed008be0802c080035b11ddd8802808115f10002e880240800e170daa90806008001d300ad7080a40800c5f0030c8800a080c71b0021b480964b5ad80042,
  0x3a012800240800053080006105730100a2080044900fa7480201bd7fc02ce08b7e9b00006084160833ca300038c80de0239d8000408077b300cbd08008080440b0018a0803a550974007208001df548fe8804e08398e3000114801e081ff0006e8b0f1c002a080166f09cf8080041e8dd8001808018d91d578880080800cfb0067488034028c50000608ae040078064ac4000e080034702e328804809def91000008808208064db001a64801808000d3d3946480420aa850000e773a6400360a843c300000880160800f250012cc8006080017b6c3f9080480851ec5000360809c225918006e10d1f40010080003b0450cc8456588fc002e40829ff500012880040801fe10021f08084470298001408005930049c0801c363e580006080a553001ecc804208253c700061880bc080134905ed0080483a18d00048080110b0122208034386448000696c2c4007ac774680066,
  0x8038c900b5cc8016080056542e160803212644c002a0801777002138801c0800653016290801a0800dff04630480460813cb50001b0802a0334140020092ffd100003480a20804a7d00597880360dac6c03b20806cb3009f4880b004125800220770040018109464001a08001fd080033b0151c1000449642800780801849075a68800c94683000f808027e302e4c0821c081f2af00096881060af8fc003e085367700008080be0801da70e00f4801e212ad80012b0cafc00484d83a4009802cbe4003a08004c70086d0801a080058131a3ec802e0889245000060806e0b8b5c006a0812341001590812e08007f7026b6c80d8377ccc01da80fbf0006a08012310af4f48006220b90001e2d3774007208007eb161cd080420890640024085bff700003c800e02b7f80006689a5c0018080083f00736c803c080055d4bb10480120804a6b000a10802e2a9b640006,
  0x8035c306910c809c91f8c4009c084d9210003d4800a05e0b000804216f00046080078b00feac81824609c004a4082eff1000068800a0857d9d0000fc801208007bb0b34c0800208074e100523c803ca2a2f400301e616c0034082429b0004a4808a34f1e8005a080045d3979d4801808009593859bc803605ccb80006080500302bfec807e0801837044d9080fc0803857000408802401f11000784319a0002a080b6b10021fc808c080c211000154801cdbc774000e38c420000c2108d8002e02aa44003c0800061585f0c802c0c6814003c080090701661c806c5ca394007008168e300180c80e608001c100bd2080421cc064022608001f705db10828e08101f9000e1c80300800139015d2c8024080016f3107c4804819c56c000220e918001e24d10c0042902cd800420f10dc009021fa6c00f0090592f00004c81d8080273705ed94817c,
  0x8066100254213748020a01a70401c208bcd001560abab4003010a4f40030059b64000c01ae9c000a08008210ae7f8803c0800167a7b1408006054d5c00c02a420c001e17b3f8000c081d297000ba0802a027d2c001a08037f703eaf88018080013d059f4880dc40fe3000180800371156cc0811c08000e302f498806a08002b36a0c148060080fc73000bc48038080085900d64c804612d15800b40814c6f0000f083ae080340f00993c8336047f8800800818307000748800c0801163002110800608002f5072484802817244c002c3a1a7c0010416ff4002c1c7dc400060800d3d051338802a18e77400161534c8005a2d1ca40038080010100fdac803611e6e80030080020b2f2ce8800c0981d000100804e37002850800e080a3e70006c4800408040df01f29c8054081a86300147c803008004e1139b9c806814be340180,
  0x272d6c0080080064900265c81c008004c78d13d4800208000670c7d08803a0801bef0083ac801e74c1a800a2080309100209480620805639000b5080481109e000a808000350759b08052080247f0529a4812c0858cfd00003c80080803aeb00601c803c08022bd000d9c80360803b39000620800a0b631c004208003f11648f8804a206cec0034d3943400382a57c4007c0806dc3000204804e0cc288003e0785740222080031d00e3a8816808000b57bea088138422d08010208008f500f9748102080009d0289c08082388cd401b00805683001c5c802c3e88f400960ed838001c08108cd000ea0800c0800a1302f0b88012198f3c000c0821fc1000084802c02824c0028080dc6f000f54802038df4c00700800f29003dbc802007594c000a5b917001d60800c770020ec8060080013300e204801c081681d000d2c801e0800ec3029970800c080ba5f002c8880480809e0b0026b8800c,
  0x458fd40076080bc8300043880722754b4009208000e51743508064080ae9b0039a88012096e64005011f0840016080153d036a38802a01ca040024284d3c006e0800985016fa080160804219003da4802a0801a6b1106a080200812d6f0001a080101fb6c0006803ab700030d13b10003a0801af302b32c804e081f8670010808060b1ffc00014080018d00f9b881140800a630018b0804608000650b070c82ba01dd7002521529ec016e4ff85000280801ff300732080560829dcd0000948064080103d029b14801e278cd00018cd65c0006e155aec007e07e868000a0ccce400b4080151700336c803601a10000deca88ac001e085aa6f000078801208054fd0169bc8024081e44500024c803801c21400185d7664000a124ed80026456c8c001e0802b970040a080e286ba04002a08007cd07f00880fc06399002b2,
  0x3d0028011a2635540112178b00010a08000490efc54800a080036d429d98806808000e90e8b8880420801541174364803a08026cb000e70802008a20a10000508034080010f4ed4588006644c34000c0803c710052bc800c08001850a052480320800c89043c1880760846abd00047480320a9718012a04ab5c00600ca284000e06482800ca080a04f000654804e0aacb8007879b5b802a808005956006e88082082fe5b000264830e2fed38000c080b11d00ae208010080145926298080c00801d6301e00080128699ac000e7895c0001e1fad94002854141c0012177870002008031ff004f70801c7d7cd800320a269a5000014801887db2c001c0802267045414801410457c002a080bb6d000250808208001eb10cf8c8240020a6c001e9def9000020800bb92658d4806c035d2c002208013d51f6650849a15320c00240802da9024ebc8018,
  0x80018508001910b892100181fd0d0002642356c000c18ea7c00360800d55024da08010080024b01974080064ad95400320800aab3f2d708040900b10003207d02c001c080c9b500053480d803c48c000c08000a30205bc80660be2600038081ad110004d0810e0800b7b015d6480a608119e9000be882100800b1503d788820008008710ff568802418ef20003c0800305008278806408014b700672080de08049b5016e6c82400a031400383a5b2c00040800eed00a89c801408908c9000034800c233ffc003002468c000cc5e16c005a132e000004080095f555c78805006900800240f0190003042fb5000540801c8d005c9880b205a7bc001208012b905f580805a4a17a400900802cad05b07480e608032ad0035e080526a308c03140810a7b00326c803a02f3a0000229137c0060080249b003e1480541ce9440052082d6fb0003f0811c,
  0x8003fb02916c801808001071c026c801e211788001208008ad0172d4800208012fd05de00800602194400223e097000183d9080013208763cd00009c80b008cbce300001482a00802c09002df4808208003f1023b3880081db8e8001c0801efd00e2b081400cbbf0011a080015b08f534803a134d7800c008112ed000528801808009d909dcf880240eea70006e023f8c000c086e76500009480a20806c7d006ad8800a08006fd013dac803c080abc5000204801e080015b01c170800608006410fa35c800e08008f9050228803a0f2eec001a78e3c000400642c0001e08008db00579c80200800e8f041b4c8010063aec000c0800e870262d48006080467b002700802402bb18008c0800823177260809a0800599005bd483440eeccc017208001f76741008176080175d00ffec8306069f5800240810673002840802219f3a400080cd1cc000a08001391352b88030080009d1f1868800c,
  0x800853006db0800802f32000101b018000860819e89000e2c8042035f900054080064d057f28803408023ad00816080d208daa1300003c800c080065322ccec81b008029ed0c62948032d0d9e00004080289f0233288048083f07d00007884c4081b3850008c080280800a610f0690800e05308c003610000357629b880046d36e000120800977002724803008001a30800241052585004a08000ef092008803a08000fb08002e3091a650044dbae1c000a4420380042080448f00d5cc8018d94b1400566ca3280018121418002a080194500ce2c80300805c0f0002ec80f6080bcd5001df8812c0800e7500817080060221140004080128f02a744801e0840319000060803007470001a6080151f010bf484e620bc480018080835100038880580f8b3800142017a00040081c45f0001208012080031d0398f4807a52392800901b10280004100001d6687608060080020b8e1e20804a0800ae705533c801c,
  0x803c1f002da080280237300018080585b0006608072030c9c005a1575a800203a0b38017e0803ab703b7e4805a080075705e45880300802ae30018d8805ca96600001c08008db003a98801208033c10012e4800208013870042e08084c09058004c080079f0a4400809282546c001c8256240080080215f03427480c6198c880250050d480002362a5c002e07b378001e0c155400842a17dc007a0b35a001b0030f80000a09039f1000054809e08020ed00d370805a4031cc0076081bfa9001950801801afa0000e01ed94007c080089f0471cc8074080125f14485c80ea080008903385082b2023c5c003a08001b10125e880080cd92800babf98e400040c04bc00061164600014083afc3000068802e08000e52eb06c800808003df06e614801008000670679148096080f35b002c40817a04658400201452f4002e,
  0x1baa0400061780680044100000d274780801e0cbd87300000480182ff7bc002e080707900a9c88020080a0390003e8805809ee98000e4e3cbc00840804b070003ec8018080b28b002324802a08012411ddee0802a23b3fc003042cd04016008383c30003e481880802947002b54834cd820f400200803eb900094c803c08076db00067c80180803c8900938c80280877c3500002480b4080003b13dd6c80620ed5e00016028bb400360801b651131a8800e0bd819300000480340fba9c00900a04a5700000c8020080ae05002abc800a080006b022830808c0809737001978813608053f3017fac806e024d10007008137290001b08048080230b0cce408072080115f3a4214801a12d948006c0a1e70013e0a1734000408004ebd9ee1c80600800f0d04374c802008186a3000be481d208011c506f4f8801408005cbc0400080e21221fc012208002950078e881c20b8dd81000004818c0817851000104801e,
  0x16e66c005408010af019a3480601c9d64001280eb60005c07dcf800ac08013f3148d1080fc0805761000288806cd9d1c00030080044903f66080c009576005d8065fb0000608081430043dc802408003ad0085ac800c0822c2100050c801e08008ad782ca8803008010a30060b8800a0803e1d061b84803615f5880054080008308000a3741601002c12d0a8002e02a87c000c0803d9d0147e48098080298302e034800a080045d03405080922fe444007e0e7bb0001e08058ab002cfc807eb9c82800b82c4d380050089cc410000f88042080928d00229c8094080058f026bbc806e0844257000400801608016f700cef4801e080040f02311883606059580314162590005801fe0000080800b6503ca3080242e4728000408000c56acfe080a40804339000c6880160200340036143f40002a0802a5f0134ac80440803979001454808e080904f0008e8801e0800ce54979c481bc,
  0x62874001edbe358003809e9e7b00000882bc08000ad08001192f4cf1000e0866fc00462cc3580062080025f08c014800408009ad00306c80f6032cd0000808023950e37a0801008000470373808026080028308007eb0091c5006413cd1c00080800e3502fbac803c09e71d50000148034080051b01c2cc808a0801a17009858802001f528000c08012b902d8f0807625fadc0044876f04000a085f4a3000078802c08002a508003350359f1001e08010f1071a44802819854c006c05f75400f00806e45000a5c823c080132d18cde485c48f68e400520c70c800e602bf4c002a083bb490002188022157644000e08005ad002ba8801608b52df0000848006107250002a3dc02c00380802d490011a480229a93c800421050b400020800185082000802a2d37ac008e38e590000608001eb0f7a948030169d3400200800239008c3c800c0b14940064307cec006c,
  0x545dc800783862b8003007f888003c47a56000162ff61c00620544d000640800ed102a6a880320cca7af000004800602adb8003c087071100004080220997ec005a080150b007908801e08008e14addec806606dbc00030084b2770000608044027088003622812400ba080040708004c1009bc9003c0800ac10037008028082b73b0002d082480801e7100c3208058080088307da3080803c8c50002209a172500000c80141330dc00460804f25000468813e853b9c024e07f360016e19f59401262582d8001c080c4d3002d00800c1ebf28000c317850000e04d1dc0028082badb0000cc803208003c7006a0080d8080422904f5d0800608018fd02bbec80c00801039036374801012b61c00562f45c8000a0804f85004c748006080033542b238800c080399b0108c080a203fcfc03485054dc012808063eb00071c800a0822645000438802a,
  0x8a9fc006e605828006a0814a1700099c805a0800295006bd080080804c790008e08016080127d28d5d4800c0924fc00c608008c30f80708086080022303699480e208014750d9f8085ae385c6c00300741ec005808013433ad52c80081d97c4000a59bcb0000c0800761113e388002d166fc000c0c5b42f0000048012b7c8d8001e08004490046f4801608a49b7000030800805e9a0000a3e33dc00980364c400960a3cd00006047aa400360805f63015e388012080170f000d6c80466904c800da0800463007f9480ee08003370aab38821c080004f080009720e14102825a288c005c080003b08001e704a6ed005a026510001e080222104e424802a0801843016540812c15f8c800120804c1b00179c800c0805aa301475c80367d77c0002aa2fa94003c7a2b6400160806b0f000288803c025fb00006080065b01c70480365bc038008002ded80018,
  0x80035907d280801208380990002f4804acab428003408004cf003720801e0201cc005058844c003a06d2f000c6080069d183864809e8d9ec800040800fb3114240800608049730029dc80243018cc001e0800c07003810803808022db0026c080040632e8004e08001af0421a480080831d770006f48016081aa07000660800c080aa7100544880900800a99003a688038a32e08000650c33c00283af1c400140b980c00b80fb42400140810003000ed480240b07ac00de08006f70dba18817e08001190800191011c7d001a23b88800400588a8018685cfbc00184d07fc03c2157a98013e08001e700a5c48036080413b01c64080340673c800aa4d2c9c001c03270c000c082b35d0000548030080160700a0ec801a2dd5e0001e093c3401860801c2d00779880060c1ba1b000004800602c740004869a6f000240800b9b009b98806a,
  0xa4b040028a9044c006e08010bb02eab081c20803f3700192480ea08000df2d52b8802a05f8f40006066f080040080017501f218800601ffa400840846d8d0001148012c07ce0004808000a7030ff080060da4b400240c294c00d208061130038e8801424d3f0043e0800f53003944801c0747cc0060080166d022014808a8c1df80006645bc4000e63a700000a085bad70001ec801e0801c550041d0801e1fe1ec0008080049d213bbc814810071c002a080122b2dd980818e0800e21020fec820a12949000480806661001640801e23888c000c71522c004c0805f3b0006cc80660800d010150a8800c080026b105b10807208195790006e4800e526c30002e080d405000dbc802a10fa40002a080011b1c32b480260317e0003a08a4daf000084802405090400a806dd34005c080094f3d86d4821608044db00fdd0825e0802ba300b854833a,
  0x2e329000e4080067900c4f880a408297d700026080469b690400020800089080012518a1b1000408020ff060858804208043330023c4804a081012d0002b080400807c81000330802023183003ca080110b0077ac80420a75f800a408006bb00e1b0836a082b055000114803e08000ef08002d7019f01000a080812f004c2c800c08c1b40056112be8000c0c413000c00cf590002e500f94001808000ad03fccc80ce19a6f8004c080079f1aee30804e08060d900a41c801453f864006a08012af0e77c88138080159703d51881080802195042eb8818e0802b130007f480240a9d1400b406befc0040080535d00042c80240243b400980802033105be4803a020880030208b0e5d00004c800c72b974006c0800fe903258480660940c0003a0300e4003e45e1b00022080134900192c813484022c001c0800c5b0b08ec80c0713f340014136c24001008042b500078c8014,
  0x60fc0003c0801885001b48804208001d3051fcc802c0b14340036080008b9c7400802208001c100c66c8032114db8008208003977fb84c807e080050b1af35880c80825eeb0000e880ea6506d4000a08000830332a0802002fae003ee08019151069a4809608068590007f880f8052478014a508a9c00b408003b900b4bc80360802f7d0961c0802a08004450297bc800423ea6400420800a9702b620801e084a1830000e480bc3153f400481acd64002808018d90423b4803608008230215a080966d416c0002032ff0000408ba45700004880606a28b8002a080574d000b348050166484003c09b38c0468081ed310009c4808e963510000c09abd93000018807e06147c002c20c30c00c40800ddb3be9448110082146f000224801e080392f00ddc080069902d400100801aad00c5dc8030080139100552c800c080089f0038948006040a1000a20b355c004e,
  0x8040310110f881fc0801565009b70802a01cdf400c208155d50034d8804e08001cd00ee4c8048080017f01015c808208010f1082c9880080212680076070bfc000c080a5110032c48026135ad80046080191b005c1c803008017bf00183c802c0800b6592770c8012080023300c800801208185b10001dc805e08005bf045c6080300800053080008b438b4100d24339ec001811bf740008046b5c00fab4f768015c0800dc9298bf080de026f1c01f40b4ecc001e14d8f0000602a1040016081216d00016880200800191079ee880b2398a3c000e1a2328003608003fb23b8ac80220801b5900448880e41ef5a000360833dbb0001d4802408043bd04796480200567bc004e080062f004b50812c080552b007d7882ee55a03c00be0800d8564eba080840801a050063a8800808259610000c88028080008924862880260308d4003c080146f399aac80a60a3f0800aa08359cf000664800a,
  0x8000594c30b08020081251d003dd0804e02029c000c08004cd0be93c80705dd404005670e310008a0d1abc006a454f6801b26c577c02460b34e803f001b7780034080085d0482108020042e90003c4bb138006a080e135007584801e0cbf88001a08160550005548010080051b2068a480360800eb74bd248804408000c10800397013ca1000a90d1640006145e000066081bb9500038480480801079016f74803808364990001ac812601ce8800a6080024b080028d01d76d000272dc88002808012c10017e8801801a02800080ffda800fa1b5b740048080006b15a1dc801208eb7ed000060803e784b5c0010080a1e300594c8018080046300429c80ba054420000c596f58000c2a7f500006080015b00f0b480186ee644001e08092ad006768801e3db09c003006daf40032080022d20b468833a99bb5c004208001510c9a8081dc,
  0x802203007510805208003cb006444801a08028bb0374d88046035034000e08006c500fe3080ee0801ce10644dc8288083f04008a01be10003676acc40012080009d038f408026c85bbc000a053220004a080008b03d6f4809608093a70008e0804e0800503d7ddcc800a080398b00627080b60a8134000c06372400120a3c23f000008806c04b050000cb519c8002e08006115436cc802a2a9798005a084eded000294804408356570003948006a40da0003a08198bf000bdc80920803bf500243881ec04ed9005f40265180010080013d02ccb880622abccc00160800c2f00c1988012080142f003324800e0a249410000088016242484001e02a9300012080aef500b274802a4c8cd8005a4fd31c000e08002830c4958809a040b840014080e52500118c802808078e50180e4802008178250029fc801017a4bc0050080d04b00049c8040080eeab0002dc8006,
  0x1a44f400580801f9902c0dc8008080016702d424801c314e8c000ecccf980024080063d1efee08040086a495000120801e0a6df4006208022210015e08034080010d00d57880080802507000c58802808017b3119658810808010f30606d882e241cfac001e0568980080357a78007094dbc8006c09abf00192080036d0cec64829a01dfb8003c08107a100024080020eed54000c0bca927000004800608002a1015e08801e08021f1004a8480100800c4113a9c4802609c7f0001e080019908001fd00f7fd002408026cb0014a48060366a94001e4218d000300800da36d7cf0800c8f8f2800400800e21002b68805c06f2c000280fa05001a6c69e4400603e3f44001e0806485000f0880f61152ac005a03e1f800241e08c0004608087a9000f3c80081debdc004201c2e000ee08007cd00c39c81e073ba14015c84af44003e,
  0x8012df0169a8800428a940004e080009d0eab64812c080841100e4fc80f2c1f97800123710cc00180801db300928c800604cce8000a4d60ac00080c347190000048054ca9f64001c08007b509ad1c81b6328128018808006a1003cc88438039d78008a0ecaec002408038d700a5ac8010081ba3d000fb480a205c3e8006208000efc4f9b48036024d580022083184700006c800e0af4b27000008800a0801d71009354805624fc380016d9227c0084081c265000234803c27a1ac0084100003b6ba0b480620800139057fb080240800af3071b788070080043f118488804e0805f35002cf4804203b14800aa28d74c00400f573c00ce2208c801ae03921c015e0806a2b00074082e8c9aeb0015008021130010308064143808007408002b3009e20808208025b101b33c804808c796f00006c801215169800620d65dc008817e554008c,
  0x1986c000608031b1000b40805a080465d003e9480f02fc0c400481ec54c005a1a9868005c1e6e9000100800a67aff4108048081d3050003008006511494001e01d658008419023000a4080b98d0002d880d206cd24010c09959400200800115080017501256d016204667802140f7080007a145ff4000c0800a13031f1c803a55fe0000300814b4b0001e0808ccb59a80016324f54002008003a9005d7c800a0bd5580044080018513a780807802a9b000ac080024b41b788836e083e3fb0002cc80305230dc001813a4f4001c0397bc0212088f38900011080463559d4004e0a741800120800287080036d007e2500661550b800200d9a3800460800f6b003654821c10cdac0006080181300265880020800b03199f9c803c25a31400180400040060080122b019474801c37a5ec0038080067907e14c8036,
  0x8186530005c0804811cad0001838aa00000a1a8194008c0803c3500285480240800a1f007214807e029f90018003227004ae084414001e2a16980002080e4e9000194800a0800fa1028da0804414dc38003a7d696400c625549800c024f1f80020675c58002a0d52d4007208010f31eb3e0805a0807577005a7c80340df764000c081e39b000b34807a0800511015c08800a0801723030f248008116fbc003a369660001461b59800660801a7b0a53a4801e26e01001ba02c94c00120804c33000408804808009777089a8810a093bcd90000148468193fcc00cc0801543002e94812008000e9080010104f6650072080058f12dcb88040080316d0023e8805408005510031808002b9428c00300803bd700c3a4801004bc3c0024080049317dd5c80180b32ec002a08001cf12d3b080020fb0fc000c02947c001e08016f70031188046,
  0x621fc0054734acc004e7674d800020823f8d00019480b40302ec00480800d870032ec80400944bad00002480320800185063fb88034080027701158080200293c000646718380026adc8fc00be01e2d000d201bef40014d0348c00120ff4c0003472df0800120975eef00000c802a08004d5609960812e0811f4b0002b48064ac832400ba08008830074e880fc0744f0042226bf0c002e08000f10153f080387f97c0000c09e978001e080019906427480480806997001094800402c3ac007a08002a19835a0807c0807c73002d48815008000ef014b68801408012310152208012081b6c70014d48010c1ed5c0006080016f031650801407898800e80291d800385ebe7802fe0f4a340038020fbc003023354c0016080062300483080201852300010033ab0000c43d898002a080ad05000cb48032,
  0x8011ef494f04810208001a30153d881d6081a459000334808a0b2700b00000880220832ec00329cdfd000461495a400320804dfb015fa0802408004a307f7788004080024b0880508066b68ddc00c808000bf080017b0130ad000a0800683003c60806212f194006006ae5c03d65714d0006208003c7012c7480ba0804bdf011168804679f08c001a080085d00480880520868ea300005480660b494802e8080015b08007db00b2f900c008000b50314e8800875ac580006653e54006408055c9001d94807e078bb800080815adf002ea88084131000007c080238301dc28804422238001840807a9b000258824e54fed4005806a83c00aa04eba800180807a27000508801e080017b01439c8100175c2c003e0801aab00db1080040f6318003823c0f8023a02a4f400cc8045ec000a08008e9092a78808002c5b80010081800d002208807e080290303f7748018,
  0x1a30bc005e080011b0370e080989d1c3000400802c590020108098080016f134c00804e08083ed000ed480240802a4f0005a4801c57da7c002085b50c0010b326bc00c608007c90031c8800e7398dc00120800977003bd8800436bd9000a40817c59000178800608020c50032e4804eb67bc0001c0d8e28003c0800b29380310804819f9800012080018d06660c804e08012bf1b21c0801e2d7e9c001a08064030012d080100805ced0002d0801e080e9d7001c5c8026080812f00995880060809c2f000b84806a0809d6100a758803635769c00c8081ecf70000bc80360a9b2000062cbd2c002206a4d000060271d40014175384000408000bf0f44f4805a0800e350ed2a0800c0218b8000c3da250000c01af28003848dbb800900817267001118816c1006b001a0033a7000880803d79015720806803ac9000d607f0d40054,
  0x57da8001008001150800251011839006208413c300055c802835c04c000606cdf8000c080007f08001bb11e2c100540800acf003618808008132d9000418804e08000e9b5285480d60800a6100f270802c08cb78005e08002339aa1fc8012080a22f00052880620800281010dcc808e07a14800d20d3eb400cc0333fc004a087b00b0001488034080001f0ec4008012080909b000b1c8002080149f012458805a08026f500067c819e0c2fa8031657cc8400e03b3654002410ed24001c1ed71c005a35da98005a0800eed011bec804e080050b009fd8803e080011b39e08c806c08025cd001324801808042070180a4801e3863a8004601989c0006bb45e00050c25880002820fa3000c6084c519000054802c0b1994001208054c5001568803c315790007608002e3046ddc8024ab7374006208013ed0023d880340302d000ec36e6d8030c08001fd0f65e082e2,
  0x1646b0004208027e300652c80762b83c000780804031032c7080380832d7d0000e08076230b140026b72cf800d208008cb03832483fc08000a3075f448028082e9c001e080003d0b4780806e073a3c008a0ea490011a30f1c4012408048e500036c802a07e8400030085b54d000060804e021ffc00261176680046028914001861916400120806d3f002b98801292c8d4003208010af0186108078080611b00da60802a4409e401020800df3006cf881060800e7d0e0a9c80c608264e50008d0801a26cc3c001e080098f0018408004080101f002ef8800603d944002c08023530006748034080130d030da4803c08021e903986481c2044610000c05b968006e0478dc017202ca4803e4021ab0007a0198d4001808768c00cc81a174005a08001f7ba92608006082c9630007cc80d088bad400b601fd480018,
  0x925fab000030808a0800f1701f44c802a100016706ea18802408000130d9da080260292c4002208007cd00ccf080c83e65400064c98ce800aa0804a1d00032c81840801ea10024cc80bc2d4f0c00360811069000a4884545039d0000e02389c000a08008270344a08030080151f1ac4008048509a90001809294000ea029304000c08003cb48e10c805008685a500004c809008003d700a4e4801e1c02f800360800427003ea480580800d8701da24808020a07c00340800a13001af48002080006b080015b0713b10030080079d0a8430802808001af00852080bc080545f0109e880648239e000e0080169f001760840c080564d02ba88810a13b70c001c16ea14007835e14c0026396e8000460812af90008ac800c01aa3c003e50c660002407a288005808001f3037968800e01ec2c00c608000e31bb0c080400801d5d06c9c0800e080667300b5ac80421fbfa00078,
  0x800fd300a16880160703d400506ef47c00061b7270000c252a88008e08000fb080011b0abd1501b61576b001bc08026f500673880a8082cf8700064883486742f8003cb8a3a0001408017f50010a880100802c39015348804208002415200a4800e4f898800180818757001b68800a080291103ac448056080594b004a7880d80801acf03f628800447e5300038080197900fb20801c08002870108788044593da0003a083a18f00005480380f1a1400180eb084006608000074e200080960806d7b004a9c80400805345000bc4801eb2d238006e08111df0023ec805e259c8005dc08010a5030558802c08026cb000a70800643abdc00220803f590004e0809c0801a870e5338805a08ad4dd000024802c0801cf3000d7c801e0803be30025a080300800bc31e58c080180805a3b0003b080e237d0ac001818fd74003608b9255000090803e08005e702a184801e094e195000028800c091c99900002080e8,
  0x8000c5064820800c0801ce101bb18814257863404144da5c4000c024234004a0a4870005e080011908003fd0139bd00a42e0654004e6c98f000540aebd800760899dc005c08018b9010e7c808a08007554edeb080e22b25ac016406da6c001c0804337024f2480126015a8000816b088002208052ff02cff48014083918500010c80121a2a980028239448004408000c108000fb01b071004208006530b044c808a0820309000088859e0c02c4005451a44c0074790e14001e0801091025b708046124ddc005c045124002801d6f4001e0afce0003001f68000860803d1f022dfc804c0801a210131dc800e080016708004eb00f4c100063575b400be080b07d000618802a08088190005c48002080032900c860802e080510b000ce480322f3aa00136535ee4001e080253d0045d8804808003df0180a8801a412084000479416c0062,
  0x8016bd00d4a4802e42f000004a080e0b9000a94802808009ef077cc4803801a1d400540800a13691dfc80160f9a38012208023ef02f6d4819003fe1c0044040db400280800d3d007c14801e08017b903cc60800e08010af057644807008010e700569480060801e95158ad8806e08018df00c5bc801c1d6f3400020b14400016080aa8d00023480a801f554003c03a764002c6480ec01d4080551b007ce4835e030f30006e060e5c00cc080c19700244c800a21f1f8001408a00f1000020803c9cedb8000a12b2ec00d208005d17f62308032082ac2500007c806a080078d3b707880260846517000184800a0299e8001461ab30003c0ffc6800887df6e800920805f4700651480e2329880005cb061b8008e0800b57004914800e03af30003c0801faf001448805e080233300ca8c80022e72d80064094196700003080121812fc0026,
  0x80a4d10004b4805e080028308002a50118b1001e0f3c0c008cb33e1c0052035598000e7336f400420800097040fd880043c3f9000323c54a40112080eb6100037880f21b93ec00b8793584026066613c007608036cd00ca0880de07962c0066080ce2f000420802c08479d1000058804208003b9110a048046080018500cb88806c0822c8500072080a2082ba030002dc80360266700086080062b008b0c811e0850a49000318800e080153d013b7c813e6060d000d6083f1bb0003248134065adc002a07b928005e69c92400480801445003084803c02ab34001808003595b8fb480900fd0ec004210aa300032080a5cb00146c80d806e21c00160802cff031a7080021b796c006a0800043204d38804a080892700cafc800405fb5c006e09cc40002e0802861009684800807f25c002e080097102f0b88176086e3fb00013c8424d943040074,
  0x38e00002ad3c60400521fdbf8003808020c5006338803604aa94016c11f82c036c36c1140080080265306be1c800a0500e8000803fc280058029b6800140801df507928080540800443903598803c2621600012080013308003df028fb50048d48f6c001e080085f0e2730801c08027ef01c2788014080232f0479f08066214ec4000c0800e7102835480240b192c0004197fac008017e334001c0868daf00003c802c3170fc005e558c3000a40800b51002428809408004eb00f96080c6387bf4000e90668800340808bd90015308006116a0c002c0801c2d0060dc8006080298f0069a08046083d99900003c80aa08006851d27c080300806859001a2082689bc25000c80837ffd00010081e602158400ac033984003c07679400f00800943007e6c806208160f7000640816808005a700ec9080224fafac00440814add003734800c,
  0x623e0004018336000262984bc004608000a3080017b01f219001208002950608c4804e0c16680066092784005c08000df080016701336500be0e1738002a080025f00bd6c801a080012505c080800a840d8c003e8ae050001c08695f30001688026051424002e08008ef0203108018135960002a4990bc01ee08003df4ba93081ea59fa8401f2080f827000138801e0800071080010d329a0d01c20808c17005cb880aa0800989004bc4805213cec0001e08c1fc008c0f2f54005a0819aef0013a88004080002b0a0350803e08054f700463c80a0080028d00792c80021b5330008a080139d000ba480360875b0002408000bf015ba8802802a918009e02b16c00821b0858002a08605fb00003c801e2300280020080399500c118801e080ab4d002464802871736c0060898eb40110080063d147cc4805a0802333041578814e1e3abc01440809ce3001a4c8002,
  0x3ce21c001e08b2915000070801e86137c005808000c508001df01389d008408012b51b9f84826008010210048648156080135d1bdd90828eb73c1400280670a4001808209690010bc806c9a07f4003c09e37c001e0800e9500151880a4773cc00004159738003204057c002408c10cd00007c804e080232912a2708078080018d1ae900804608c79c0066ae7548009c0802e3901eff080480224a000f208002813e545c81c608011ab006ed0818c59d108000e08086cf00104c800c080350901796c804803b1c4008202e470003027baf0003e0800a75005674801053d86401b8053a4c001e080565f027e788052080149f001af480ae0257e800080801c2b0009088096a02f2c0030759a540004301c440012080074f48d9e0802605a064043208069f7020dd08240057a3000a00800f4f13c1d0804e080014b080024b0483fd004a9002800030,
  0x2ac624001208053db015738806e087720700004480520803d9100481880680c59c8025c0800c070024f082460800a570315e481b833b644000a08007cd01e8408026077564004209b390000c11eb5800180df46800040b86e0008408010a3001e78805008020b900f66880280a98a80050039148005e0808ca7003e34809208008db004768800c46f9d00028080071f0042c0801253091c000e02960000e208005c99f57cc805008005d10cb67480ca10000670474a882c60e57e4033a080121d11890881a058c598004e080187f002a4c80583011dc0012021ac8001a08000bf1f2a7c800604f71800e8099ca8004e44541c006e080285d03f430800a080007f055d34800e080037701a320801008001b10a2a8081200471c0004a080096b062e548058085b6e500003c8048940b0c00b008013570899d480060804c0f023800802e1d94e4002c,
  0x59772401ea08046b100c6a880d202ab040030092735d00003c800e08014e300d1988018080010f0a8268803608014a1012a6c80583e925c0018c1833c00122ea238000808005118f7758801603261c006c082462300120c80120406e00006376b3c006805cd4c002e080a1290002288078080473503ab18800e07a57c013808e8655000064815c05629c00161d2518006c536610001808002ab00630080201b8ec002340858a230002188510080f4c30048888078080015d04ea18801c56de10003c0aca88001a02714c000a08600c5000030800e0802849005e54800a040e600026196c34000cbfd7e4004c0c2004000c08231bf0005dc801e022bf0005a0800463003534801e08000bf78bd60803c0800a3901abf8805a0285b400020305b0005a02c1a400de0812761000ec0823808006c50075f08006081fefb00009c8024,
  0x80036d08008a50055dd00589c2d9c001a0802eb7010ac8801008871e700007880320630ec000c029cb4005808004ff12215483380811f590000f4803609f6a1d000010803c080079f0038a8800c0802573008b608004080010d015ac880e00894f0f0000588178087f7590000a8843408003b303a7008028080398300e1f0805a08000ef03438c8008c5b294000a08000b304e3a88020080010103ebe880185dce180022059b2c002496417c002408023290d4274800208070a50008b0800a08d9e4001e08010930bf4c0801e1723bc007e080098f003438800208199f90001548030081c50d00029c805a475cd000901974d00042080009d02aa8480480809dc300bd7480fa416a1800080802ff90066c88088080281b01ced88042096924002c0800b9baeb71484840d41fc004808000c165cf4c80060448c800a4a4576000d228552c0070c7884c001e08000fb0125a08056239efc0084,
  0x8147050006f8800a0801583001c14804e080d8ad000258805003cd48000c613c100030080033b0bd830803a081188d00051c800610443000260816793001ef4805a08c3300076041d84012e35cb280046081064300017481b608000ad01bb7080a203df740204081a4650001748318080094f049aac80020973143000010801c13d32800c8080169f02a5a8803a082c75f00090c801a080217d085d60802408000a3017228803010b24800360625240006080756b000d408070080003d08000494390e1003208001f3036844808e08045d90026a080080809241001a90806c0802f7d003fb8802a080014b0778e48022080307d003f60807401a1f8002a08009f513484c808a08000650315b080d6173c64002c08128d700013c819e0800cb3007310810601c3ec016808016a92c715c822e104cb800980844acb0001e8805e080016715d5e481ee086750000a02049c001a436b0800460707f40020,
  0x800c113e7a208062080d12d001714800a080e807000798803e081216d0004fc800a08004b10037f8809e3c64c400160800305485a908038080492b00172080180ba250003005b250004e080096b009b8c80120800ce374b3d0802a08000a704ce14804808008e111074480300a0a205000014805a082e7590002a8817417b0d0007eb5f304002a080015b0141e08558080262902cd10802a0f2fbc00b2bd0978001807b858003e08001fd0347bc801207710800dc722010002a080578901851c801ad3cb3800460800f0b6359348054be73ac0042112830003e0831909000254801e08105cd002db880280222780006086730100009c802a08281f500052880263034ac000a05311800782e4e6800969d4f1c001a0cb3c80054048cd0000403c37800020cc42400106e1f54001201b420000e080084107b5ec802e4b09180068,
  0x8022db009948819a080836f0162ec80c00804645003884849e433d78001c08003d700813080561038c4000a08001eb00c8d080f008002ef06c69080d4080094300ea88808a0800a9300209c800c05972c000c6784e4005203f1e0001869c8700006081f9e5000204800e28c98800040800061081fc080480800133035970800608016e1056964803c080033b00b61c80120800f0d1e3fa8801e389b7400180367bc00200aa8c4002208011d7052938800608019cf16b1a480260800097068e4080301032e00012080a2130001fc8004080076dcc4ecc801a034880017e8e310400a40519f400e208004273d26d88186080102125cfec82a620fa6002fa080a03f000384809006eae400267b0040002408c4f91000058806a08027550dc1ac80301100640008080035f02605c804eb4a648008408002cf080035902d7d1001c05b698002001f658001c080016101dca08060,
  0x83131b000168800e0ab5fc001c0801b8300216c8012080002508001011f04a10020023da000be0372cc00800800aa9003ee48028080013916cb3c80ae01a32800260802a7302dfc4803408274310005048030080392500159c8020080059300947c80eaa897300036080259f0a235c80ee0800e8f0e5e4880260895c401ec0801f1b0011bc85aa032550005408005f34bb418800e08069470016b480060802b2702f9c08006020ef400222390700024080ff650007f880983d32c8006008003cb0090288018080069d0aaf68804e0aaf3c000a0803335011058800c08395ed0002408084226f980050db1c18003a08011c3041034807e08001b1080021d009709003c01d31000180800685034b008024971fb8001e08007cf4f6ddc800241502800700800a63af63f8803c113b200060080023b04c7a0801a080013d3172f480040a9644002a08008f504a970807208009d902f7b4801810abd400a2,
  0x8e8ea80010080954b000558800e080026966b54c803c0203cc002a09d8a000184310f0001c08ac3db000018800208474bb0000c48006080008b080016f01d6c900308953b8006608104c0028080023b0511bc843202d0480366cf03540144089d44d0000548018080e4d300213c802a056070000e0cfa84001808075c003c0ce36c00123d56f800120801eef002c0c800608915350000e88006064ec4000a080220f000e888014088998f0000508016b69364000208008150025a08046081081700342c80e0097758d00001c806402859c000208002a152b86880347b23a0005a91e4bc00140804d8d0324d480120808837001360801e08023450256fc8096262a7800720a0ccc0024d94cd4012a08006cd06487880540800acf02c3708020080f25f0020f080f0031db0022e463cc40370093488700000c801ac217c0002a01aa04000a,
  0x4f1b8008a08002bd00849c802602f0a8001604809c0030081150100038480a208031ff008a18803209843cd00001c80700802597000ad48018081cf1500009c805408039bb06bb14805a053568008c3040c00060081ec9b000e00805a080015b0f4f0c802820cab400ea08000ad08002ab0a31e900fc0804a5d002610802c0805455001f78804608021e900ef6480c008005cf18edcc805c080163d000a5480b2080007f0800139069c31000208d518b00002c806ca34bac0034027c6c0026035b600036080399b043d7480a6083054b0005288488082885f00011880ca080669501d79c8060080548f02598c8002080017b00aa00800c080c6dd0002c8800c0801741002ab080d6080003b36f00c806e67e038007c0620d0004e080468b00201c802a080086902ade0801e080d3c9000d44805c080034717089c8036080240b00d400802409d2c8002e0ee50c00500992059000014801c08023ef01c614805c0800a6753b7cc800c0803dcf02101c8006,
  0x5cce800500e8228007e096029500001c8060080079d0d4834803019b27400281f6a34007e0d4100000c08015830f64c8809008051df006c788054080028302a9608024083bd5b0006a8800e0800281080064900a39500400a6b240014081d873000ea480a20803aeb003c1081ea0800fef072cb4825241c628030e080038f08004090049ad002208006df08e908803c180001114a480806203e4dc001208041ab000848806408007eb00717080140821a8b0000c880340803145009840801a01e1fc001608001330299a0800c0800f5b001bd8800609b6c4006808000c10800233054405007808007ed0082f4806602ef30001e08066070048348028052b540062089dc310000e080483bf5d000a80800e8f00110080e4080019100eb788058080006d12e7a881500803d850010c880ce0aae4c0112143fb800720a14bdd00000c80ce12b9180330080023b7930d8804e080009d035024800a085acb9000048805c080001d12e2608004,
  0x16a55c0008085cdc00282e037400840826a950005ac801297cbd800a808008ad002e9880680800529080061f0066b902bc04683001ac3bfb2803b80800101016068800c11c3100014491ba8000ab70a8c00060800185017ef8803c7530f000500803ad5001a90802804a4c0005a2114ac003c0800f29003ffc80021889b0002a08124cf00173c8036040d5000343710b8006808007d300284880240561d000040b5548001208048970018fc80f6024c1800e6080127d00137c80e23a7ec800ba0800a31018ccc804803c1d40030080025108002b30240cd003ea8b97800160800f31029eec800608005030101d0800e094774004c2f1624020ad94f2803e669bcd40012a89db800100b71980008297b98001008000ad058ff8806608039bf032424806220a518002eb8116c003221c5380058,
  0x13981c033408001b13c617482a6080092f040428806c16e360002a02a03c00080801bbf004204800c07ecf4003008018f50064b4801e096d8f900002880160daa3c005c08054c5007f34810808001fd83e2d4800408ca84001a0803a1f0006588082699f840078048564009808009ad34f95480640801b73002b5c800830869c005a457b88006450f9a00002ca4b1c00cc46c2140010116214000e08000b30630b880220812f7700309c82c6206d580028080e76100010880149f5480000a080052f035f4c80600a7c02f00000c81dc0803c17000794827408112cf0000e4810480fb04001e080119b00e61880060225dc001e081c931001880802e0800449007a9480081138e40036407eb800460805579001ca4805a08042f1003c48803c08002c502a4b0807802ca00006603bd0c00080800eb90fc5a480f0080a057003154801e400b08000a,
  0x80244109dde8803c040f2000140837c9d0000b88030080011905a368801c080edf50001e08066a81e54000c08f0de7000024801a0819e1d0000c880b25f1c6c01fac0a6f0000a082ad4900006c8080081c1350010ac801e08001330a0d6081321415b40016081918d000870809e056884000a895380005c0801319001928803408019330010208008081186d000190802a0800b99003a7c840808002810068e48004080150b01457480064c129800ce0809bb1004664801608002bd008c7080c00509700006bb3dac00a8742554001a080011905a20080600809caf006a4080b80804d41002b50800608004cf00731480620806ffd00290080900800233009da080880800355458c708042721d94001a0800ad90367b8800a0802a8b00102c8048912dec000c08005e700360c803006e6dc006e080b95100196080280809f61002970803c1000e2100b3b88008090448005418cb2000400802eeb000720801a,
  0x49acc007214c1f8001e033bb4005a080741b001ad8800c080037105059080d60aa27402c008005d500b6ec80160825bcd000138804e0808b910001d4803027bf64004e080008901dd00803e080010f080016101b275002a08001d302e490803a080700f0004ec8002082a0fb000128802a0805f7b00281c805461003c01a8064af400ba08003ad00a51881b203f61c017e0800a7b8651888014020570002415623800340800f0d312b408008080074526c2d0801eb1317c003c2034ec003408016eb000f24802675825800b40800089a2bf20805e0899ce300006c825e08001b108ef088002b0e784003c040b7c0006080051b09f3e080520833de500065480140802e1901a504803a63f120001a12f56c00a60800d130513608014080029508005810101f9004e2eb76400ca6b3988003e0806b2d00083c84d8506d54001a2c07e8001e02c6bc000c656ddc005e,
  0x8026350017ac800e1ac560005e08043bd0188dc801a03db70002808001f300a9e080080800595067af0804606adac003e42afa800300aec54700000881f2a3b95c008208000170bb800808c08004690071988012080135d002074801608000bf0902b8805a080026b00981c804a08005fb68965081b630cf1c03e80768b400423e19f000240802ae3002dd8802c0800295080039702a3b100160800a39ab2bec80780801d1b189da480300800139080048101088500ea080122b080be08002d27a240022081a6bf0000d8802008002f965f428801e080002f08003370dd375004e08008db01fe408190100030508a960806008015c105586080860326ec00e8726a8c000e0800455008218801e080221b009a6480180806ccb0082ac8054059a44006408005ad005b14809c08053f301e68480c008098cf001464805002182c00b81471440266080006b16eb78802e94b00c006008008bd00a8fc8014099e28700001480520802fe700c1b0801a,
  0x80f547000bb88012047424000206761000a008001e70800281012b11002c08b4d4f000058836c0802e9d09920080340682c80024082cfd1000270800c080e7f10002588008080038f0106e8805e08007bb095f3480fc08026ef00177c8090080930b00d3ec805c08018b300193c800c3ef12c00d0172e2400980294a4009408002f9004b3c80a4080e801000fbc828e0800b990019188016080006108000e90e8d6500540e9d8400060802dc506fa68800208013373f52cc801009d914002c3c81a4008408003d100697c810e47ded8000401e12000180479d0000608002f5141bac80ae218808002408008f512e7c0800c0f8688015e08090c10071d4809452d13c019408017d5002a7c800a0802bbd000e288014270e60000c0ceca80022076bfc004a0800a7b16b470806a0812e6900303c80a4080fe4d000304838e08045a30430c88042080384b072c0c80202134b4001e08019c70020f880be,
  0x61518002c08009354c13c0805a03efa4006003ff7c000a0800c31009f78800602682c00da022c4801449c151002e2080555b03373483b80a5894002408d4a4000e0806e29000698802e2ac66c00420ee6f800300800095048e5880480800b659d4ad8801208001b70a03bc8006080139d1b9648803e063754000408003054ff89c80120800e171ddbd0805008005ad0052108034061458003c080015d080041b022771001a020594000c0411c4001e080915100635880520800fa74e0abc801a11fcb00030080aa3b000950803cdaf61800ac080092f21606083200800e9b178d60806c83e14800400800d81015378803e326224018602978001c047ca00021c40fba800082652280028080111507d2f8800e065c74001814c3d40052086c9770000788002080319f00065c8082081239d0008d0800802cba000400802ecd041b208024,
  0x800061080006d0832f100e40e8558000a096f3c017a0f846000de0b106c002c114cf40030080195103dbdc80b40804d1b000694801208006fd5493e0806ca90d38000a04776c005c0800049080012506b7ed002a10ac78001056bc980042080017f02fff4803208d0d3f000020807608001bb02946c80b61cbe380060057e68004028d718000608008f5461d2480e61dc270023a080107b00349480300807255000ca4854a08029470040f8808403bd00000653c0dc000c08008cb0145ec801e08000ad08000e530612100120808ba9005514800ec9e620006a0380040020080335f0024dc802a08002c5402da880280800c83032418803c17f6d0009c080139f3e0328800c125a600002082792b000124806039911c00342bcddc0032c2c710007e0801ab103adec80162adfc800a82837e8001a08321c0024080a6ab00391c800402067c001e,
  0x2c6f8016e07a774001c08002c500843c806008000e500fe34801ab88cb0000a081add7000dd4804e080215f003720800e0800dfd006104801c0800a9fbbf5e4800e080e94b00077080040800683019a88807e04e594005a080fc430005888032080080f5d8c8c807c08003e5124164806008000bf080033701ee7d011c089a5d100003480060230680064083899f000090803008010a50857108006090d3ef0000248096080035f004518809608002bd03b304800c08052a5003cb484fe0804c8d0002e880146b03900022080036d018d2c8002080006506935880760800bdd3731948026031f10002808006234581c0801402da2800120802a0105d1cc80220813931000450809823530001bc0d4108005208000b50ab9b481740809751000324803c080049d27078c806607f308002c2037e0002a050564007208004d5260eb8807e1b9d9c001c080038b5c550c800c0831469000384806e08004ff75fd008058080562f00561081d0,
  0x8bc158000c03720000060847c710000cc803c2ce70400140917791000034804008063170072cc806608013ff211f68807e0284c40002049588002a08010850038ec80a608019ed1099388072080c253009a44808c08531490000ec82684ac7fc00de0800139239ca0801e0800e75015084808a080014b038310819201cd640024080082702c52c800e080115900fd58806c57d55000b208004070b40cc83080803e8700121480540cccc1b000004801008006ad00999c800805a464003008003e5011954804e0c3958006008006d9002858808808003596f7ae88020021928001e197c6c001206e938000c080c6f100062080580800397217b90801e08004a300a79480120ca59000662202cc002a0c087000e6080078b007bc480be1ae2180014083aff300004080d203c38c01fe080bae30002e082d605438c010ea8ec780022106dac002a080158f000cc08014,
  0x8001cf08005ad00c5250006139148002408007b5336c10804e08003cb080042d0057ed00600800c2500377c809c080039700d78c83ea08037f7000448801c0806b75000c308014080065501ec08801c0801eef00e190800208152b700060480180800af300dcac801c0803cf10020348048a0ab8c00900910b81000024801a6af9c0000a081196b0014f480a4080755f0005a48052151bc000080801421020390805a0800b110060bc809a1480c8000c0800f6b0aeed0801e080033b040b2480a40802e3f0014e482aa0800b2d00151880d445f9b002be72515c01da23ce0000ca040d940054082ad2b000144800834552c00520800199019e90801211919c00420802e7f05fe6880147bdac00082083ed650001448018084e33d000114801e080017508002d701d37100268bb9740018084fa2d00005c8006080582d020d288004082d8d5000240805084ede0001008002dd00d980802a0a00f6300000c805c0812d5100109c802208017b31c4a90800c,
  0x8003cb05a178801208c1a4009a100006766a6e0809e080091d006704803008004930129bc8016099a3800a2080015d080026500e545006e0800935001858804c08000259c8e2080024371740006080033734c61080720800611011f3c80be506f100174532428008a080139d171edc803206ef300060083d9f900017080100bdd500096080aabf005d3c827208008f5a7e720801e52bd0400300800ce30a4cfc807e69e668003ca1d4f0019602ba3400020ca52000a606153c0002080dc3900019080580802af10043e080fca276c8004e01e5c40020080051501eeec80220803307001c088008080014b0bd4288028080006708000970396d900242fda2000329c69dc00288baa0c003c080187117ce5c80c208002e708005d500d51100820819e91001b848042080009d02e63880ea0800acf224184807402030c02e6035520002a2bc524006208015650014c8800c09b74650000108006,
  0x801433040b78800e08026cb000ea4807608005fb003990800c051eb800084528780034080008b08003370319810032080d5c100013480121911680024300e90001e08000df03babc80dc4cf65c000e086f200006027fdc006608005bf007468810208028f70bab8480d882b70403fa08000c1020fa0800201bd1c000a08bf68000602cf4c000827cbb4000610e9200042262b0400760d13700018821dc001ca082aa5100010480a2080c3d10002c880a208005fb07f324804c080566b000654804a38f818005408ef2c3000010800a3830dc00ba0800a390e2c38809c080062b4fbe10801407aaf80046082dac005a04abc800260a967c0246080715d000af080d04c26f0001e080b2f900285c800c080044994ff5c809e0809cf100d1e080ac08000710314e8823a067c8c0048080b5690001ec8084080215b007b548014085878900005c804e,
  0x80235106963c808a051108002010c92800280800805978b8880060822dc500014480060e4ae00078087f00100009080ae080082109111c80360252780080578ed800161236b400080800f5b201f5c801208004c7301928803408001676a6260803c034698006e0a02bc00540803f7d05381c80b205ce8001d40a8048003208008e9003d5481a208017ff02895080b60802ab9008d048004235ca4004406379c0052080032b9196b08096121f44037a121c30002e473b14006c982f44001e0809739001b00800c08003351164a880200800b9b04019880102dce58003c0804505007bf08014025138000c0800481059470800c4386f800c603e4f4004803eda400660803d6f004ff08054080565d001558839a0802a1d01f374804e296d1800060be29c001a080092502163880ac031bc0000c080229d02adf880ea089323f0000fc80de,
  0x143b380014080080f05eab080760881ac0006080a0990056e8802c08089fb0037608004080c3b5000138801a83321c002e08002bd01ad1880da0802069000b9c805a0c4b20001c100ab800aa080ac8b00c3dc819ca9f284004408011e703253c831006c06c016208000e9039ab0803c74a9a80036082d8530002ac80f608003590092a0802a08001b708003d702fdb5003c08020890eed048066100001fb508a8800228941400046bda4400320b33f0700000880700802735013038805c080037153cd80802e11061c004a031c70008a09ca82b00001480d0c6288c00b601a4500012081386500029c811457610400b42a1bac01020313e8034e081520b00031c81b0080fe0500346c803408000b30daed4802a08022db0fd8008008082de45000070801ca8e508004808050ed035a7880206bf638000a0800071080011905e2e5003c613134009208ea8fb000028803a08044d700063c8054,
  0x80201b0065e4802202eb18001a28a1d400ae0803023000aa8803c437410003c080181303a85880900800aa90092c8802e08017b9001b9c80061ef1b0000601ebf4003c08002f50f003c808c0feb3c01064cdec800de0800611004a7c80421e8ef804c83075a801e0301db80074080092b002f30801213fab4003c08067030023ec800a055260001409dcb7300000880360b770c0034080015b0cc51c80360803f5902f178808c6374e0001e05933c000608024fb0043d8800609ae013000014808208024c5050d48804e07fc2c001e080116f005c10801a0801273002ffc803008023450a96c48016250f50007e09ff24008c04c66c002a955a9802282d956800ba08111970040c48052080089f17e320824e0800c61004ef481a2537b4000aa0800049223f94819e08059f500dc10800a58d034000608006f700429080080f1d000034,
  0x802531010c20819a0899cd900008c81de088cb0004810b8a000329b8b7400720800dc7001378800408dbc79000030800c0800737002328800233a21c0028268fd4007e0800a9f001f08802c080292304e5b080642c14f8006206a9640234160934028e031180000a08005812ed61c8042ba2298006008000354a134880620804a4500050c80be080f2ed000558800c0800d4f077d30800208031d5012e8c8070080184300b8a4801e027090000608016a9043044800e08395d10000e880b8080375d004cc880181e5b0800422938a400060800fa103aab880a80801f4b003dc88002080023b459a64802e080008902b098804e0801b250a0614802c1334bc001c0803637000b7c801e081c3390003c0806e01976c00fa080087100c99081344b0f88028608001a3079f5cc4320800419004728800208047bf00049c802a08001b70464c08006080062f005ac480342be15c003e0ff850002a,
  0x800ce305bacc80e42e288c001e29d3c801140f9220007c0800cbb091cc8800621aa640036080463d00fd50803c08102fd000c188024afb7b00024080019102479880140debc000040ae22800b408002930388508012087d8c00060801723040fe080141090b8007005368800d2065f04001208007d30376508024082ce0f0000a8801e08002f900ba84801a153f3800342f88f00050449330008254a19400260811d11003ac080520d80fc000c0800233014cac8062570f40000adab554009c080022d121eb483127d3cd00086d2e534000a5bc950015e02a2b4001808020b101294c802408014d50018148268080021d08006bb0087250162a608a8000e02180c006404c0d400020801fb50013008006073eec002a4c4da00064d1f2c800300801253017778802a08054f7000aa480b00817ff90001fc8052,
  0x81c7710005288008080076d02e468803608012310049b480340d8ffc00300802d610265748024080620900ba24803c080298300defc80060804897000318802c080092f069ca080960800d813afa74802807ad84000cc1067400020b3e9bd00000880c401d040000c1d2338000201c90c00d008004eb48fabc80ea080042700ecd081e80800a9f005620815608014cb012ba4802208014e7092d9080420808687000e0480360966000066080010701953c803048459c01ce41be78024c080a60d0013e0818025446000200fa8a0006008007130aae60801c080015d0d07b8806008240bf0004f8800e02f1c4000c02f6fc001808055a900e7ec800a0bf7f0003818cf4000284bf4b0002c08002810076b8800aaf38e4001e080006d080089b0248b9001216d3f4017c08006170c1b6483180ad3e40042a44a4800121258ac005a593560008402d0280186,
  0x80fe8f004df4807408008ef00f6a480b85125bc0054080118d01b2f480900800d3f074bec810e08018d70437b88056080cbb900396480405dd41c005008006b900895c801249bbc8002808002f50679f8800c0800c1100f480807a84c64c000608000df91d480801e644024000a2f625000440470d801080807c73005408805808076b700061880f206373c001c080125f000c6c80b408003b9196a7c809608003736b72b8800e080cd9700112c80100801d710119048002d4e4d8000c080065b00616080780800905d3ab10803c08000ef08001d313cca904380801bd7000ae8829a5495fc000402841c001812759c000608292210000908018080777100576080600877200012add3fc003e0fd10000420c079c007860afcc0070080032b006d2c806674f760005a75f6b4001808006fd078e648072299358007a0800a97001864800408554cb00006c8014080007109b6848016,
  0x73fbbc00100800551066624809c0800dff2307e4802a1ea5c0010a2b1dec0016080002bb89200804a080357702014480300800ab500774480480806a8701970c80940438fc005a08032cf000a20803854f7f0007c658848010a08001990800355032fe5019e04806800dc0803cc704c0b081e20800ceb0277948078082101d000284800408e46400062b55580006080009d82cb0c809008034450155ac80321b8158002e28a8d4004437f9b4000a0856d89000120803e0800167282d3c805e0800095043a2882c00840747000098800a08318a9000594805408008330043ec800c022f14001a08000470483a0805e03bacc0060080062b0d0d7c8032025940023208062db01038c801e8f772000380369500004084a9590001088012080c4730071ac803208067bd000320802808019b1000ff0801e10782c0072080009746ffb08038080eb31000dc080ae1b973c00103b87c40018,
  0x8007e10480fc8020282a5400041e066c004201d118003087f1c8001aa3feec001801f20401540855a5900006c828a0810823003298803c08005a72257f0801cd81e18002008002a5038668803408080c90006f080140800071055c188024081825f000280804008006cd02a000802c08048b9006a28803c080274d007ed0805e0816f93001bcc8032080283d000d108010085b7e1000090822a08006d329d65c81d20800ac195dee8802a080002908000670a6c5d005a0835ce70002d0800808005db1a1e60811404d528009a08000bf041c64804a0867465000110811a492e2c01fcda331c00b0080109d002f5480340800653020904801202bc980020081b149001fb880703d2978002a0800eb91b48cc801e08000ef0178988008080040916a488801e036b5c002a12f2f801c8080152909aad883b845cd680012080159b003534804e0812dcf000a68800e2218cc00340801df500a50c800e0800c7706c988801e,
  0x8309110004808002c2b2340060064ce4005408020c3012374800403036c001e08003fb02f6d0800c0801db3004b7880260854e7d00002c80d60ebec0002608012d1014d5c804004e54c000e08000df1230c880c4248c10002c947a080042084b1eb00022c800a08049730004e080f00803761005e80809203ac3c011201c9680074064870003a081c41d0009b48042080045dca6de8802c0807b2b01990082bc5af1980158080aee300051880302437180210426668005a01ce2c00048351dc0066065a3000120801345004c5c807e080692f00dbf0803676755c001a2bf87000360406c4006608004072b53e8806a0801069002544805a030570002c08003fb6eb05880f60fd21400640fc24c00180800abd00e87480721bb4f0057e075fd40076080062f00c88880120800d850022748012080015d21540080060425640030,
  0x804e1901bbf4815c08014e703240c818201c64000420b4d1c016e08000d302b660804608027b30a1cac800c45846c008c0440bc001c0909840044c4bf4c001e0804f81030c0880e897bcd8005a030ffc01ce0852775000228802679480c00160810a33003e70800c08a44d10000188014081452b001b50812a39feac0534080040f12dc4480080815515001d3c80648eb5dc001a230e78000a0a626cd00000c804a0803e2f0039e0801e08005d17bf364805a08079a3004ff08030083e0c3000050800408007552ba0b88042033b1c00320910a0005e080599900a9a480140800359048b8c80186cad3c00f6060520000601daec000c01f0e400660800b99a625f08088080006b38c16080541113480012080e93300066c803808001df024ba480365a71c8006490729000fc19c33801bc08001850b034082b404fcb8001808003a100ad688094,
  0x9e4b5001080800751213020825c1737d8009623154c006e0800043080013d05e8e1002a4976ec000a0bde5800260801115000f1c802408006d308007370022e5002a08008e97ffa3080720b9ad33000004803c08003d1080048b003a7d004604a0e800089db2f8001c08016e100c4e0806208005090064f4802a080015d101eb8800455c5c00116080294700cfdc80462076d800660800d55001dac829a080928d0009d8803603810c0054d4dc24001a0391400012d57db400480807fc300155c802408009251c4774804008022a3003204815050dd2c01160c8a88003408021e90de7b0822a05ece400e408018c727614c81481abc74002c080107b30ea8c80221eabd8000e080081522451c804c08126ef000174801e061d58017c02cc6000543809f8001215e30c000408000df99e3048030039e94007e08005570227d0805c08000c1035408803c0824269000c808202,
  0x8cff20007201e29c006a1390c80002089f30700008c8004c2fb74000808aefbb00005c801e124a90001c100001f1243c880121c5ce4000c416964000e080db8f000d40803a3903840062080061f006338808401e88004ec033e4801202dd228001e02bcb4000c08005ab02c1bc800a08002090093008030081a07d0005a080300800241159240800c0804771000528800e08058c700a754801e0801a890113b0807c026928003c08200c30007e0800c080006529fdd8803601ecb400320802065065188800a08000b502d96c80309f39e4004e1e6a68001e30db6c00020800bcb041f98807e0800d8d151fb480b810002870e6ea480260a5b900082c293f4003c08016d901002c803ca0a24400120292680054080183b0396f08014082b9d300005880f608414c00d203e6a80052d3280401b0080b3cb005ae4803c021d8c01a6,
  0x3a568005a0c5edc000c08001850100548022080004f2dbd48803277a1f4007865e4a400d20800565002b10809a0862fa500023480981dccfc00ee08050a1033cf0810a080246703a41484146278b4003408001eb02225480020683d800160807d750004bc807e0800d8d00d3e080bc0b35e80018be3fd8001e0800335011ee48070059a3c00ae08012530642c080060816169000da4801a080457d00190080047927080026069904001004e984006614a3c0002a080917b00aa7c80d29de6d800240e4d80007408000e901db58800408017f30c3c90800608146990035648042080002f0800301065401013421aeb800ac080023926d54080660810189001014803c0e4f54000c0803c530399e4809608fe5e1000018815e4c65a4001c08008270487d481a40db2c400840805e45006384800e440d88005455b2b0002405b778009c089683500007082e8,
  0x733eac00220800dcd01ac40805c6f9ec800120800fbb002f2480480800265073aec813608000e902e098807208251c300051c810408011ef023d74800408009ad4ae92c8062027470003683cb34001002f72400300860e5100006c803808079b70008ec80900804dc900040c80c408002cf0c1dc4816457fae40108080571f00e0d480760803103003378807a080013908002a50ab25500880289740066037e1800b606605c002e0800a7503a6b082785e26a0002e08187c003c06ee5c000c14e9d4004e08007bb03fdf8812808ac25900003880e4080052fa38d40801667baa4001a080050b0082a081020800e570013f4840008002a10076ec80140b8f641000004803a17dcc00012080276d02163c8024089a9c0030083317500009c806008007730082ec800294e170001c0807d1b004368805c03b740000a08008dd001af4802a25eaf800204b3538000a080097101a2a48086,
  0x80aaab008580800808646c90002508058080006713fec08012d75f44002424d08c003020a63c001e080335f002598803c02f4c00206080157f00404c801e0805347002ff8800c08016f9011c20800636854c00360800823272d088030bf81780046091694b00003c8090d4232c02fc08002dd1291dc80dc081ff8d000c24800e080083f01c5b0803c0808563000f0880b2080810500c33c80480801a3f1ce9b480240800a1304a4e4828e07e0c0000812d310000408cda5300001880080345c80076084115b00003c8072080049322ab0880264ebf0c0060080038f017e7c80060800e2120f650804e01e6d400280800119080015102850d002008807d1000034804609523800080826ebd00047880a8080009d0ac6488048049b98000c0800b0300223080821ff7c400920238e800b21115f401dc0b87f79000004809407011c0156080067f00d578801e080b2b700093c8152364a7800ba,
  0x80017b03bd94835a08ae3bf000020829a68980c0120080958f001e5c800c0802eeb001e7c813e033d48001c0800fd11474e0806c2041380074083712d0000e0800a0801a6b0009fc807eabd0b0001208042050241d4801e095cdbb000030803c08001250952f88036027864001a0803aeb03353881a4393e9000a6080009719911c80420704400018084e8dd0001b0804a0801a2d005dc4802205c568003c080541900cb4080d208004090063fc80060e2890001a06f32c00220391f800d208017a5000d2c80aaaee4200318021e300078041000005e0801fff000b348008083a48700022c803a18e340000c08050470049f88020181b98000652e20c002294dc880062a444840028080042d23507480480801b3700149480c20277f001560806dc30046648028080002508002091686cd00544df8d40056080062300ef60801c080e2fd000198825a2192ec009a,
  0x80071301d89c802a37c918000a0800edb00102c803e08011a10f7678800c0801085265fa0800a08015f7073734805608002a10e4020801c086f9b300004880140830c490004408042080032b03982c8012053e88001c08661970001e0805408001fd2216588024750990002c04f568004c045600008c0bb28800187a38a800187efb78001e0809e47004a44804208023f3000e4880400797b802660234d403b20a0d58003806d508004c080028dd1745080080806539002600801608313bd00030c813e080049d14dbe8801e080ada100222c806008084910058ec808073a6e4000c0800493081dcc80120800e4b00e6e0801c080348104297880aa09941c006c0727dc0016100013706a1d080a2082a9c500009c808008078970022c4800ac69558004e0800b2d002f34802c0584540010081683b000984807208001f7260c40805008058ab000860803a08121db002904801e08047cb041af0806e,
  0x801ebb0035f8807008150b5001b788108080cd49000228808c0703300174082d2e7000a78800a0807b5f002904806c2ad6bc0176783bf003d20800377013574800a0800029067f988036027e94001e771570001408018a7005008804008010390057488042080240b0043a4805abab1f000241d8c38001408006b90e1640803c08019db0098a880b208147190003b48038080e6cb000494818c07952c001608010b10543f08012aaba0400080800ab50077a480540992a400100800d5501b4bc80060850d850000d880601061e8001e080010f24776480a408012fd000dcc805808004bd32045480081f18dc0018bec3cc003c092b70500001c800604d170009a88d274003808004075b061c805e0829467000c90801826dde0000210000131fc6c480d6080b5e70086d0804e03030c0038538394008e9a3b4801d40801b650058e086960800251a30d3480060336a80026,
  0x67860002655297c00b2ab2a90014c871fb801200809d6100023882340c4e7000d82827400070080eeab000960800e082508d000cc4801c1205dc002a99ebf800080da37800b2081ce0500099c80120801bf70b15a0804205dd7400260815e51000110801c08002510092b8800c08208000241264c80048080014b01add8801e2d4f7400b640000026ff454c0120812707001a5480460856b001ee0ae2b4035808027a704dea48032080059f035f2080180800329006af0801c3ef568008cda95a0006c065e28003c08003d70b3650811a04618c008e08002e30cf9c0800e0803d9700fc0480360804297047e1881980c825800120816e17000ff4805e08024bb0028388024a0da60000e0800a39022f048028085012f00006c800c080092f6ca374801825b024003608076db00264080140a1a92500000880128a3644008e0800d850016c88050,
  0x8003130ae9c8801e080067f5757bc80be08016bd12a950801a5b74c40300057f74009408ea94001407d01400480801f91000a1c804c14f3c4001e84d96800669d1fac005472a23c01be08085a3011fa880640800e8f551c70803c0801e8f000bb8800808017ff000a4880541332e000de0fb1d400b808123bf0002f480de08003b957bef88014080064d003c5080760802bf301ff7480b616c94800b208000a702b2e4800e03264800768a5994021c08032cf031e8480c019d9640240080017508eefc801808f15400020f782000360809a13001394804808019a9028eec80480ba7e0f000004803a08004c102c6a080a20834105000054801408007090cdf9c8006229d0800360ac75c000604f190002a18ba64008270e6a80062080f13d000464800a0800043079800c0cc0cd2180134026c0001f2080102500766c801809bbe3100001c8046,
  0x8014750641e0803008039790187c0806408045bb002808806e0800a978d9a4c803c082a23f0001b48024081069300022c80c408001a500d0d4801e2c6a780048081666d0000a8801208062d70040ec8134027764009608000a72e853082aa086b1400120ec5f800140800161499e70813c38e818008a0801ddb00b79c83ea08001f3702570800e273514000412cf6c002a0800509016278803808037f3059a38801c08529e7000090805046cb100028080229f002340801a300c5c001e082cc57000170809c08af95d000028800c3c5e0000a65c940c001a08025bd0a8380807e03d5a4010c080038f0cfa2c81ec07c0ec020608047bf003fb880522835fc00b6080189d0055a88060ca3fb8003608034ff00799c802a0809b9f001058800608036e300049c806c83a4840028080a55300bfdc800e01fda800120804813009754803a08032b706c0f08002c4615c0004080e6b7002cdc800e,
  0xb9cf800222c4ce4001e081005100271880ec080013d03241080c0080bed9000590810e08000ad0f2bc483b4087f1401ec0df33400a84cb90400b805f2740012080022d5745308006ca464c0032075820004602130c002a20ae400078080013908001610519f1001e0801039166764805008030e50008fc80ca030d2000143758080024b39e1000100801a11008370806ea1b564003a78e700000c081f7d7000588802c05aa9000e80675c00080635cc0000c080224f004fd8800408001c1011ca0800e08008e12fc8b480280803bad005874805408005fb10e23480aa082d817000058828008007570192488152618bcc01e408023e300eff480908066940018040aac00560802ed300adf0803c0abd41f00000881bc026e60006a082eab90005f4800e0ae770000a0855ff900009c800c0805e2b00453c8018080275500150c80741c7d740006,
  0x2d66bc0072ce0d0800cc07ac50004c08f117500001880a4194990003608865eb000034800a7298100008080006d08001b707a801006c0872f61000058800a08005cf1ea9d4800c080153d00981c801e080fa6d0012c08032080009d080015d0a1285009a08003f50ea528800608059b1000d5c80b48b077c001442811400480800359027634806a07a0b801580806faf0080d8822c0802e39000c6083901d4c00000e080179f06900480240c763c003026d664002eb3532000120800259106a348030080051b0b5eb480b4bcd93c00544f4574007808000ef08001252e974d0050698bac00720a50d350000088060030cb800280d1b0800240800b290043808044080403102a988800606badc00060362e0001809119eb00001080060801d9f000a3c8076d9bac80056080be79000a4c8010080189d0c0774800c081015900261c8002a8d190004208005cb00402480ca08001bb00e5c88008,
  0x14269800542d6c30002408000c1449418801e0801f9900119480e42f53ec005408005290b907c803c0814c6f0015fc805a080103f0024f0807a0807e4100fbbc865a7a46f800227c6e6c00142a203c000a08331db00019880861ffae40024082890d0001dc804c0800cb3006a2c802a0cceb800140808365004c008058375ff0000c08002f51a8a28818e2010ac00220837679000558805401a85000020305d4005a0800aa9001dd880a2080080527ebac8028087484b00018c801208004eb0210c080180809c4900e67080560816cbb00215c802a0800053092cf080a638a45c003c093d2c0050080c7ff00011c8016080005903ed0080200808209004f4080c420fef8000e03ba0400163d305000420c21b4008a02f47800fe08083dd00032c815a5df7080552053c64000e038498003caa1250001e6ae4f4000408001751632b48020,
  0x8028df00bab480de08000c5080014b037ed900c80802dd3001d38841e0462cc001411cda4002e08001333479e880182227f800b40800c8300bf1080e60825e37000194814481196400424a577800100a53480012080015b3173dc807408006a30023cc8012080a6b500a138807e08019330870ec807235cb58004e62d6bc01444b761c003a080008b02997080960818905000e6480124808a0000c0800239009dc880840800649035a00806c1890d8004208005db72b40c80021a4aa00016083150d000084807e3dda7800860804c4b0007c481fc081b7130000b484fa080e9630009808018075550000a0abb7c00325392b8009a0a11840078170d24000c084e3d7000114800e080017fd7db8080180aabd0002e1e5694003e283048005208003df525a5cc09e0800e571949488016083244003e080010199d1f0801e0802ce907a6e4802408000493e033c800a,
  0x80281b0011b0803408034910029b8800c361590001208077cf011364806e0f3bb00054080664d0063c8802e080310300c51c80500801f85087104801c0816d71002b44801a027d000004512aa80050080074f0389d8804c0800e3b0192c081c80813c01000690800e0802e0d002f24806408a8f6700008480ce0800281007df0803c0801aff003a48808208021b3004074808a0805f3b01a760803e08021dd00607c847e08000b504837880f01d4318003e0808f6500113c800608027af018bc0803c08011d12d8b4880642a8400001e0449c400500801741003de4801e08005d101ad5880ae08060e9000484802e08017d509c1b0801808000ef08004fd015f0101f43596f800120801c2b12e6fc806426b86c001202c8980018080129708b668804441f7d0001608013c304a7fc8032084278d000040804c0807d33001818800c0800c5f001b30800e08096e50076dc802468908400180806ee300322c803050df8c011ab10c58009a,
  0x8009a3003600804a42e77c00e808006c505bfa4802c0800e6b0034cc801001c0d4000cd3e444000826ba2400a0080748d000fb48216080050301a430810a08250f7000b2c801808053db01f18c810e0817177001b5080a008020e7001dd08074080006708004cf0274e9016c080e87500015081d40459d8000608000954436ac801e080015105ed408060080235102f880801404de58001c083125b0008a080080806fbf008ed0808e08000ad0a5edc8042081c135001d708068081574f000c20802a12b2dc001830e8cc006622a330006c080134f02504883f608002590064fc8024080819d006f5c8090080022d0bd044802a080013301c6f08046024fb4001e0ffeb8004e0818c17000174802a16570800061451040062033598000c0800eb1005a5080280801ee31667a08036332394044cd077c40018080049d00a09c802e0855f7b000030804e0898d3100005480060873c630000488036044cf40056,
  0x60733c0096052400007e1f1b0c001c0805c3300a65c800c238494001e05db88000c0800373054de0803c08140fb0004088032392dec0016068e68005008020fb021898801203a1bc006c69dfac0142080103d07cba8808a080bd41001374803201b44000700801eef02b92082c408000c1080015b021049026a1cea14019e2968980014b4b320002a02fb9c001c08002e3050f94808a08008f51add80803608001a505792480e60800239048c088006758dd4000a3cd9f80044080028d01cc6080180837913000070802a08011a700be6c8018080c4870011848018d5fcf4003401d724000e080170f0256588042051b3c004e080025f6342f883640800bdd16797080a208011c302471480f0d27e9c0302082d6430001a880a6088a965000054803808007cf07fb7480040802923000c848014080227307ae1c802a080602f000f28800a0817d2f000384803e08015250085b880ac,
  0x8010390020f88154080277f07206081e201cd0c0214080043f01d8ec800608013670035e880620875d0900011c806608128150003e8803a0802ab9008a5480141ba8a401c8,
]

theorem S0 : RSFrame.seg 52065072000000 52065072997064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004551040400415050111404111410010451541105441010510500014015110411004510410154500500410455004140440401011004410504511041050110454415014514105505415555114450551410550514155500500414554510405114540154551500015114404551414110414414515041411414554505555014415055151540515451454555514555515455551545555555510415544515555514555551555555554551505455555555555555555551555550515555155554555555445515454555551455555515551555515555555555554514555451545555515455555555504555555555555551515554515555555555555554545555515545555555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065071991808 0x0 D0 8046 = true := by decide +kernel

theorem F : RSFrame.finOK 52065072000000 52065073000000 52065072997064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004551040400415050111404111410010451541105441010510500014015110411004510410154500500410455004140440401011004410504511041050110454415014514105505415555114450551410550514155500500414554510405114540154551500015114404551414110414414515041411414554505555014415055151540515451454555514555515455551545555555510415544515555514555551555555554551505455555555555555555551555550515555155554555555445515454555551455555515551555515555555555554514555451545555515455555555504555555555555551515554515555555555555554545555515545555555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065072 * 1000000 ≤ n → n < 52065073 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065072000000 52065071991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065072 <= b) (hhi : b < 52065073) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065072 52065073 RSData.cov b hb hlo hhi
