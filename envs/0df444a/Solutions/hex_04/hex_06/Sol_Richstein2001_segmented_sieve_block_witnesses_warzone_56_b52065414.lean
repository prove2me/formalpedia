-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065414
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:46.65011+00:00
-- url     : https://prove2.me/submissions/3746e891-163f-469d-b844-db8aba8cc436

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065414. Every even n in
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
  0x45d5000680804a89039920806a080011b458fc4804e0396f0003c444078000848a058000a07d7e400140801633002cec80700800ddb0030cc8006c345c00056080031302564c806a0800283080052900ec4100120805eb70228cc800e0b5a00000c3acf5800364a3ce4002a0801cb501e6b8801c08007510028b0801a08003290575fc8036a0c4300084100002b186988804e409b7c0264080021d08002a5012c1504b0080cec9000b2c822008af60d0000548014080924002e080026900bf40803c205d280026837194001009e651700000c8056080028d00811080302e77d000342995c8002a61ad840056080110546da5880400800b65003df8805606a19c0010397cd4000e0a43000010205320001414ae18006c080135d1e7d6080160808f99005f7c80062fbbd8005408012af45390080140801231030608804608006bb02b29c809008009c70035dc961a,
  0x8028510604848118080398b02397c8006080008b0249c0802c084dfc300005880c63bf1dc002a0800239218cc880c4126000029008175270008e0801c39c138000c0834dbd0001b08012105a8c001a391b68003c080110b012a4080540801145005858813e14b4b403701c1574000808023f30bbeec800a0800fa71b7a58800e080023b36b47c80060998d6100001080a00800805004d108090605d90002a08a57c002c081205f000184801e0f6188002e0b4e7c008c45627400400801efd02e674806e08108b3000cc880d69e27f401ca08002b33b139880e82a0048002a080351d0185ac802c04d8e40006b97130000618d094002a0802f4d0268f0801c140b6800120841aad0002f4803808092b90020b48036080f01f0001d8806a0800fd322c01480060a4628004a0807f6100031c802848f7d4004a080149f0054a08142080112700585c83188b101c049e,
  0x1d478015e066c2c026e1984b000320803aa5001b8c803c080008b37618480640248dc004a08761710000f88040080055100424880269f4cb401201312cc007008004190076d480020b0698004e0709f4007c1d08a400cc3942cc01920800ab500421880320801db7002954803c08037df0508fc80ae08006830110e08018080136d001790803c48233800521518b4008a0800107080022d107581002c050ea800e8bec998031408000290d31b080c408004090562388054080538700570080ba09beaa100000c802008005ab00382c800a08000a7080010105476900302f4d68002a234a74000c09565bd00000c80d40239d4001e08066eb00081880060806f9d00ab0480ae080092b14d62080300d8ec000c601f25c00220801f4b1153b0833e059a1c003c03a6dc001cd60b6c0008080b9150068748034075b6401a00cb09c0034080022301820480d4,
  0x1aa5c00a008651fb00008480740801e170fa594809004684400484e217c005452a71c00040588e4007a30c82000a805651002a4c8e158018c0357f0003e080102b0011a4801c0808a350022ec800c209454009c24ddf4005c080040f00f44c84600c4a7c004a08130910003a0801287458c004c08003c70ea87c80145287fc001010757400e00813b3d00186480ac25ef540002614480000a19e4ec0026080003b046820c036081ee890002b481f008025f90c53dc8012080457f00c87080322fd3c4000c0802ff504fa748012afbaf0000c080e74900011880580716b8002c082cecd000430805a0802f0904c1d4801c080a82b000a14820a0801f9910c3b082b808007c9001c808024081fe49000228804e0a0ecc013808007138cda14801a0800265020ff8800c0801bd100356080120800a97058ffc800a08004c10bd4988050083feff0000c88070,
  0x5ef2cc001e083ddb90000f0805a08335b900056480661ae6b0001a082e8c004017180400420800c2521079880a2080121d03276c8102084d33500009080860803c3500092c80fc8736dc000608000b3080017501bee1000a08003e51cccbc8090081497b0005ac8240082b3510006cc840e8f22f0006e1874fc002836066c000c08001a30800287012265000213614800240800d3d0031c0801e0811d7700263c813c080013308001a5088b0d00320816ebf0008f8803c0b66500024097afd1000028803a0814d5500078c800e94898800480802c41008b1880e20800b0300fc6c803008020a100591c81880a049c020805e7f40020129ff40060096976900001c802208281990009c0804408006c50340a8833410f5900008080031d066dc0800a3b8f14007208014cb001bd880f6105ce400060805135003690803608003597322dc8036084b51d0001f880380802ba5002258802e080072701c11c8050080cd1f0001dc8018,
  0xc6e40030c081072900058880a20801da501c32c80360b7708002c0213200004951918007e0d881c0048a39bfc00181690ec003805c33c00041c101c003608002770161888042080028108002d700c48d00440821a0f0012bc8016080074f2c1e4080e6120adc003c07a4ec003c08028670256cc8132080082309f2e0805a0800d3f00ebdc801808019db1c7fec805405d11c000608021af00258880ae08001a5080028d039c2d009a1ba57801ac080083f006c2081ec0834baf000188829408021b50418a082dc05685800040800257080028700876100180801a17009d50802008004073f9f70800a01ca94001a0863703000028804002989800240800061058f208008082090b00149080280800c73081780802a080052f65ab948012abc4980032080f5db002f0c800a080011b01a190803207ed3c00040800b1500401480920986000022069f24003c136e3c002008003b3014bdc804c,
  0x800095114d208048080023b01d5b080500807b4f0073f08022080134f003b9480440804d950015d48006080b3e3007768803c08001012d1460808e0803be10029f4802c0b887c00221fb2e800e61535fc0016080048b08679080506388f00030061bd00060080300d0007f080cc6bfde8000c081918d000500800c080051100afa880060330dc002acea7e8006c0818f6d0002b080181040800070132420024e8d12dc0358080118d0170ac82fc08030b9004bac801802f5b4003608038a7012740803008000530800599041961001c0520380024080d211003ae08080081fa00016080052700381c801a0c9b80002a251734004608049730021608024083da03000198800c0800139019140804eb3f6c4000208003470245e0801e9c223c00780833ebd0002e4805a0805897000640803a080089f0035c4800c08006fb02cde4800c08700c002087ef3c025202c7f802bc,
  0x80e219003cb48048023cf4023a0800f9521fd508198080001d08000fb25044101921d4a4401384c22f4007e080a001002df0801e08023f9003d2c802c0800d3d35173480240f00140004080079d41bd7c800e080803f003b3080480676600054030e48006c06ea200006171a8400781411ac003408002e701101c81f8080226704aae48170080e3290037ac80c604d26000480ad6f0001601ac4c009218cb800034083b3090000a8804808b77fd000018806e08012af061bf4800408000472031e48014080f7eb001894800408cae43000054802608000a703180880900801a3500153880900804f25003338801e08003e50152ec80ea0800c8910193881c208001156b90bc804c9174b4001e08003b903eb80802a08804d900003c848c08009f501380c8162569bb0000e0833edd00019c801c080003d0662c4803208006cd1c4af88058080074b0045a8801804b5b8004e1173e40062021d2800dc,
  0x3a284001408122ab0029bc80540812c130002a4803405163c004e08007cf481518802a080337300063c8050080341b0004dc80420814b0f000140800a0802a2f0015cc80020abb9c100000880104905d800b4080bb09001e60809c4f57f80036064494000208000fb45d6e880340800e3b00801080b00818ead000df084da080010702be4482820801a030009e880640800f0b0419d08020080144d068d5080061d07a4000c080219700f82c800c084cb91000044801c084a4eb000204801402f8e4012c083913100005c810208004ff005168801e0800a31002ddc800a601788000c20fc70000208043c7010f24803a08be07b00004880240805f35000510801e08007e1004fd4801a1ba820003c11f6c800100800313080038b005119003c080003b04f83080d208003b939e9dc804ecd2cf000c063c6300008080004f080036d11e001000a08003fd095f948036668e800048080017b08001eb00abf100060815bbd003264804e08000c504fdb8802a,
  0x80006d094800800603a14c00500409840076080040f080045d01120900e0080d2bf000ad8800ca55b70001203250400420801c4b000ba8807c08000df01b510802a0800a970017f4801409b0d40004028d04001e080042502253080360287340080094c1c7000014829201fb6003ce3b947c00164e36d8003608000e50aaf3480840802b4b006b1c80b60801ff3163c28807e0a1c6c000a08184c30000a8807a0801675001edc801e0817eff0006b8801c0802d3b039d8080320802a1d003cf4808808008bd11d594808608000b508002e7028c010082032acc00a4080556f005d44800aa1e8600024080006d1627f88092080655700091c805855092c002001b44c003a0800bcf01ed5080c636a07404040800c61002dec800401ad840006020a18001808001c908001eb04924900201c8358007c14cac001dc0870f801b4dbcea000320803f0d00977c800a0801855008c28804e,
  0x800b2d2c4a94801e1fa930000a08006a10029348006165f90001413ad88000a0324cc0086054c0800520801b3b0e559c803601b9d804f2080028742c4bc80500806f3d000ab48028080013d421b8480080800e9b0019f4801804fe4400640806781000954801e10000137300208006080044573a8a480207ddd54003c0800b57006e3c80a80801fd300955480de0800f4d532cd080de080445900c6f482140d764c0036ad49000038080385f0056f0800649be84002a0806c9b01c91080160810f6900450c800e08187570000e8802e98d27c00260b434000100835bed0002a080140563f8007e08c500500005c80220802d07072ca8804808069e3000348804a08000f108001e7081f05004608359830004f880080b4892b0000088024040a50005e08007cd0058748186081eff70000a884a60801d7500104c80d805008400c4082c5cf000a74812008121a50034d4809e08002a500ae3880b22fc82c0042,
  0x800aed06c8b880482707f8005c38a9b000280800233032700801e3a683c00720800409009ae0802008019b101b760802a0802615095edc81025e9d68046e0800503007b64803008012df000c2c8328080006708000c5029ff500020800b3f0280b880f00800b11002428800c0afc40005a081a95100014c8030080048ba524448016080b82d00108080120437f4000826b894006408000a30221dc80320452e0005e19f404001208372c50005408048080179f1b6870801e08003a10d8a4480060208c800200803871001228800683c42c0046021f9000b60803a6d003bec801c3fb1540042080855d0002e8802408000430800095063061001880fb50044c05e528002e081167d00030c80b41beff4013402954c037c080006dca2bdc805408787d300002480140b7fe53000004804c080ebc0014080015102948c801e023938001e0801d5d0190b480ac396f2400260338d8004e,
  0x832a8900013480100803fdd00060c807e3475b0005c1c8f9802860805323001a4c814a01b22802d60801fe7000ffc800608003d1301ec080146bf5a8002a080015d02bea4801e0801e4d0027c880060812c770003ec80a20327580030095e78001e0816b830000f4809c6ecf2c00881892dc00aaab0b80004e0801273221f84802e086f58001e05cd240006083101b0003c0800c6f3d680008035ea8000a080012508003ad03ad7d006208059ed00d1c082ca1c156c066608182cf0000a080660bf1740030081b34f001f7c80040812c710009e4801881954c00360811227000bd0802a0800449013b5480260800e5d0025108088ce5ce000140804121001e8880100aed98003008046a900226880241562700006080403100177c8074772cac0040026a9c001802451c000e10b1f0003408003fb00dba8803c080006508001d30ebad1002c06e6480070,
  0x8009fd023e28800408012732c5d708006080d50b003b94801a062a1000d6080096bd5588c8042080005308004cd068ac1004a086191f00022480a6db396000420803c110094d48062481ca8041a08039ef002aa480ae051d58019c099db0003005c19000de0c7314000e56502800180801025003788800a04c80c00120821775000a50801e08045a3008214800e02c7e8001e08047a50038fc801e080402b0004a08100080041b60bb208246080bbb1004884807484a81c00240841b7f0000f480040810c670007ec81260801271028a10814a337af400f0080036d00c80480da590a88008a1b5e34000c1581dc004e08005fb6b3f208006081650500095c8144080539f00a66480284e687c0002041de8000c08018d7004960801248c344009a08006d300e4a880a41750400046080008305856c8032080792b00da3081ba6383dc0068276ecc00580800b1b249a448038,
  0x80d82f006fc4804c08040910007a480b0080363b00658c8012463060003c07d6980058080127904f12880320802c4100b464805a0842e4d0000a080a81597f00174080015b142148803ab1026400180806fbb0072fc80120800a7f1c8ea0802a5e04f4000c0808af5000c0c856ad945e002060824bfb0007ac800608000c109ac8880100800223da41988032080078d0190dc801804222c002441549c003608007cd3fb2a080400800337066a20803c76b258001808004ff2b849880d43478f00004061c980002080010f080013d02713d007008000a708001e71bdeb500920cc9800112093bdc012e0813feb00220080cc0800ae500b30880400802ba9000738808408003b90114608006685164042808010a50210bc809a0805abb02c2b08020617c90009a08be4d500002481044101c40010d21eb4005c0613ac0030080022dca8014810e08001396ab080804008001fd00de00801808000b308000e304be71008c,
  0x5ffd0800ac2e9f500020667e10000607a59c001802fe94003036fd940016080007108000df0457c9000c232470004a01ec4c00280803c85006ef48002080363500192880040801e170a03808144066858004a0805f7701cfe4800a080ad05000ab0813e0509c400aa083680000c490ec8001c080003d04335080620b81d6100000480040804a81000c848008098d14000405b56c001a1098e8008a081b77b0007fc807208005573fafa0808e023f4c025408002cf1c0a8480fa08008a50336a88296026f54005206c5880008086b8df000098801621e34c00360801af3137f10802003403000360801b4f007d7483000463c4001020193c003c0822b6d00050480482c031c00120807655012cd8805030a64800d212fdb400d29eb1900106081af7b0000b4802a2a26d0007e438f6c00ea259e600032,
  0xbfa2e4001208007bb962800800a085affd00012c802c1a137c002eb34f48005008012b90962f8804608087a10022748026080002b0800259072a41005a10939400240803bff000bfc804c53799c00800828651000e448018080974900055c80d801b2cc0016080002f15afe0802606af340018037e140024505f4c01c208001c908ddb880cc10000b32aa3c0802e08359c3000054802a08003ad0cbd9080662f5f74004e08011fb00ee9881342db74002622fdabc005a0800059046068805c5ed53000ac080091d00334881d676868c00940801df500201c804e0802135001b48801ad9a2940030082f3e300007480660b9fa8000a03a4f400540801a210114e4802008001c908002ab00b3ed008208018e504396883244ac4600030081003f000cc0800c0807c81002d4880380b6738005a0822b9700100480165661a8005002124800300d4be801cc08000a708000ad036241056c,
  0x42e64005008001df01787c80128e103000180f97000066621f1c012005a1fc019c07445400180a3c36b00000c808408017b916029c80080957bc002a08013ff01cca0802808005ab005eb0800e19a774009a082e06f00048080740f1918002e0802807009b6480b6080018d01373081ec08194810001a8819edbb084018c0c567400100800925001c5c80123d1160000208cb047000014807202a268000408003470de93080540806da5000f488024080022309918080ae109d1c00080810c8d001054801e0801ea10007a8803c080dcdf004f60807008010c934e48083c208003f5015674800a875da80006080128f329e5c80180805fbd026de480082cbcdc005208028490a8648802407dcd0007809dbc00180080065302574083841f84f8003608001b701c1348068c6a11400240d3084004831f1b4007cac965c000e1886900036,
  0xb07100048080010d0159a0826e0b355c003e0307a8007e0801d0907b3f4804e0802e3f0197f0834008163070000f0801425ff580028d14048004a613364005e080b4f700385880381b1988000a01f5e4000e326e18004c080020b06c2d0803008001d30942908020443cf0015c128eb801c208b85e300001c802e05eab800060834d6500008480784546bc005453a63c00567dd33800ee0c363c00060800f1701f500800e080062f0973cc800c02706400640198e400120aad600062c42aac00460819e1d0000f0822e4ea4c4002a08119890027608390024e40000234840400107c3e540026a33b70004208003d1007c848004080631d002694800208000670535c0802a082d7bb000094806a08406bd00004884980803631002898801a0a4524001809827c00603595940016081ac5d0001c88012,
  0x800f95175fd8801008042c5004db880240825b5b000150801a1c1eac00b808007c31deac4807e0805ae5007cb083aa01b98c04fc08100b10025a480a412737c00060800a9953a7908064080b8210009a880120341f4005a0381f0002408025cf0cf7c8802a030e1c00500dbb14003608020ab000878801e0b2c94001c9175d4001a072260000c080cd93006248800c08020fb01f8708046084ca690000fc801408075d10055cc805a9076480016080023308003b3006e4d00740800e6b02cfec805e0801c27001fc884a405de7001d4080016700cbe880bc150bb0001808011d1002b60801688b5340008ab27bc00302eaaa4004e0800f290177988048094623d00002880de08000bf080044501c24d00a808012bf003dcc8004804b9400cc01a8a4002008007551b10ac80540cc4ad1000004807e080033d014b18800a0803983040d9480320800269007d50800a083871d0003848018365544000e,
  0x81b0a10003808076202b5400440802b9700067c858611220000d20801433003c6c8056597c70002a0801ba7024d04802a4de4d8001806db88006a08027ef00705c802ca5460c00462d53a000681ab37001aa08002cf07c66c8040032e2c002404a7fc009c0800ae7003e048006362e5000120b1534009c080006508002410314c5005693f148003a0800cf7001584805c0801d710ac594801e08000e5201e8081540800de539e298812e08046cf0027dc81e008001af08002650105150028a5788400386b92b4000c02f83c003408ec15500006c805002cee40078021464042c111674003c0801acf000c1c80340365dc00304545fc001864428c00a808edcb300006c806208006c51112f0800a158c0400120f51780032182d7c001008011ef00204c80720806b2d0003f0809292d20c00600800151497f148022021be80008,
  0x3ffc006ae08005fb1c3fa48242792ee0000c0800fa10250a8804608001b7011904805cb32294000c08598690000bc8022080346d004368801a72f64c000608f2280034080455500048080380800b931a5cf08048bd7b8000940804dfb0004088036080230b0d1184800808003fd004934800a08002650316c8802c0a1e300040089a00d00003080780800b9b0e7c008014080a0f10020d880040823d9b000930808a150234003e080c54700224081c8155cf002da08007db0ba45c810a080439300a288807e080065501807480180809ff500037c80180800a8500c8e48022101298004402d8c000180823a2f0012108028dc0d4000420800515077de48018080022d022e6c80a8b4983400d40b41c400e4080a577008254804e1292b00082a8f3cc00d208000470800053d32409001810a2c8006c0af980005008197b1000da080820803059015354802a080227f0087a8805408004d50f702080b0,
  0x85533d0001cc8016026670000c0816699000798806c0800449c823e08044080006d0ce0688036053374000a080013d0d150880060810e710005dc800e080be25000d10800a0b27ac002c9d2b9c008e080a387001338803e080008b024adc814843cca400620809df1002a288052630894000208006d9002f50804e31d6d400ca0801ca5024300804808001330801f0808608008230b91ec80e208001853154e080140800679014cc88082064cd4003c51b1b4001a02b138001c08017d5017010807806822000ba1e28a4059c080002b3e62b480ea43ac2000a80800301015070801e47a1fc0012080107b0052d0801c08d4a1100001880200800bfb1597a8817e0800209911814805008002230082948048080158f000c4c8010200000721762c801e0801d5d02b2f080183defc000689445700072058a2400820800f6707c368804e08052c700111c80360805f65020b80803608009430034d4802a,
  0x801e49016a8080e802b290005001f850008208006650a089c8710080df13002f4480480802b3303c2d4801ec2ff20000a080f4af000f0c8032033cf8001c12d590004e820fd400aa385880006a08006fd07401c80080801d2310e43c804e0801b6502ad008004161298001808984eb00001880200456c8000a0800f7f2d7a94805a0800d13041dc0805c039098005201989c001e0855a7b000048802c6ce5f0004c41635800440e8cf0001c08030ef00aa288098080be6f00216880783ffb68006608005ab1255648046080009d18870080069fad94000c08005dbcd24ec817405e91400064d76780018319878001a35da5402bc581d6c006284740802d621f91400720a0612f000008838e0800a6300ad1c800c4f6cbc0014117d6c003a08002e3087af880060810b2f000204800e08041cb0004c0801808001bb080033500bc51008a,
  0x80074b1e8ea883ac0800443004dd0804e55fb9c00d8024ccc02d60800d8501f518806c08004a30377408056085b25b00002c805e144eb8000208001d300f8d48054797f1400c61f20e0004e6c1fc4003a0804aed001a108036028854002a080abc5000510809eb1a444005a0801a93020ea080600d22200022052734008008001c908003f502e7fd0076080349d00b2b080864c1b7c00f0353a44006c108f4c01804af4440154a292dc00f606ef2800c80805815000f28800c0800ce50ce230802a080a459008374801c080034777bb9c806c0803d9d03375c800c093c3cd00000c819a01bac00066080020b00ff7c81680800d3f003154803608035d5000598802a08014b70134d4802807af940048c539f40024082226b000a5c805a080010700e598801a08045bb0238c4801008dfcc0090080010101ec9c80120803d1f01c29080662341d4002c080cc9b0027d48066,
  0x81c1b7001a3480b00801421008da482fa0fa238010634799401a06179d40028080013708001e70210fd002c080017b00ca0c802e0800737008a48802c080099b092620803a031224003e0807b2b002c90813c5f9538015c0800f0d102600801a0802011026404807808146b700043c80060205d0000a3bd1d4009e080c179000580806a161f4c00f6080307907404081ac1538d80046080199907a4b480729b52d8003008003b30402188020080335b001fa880460a5dc5100000c8170080035953ab74814819f92c00d814ec8c0012080325902e878801a0746fc005a0873d17000020802a06726400a208001df080035b01ef0900301049d80004080033b00eca080380800577007490811a0802a8b0320cc80fc201ed4014487a24c002e020460004259cacc002c15802c008803d89c00024c56b00006080006503bbcc802850de340054080831b0009b48062,
  0x49de0005a07027400e408003c70176d483660800337007018806a080110b0630b480120801f0d06bca08020080009708009ad017fe101d45328680046080ca09001f448008080e1830007e480307211e4002e08001390421e080381eec90001808001cd47d70080041e277800021b108400180800c2500164c801008002f901af7c80360c01680024350f70001202f1cc015e080045d0c6fd080100f9450009006615000980801633022ba0805209c698700000c851c0802a8300477c80800314240088077f64007e080035b08004cf005029005c08112a5000200809408257d5000528806e7b4db4004006786c00780800d81002c3480ae1ba7d00038080003b1847c0802410fb58004e08009a319d8ac801e080b8a500062080b8080074f0056708062dbf3bc00123678e8005408043250049a08028080098f17e410801a1367240060080a511000284802e08000fb08003f50159010072,
  0x81708f0000f0800208193df00022c8028080044914937c80121429680014080030160ed70806c08010911c9478804001b528000608dc3c000e0801efd071090804812abe0004e07822400603df0b4000408004b100a9a4801a0fff98001008000b308002f5015b29011c056dd0004001c830004e08126ad0021fc808601f9880022104a54001a080026b0069b0806408001fd0afb4881dc080011508001b101351100de0dd3a401a2112fb0007a0927ef5000044801c257fc4006e0800cfb01e988801c22767001d60b0dd4023e0805c0900b35881a0044518002a08004a300701c80220800c2f383c108062176884003016ab0c0070081b9470000848006022d40002402275800060800dfd00c2c48036080026917c400812602937c01220800b3f008db0804808000e9048760801c903fd8002a0806ee900c33c8054af05cc00e608002953133608060,
  0x5897c00ba08005cb00380084080804fd90007d080303f99d0007e040e8c026a162640009408000c13ddad880120803c97005db4801e080143b01e1c880180abbb8001208002330317f4804e2418d80032080577d0031f4804c01e80400240806efb002bd4804a0802027001390803c0806ef900623880b20800239014a54805c04570c00220a5768007806a728007852b5b800240c3d50003008001b708003fb0362d1000605cc3400a20800259045240800e08004fd004fdc801c0a998c009808003a9111094810008045310191f4800c0800907003edc80021000eef000ee08028080038f026df0802c082c43500018880d60211a400141846dc00820800c73032b208020052820005424a8b8005a573d4c00f4080e8e500398480b64f0b70004008024cd0086d08014080032b1a0a288100168ee8010ea6bbc40512081ba870008d8817813e3780084,
  0x80de00022157e84002608195590001f080240803e630032f8811408013f300b560830c0801d6901fca880a60817eb5000a8c80a20800329024c18803c08055630013808056080296f00247483d0080013323ccdc801a08000f103340080220810e4d00032480360fb2500036089574000208019151a0e60804608006cd0033fc80500801c330036dc8030080026900662c808a08043e701d9c0800c62336800100805cf9000318806628cecc001208045a302dc7880fc080884300a6e0814c89f8a80006028e5c001e42cec000660800139080020902496500705d9b7c044a08008f5016800819839015000a20800e570010a480d20800c950027d8809008658eb0001c8800801dc78006408000c52ea070800c080028d0073988008081673f002068802a082395f00115c8036037e5800040e0700000c02d768002c02f8d0000a019df400200828ead00008c803c10a1bc00183ab89c0210,
  0x80023b0128e08072a0ec740036081fbd30001d0800c63a538008e083ba4019295bd88057e08003130374ec8066022930001004977000aa08023ad001b74805a6a9238003c080f689003eb080ca577524002a080010f08005c9027139001a087fa7700016c8022085313b000210801203c5dc002a0800fa70088c8802a080049329a96c806808048e500050c8040081ab5500054c8050081a66b000f5c800c0800cc715d2ac801c08052ab0086048014080064d00eb9c80162d2d30000808000e30514c0801e080127902d074808ed65d6800548880c0000e081f9630000948322063660019408011f507728880e2058c44001808006531bd19480a20800e2707c380802a081636100273c802a2d8a7803200800a9700e5488024023c30001c0522180032080848b002204808e080023900f3488020080293f00083880340e1db0009601be34007222dfa0001a080280701b8bc8006,
  0x6a90d40030062afc001e080059f034710802009b1b6d000010802a081e3b90001e4802e25fda000540848e570000a8806008006d317b3f880680a05680268c50b980570298758003008001df0312188026080afd5004324807c042744005c08002a15542948072080151f03e60880062a0d7c008208167810000d8800ec69c940034080064d006504803c08013f30427d480320810bbb0043a8801607a2440032026f78002e01e0fc0002080002911712880c60800293005d1c805e019bf000560b648c0036081fe800e407ad50028c0b74c8038605686400060802b27009ec08004080038b05b1b88036081d4910010bc80481e93e400080daa2c003c08011ef03fa9c80420801525007330809008012b500173080042efe48003008867b9000078803008031a9006b28802408005cf05ec80801e069f540006080086900b8388018af48680074,
  0x557f000240804b0b00b5d880240802983076fa0804e028864003a08045e3010d10800c0218e80002d3eb6c00d2080151100b210800a240dbc003008317b7000264802409b27400a225521000846b96e801ec024390009e0feda401ea08029650016e080129098f40026037bb00034080b07d00025880129523bc007ecbdcd8001a47d39400760800fa3015e5880740800cb3060a60803c18b7c800ae0800bc3012e84804c08239110000e4800608009f5002d78801e0801e89004524806e076ed0005408a118003a123e1c002608002f9039f08804e0807439000644815a08004eb05fd188176080008309163480789267f40126029ff0040e080cf6d0039bc801e080e819000118803408252cb000090804e56b6d400366c262800780800095080074501bca900080a54eb700000880280800407011a78801e0a0fbe700000c802608001193a33108052,
  0x81df4d0001ac802e707da8000e10b31c000a22753800900ca818003609344400d208011590098e88404462ee000580806b950062108006080dccf0007a480389978d400280800bcf14175c808c080dcbd00071c805a0aa5280054079ff0002826466000140e1f38004c080011900fd2081ac048d5803e4080048b3f6080804008005ab0039008006080127d015e4c801268c37000120b924400260405a00090590bc00016080042d450f0c8068080673700c94480280848ed50002c480f608000c7022ff880862ee254004008007610637bc801405c2e4000c02067400882af51c00020567680010080038f049d2880320487dc000c08742810001cc81c0080050301695c80e0524adc00a008002954894a480a850a7bc0144080df5b000e9480f80805dd30004b481600840c750000cc822abcf5900154084f78d0000a8802c,
  0x3c7270008e08004930197948084080124104cc148020080032b2ac17c81b408039bf04cf2c83180800aed093aa48006080607301aa78804208d0ea10000248006080c91f000528800e080164f08ef4c8010080102511637c8032304aa80004080758b0014d080183ceb2001a601b8b402e2082b31b00025081c80800a21001a808012081f49f000a0c80060e85b000100804a41014e508018261000001a5dc57400400800989005d2480246ab024000617a8b8009e01a4f400100a4f24700000c806e1e314000a801b9d0033022ba7000220800d850a3f8c800c08002a50dac94802402eb6c001208fa895000048800c08003970048308018069c00001208673f30000fc80b4080155f0081848060080310909c09c805408000c1080052f030aed00124740780018042a08000e039a34002e01fd40001e08092e700ee2c80361ef6d80002080055d9d7894800a08003b35f2f80800e,
  0x911d6400100ec874004a139d80004049d70000c008001cf009d80823001a860008a02f98c000604cc00001c910998000c0802d9d000d5080ce026b4c01b61cc76802200800cfb1d1e58806246c33c008408633970000f480d208965cf0000688016060294003076ce6c00b401d7b4002a080078b019a108044164cd8000a20cf7c000c08006fbbeed7480a408044ad04b2b4808872cc24026611ed980066084da0b0000dc803a66e26800ce08001990c4244819e0801855000940824008006df0023c0803a0805491004a7c801207b9a8004e320bbc002008000bf117c04809009d30c00240801c0906802480187129e4003096d31c001008002f9018fe4802408003fb0f41f4805a0823bf7000918806c32bf20001e080062b0070a48038081e90d0019c4801651a6f8004e07b1a4005608061550214408018,
  0x2386a400500800fe91c4ec4800a181ce00050080220303ce80806c08004fd06a3d8801208014450d00c48036080144d02bbc8806c13de40000408000fb01d3e880ae04cdf40038b1bb6400585532e4007a0805213003f8880060e950c003608a230001839a660003c0806949001e58800a0832b2d00009c80060807dbf005bf8804e08060cd00c654800c080022d0cac148044206d94000a09e5d97000018814008014cb039278802a96f97c00460c2ef8007201eabc007208070c7004ad0803c039f18038a080020b007a64800208004bd462080801205ffd40018710b64032808ad2c01ec080077901023c808c0801ead08ab54802e0800f431b6bd08050a60870002e08228ef0000e4801ea43e38000801c508000c081a4f1001b7080100801387011a30801408006fb00b158805e0805cdd009294804a08a6d8f0000588024daf5d00012080121d00a45c80fc,
  0x801aff11ebd0800c082fb0d000688806608877af00001c805e0f95700054c7b31800f008004ff005058800208002cf05c27c806c0802add005704801c08001197aa8dc802c085914f00020c80541cb1ac002e11c3b8000808002e702eb98802a08041b7000644800408002870583ec801e08991fd000030802c37c348006408007b500b19080d20802ac500072c80081efd8401600803bc300084c81e88b4f5c0022080af75009e5883bc0f1a90000a080184d00963c800808010a52216b4805208300830007f880620800859017ce4817255a8e000560801c1303ea8c8012080311900b110800a08030370005c4801a080062f002bd8804c0803cd1006570800608008cb00eb8c804e7c99c800380800199049268804c08000bf7137c0806e08008f9012d5480a0080c28f000294805008010f10023b480342c77740030084520300003c80f001fdc4011602081000520804fcf0080ac860c02dc84005c0800827006b6c8034,
  0x34edd0029208037ab02b74c80384af04402140802a55002c4c802c0c339401962feef0008c080954b0052a88016080048103af2c80260801945005f00801208007e102c6848010432c9c001292a348001211ae04003e080040f463ca88012080e08f0007e481185d726c000e0801f85120128805e0805a1700a4f480e0080316d005c9c82e60801a3f00114080921110ac00340800df30017f480480800257076d94808a082f76d000150818808023e300cb0081c62d489c015e0204980034021b1000020dfc6c0028080115f1193dc804203235800981a6dc800124828ac000c0c81a40112080dfab00301881080b0f28003609faa7f00000c80560ebe4000d801a6b001541b5598002c0807b010098f081260805afd00046480523d98600038025990004639a224006603eda800da09d06c03ca1e35700050,
  0x19778000c027a6004e40804fa5004008803008008bf0b0388803e118bdc00782c48e40024b3a0bc000a2e341002460214440002061420001e082a2ad0000c4801c0800f3163aca4803c080d933000dd48068047564002464dda4000a080098f1a7e58819808018e5006a38800258519c00169809e80012080302300ecf4802c087609900003480a613c4a0000e799f0c00a8087cba900004c807e142ec8000c4ce320003a01df3402b8080037700c324801a08e89a3000028802a0809fc1005054801203e350006408037a90234d880020812f4f0001fc80060801e25005a88809c08d5ca1000040801208003ad07361c809c179324004004f5fc00440806d9300058c8018083114d00009480180800283041e348034034a1c00f20b9290001201f054001201fef800160801d410012fc801e08000b508002770ab181005a12689400fe,
  0x61842c00320818b59000158806a080103f00552c80780800dd5008364804208006530195008002080bc8f0019ac80301aece400343540b4004e080157f00a7588020537b78003008015d7000ed88064080016f009ab080b406bd78010478e74002980805dd3008a9080aa0ec50c000608045a3000eb080183b2c00006408095f9000828810a0800e5707e2fc847809947b900000c80082583c400240804aef0039dc801e0804603003ee0805401ae5800103dad1800189a98780006ba135c006e086756d000040800a08045ef00a3bc80020801fa503a7c88048082b17b0000588010080c3a7000cd8800c2ec7a000c043902001e8080337f0009b080a008000670800241043e910030080489702c910804a161314002a0800529228e7880460800bfb00b8bc80ea080aeb9000a08802c083617f000430804c0800cbb0249188014080164f002bf080dc38c5c8000e0801459001174803008032d101601c8012,
  0x3828c004a080038b00fac080e8081e167001110801a08407e90001048070080189d0033e4823013118c011a08001bb01bfc88022080074f00252c802a080020b029a90813808000ef0d92c0801e08055390020348002080e095003b80810801d4d000220801fe1011eec804402e694013808079f700ae5c818408010bb19c92c80720804b25010a88802444430000026c1d3c002808019cf001a4c80240dfd94002408012fd3e88e48014080093503f0448046228ac8013e08007e10f4d4c804e08005db124ad0802c02688800d60ccbf4004a6a58980082080033b57ed548042195b10002a080c99d00056483f0080375d001494800c4e717c000808d305500002c802eb70d3800380809d610003e8801e080148d00c83c8018080047f0039a4805408080e700c25c80420800c25001b50801e5a6b3c0012080560b0011b0804e0807d5900ac1c80ee0802231073038819a1d6c8c001ea4172800be,
  0x801525059514802408a8ac700009c812208006530026f0800409c06fd0000188008742d68000c01fa00001008033410136e0803c0800089080016f2408b9001a0802719007054807c0801d3f1a3274802408033a3006aec826608005cb0180288088080006d194b38818c080002f24bd008002080bff3005f9c806c080080f5261ec80c008030d700497c817a080013901b71082700807b350092f080580803bb900d62080781e5c10008a08108170002948018083207100033c80088114d4001c080684500adac804a08006a10fc7d0810c08002e70145f88138080021d6208988008080c5a7001b98806608013ed01922c803c075a840018080013d00efa4802a02fb7000460c73bc000c906d44005a634d5800f0091f77300001880da08005ab2ba1ec80580802861003d148042080025f00b910812608036e3001164830e08043eb00318880227446fc00086cdcc4003c09a19c000a080011b08001a5027379002008009fd001778806008000ad4bb428803a,
  0x8033f10040a080040802cdb001d28803002e6f8002c08064c10003a0803a190ee400206ce8c403be080007108000c50226b100020809d1500c7b48006080024100e42080340b7948006608068870002648068918eec002e080003505bec0803006672001100800bb90895c080c40b84e80002080032901613c80064676f8004c0800a3d3238b0817c3987680006080013304685c803c030764000a043800009e8441ec000c0ec48c008eaf551000123b0ed4003006597c00243064ec008a0e8830003808dae3d0000408070c24de000360efd840080080214f0067dc8048111164008a0629f0051c070fa801480800d1f372018805408020ef003ae08012086fd1900003c803208020ed0c140880120801079000e848034080134f027aec8020147af40010133bcc00380800b8d075f6483340cca5c005409afa40018,
  0x249a4017a081e2e3000430808208019ab1259c480203fcc04004608016250930c08060739b0000620800a49d4b5ec808e08015bb001c2081b8024a9002be0c6425100000480ba60a0c0005211cf4c001475565c009a6e4b4000780815fd9000930800e080565f007d74809a0800e17050b80808a08001a509b94c8012080013931df28808605311c00ca0802881053d78808608007ed1b94ac802469566c007e0800d4f03dd38800a081807d0001a4803c36f27c002a080009d032ad880300806869010068819806bda8013814f118002079bb1800660a6f4c0024039f1c01f6080139d02f0e8816a0801aff001084815408018b901bc8480060e63700014048d7800187d1aa8007e08040b103a264815c080033d053f2c8072067c40001008000898df1e080062f68d400d206a5f0007e0bf004033e0800eb900d04880463e95a40026,
  0x800065080011b2cf059001408fe1c1000020804c0818a91000ca8804408002ef0dbbc0803c026a580042080247900de5c80b80800241080059300dca5000c2aca7400aa66933801c208221110009ec82b00259d4002a083cc1d0000f080264d376400543a3cdc0046b0ccd000660485c400ea301d1001d6083203b00005c81622310a000640800101198198800208007b50056e4804c0802849000744801e08001af109500802a0b8cd400200c41f5500000480041f8354001a1bdf90001808000b314200080520250bc0020026414000a1a7a08003004f30800a406182000b8080178d00c15081f40aa13802a00805ebb019e3882260800df31aeb5481200801a87002a0c801e08006a30b34008014097aa8000a080183b00900c807a08086b700041080120268fc002e148a10001a08699cb0001f48052081ae8d000c7880300b50680020080756b00c688802a,
  0x19e9ec003408005e74837bc80180928e7b00002480960800a97012078809606b61c004a08026cb000e0881901f306800a43fc020001c1b0cd80102048b64000c08000b55c628c8026080039723ec00804008026ef000a8080440807dcb00f938803a147b1c000e081a8cf000ab8804c0802e1902151080180626a0001a01e4dc001008cb041000024808a08000830d56788030080d4ab002c88800c2acfc0000608006fd02bbb4805a080005308000711cb30100de24372c000c2340b400660800ae50174608074080015b0f61588118080092331d418800e6cebcc0042672c08008a06542c0178080098f025dac813a70f270000625cae4001010ee4c003e66a0e8000a08020ff00f9b4800c04a9940300082b5550002ac804e080010f0927c082ee0800107024414800e03864800040800335441fc0800e0802f0b0008e4800c08000ef01379c806c08019ed00a64c8016,
  0x8052190003fc802c0800d6940f0e48012080020b063a28800605ba840064209ea4000e621dd80052067d34000e03d16800040800003c0f00080622031f404560c521000160804c79014d3c80060801073000fa88038080319f05640880182271280072552914001208000b367ac5080462a7ac400e4097a66100002480240800b3f002b74804e08013c3001188802404311001220802f090092bc816e08055e7015bf080a83d214000840850eb7000068803a155c9400a20800c070df800803c081cc0d000288801e04f92c00360800eef1c3da0804a0800af103550480e40801dc500472c8016146148002a6392ac001216b4e0001222ae5c004e9d0f20001a0c78f400ba080253d0566f882a08cfb8800e8046e18005408001250a584080241d68380018084480f0000a880200809257000d488028039af800fc0804db30324c0801a,
  0x80295d04323c803c1c28f4000608002f5050bb0806208062a501852c801008007c93db87c8032080567500041881c6080260b0469a480260949d0003a08083dd0145a4802a080060d01d62880720804339027a14800e6753980024d16240009a080306700051c800c3262d4008409bf51d00000c80c0cd1e5c01700800241a1c8fc83a8080006505455c800c0450c40012080011b0446808132295e040090080c3cb009134800a08016b5000b28803e2328dc00360800065080018d0eea01001008003fd32a5a080a46bc368013cd985a0017616462c00460821bad0001c8806c088a08f000030800c08016bd00da88803c8832c0005419f9080006c0f7140096059760003010dd00003e08015c1027014802808078790052d4801202d51000420520a400020d6498004804bc6800b2034d640450036144002608001990491c8801e0803b71003c1c801c,
  0x659f000520821b5d000534802a0800dcd006258809c82b720001808006c501d0d0805008004bd00a0d080940a1b38000c01df700032080501d00f07480ae02cbd000f4080027708002bd00cd3903080805e9f00a498800a89142c001e0800665016458803e081034f00265c800c0bb93c002408825e900003480d208719ff00017880780738f8023e09ff5402587fe02400060c77a00048080006d0800083da9df1001e0800b1b00155480689ce144001c08134c300014480320802051005828803408004071203c0801e080c43700015c803265b7e0000608000530d9bac801e0804d2f032848801208001251d6d7c8006166628000a08025430ebdf480f6033e28010808308801ac1cf1c0015c0800c911193d8832413e14000a805c8d00078095a80006c09a8f8002a08008bd01181c80ca08026f508d3c0803001e7e000c6080009516a79c802c294ed40004,
  0x830a6300005080b808000650c1440801a080099b00170c80300807f39007dfc805e071490001e08376c003ca0b474000808097c3008714800c0805cdd0003ec805a080332f01cae08006043204003c0819c2d00036480ea1fb3980042080005908000e505aa1d00180ab47c006662abf800360218d400460806c3500585080840812e77000e888176080097102a3ec83f0077c8c000cd47f2c01080703cc00880869a6700006c801208001df00c2a0802a08021970324fc8008020cbc001098eaac003c76bec400c20852e7f0000e08034080017f116ec8803808024fb001a18802a2d6a1c003c1109fc028897d7a40028080179f01f2fc80728a2fe800247aaf300044558938008208013490eb92c800c070404004e08000a3d8963081e60697ec003c08019b1000f2481a062f41c002a08002230181e88058180d08001208000a701860c807a,
  0x800a3d043018800a0682d400185f8a94000e0809c9d002138810201a11c009aad4d80002c03abf8002808000a3026478800c080030103b4c0802647fd04001608001330d2348800c080c8b7002550806e08004554c432c8024080d495000be4801643f9e0006e080064d224b9c80a00800425012174807a024cd0001e08000c1080033b0b8905008408007bb00774480605ea27c00ca689748005cbcab8003a6034b9c000c0894b9b00003c800207b8d80010080a463000fd8808c1774a0001008001fd0252c080064fcfa4001e49f9080044c17ad000660807aa50002bc800c0983cc00649532bc037208000293833a082520803ec500057c802007c45c001e080004f080031d110441405808025b1002bb080500813b7900047080220e3844003808135f50012a480d2a53f28000c01bf80000c08002d773284880480a4e7b50000088088076818008c,
  0x9c71af00000c80c6088b1030000c0816a0b186c001808d6dc0028059c94000e0422f0008e080032b02f6f4801e476ec8004a596f6c003405402400480800139016584802a15b778002c0800e5d1b35c08040147cc0002001b400000a08002d700dcd4811c4d758401240800f4d01b3b4802c0e9f4400540801b4104e0a48246100001f08000670f8a21008401dc98012c0850eff0000808058080a4ad00069080c0084ac9900003080060cd2cc001a2d15b000880800463264300800208001cf0dea7c804c080c2b3000414802c08030b9001fb480240800fb300108480ca080033d0179d0827008000b50521d082940800d015476388078026508005608018770a317480482d009400de01dcc00010080008306d1a0808c031268003608402970000a480720931180084082aa6f000cd0804e030a6c0054b6a5ec0012080151f16532880164be3640002,
  0x3f4e0062408004bd0183d880180801d3900e1a88038814d3800060800f5b3b851c80280803f5f00bff4801410994c005e081973300019880a8098896500001880de4964c4000e0800061080017b09b811000408010c119918880060803dc90031bc80141b7a14002a080b28100154080180800f4f131d5080540800119179638807e6cad1400545062540070034e5401ce4b54480002080408700040c801808009f70025fc8048080076129bef4804e08006bb0089188252080999500029c828608018df0e3448800c10f4a0004a0816ed9001724805e0811d350001b08098080277f0181a080300911523000040803c044f08013008003971b259881a6268e34003635ec300010115b900018498d20004808017a5009510804e89e44c00140801d9912cf1c802e11e230003008107a100057080620f7cc4001e080653f001c70800a936084019a11fdc8039c021ef00082,
  0x803c6500ac50800878ce00001008002e70595e08038a5ecb000407692f0000e080442901e2d4801c817fa4003c080095f378804801208019970114008002080ade7000244814e080138737ede0805673f744003c0800a7b0046b480764f5570001a08007d3161384801c08019790075cc800c08a2cc5000084805404cb3c03920407000042080146f003ae48006216f70004c0daef8002a1ce294009256386000be08009d9024d14816e03bd4803da08011150037b4800c31c2bc00582d77c400446dab4c000c0bd844000408016c304578c80ae06f918001e01a79c00060f444000e60800d4f00a024803c080363500263c81081eb9ec0022080c773000c48808a0420540002030fd000a80800089661340806671114c0030080788b006e8c805201a01000060815eb7000144801a08239ef0003d080b2a3ac940096,
  0x30e9c002e080bc8f000bb88030339288001a02f854003a056190004801c0e0004408c2b802404b12b80462039f44004808069c501711c80f008001510c260c801208000470c9f40804008005c900d140800608002e751e9c4802c1fdf840028080f0a900018c804a5256f8002801c698004808054fd000348800c047280001e01c08c00623e00800046080018522e534807208005931f29908018080044900cae0809c0e42b800180800679312c1880d8081bcb30003d880f610000530ca65c804e08001a50d9140801e08085a5009684805a0808d9b004cb0800c080015b07ac88800e0603dc00060800859006d10802808b74001700803299045ca0823210e3840134029534005a08001f303e5a0806a1a652c00420ce6580036071d6c003601bc9000060800c730014f480080a7e9c00300959fc027012caf40262,
  0xbec93800b001e0f8013c03e2e00470080bd5f00014082d491c488003808008db08a9f8801e08005d50203b4800a08466e10000788030040518003637b894008c05d62c00484b3d4c004e0806e3b0029988034083559f00036080060800b65020ae48090204d4400420964b0000c08015cd006438803208015d701164480be0804d0f005148803e6165c4004e0800359007220802a080035f00901c803608001e7080033500ade100ea08073df002a7480a208009850018b8801047d2b8001802ba88004409e66f100001082221d7ed4025e08c6e5f000070811e0800e212c130c803608001af00a12880180801acf03754880fc0800871049020801808090c100d3b0807808004cf00330080060802ccf046e9c803c080078d2fd0b480a8087fb65000054803608003fd2202c0801e08005990200dc8050080143b00172480ca08002d70109b0802c31d5d8002a08253630002e4800a080025716afd0802a080021d55d58c80d4,
  0x800ad9004964801088de5c0008086f6c005a037fb8002414a0e000040800035080009504c3f9002008940e1000028804e49b6ac00ca0802d9d01bcd8800203100c004c0800257006834803c8c9364001e02d1f8001408759000100b6130004eabfbac035c1f2bb402940b3884000c0800f4d2f81448022a6ce48001408198f50020f0800608008bd2f045c8060080006b6a26c4805804467c001a12c620002e01b8dc008a176c10027c3a52b800386262b8001c0c9ff00020080d2fd0002308048080af7f007b40800a67683c0002797e88004639738c001e0803b890057608012a2dbfc004e0802a0100276080480800f47020970802688bddc000c0bb45c00340fdcec00860808cab0034b88004080049d1788308002c7efa400fa08017b9064068800e8a31b40034080401b0004ec80de,
  0xd6e570006241359400520250f80054028020001e0ca6ec0096a2ead8004a17f56c010602b368003e0800641a49ccc80c092042c007808005dba34ccc806a03b4480044047a700024080963b001628800a080358f006b64823a08038e3006fc081e808032f300c370831e08000bf014884804e0802da904e3588040211578001202448c002a080538f000360801a0801f9d00086c8046080043f096c60802c08001af080040f018459000a0801c550048cc8066085997d00004881080803703000498806e1f99dc00fa08001c1122a18803c799dd00038223420001e0933ac000a12f3f00014c935c800a60dabec001208003f508006d3006e59006003e6b8001e0800eef4246bc809e280040017e07311c00ba08000950c99f0858e034c2c0002179dd00058022500002606b044001c080028d10eb94801a03a4d8001e,
  0x800167173294800608111b300032080220800649018d8c8024086574000e0801d35003e1880420800b6f0dca148018080114003c08006df02228c805e08c719f00003080f21126dc00903afba402440803e87002c948026323108004208059750004fc808e1df08803b60aab54006608008bd2e3ee081fc37edf80014330b80001e085d281000064801608ed880078080034706dab8802a08000e3080015d0980350032080103d0012d08022080085f032dcc803805d4cc0018081e8c000a0800bcf0082388014145f10002a08e298b0000148034aeaa94001e08020b1000ee88012080025905319c803c08017f3128f7c827e0567400054295fe800840665500004080002b0800199112c3901b0080016701b55882dc22b570009699354c0008080e60900015480460801f85027ee880e601f2ac0072c26cd8003cc3ef0000220a5a2c00320803a130008c88034,
  0xb19340003a080b2b7000d5c8066080135d02c400801e03ddac000c14639400c6184c20009c08053ff00049880d4080098507fe4083ea0801b7f00098c820aca76d8005408000a70e3090809601c3840006080069d0061d8802e01be7c004e159d80001808000fb01fd7080b00802755001d908010080703301119080360814cf5000e648042080003b08000673862e1001208076b700e99480420803cbf000738801885c8a801e243b254006c3c6fec00de0239f000f4029c5800f0080060d0078a880140800713002b408106080010107b1ec805401de740302080d5670065a8806a080015b10c8cc802008040bd010ffc808801ff8c00540811fab0000fc80483354fc00260828a8d0005e080120802a83000eec800c080026503ef74801e08001f70df35880240806bbf007660832e0e1c24025ecd27980054080071f03c6608042750c54000e0802d070016408028080015b1c02908002,
  0x80023b462a4880640800823788640824e08016db1fb6a48016abffa8007408005f331547081021e3adc031008003cb1d10cc806c080064d011db480802434b4001808010f30c6ba480ca0800d21015b10803c08011691a08f8803216ce4c00220802f05002010800e080ec1b000784800a08001a553a600805c0542d8001c0800d8101665080060802e1f000504801a081844900065080c67a76a4056ac5e930000c3433e8001e08013ed015acc808a08000c51bd388804806132800040800095080009d025ef100fe08021af0097c480ae1bc898011a08018d9022d9c80be08031d50005e880122377bc00480291240012c4a070001208007791d0cf48030080563300a2cc803e13b5f0003a08109f70019ec800ec901000010a05a20002a0617c4000e08043570014b080040a93c800f204b154004608000e9080022d02ccb90018080006d08004270280f90024080004926c28080020807bb30012dc801e,
  0xa504c0204d253440240080263b0042ec80420c3e3800040801b590cbb20801201d544004e0800029080027720ca610036083f94001201a250000c0805d310005588006025b84004a0db2c80022080160900a68c809203a550010c0817a7d0000a88030917148006c080004908003fb03eca10078080c3e3005a30802c0c0b6801ba0947c4009e5e6328007e08059030017ec838e038250002a05939400a20815145000108801a0ac1540018090e2401989a4c3c0030080260f00eaf480280f471c000e08002a51d8bf880d00801709005b6880480800bcb002cb8802a2f7b4c000608004a31503d880e608003f5209a7c80b40802ecd00de9480fa110b20019a080020b06f8ec803413296c004e08348c7000078802a061c5c004413739c000a080269f0009d8801208051c101bad48038ac168c0046080214f00079880062720f40002,
  0x80006d04a91080900800f7f018030803e08087170008d480483aa564013608000d3058e18816e02924401e608001cd07e8708216081f16300039c803e080585b001a6880785d68a8000c615f2000580800e1d001d10802c4240e800a807f43800160a3090f00000c801408091c9002b9c80dc080ae4d006c9c809095097c003e88ca2000a0080079f003de0800e062e040010d1a54c00500801e2b004e3480180800b1b08662c804208009a9223990802234fd1c0008080018d01040c800a081ee4d0000d8809808015f70086f8802e04725c00cc0389ac03d814acb4001a0824a510006208072564dc4021c1161340264080017b052db48096083fd33000370800408006ad0021d88024052080000c0a6728007e02955c0056080046900d3c0803c0801fd30887f880102e1d78002ab33e44002408012c1010044800208116f50004d880546c272001b6,
  0x833a25000140804eaaf734000c8224f400541ca80c0006c9a748009a080205f0009e480620812dc10001a0801c08000b508001151f19b9003e0800f4f09280c803c0801763001bf4800a080003d275ee080269dcf240016a341d8000808000ad028ac88072080b5bb001654801e1ab3a800242190d000840802185007b88801e0b8f011000004804c0802b6f00dc5c80b608001df00a028806402d1e00044080819d000928801008000df08000ef1eb3e9004205d624001e0800f470018d880860809463004694806a858b5800020ddbf4006c81c784003c095f80f000014804808032d1039e6c8030bf8d6c001208008410838d080460800c5b053bbc801a1b0770004e7d4bd400660b0be49000008801c0802a6500aef080560805fcf00031c804804441c006608024b5001d488120087405d00002881360801c4f006dec803014769c005c3c62840022080016f300000800e08060bf00edec806a,
  0x67338000c08135890001808074080018508001eb0d707900f4ca5e10007e08037ab013ac4800808539d1000224805225620000ae080da0f00276c803208005db0095c0808a080669b00cc8c801c37cb0c006e087f91b000118801e05c15c00ee080321703d8008590534460016e08b880500001c80280802f5100057c8024b745b4002408000c70f17ac802012f064000c0e80dc003c08006b900358c80121944100058d3d8800020080010fbddcc0807e08001070f967c802208012b33b5e00806208003d108b54c805e07c9800024080000d08001253e2d590080c494480060080094d003d7881000800757001f6880e008abfa300005880280807211000978811408008bd01d4c080480806a4b00111080c00800061024e7080140b10b430000088028022fc8000e0800101189be480341fe0b4001815ed6c003c02ed64057c08371c50000fc801a080058104dce0812a06b91c00200801357003b5c8006,
  0x81188d00034880140800cbb0ec09080040895e5d0000188024026ca00030080503500030080140803023000e1880246bb6d00018b029a00034ae2748001e08009770d6164804e057ea0001410aa8800780893059000088802252449c007a08014cb028d3080042531580110080010d0ef038806c09937001da3632b400280800985013464801e08010b11c48b08050085be3500007080de0809cbb005cd486c00e4f64000a1151a0000630321c001808013bb000e04800277f2a0000a08000c103855c801e2c1d500042257844000c080463900a0d480261aef2800520802ba9007e6c80027d9480002e080684d003da4802a080013d014c708048080002f08000e9a8204100060800ab5014d848050020d8c003407fb9c00120800d4f3913688030ac6f6800180800481397d28800c0802b31098be080182cd1b0003c081392d0001f880660e6c94002a,
  0x314040026088f699000070801c080003b3ccaf8800e8018b4007c0403a4002a0800d2b012cf0803e0e0c4400940b8344004e080036d0966f08042080110b0bcf1c801e08431f3000450804411135800460800a61068ea48032080c12b000ad8802eb5fa34003608adb2700003082240800a9f53f31881480800b11004968822a08441610000c4801e44657800b208008c303195c8080080782b0001dc81688be86c00100801bd900471c800808008f51ab3ac80d208001990800269013b410082080279b0007ec80300272f400360812cbf000150801808004d50171c0801808ab6fb0000908026080629f016d1480280800e59637824802008ffd4b0000348048080151f025c0c802408015d704d8dc80c60808509000a70805e080cc4100159c80203c475c00460800371224478801e080de5b0002048078c705e4008601f8d0004208001b701d5e48024088d96d000064803a04d9d002460837d0b00065481f402ee8c0442,
  0xd6f66c003408003fd007a7c803c021e4c00120f4350000c08003fb77dca8800e05c624004608017b90010b0800e080745d002efc80fa080022d080033b02ce8102241ac188001c080169f02970081083800003536250c042081256500015c8032023888002a5477fc000c707aac004c0816a770025748050024ddc000c1f0c34000429a69c0056068b280046520d64007a080538700305880c60ebf640046080051b06ea00800e080527300d79c8028080e71f00660c80440810d630002a48016080023b13afa0812608008210031d4825a0800107061b208432038d2c00040833e150002ac80ea019f20003c076e480014080517101d300802e10e2ac005c4d830c000408003df02a78c80180454ec0038081c0370003a480e208006070025808044226f18008e07fecc000208038e300050880a602922c0048082d63d000834802a046ea80066,
  0x80099b28fb5c80040c9cb400140880441000034806c0802b3100501480300800f6b4d482c80f601a7c800820bc8ec001e2c10a8000808039eb00da388030d3268800b8081c98700145880fe080489700a394827008562fd00011c8058080006b023fdc809e08001a3019f108034080ebdf0003488066080045500809480a8080028300b70c80180be89c0056080011501adb0803a39cc6c00600323dc002408004eb0033cc80480c71f40012036ba0004a08556390000bc802e5846700122080c06d000424804e440330004c0f27a8006c0cbe20003c08005fb0091688084080008918d4a080080801edd00b870801608030a30088d4805408004cf0038c480660807e91000c30802a080550702a57c800cceb2e400380800b7b0ba3c4804e504c38002a2c9d2c04866c1b080016080033701c674801e0800923d65c9080502cd710002808001a301b6c0804a0801f49000b44806c,
  0xfdc4800240835a01000550800c08014bd002188822e16329401a802511c01aa3f1128044c4cb44000701c362000380800d2100515080060801d39001db4803008002cf147524801c08024f501755c800e0800b3f003fd08028080026b036a2080500927b1f000040803a080214f00a3a48020060c4c006418750c00360873b0b0000d8801e0802e25004764802c341cfc01547aaec4011a08236930007c88038080006b0654c880ee08021a10362ac8002aeb8e8000c18bc00001e08000e3a6d3fc800a04d61000140800c6d10b1a8802a3c0e8c001e01ceb800461a2704000e4bd73000342c3b98006203124c00ae081aec90005d880be080387d000444801e080103d1d76908210080021d25aa3083062499cc00aa029f5000280806da50045c08032692374002e02aa8000b607e75402a40803c6503854480183514a40038,
  0x80004709100081d4358bb802fe297684004208016a9000ac880842550f0003853d3e00090086987b000040802808076550017d0815e080f0a3000e3c801e082fd97000058801c977ac000e006320000ba08004b100df0c8004080050b38fb74806c080008b08002571f7065003e60101000040800cb30184c8805009578800347e68a0003008002e300eac080422e5d44005603679003fa0ab1a4003601b450002008000590800233034b11007231772c000c082501b000604807c080183500578482f4080069d009d44808a6db90000140800a9704fb38803601ad14001c0802831009204803c599a0c00c608003a12a3cf0803e080fc4f0001cc80280800443075e04802c080085d001bdc80a80806f79017b7c803c08208310004cc8028080006d11d87c80260804e8b000a78800a080562f03168c800e08117a9001088802e66e7fc00140820b4003a080008308003c706ca81002c77ebb80138,
  0x800551002f30801e280d5c000c07eb5c012a08027d101b378804405f0c000f008006170030e08130080050908005ad0064810008c6aed0004658a99400960d432800c0794c8800060800f170034a4802a08004cf031f38804803dcc8002408005a702220080740805d4700e91880065bccb4003c100009dacd1a4817208008f52cac90849e0975240074039ff4001808002a100859c803c081056b0028ac806a08000e508003010a3dd100542328a800086dbe38005a080d55900058c8012080076d00ab80801008166a500012080f0080028d447a8080260802ac50023fc802a0aa3e0003a0df0ec009e0800989631730802a0d9f0c0084021e0c0136081d38900088880a808001390bd9d88012227ff400140253dc0054080abc10001e4801e080e61d000b38801c085e4230001b080840816dc50004688080045ff8002a35765c00a8033c4400529f1da000b0,
  0xd43008005a0833e51000344801608001196230b8801225ea14002c6c0cac001601cec00006071124008c03d964001c082bab9000b34814a0681300048132cc0015c08070a5002dd8812802a038003008aaf3f0000688024080028715ee70803c8fccd8008810004a90d735880b408000710296a08252721ac4000c0840cd300003c8002073a2000300807a59001b808096029edc000415216c004a0801ae30daed8806618000059e740c802a08006bb01a5e8800603a484003c080605f000e54801801bb9c00840802fdb0014cc815a0805b79021f48805a0801849137f0480360cb98800542df360000258690c002a0228880042151394002a13a510021633956c00b4a5b72c001002637c003c0802f8300272480d203dc20002a08075e50046d4800816e07c006446e6b400de1e46f80044,
  0x30d75000465218bc0050080077934b2e48082080004338d900800e14a634000678b138002a095719f000014804e080015d0128d880340800d210c55808480036780002608000c508001b1039d6500040445a4000e08017e9003bf0801e0533840066080049d021a488022080d2fd001d1c804e0805e21000e28801a0801a4d081374801e08046c70010e880dc642c00000e7e5a44003c1736b4012c56432c0138080183700aedc81de065358005608093b500db2c802a08090070012e8800a0800fa300d23c801259829000f20801b8301afa4801e0806227005ff0803c0807f6d0023c883ac080068588554080540802d3b00c07880b41ffdd000240b704800c808019b505282880ee08000a7080010f0b9d25005a089fb8002a08000df01e8ac800802887c00340800dc7005604802c0805dad000c4c802e708bb800f2261034007e080103900e72881f602a60c0014080018d08002ab03f0d500c6,
  0x42f61c019e082a227000388806038e438005e4fdff400240800ae54924748276080003b0800223364819001408932f90000a081620806265000764835207beb8001205499c00aa365480001c080121f00aed8804828dd48003056c1d800da0800043044b54802a08005652b2d70800408001075b7f58804408013450378408010340320009211370400ba0835257000118805e32e5b4002408073df00099c816a080f6eb0005908058049980000e0805c33004d248012080080505da40801e35425400660807db7006268808a08002d7608a448082080222501ab20808c08036d1001e3882800813d8002008020ed006058824a118974011c080644300115480300832fa700007c805212a6c80068045b08001e080175d005cec802815498c0024080e66f00147c804e0809fb300082880422164a4003c026f6401ec2b4ea400680daecc00220809a2500a2908050,
  0x8043f101ce4480160800b470b1c908044080065300f2a880640808077000f0080780805f11000e1080300807f79009810805c08005f301dd088058080af4f000a08800e5885b4006a0800925015f78814c0820a3b00014080162cdeac00609b75640036080386f00379880380801f0100af1880fc0800ffd04e70080460448a40002073990002e080075501277480200939a6500001480280800557002db4800c05a8f4001e080078dc3aa70806e0800301034f7c802a732e00052208110e10009f4825e16690000100ed8a0008438cf5800126b1714000c0d9c5c001e138420001e0813b6100023480800802e7f00105480588303dc002008084cd00238c80221ba470003621a2cc0078080bd0d001f14800c080a12f003444801e094d40000c08079250006788014083f871000100801e0800d87055e8c801c08008bd0035ac803e7497100010b10630002008001b7292b10801e,
  0x358a14006c0803ae102cf9c801e092f90002808030910005a0800293d75c008e7b540000b00712a00090080043f003b80805408388690005088010333138001a08012d113225c805808049370033b4803e0808a19000b6880640a8b1000120807e7d000abc807208007c3008c5880507c7218000608006d30036a484f2bf0db802f2080fc6100033c81620800593003090808c366aa800123d00f4002201f110003c0801d6907c3c880060800c110017348014080020b08d3c4801e2d04d80018080f7090000e8806a0802335057c24805402328c00b008027e30ea04c807004179c0060087a06b00006c8054862b0c00a206de30000e0b247402020816b950003f0813401d308000a08005cb16cc2c80aa08516000a07490a000860803daf05156c82d0027a34018008042f100fc4c8024048644005e080003d0800053079531000c051108006e,
  0x203e74000cc1266c003e01c55800040f3960006e080738500030480160b5ab80078082d6c100007880140521c000122d06d400241a8514004005def400ce6844880058080008bd74d3881e23279ec0268080539900056481100803d6f00a87c806c03c2bc002a080006708008f902cca900e2081a0cf001fd4800e085b28006c0800335080050b0045b1001c08022db11a018808404bff0000210c2a400420800599297ba8815613162c01620805c5100e40880ba3669740028084978100003c800c019ac4000608008215b0410802a08068d10106bc800c083118d000054801e08252b90000d880500a61780012080017f00c81480969cd948005a08000c708002330c524d003602e238001c851160002a0800dc902e6d48024083d24021e87ced8012a08001676e4c5482c608009ef00269880d608b85400188544e4007808b9fcf000054802c,
  0x1a304007a08f3f0008831dee000128a6cfc00245572d40014a3abac009406ea54002403db0c00320800a810041a8805203c21c0048080374f0009cc802a1e903000140800329008e78802e08cdceb00003c804828856400780cb70c007e692f7000060800dff2968ec803208d0fb5000040802e0803d970175d4811a082388d0005d081fa0893eab000094817e3a1c40004806abf00060084f37500009080380801d410034008006027484005e035b6800b411685000560803dc1000974803608325c700072880060801ad5002d14809a080148d0021188042171f9c005c0801a2d05123c820a085768004202f29c01f60488580026022e5c001817b654001e5e4b000028682b90002415db78005008058f9004fd882be15d55c006408006df3baad482400b457c00382d98fc004c,
  0x80132702553480460800455008790800c081c277000348820c0800f070016a080040801517009af880020802a9d003ebc803c1055540016085988700003080060800065080024b08520d0018080031302c244801e080244d01d298806031327801ce03e01c019a12c398012607840c00e40259c401d40c8fb4007808000ad08001cf019eed019004fe0c00662a0f90005008011c32db870800c08528fb000238800408021b502b770800243961c003ad12d2800365f68bc005a100009d70e468801208002a5012c3c80d408065530002d480e80870cc006c09b52c005c084f20500021480a613d1c0003e0800b2d27f3a4801e0800529004228800c08e1f001120804ea1008724802c1aebd4000a02e7a0005c080edc5006728806c080187f1a875081aa058fcc021ccf77bc0276ac355800040c7a70003008003550d881080120801297176e74800e01e0d00046,
  0x801d23015c7880062ba154004208008cb00ef5880380801b6b02802880640813d9300078080aa471c4c000a02299804e6aab14c001e0827cf7000990809008018070c1530800c0800025094ae8800e0a1a640072080028d080036d028b090036080189d0242ec800c0dcb14003a4b216000264c07fc008e08000470a4478807e0800071033a5c80b6080007f021f70802208018d9003e6481d4080a187000174804e080d925000168803e080625300388480760800481c766e0802c066a18001c0801bc50e4330800808069c5000280801e080017b084b8480ae5f61380036b164f4002a0e963800a258b5fc03a008011fb032c94829c08018a70111048010080046316b60c803602e6200048080008b0220b0800e0800c2f023efc8022080d01300057080b40809a75002a4880ec028a30001c082a9350003188012095484006e05dcc8005a080427d024b4480a00d6ac400a408387790000748090,
  0x80a81d0004fc808a345730008e080006702793c8024076df4000e03dd5000ba05602c004e08051790023c080461c9344000e0ad5dbf000008804c080004f04ed808020082b40001808022b7009ef0804608002833796bc803001c4ac004208006557d33a0802408be21100001883480800df30da8f88108080722f013ea8800e134c2c004e0804061000500803c080a295000848840e085d889000034807c08018d700153c804e9c8808003c080001f0ab720803c07af58000229669c005a3a94f0001c08000c508003d7018c1900020802ddf001da480586474540054080402500c90c8042080a45700ceb88014080009d2c29f0802a0809635004eec80281a12dc000208008270066e88030029668006608296d10008bc807c08001071773b4802c06685c0042027c9802d0bbc2e800ae0800329018b4480300802a8900148c8016088be0b0000c0801e0813c9300243c800c026c4c0012,
  0x811e1b0005c4803c08018df0fd254805c38c41c001216b6a000340e5e4800366cfe4c009e01a050003c04f688001608dddfd000054802c0823cfb000b5c805e30f1080002afec94001c080010101db748020846b44001c0e0d8400600a6465b00000c805430648c005011a40c003008005ab2dc904806c08006df0b774c802e1585f800300816ec5000468804208025c008402196c002ac8cbc80024093180003c08001610109688032089aea30000a480340800b03435954810e080463901f4a080025c26ac0076080011b00c990800808012af0d9a60806a08005d51ccdf481e608001eb015180835c0805c87005fc8801808002570072988040080078b0074e8813250e80c006c0806f110027b4800608025731016108098080a937006c208048080028d00fe5080a6080016f05c75480021be540000c0800b931d2618801c100001f3cb310807a080079d00365c800c,
  0x3c440007e08012c1108614801e0b45c8007808001f3010298801c08002dd546a20801e081a53d001ca4806e3f15e800348df360002008091c1007ca0817a0712dc0148080024187fe7c801e0802c870148e08036085d5dd00017480420adeb00002052684000401c314001e03cfa8006e131aa4006a371ce80090085bcf1000048805008b990f000088804e08000e510369c826e087010f0000c0818e1c80ac003a13dc1000980800373042a00800c0a9b980004080250100c96080540ae738000c0fd6e0003008076df0006c082362b9a2400f0082ce8700019480ca08006df186960800e18826c00300806c2b001a44800c080052901150c800608079d5001040801c0d3de8006001a41800a808001390adbc8801e0800f31001d04802483dc8400200883dfd00010481260801b910e262880103738180618080074b013c68800c08000252b87808006,
  0x805ae5001044800208012b500fbe0808e0800c070023c4800602af48003809f9619000008803c436d50003a080015d0800463013945004803ec6400e4080a1290009fc800601d028003208201550001e480420800dff1210d080420801bbf04e5d48070080049d0099cc802a0810a11000318802408099d7005190804e08677b3000204803808062d5001bf4803a043830004206f45c00a20801ddb07ca88800ea643bc00b291aa18000c35e410003c0801139009708806008079cd000348800e0800af30dc1fc803a557da800c00800a571634e880f008006f7462f7882e4080a837001fc082ec5660b801ec4fb450003208101f90007c4801801990c000a80fe68000c0800e5900c5d08014080008308006410253790004080059900a560802c0810b8300167880167f8ec4004ac7d438000608025b1009d94800c0f80cc00482e8a84007e080d98b000b188012166604001613c51800a4,
  0x81487900146c8028047184003e080015b08001c1012bd90070037068007a086e8bd00007480280802905024ce480fe080023b137a3880781da5f800040805fbd01b0c080020823f59000c3480064e1d30000c08003476383188030080040f008ea8800a0cb3f4000e17b898002e0801b91039e7c80265c8b2000f4dbb778001a08030a90007cc801007152c00561736a8002828c2d800021b886401b01c4fec00240800f5349ec4c8058080980b00d80c806ed3213002e8161e6003c00804e67002560808e0802d07011acc8038210034005821a7f4000c0800fb500120c801208052c900fd08809c0802ccb012150805a0af05c003008baa9300006c80420811d6500088880060800397004d7c8024080004f330b948002098980004208001b708007370086e50010080db11004b24806c1d430c00b6099d780058b67f18000c12579000320800a7b5cd68c8004,
  0x802d9d0127e8809c1262f0018a695b14003603f33000020808803001e2c80b2046998006c0810b2f0004b0801e01c6740002048f10001c0812ae70017e8809808001b14bf9b880880800241363e28812e0290a401d8430e840002080085388fc88808204b3cc001408001df00dc5480121c1108003a08000b3032e7481d408015c102c3f4805601a7d000d80800e1d153380828c080110500b0288062080078d1e943480360801247011038802267374c007203baf000303d12b0005a0800aa900a3d480200810e7f0004048046696e10004408085d50001b880cc080179f002590800408a12c7000048808c08062db0020b080040800035080004932bea9001aab2e640010080035f02bbfc8006165af800900d5d3800e008055ed00c29880040aff2001b8080141b045710820e071fc4005a0813bd10001208480080010d04cfe0801e080006d080017b60e1cd003e081f5d90016d88042,
  0xbdd4c00363955e80004080c7630005708080042ef00034080092b00ec2880240805c6f001020850c0800029080006563bd9900820803b5301179c80360808e73001c0880080f0da8009c0800cf71525f0802e01fc14000e0cc0080010377e080050b5c9180072081c79f000124804808174bb0001cc802a081157f0031f08016876c24003671f538002a08000e310de5c8008080025f444c3480a6023bc8001a0261c4011816173c00540801b250930fc80720807895000a688074ae3970001226f794003008003970ddf54804604326000020629ec003a08001eb20e428805446fb00008c080122300249882b6022ecc007e38a480001e03e7fc0012aff1a0001a281a74003608023a7067580804608019b10752dc801a0817bcf0001c0809a0800bb70015fc806608025bd0bfac080e0080001f080003b33ee0103240800779004258807608003f104c4648062,
  0xac5324007a099f993000010814a0812cf10028f480e4067a74003002f1ac00280800a9f03861c8018025c14001408009251c54cc806c085437f000074802e0a1868003608077f300c27c800c08004811023e4809e4600b800a00804d05005ef8802a0e328c00540828bcd000084802a0802f6f00d27880ae01ff44002c08011ab0025ac820e08000bf9f664880069afac40012286cc8003ec71564008e0802ccf057c3080020a04b4004008004195f2f8c80c21723b803ae080055d027914804608002a503c7e08042080625f0114548012078c78001a0800a130058b4801e1453a8002e08002c535b1dc802a08208e50000d8803c080264b004e6080080644b0002208029a7019cec8014080e4f50029b4801e3d5668003a081355900068480de19c03800c207bd2400420208d00006081dd05000974800a4d2fb00116afedfc030401ea8c002c,
  0x198114004a089147d000040806a0800f2500180c80a208020a10071e88110870c98008e0803e7700ae84801e0800d870810908060052cb0002c5417d80028918258000e0b9fec0004080127900879c803c080028d0333b480060833367000420805608001cf0a0dec8006311de80106080017f022cbc80a20800305006a0881b60800ac1b4deb481b808006ad00fd1c804c08012d1018ef480021863200108080d60300043080365ec7e403401807a40048080650b0003cc802a042fc0006001e000003c246cd800620800fef1db70c804c0800257011cdc80360800071061140800e08017cb000bbc8048080750700167c801e0805cbd00486880540800e2700563080180800251c3c40080a808104e7000190803a5e9cec0368080e3c900010481f80804c1b030224808a30f4d800340800829025e008024151e180002278d040082080020b08003d100975100260804115000dfc805438d244001c,
  0x5d7e4002e3b0d30000e08043eb01169c808a356b6003a8080082305305082ac1c93b8008208020b900078c80d4036f0401320800305026e5880180831c79000998801c0803a63000600801e080161b000e7c80d40800443003e74800a095c013000018800602ed4c0048080377f0007d4803208007d30151e8801608826c3000084805a0274f80060081ac95000438802a02cdfc003e0801ac9007a78817807b4080068d8fae8001c0805449015960801294490400120634c8002c06380000580895c570000f080e008010af001b5080ea08003fd005e3c8010097164004e0801223050700801a0474f4002230355800aa080100f1c469c80520802c390326d0801208218990000848024c250bc019a106f9001800942b1d00001081920800653003ba48076aadea000b601e674024071e15c000ab85f60003002d18000360803821000a2c8060,
  0x88840c01025cf88800046ec070003c1354c800d408000c1015550801e1d645c005a0800a6303820080588099700038080095f047ce080a608008a509c96c805a08027d102dde081508b9d4000180418b003780801f4b008fa080e6080a59700025c801208004ff039e90800c08021c1039fb8805209750c0024082faef00029480e4080022302f604849e080033d7faaa880080801db3025cb88024080035b01bd3080240844b8008a1de934000a0356a0001a08000ef0800281012ba500060800067080006d0399e100700803a15005ac0800215e05c0072591478003c08032f90311208048c3893000185cd520002e08000c1013ac4800e080496d0029788024083bf17000460800408003e506508880260ba3440042b8475800341031a00032081260d00373c80300851cc7000034802a080233501097880160812be90000fc803c0957fdb00000c801e352698003008033eb0007f8800e,
  0x20514007407133c00a80856a5f0000ac804e35aae8001608001cf8a95ac8060d0854c00f035625c01b810742c002404954c001e50387800820800d8508a75c81940434fc04143eed3c001c080071f00639c80320801549008408800a0802a970025bc802a08002dd036630802a578214003c08098e30022448014156c8c003a0808c8f001bd8801a2e5a84001608003f5465d98806c0800c6170e690801e05be9c00380827140028080060704074c804a080a1b700148081da0752e401381bb024009608009c715c3b0805e08002f904649480a2049a7002060804b43002fa4806a08240a1000150805a5d7d4c004e01b900000650c1e400360802c9305b3c88032ad52c401b60800347080094f004b290126d7d13c000a41506800fe02dbd4000c0804339001e8c803ac5a39000b40800137080015d10810900a208006df0020948104,
  0x8013430046ec8420080faab001ecc81d4080152504821c807802ada40020088553500001c8030080d70b0004cc803008196990009ec80728cad400054080164f2caa48800c080a2a900028080460bdd44003c080881f002cc4801e0800c07013ec08050c6f160003c783db8004604428c003e080017502662080480804b0d00053080d874efa00048080634f0150b0808240b27c018e08003131da5b080540802303001028801e0800593003814806a1de63800140800f5917c5f0801c0801619001b18802408017c9003ff080605b86f000cc080017506e508817c0800e710fdb808226080046903c1748042375e10000808008c3052160800c08051f70006b880be080179527711c82a808011c52e322c80120b129d3000008801808e123900003881540801541003b408182080132d002b04801008051070093fc804408d494001c08005f300ea2480322850c8000c23bee000c4025668000c08010253aaac08012,
  0x4aa3c001e080098f175ba880320801433002f9c801608137a10015a88012085e2400448c369c0028080026928bd74801e0b8ce0008a2a9d2c002a080050396a4888012080157d00159c801e3da088004a0800a3900e8048046080062f85d958801e080009708001330396b5005a04ae680096080160901857c802a996018006e090c14020805da8c02c00800fbb00496c82220801327168da881720801f7b0030248012080675b024030802a08180410000fc801ac692d800160806e750004bc800608008cb007d70802008006ad304670804e0802f570614fc808e446268003e107a8c0052d51f6800361c98cc0114086b167000174800ebbfc78003c0804bcb008b9080e24d7ef4002608002a10800301029981008a024d24000a080284904e138804a08104bf000274802e080242904585880020840a870002b4808803321c001a08000b508000e5021c2100180996f1b0000108022080099b02abc480d8,
  0x6dd700048037bc00036080008309bcc480200806d31000c4480a20815e45001850816608128890041dc8206080070920c578826209864c006e2065580006063d7c011208017b300f5588098059df8007808232090011a881cc08004930044708012080095f003204802408090400421696800020384ec000340801529010b4880260a15dc00cad42a280012b1dfec000254bef00024080152b0023c880366f774400060800119016f30801808000c1080016705cf6100820803067000bac801208e548003c08131a10011408012080227f1362e4806c100012512f1a481460808b07003ec88582029f1402a60811b67000128800a0800cf70ae47480060f5628002a0800cfb060edc80140804c55001a2c800a0800d3d00a57880200cf6280024082a6310003b080a010e5100006080d099000b34801e0805e2d003258802404542000aa08002a53d0694801e08182ed0007308016,
  0x800049034da0808c08001d3451f2880540802627001a60804c2898a800d2069c6c001403343c009a080003b080020905efc9001a0b435c0082c1e7b0003e0815e5100070c81420f3030002c08ca3c900003881ce080016f012034811a1724c800ba01c5c400040800fa3025c8c80060882207000060800c08001e73c2d7880bc0b6c50003c080ff4d0048988040080d8f5000be880302c8b48004a04e554020808078e501052482065301e80046accaf400420809ac7004938800210228c00340805b49003d8c806208016af0176d880fc1831d0002a1d6984002e0802add08f8e08020263320003a06093c006807612c002e1af0400050324920003625535c00ee0802d07000588826ca61980002e08004bd0123e480383de1340006ac97480016082fec002608007db4e7c30803c08008bf002eb8801c080bac10010808018,
  0x8093d700082c804c08040df0014dc80260800827004be8803608000bf083204801c0669cc002a08010c900a2f08012080011b025b0c800e080050b0660b0805808001af9ba30080421c50e400241ae5e400140ed11c001c0808f45000204802a0803277011e808032050e84001c080019100e70c806c091974000c07bb1c000c08009430121a480b4019d1c00aa08001b104aea0807876cd90002e0800481003ffc802608002230ba268802252cb24002606411801d4a3663002220404a4007c080103d04a88c81740800ce3017f3481d608448eb0002808036080314500142480ea0d2bc0001009d0200036051d5c0068d920dc003008004d55b0d9c805e0fa36800063a2744006e08071c90091a0803456e33800200800241045028802208000c55a6e948002d9fdf000401a9c10001e0800841ad6274808018308c00a22b12300088,
  0x848a9700003c80329cff40009a0800c9169053480560803dbb002120800a08020ef0142bc804a2a2ed8006c080052f76eaa082d60291ac001e091e680082740c7c004279d610001e0e789400300606240020080137b188a64801c0801a17014b1480380800b15006adc80060801b250040a0801c089ceb300001880e40801c4f03af2080900800059080060d04884103b008afc15000020801806f050002808065ff001ce0806c0829165000078808401fb00002a0a674c002c5ad8dc001608006f70c9c488078080cd3d000258800c02b86000321bfc8c0028025464003e077890005e081037f0008c4802a0802ed3083d60800249afcc0042084944d0003c8801815acb8001c080463d0199b0800e08f874900002c810e08019db0009e8816e28e4ac022e2d8f8004bc0841baf000208807c08ad5000240803ad504dc8880504f0df80090080232704bd58801e,
  0x8120d700013c802a0a2850001601e18c00020a4da000300800b65209c8080be53bb840002196000009a0620c4000e476b9000480800c25009ee0801c0c6738001e0714b400080800665a3dfa4800c0802335002924802a0803029004d90806a04e2640026086e28700007080060801871180cbc806c6dd014001c1185b402120800a85899090816c080038b005358806c0a70a00092d5fea4043008002a5334adc806608009e3372690807e01bb4c002c080026b00e50c801e7eddc0001e0801d870128fc80c00802abb001a6c80180373f400047b52ec00020803347067298806c121c3000f04f577000820eec44002408abda300005480d8031b54001238dd50003008024cd03ca5080500800dbd023c30803a1e64d4000e08002d7789c208082046614001405212401c80805035001db4819e1ee9c801a2,
  0x80253100e308808a03afdc005a03aa50006606d45c001c08000478cc8ec80f00808495007f1482a8080148d000e3c813608004c100def080143262d8004c08000fb021c3080860810ae900010c8010080193320adec818008000ef08d65481381785cc0044080550d00437c80360caf60001008000830b574080380820bc70000708028080298f014e808038644bf0007203e4bc006414fd54008c0801ba708dac48078080164500268c804e0804087001640800c01f808001201a444002a0800bb98a7e50802808b4845000060801a08053f30080d4805e08002a10556b0801e08004450286bc801458c004002e3e5ad0000e027104005e0303d8003608021dd084dbc801a083eaaf000538804032b1e8002008073570060e880121ab3fc00840806e77004b7480040802a8b0006e4814c143534061c0800709770b5c80c2c96830017208019b100438c8006d80d80000e,
  0x864db90001b081462cafa400fc08003fb5dd34c810ed03bd00016045a14001408005b3012134804804affc001208030d7000f38804e0806ca9010054801808d04db00001c8004c9996c00d80810dcb0006248014037e04000a0ed4980038080017f080023900a899014208030a900b66480203e2c1c002808000dfa758fc801e08491f9000108801804cd58005408642f100003080b6080062f188dc480640800cfb1dc754804208001cf049098800e1029a400060800e09002170800a0800065080016f03276d001e080092b003480800e0804bdf00277c801e026ba805800803cdf01d7a881f2080175d01babc80860802239000fe8806a04be4c005a035f700054139a280006080a1ad00c86480022cb418000a0e877c02782a33c4002401dbdc00120801505000b088004080040f03d98080b4081bb2d0004c880140800607030650801c216c18000ed49774001e08072c7009be08024,
  0x800125c7868480200827c650000a4801e25dda000100814ddd002040804208005936d0b9c80422b1bc80032028474000ca0c06400240cb332500000480822d819000e0080010d0800239015531004205417c0006080a561002420801e0800d3d0400e480362cc638002a080240500b5cc81068b138800aa0800595007cf48016080158307d7d8805aaa6724004e0802753013d2880320828bbb00019480d002934c00ea04431002fcd251f80004080c103000db082e20c6624004a239138000408008dd024ff0803c08004e10db6d88098080003d09c0b8801834db7800640801e4f06357080380802273005780801c08014b7070188807e0802fed0008dc803608023ef0154e0800e0c094a5000004804c0800a1f22a1fc80380809319004444800602e6d0003a0801d4b00255c801401b7f4003413806c001447282c004002efbc007e0800061044b388276036a740336,
  0x49e24c00cc08070cf001bfc800666f19800120fc81c000e0800d2b002348800c0804a8703905080300801609001c10804e082d68300006480a005f8d402c003e564005a080105104b4c081505541a00154081dff300007880500807d530002088034080027701137080020a7fb403f6045700000408007d3017178803008012df0090d8801208063710016ec803c46293c001808005ab08007090049bd000802b80400160800293005f70801e3ab864007a077f2000100805cdd0029408014032a28002808003fb07c3088032084e59b0000dc80780808153000d0c80d008044ab0119648038062e3c008a08003e5c290f0803008a4149000050801c08021b300079880d8c782b80258019878009c080004708000e90da5210068b296d00270119b10035e08002410094d480368045b8000e80ed2c0036080098f364040800a080136900c5c4803c080d0c1000144802604cb080046,
  0x800e09001bc480a0082706d000084804820a75c004409be94002a080b4b5007c9081ae355ca4006c080076102f2a48032366658007e081087300092c801e8aadc00048028e10001c0800ffd052f98801e4d2e3c007e08004d5009b40803608000c50c7e3c82fa0800409018ba0805c2d93e8000609ed44000c2cc6e4004e08241e10000988070260fe80008869f78002a637bbc000c05491c00940800427022a4c80800bc4f400640800269936ef4801e0274e000ae23df240074080094910fbc480540802c6900514480300801f9d053494800c0801f4b12490c808a08000e54715f8817e02f2bc021c080009508004ff06611503f06cfe1c00269076b8003c01c1500036080146b00113c80160e593800da02ece4001008f8140060080181d001a94801402b38400220a4e6800066be23c005408034e1014a9c800c,
  0x61634000a15bc8800680800f672b8808804208000b302fbfc80540c4594000a0963ab7000018803808022e502c678802a3b15bc006608000ad034e5880960801b050159948252080181d0ac31880040876339000030800c0fe688001a08bf24000c08405c018c20449400700a896c005a080017b010a40805c1ba8e801180816bcd002a78818e09d7d9f00001481fe080562f0157c0809a0800a3d003c54806004a574004808145cf0006848096030090009e71d98c00522f14b000c0092df0002608c8a43000044807008004bd1995e4809e09218800c6080043f01714c80120802b6d02462880520263f4006e59c248001c09396001aa64c254015e5f1ad0028e0802ce30066ec809c08002b301a59c80408ef43400180818c65001a4c809e08006559883708012080025f0667dc803408010510ebe9c804e080008901e2e880cc08000b373cef0828a,
  0x15ed4c00640800e6b0317c4807a08024430034d08120081910b00035082440994c5d00001880148f2760000408c259f000018801a495b3c004808b5a9300001480040803b21000abc8026085e54d00020082643303680040080040f4f92188002c54dc4001c080334000c0664a4007208020ef04938080f61f971c007808005150800709002c4d01082a97bc00c8485bb4001c0801c3308ced480800ee37c007808065ff00ed4480d6080001f07ce908132080078b058e6c800202e6d80012083d663000514802a0837bcd000670803c0405e80198080127d0020a8801208002ef00799c80246118dc001c06276c016e100002b071568819e0806d7301f104810e08ae8650000308078130860000801a9f0004e08270e900009480460a573804bc080de830013b080020800cf1001e948016081494b000600802c3f0b18000408148a9000360800c083d8fd0000a8800608043ed0014648050,
  0x15bb2000aa09da6c000a01f60800660806ceb00be74824014294402280802a01000ce480780804be30012fc80e4081975f00009c810e02f0b8007a134da400726e3cb0002408000670511588016080296902cf948066080040700c27080060257c4006208023e3006fa08064080063d0ce7d8802008015170040d8802a427f9400ba0a723000049f94c800922ea2f40048080072702e05480462b4148006caa2dd0002a0800067042c0c802c08007bb00500c819ecd86e8032401a00001920d84fc00e2080f56b0009d880201498e8004e09be62d000014801c080392500471c8006081f6570000d8801a08140c00340800175080049d026f7d005cce5ba4009a08000ad01e7b081860809b7700186c800e47fcd80028dbdcc800a808004a302b54880501093e800220800d8b00626480540801f9700a1948060080060706bd2480b0080d9910009ec8198,
  0x8030a900166480240800d8d01eadc810608001df013668835c080c8810002b08076020f1c00d4045644001c08000130e21948012046f2000180804a7d004d70801406b518005808057af001e78817c0803623003ca081c208092a1010fcc806408002d7052ecc807a085a28d00016080129fc3ec001c0840fc0018080269b00d95c80b65b949800a05acca8001e0806f1f0015b48008080413b00889c808a08009250110f88124064080005c08496bd00029880640805bf3000300808a25c89c00d40801ecb0048c484904f5e1c00600d2b34002402ec8c00260808ac1001f1080340ece6800240801b3b0448e0804e04afdc001a681c70005808006f702f6a0803e08119ed0001e4812c08011631fc04c802e080959b004fb080da2f8124005a0800b3f0018288066080abf100035c8052080f78700013880500731a8008a0869bdd0000dc803005ce0c00100804417001d048042,
  0x8011c3019504801e2925d00024080c72d002ab8805e080086980a36c80a2080156b00e2688036082082500026480244d493c00200803217000b6c80fcb17ebc00183408bc023a0630e801e09f272800c40804f00012080722f00c45c807a0801ca514e59880fa0806179015fb48134024074001e080aa950008e0806a0800557002eec80021114a800040802f1107ae80807e08002b31a601c8116081eafd0001e88054019d90000a080161929dd8c802a0800aa9001998801823a5e80020062c78005e033024003008c744b0000248012080c49100016880a8080b0530002b8800e080020b08004a900a275004e080036d006b3080fc08122d10002d8801c08025cd03d860813a0801aff000b248202080dbb90027a8800208020b10b65e480cc16bca400720807991000f88808213b06c002a0816c370000f0800c1cdc28002405ed10005a0801f9d002934802c0802c87095734803008000b310cc648054,
  0x8001a50134d0800e08197270000bc803a0800595063d8081224cc46c01fc08003ad01014c8036047f8802c60801c7304f1cc806601aa80003a0803085027abc8026080080fc6a84080460805f47003da480440809037002c8480060801cc9020f20804008072a30128a0800608023ef00c9b480304e5b8c00d4080004f080005302ed55002e01fb300078bee24000d2858d74003c080e45300704480080663ac0066a1925800520983e7d000024809e08002e70e8c88822620c2a400a2080548f000c788006080aa71000aa480060800de70888c0804a5d835c001602f580000201a2540006111fb00060b5de300046b360f4006e08084a900b4088072267e0c00240800c07038cb4804608086410025508240080336704eb10803c0800b1100c558802c08008bd3eb240804202a6ac00480801a11000a84800a0830c07000138800208224210006ac8018080329f001894802a0be1900012,
  0x801bd903afc4803608048190029d8814208129b50015cc82ba109120009c13b6280166080a3d50007ec800201d158002408052970014f0803408050290002e88060086b7250000a8800e5cd164009c12e45c003c03bef400545bf1a4002e05eae8005035471801423b2e3c000e08362650006e8804e84f644008e0a30e0006008001910800223012de1000c7b6be800780801145008e38826c0800df30db080803a08137b9003f84803e0800313013cd080e2083669d0003548192a6b828004eba95f4007407c8ec0018080043f024604804208004553184f0804008001a308d030811008009c700edd0806639ab440082123600007e081b4ff0006e4807e08034550005e8801255e6840078046b6c0002080014b65f230804608009a900525c802631b9c8003001998800a2080207700118482b8080373f006e6c80420800ce5611a8080940805a010024d88024,
  0x3f63e4000816f81c0034080189d0026ac8002175438002e081b1490020ac802c4509ec011e08020e7012ca8804807d3e8000c08012c100d05080140801327010df880281f0fc800ba093cb401b02442e40192080becf0013e080840808c39001c6880080830eab0002c88012043fe400be08005abc014588120080003504ad48839e08032c9001b1480060801c19009a60803602479c005808f7e4005635885800160801025012e1c802a0fbaa80026272b1c002808ce81900003c808603e090007e0800935034274828c0801b91015dbc800801ff540052080023b0615d8800208005510e254c8256a64b0800063c080400960d314000745ad6b802041bad5000280800f9523d480803201d68c00040815401002f04801808064a301c7ac80d830ad1c00060803d1f010f68813e0720b400660807f430063608008080173322ab308006,
  0x403f402140800e3b00186c80066299400012080003b04131c804208030df00493880f608041770038f4835402a234007a08075fb0037308004028638008c080d96d000d1080180805bb1001ac080060802ccf003cbc80b8181e6c001a0807c93003b30804808017e1011a8080b208012b5043fd48218116e54003c08006d3003c4c802e261b28002a48195c0038081c7450004b4800c0199c4000c08009c7282b74804208001a502276080700800445007440803208000c7018074800a08001cd080026501204900120801b2f0d56cc80721c29c000b00817551000220863c01d668002e88db8c001e0802203068f108008080666100d4c0802e0fa764009008063ef001f14802c08005770236fc80240940aa700001c8088c802d400ceb9228800a802ebc8003408030a901c5c0801e08000f101abbc800c084325300033c8012081ed97001248801808d1689000018800e51545c0004098a54900000c80a8,
  0x3e77c00ba080914500f9c8809a080048106af14800208002e301889080040835bf70003a8807808070330005888114080035f1236908092441b14001c1d0b5c000e02a4e8001e0211b4003a08018c7000d98802608283090000ec80ca1faa1800a40801e2b0a4aa0802e01e564004e05d2b800b605eb1400120803c5b000d888040080801d00490880429c77c4003c0804aed000aa4802a02dac80020272de8031e166714017a06bb180130090977500001880aa09ab3401f20256c0007c0801ad700196880062210dc0026d33bb000a00801e7114d870805a01eaa4003868660c001c1229f4001a04f460000408f5a89000018804eafa49c004402b4cc005a08000970ceec080100800cb3008e2080060800d4f208d3480480800265080029501d24500120804f8100bd60803008098b1000180801808017d504c2908020571270004e,
  0x216d1001b6080210d000a3c80760801a3512286880140809287000ad0807c0800083075978802a0affa4009009f0cc00d8080534702ffc48050245fec006a08096fd00762080480831679000090802008001670719b0804e5103940030350b9c0022080402b0003908030088230000c0810e8b0031c8803608006bb1693448050837bb400f008088f30096ac81f006ad7c028a0801763004ec8800408005ab0235b080ec155b1802e0125b38000c421740002a080580f00105c8006080595d0005a080120800097036b1c800e08554bd0000e0806609dacc00b807d27400600bf9c4001a08018d9006590800c08006d3027f68801205b9dc0034860e44001408019a900fac4800a080079f0034b0802683b33c0072080127d1a63e08060082d1750000a0803a0804dfb03426c800e03f77000700803c35004d7080c808008510036a0805e5c5dac032c1bb23c0228,
  0x230258003a18cc2402183bf65c03de6aa308015c4afa50001602000400080709dc002e219df800361ed3bc001208046090171d8807804abc8000c08000c1058320800208038530045d4804e1936c001e60806df7009c3480602beeb40136080023b01f6c8802c0800a750069b0802acc761c0064057a4400185fccdc00368524f800180806ebf004b4880480b80c8018023f41800c0a3b76802e899985800ba08002ab38ab9480c8461e3c00040801421050fc4800e081011100188080540800905004168800a08010f354339c803208004451fd9e080421b454c00d2779e28003c572540001e08047a5000be480060f2db8008a0bf09c004e083ee790004888036612124009c0480bc00460450d80018331cf80036080191501e1bc80f208011151586c8816208044bf00133c81f2,
  0x1fb6e00028080edc5003630803c08529a300004880380805ca701a258808a0fb864003430221401620c79380042080076d00a854803c7d7f24002c080d7ad00733480d80801b59000e2c80b4081734017a8510a80016139ddc005a0800139080067f0199c9002c080051704a110808e11ae7c01e8080299b003484836a08002690174f08006081523b000c0c801e08017e1000c18802a080f23b00030c800c96bcc400aa08039a10088e8801c021ed000300802fe700cdb0807a14d034001c080012545e4fc803c080121d03006c800208013c301001880be0801ce10cab8480b608046e5007460805a080052f005254808a071bd8003408002f50129f080500802f8100e7d080309a6af000360b2f1c01da44387000840822dc3000398803a08018d9004fa4800e0800b1109d3b8801638ae04007e08002bd0806108048bce200000c01bd98001206aaac016e080014b00c6788020,
  0x8809a700009c804a1a2790003408310c3000078805a024a2c000e639c3801900805cf9007458808c08011a70081e0800a09d2e400121c4ad8001a080120d0d463c80101fd28c008a0f8400016820000072b9d70808a080083300873c8198080013d00df7482480805dad0005bc82260800287024ab08030048d500104019e8800344bf24000380800599410b30802a092e0ef000014800a080082727b02880442c04e0002208003fd0f7fa480260800af1006770800a08002e7080033d005335006e0807c31000460803c882ea800360709340042080107904328880720804ed1009c4c8010080010104d8148050080a4ad000b54801c23754c008608011ab11ced0820a1b484401ae3d6c20003602ef5c001408016eb04f064808808003f50118ec80300812641000ffc82ae08044ad000f4080480801391121b50808202583c00ea4a6a480074080055d055870808e0fef64001a,
  0x80281b0b5e54800c08016c31cffd48044080141b006a64802815bd9c000208002231b4f18800408c6461000030801e3f5574000e06413801060802ac500120c80180852cb700006c806803827c018c08000c108007b50143cd0058080975d0003e4800807ce5c005408003b30bcec4805a0807d33000b48854484dad0009808002ef0301a0809446c3f8007410651000100800f17004c50803608038d700267c80324143e0002a8432e4000c220f84000a082093f0001208044080701f0070588030080cbb3002d88806053b108000a058ca4000608004ff017868801209b28c0066b0efc8011a047b14001416ba64002a084446b00029880be1fbd7400ccc95664037a033b5001b433412801dc08000e5041230803608a7bab00001c800609397c500002880222b7d54000e17c698002e08ffcc7000024801a03fa48000408000bf08004190161a1001e,
  0x7e56f4008a6fcd2000620532b4001c0800377004aac803e0803a2700732880ee03d314002408085f900be5c8032087eccd000020802e0f38040012080008b026e20801ea690a400020800c89022e20800c08002ef007018800c0836cad00007080e20d8e64002ab0deb800f2130084026805ed1c003e1a53480322082272d0000e48162080ee000b050c60000060858c1f0000dc80125358b00048088040002204b054000e4f69a0003417f4a8002037b2f800460242c4003818f3c40078080a9c1001154802e08029470025b0801208000e9080035b02082d003e080090502c4d0808a08025bd00073480820800d3f029238801a39868c00480800da3056fcc801c08008270213e481ee08007e1002de080fa0805740132ae082805ac0a76700050539210003c0800f4d008ea88018080017f12b888801208f72c004c,
  0x800a13141d0c807008005d500954c806205c8b800520802c0906f5f4804e03d4880018080684b000ee8802008006a100347880223eadd4009808001912f3b7c803a0800bc301e480802ccd8f2800ee080026501f11c85520802c6901a3b88032256dfc00a60875b8017c080698300170080b80800b9b005a90806603eff4001408083e9000344801208011ef004e88801e0b8c3e3000004802408006fb02b904802408116a100273480b4231934001e0800829010e8880280725e80024031830001208006df3bd144805408002330db744803e08024fb001f7880227c9a4c0048080098916c1dc805a08000650dd9a08050080042d1aae008048080018d00b5f08150080004f031cd0802a0868e4b00015480947c30a404700a7254015a030fc0004a0834c4010208008bf002cc8802808776ed00004880140801eef002630804cc1b4c8003613475400600cdcd4003c08006cdd5aefc8060,
  0x44aa8c0072179ad8001a0862f9f000094800401ae2c05423cfa580010083ceef000078807864c96800aa080268300215c805e32086800309d2978001e1900ec003208011c3047cd88010080075100b3288048026ef80012c00a5c002a04f650004441a1580018025958005a3f3c4c000a801030002a081843100032480620805d310083f88024080006d1ae010804c081fd4b0000d88032028dec0010084d140014ce767400960800469133120800c82b9b800101bd638002c23c27000707dc3700074080251300561885f4080016708001af0a9361002408079c9001568805408001cf1669108024092b2f3000028812c35a110003c08018b30010b8803a0800b6f38604c805608019b101e0e880120801aff0285ec804c08d024002c6ad68400340d9524007e203280000c091c3a7000018803e0370c40018,
  0x83b923000100831808f18a300005081020802359124124801608026f5001c2080b422c6f80018d3db080072080016f0ad45480602be57c001208002a5080033d01b24100ce083cc1d0002cc805406e11c000c949ec400040868d4003c21810c009c0804297019d048032023b2800109a774800441029e0017839e49001d409ee68002a33eebc0092080008908000970aba9100761b38dc00983a037c00040800abd033c6c800808093dd0016c4803a08021590fe80880b603a4a400a0080009d080014b581d0d03e6033a900096dac6a40094078ef400aa0cdd180018082b939000608800608052ab00c5d48070080783d00281480180f8c7c002c080155f000f2c800a080223105b6b0802c080095f016df880700800d8b01b708803c08009d9444ea080b0024680017e08079690097d4800c0811c170008dc802c080dc39000f74800a080017f08003a1015f01002a080040f007ecc8108,
  0x80073723c578801c0991b0001803e520000879c450002a08006fb0089b4808803dc5c00086a4084009c1e14ec000a080017508001910c0ed10090080a355000330803208170ef000134805201ebb8000e0a29dc001e019c9000760800bc300714c803e01a138003608008c3044c44811823a80401f8080429d00183c8624ab0bf4002601ad98003a08596c500012c8014139b4c003a0503880050085f981000058802403e1d00004075d68002a082daa3000b7c8062080502900f1f0800c08053f50011f8800c08010c904c6c0800a2b89cc00203b41ac000408000e908001610239f5000e4de498001e080830b00456480424f799800ac8793300012080230310acdc802a63ba7800861b28dc0012080199300108880cad6c8b4009e6a9fd801841dd3f000e63ce86c009a1bed9000aa03007400ae,
  0x84e0cc0016080055700c570802a08000d31721c4807805f79c002608004a9a78d00808208001c90335dc802a080035b14461880260c3b0c00880818e830011ac80200e144c00340800269007a348012080002908001df123181410e02117403243deb94009014807404c405b424000a032b20004aafc31c001c081f97b00030c801e08007c90307c880260802047001d4480600800dfd0230fc801008024c5002b5c800c2e388400801abd14006c2307d40006080f4c30004f0805e080edbb0008dc805a6786c000202ac88000701079a000500802c57020500801635322c003608aae2b000018801a08003f100a90480e20802c2f07305080b60802329006de4814a5d071003fa0827cf5000e4c80d4080037100a1e48010080ba290003548090080490300243c809c0802f4b0008048098080002f0aee0c8292080006d080023b0f06a9005c02a490001c080071f002fb8801a64e98c004e,
  0x80b3a5005e9c80840800d550149e480122196e8008408097d300aa8080280aef90002a249504002c38668c000408004630077ac80120806a750015188066080b75500b1848050082c06b0003448016080051b013140843401c6d800160800a9901008c80560803d7b036580813602b6a4005a0800be10145e084020a0003b00000c8096080076d8cbc508030076e90001a080156728f75c800a08016d90023e8801808004bd005ef880320808fe100a6c48024274b2c00240286b400060803c85013ad8800c080040f08006fb003a41000c0800a4900b788800408005a711b32080140800a63001d78801007a2c804882545e801e61fd5c4022808003e508005db005b9d003008135a900049c8022080135d000b88806802ad480054080c9530001708024080026908004070060c90070a15068008408004930623a080320800209059584803a080539f0320288012081e4db0001d4806604e9a800080268a80034080001f08000e5342f610032,
  0x11cb400006070ffc0006053818001e08002570800335009435000a08089c3000e88803c08000c101b120802c080260505fe2880048b98000014086d31b0001488144451510002808008bf90bd0081860803a5102ee9c87740bb8b4006c7322ac00060804505002c28801a0541dc00360dc4980030061658001cbdde900008080c02f007ba08070080364d01e00080200803c6b022540800c080011b080013d10a969002808013bb12fb2880380800b11013948800c7b61900034105d68001408003fd0598c08030080d4930009e0803008546d3000280800a419934003ed2fef0019c21b5980504080151105bf5080ec8c85680078740d58000a0805aa1027ad480120943023000030801a0926cc002a9a8ff8003006daf8002a933fdc003c080363700c224806c08002ab02dd64805e07c1580012901104001438c32c001e08004c73e6f208096,
  0x8000e9339f1c8018080410b00102480180808d5f00230c800c080010711426c815a08e22b500007880123163a4002c080833500023c807e08b903b0000408052080023303ea6c803c08001bb0f6d748086219608005801bd080026028dfc005830d86c001853913c00b04f541c002e0369000056081d3c3000c1c8058080029507effc801e0800f5b0ead688054080030503ce408062197d640018d1b31c000408001a3c82524805c0a56f400160460200006080188f028464807208000e536e4f08044080356503c938801c0800481358d708036080a7e30051e4802a0800b5707ea508074080026500b24882261ae1f401b04ef2ac05d8080077900a624801e08002414295b0801608000ad08001df05b55500262363a8000a08002a5099a74802480b674001e020460000608022e1010dc480e08c674c003a08004690282608020080ce47000920806cd09ec80016080c641006954800e,
  0x80050b066ba482820806557002038810808023f30009e8802e080445905052c80125492e80024895d400092080753b000f94802408221630000dc807608057ef02aa68802008007cd5e3cd8801c080009748f39080060801147001a6480600800b2d0013ec800e743078012c08032590113b0806c08389930000b8801204432c000a08013871397a080666f473400120800259010d10801e080613900740480c008007f7001d9485460819457000198816e01e2c4006608001330201c0801e088501900003c8002080208915188080300804253004ba0803c0801d3f0018388030082904d000218800a8e01040014083841f00004c8088080030500660c8006080003d067a708018055ec000c8080694f000290813005d0f000de085b8f50001a4807208007c90058b0804a0359ec0040080df3d003384801a0ee8c800060851e4500010c8030080405d01abb480c088957400b29dea38006c082ee670003c080f20802e250020cc84bc,
  0x87b57000d00806ebd009f90802a8790fc000608000df02c3d080502a9d100058060b4000020803901060b6c803418a0bc00c808257bd00056c810e08033cb05a1d8826e0802bf90087cc8104070354002203810000b60800125020d148004080007f037d1c80360805dd30003608002080076d001edc801604b630000c08002e301300880360891e40020080092304197480361ca74004146e23b8006a0801d2300d2fc802c08000d30438a48036080004f08000ad1e9201001c080050b2a9e28801221768c002c0518cc008a12bf38001c080001f080026b273001001e0800b030129fc803608a4e8700004880920825cf900029c81062767f8003615a92c01da08019b1002cb881dc08024dd00c290801008003e5200a30800c0837469000048803c4ab7a00032590af40010072c2400660800ab52f049080124db35c0032776188002a38aacc004868320401a4,
  0x801391019d2c8028a2af8c002003b18c004805bf84004e08010730080488012080285d0b0fd48054120f2c00061bb7800028135c30009c1765f8001a082171b00053c80300452e4003c0800d2b01532c834856d9a4045c08000e5080011b24370d001c080068510ffd4804208004eb005ec8800e2f8aa4002a08117ef0002488082080125300345c80120800cf107c9b0801a10f7b4004608003b95efef08006095004002608060bb012328804608234b30008dc800c08450e300011480b00800c25002fe4805e5abad8004236027c0078080003d045eac807a08001b12c65108016080015d2779bc8006081452b0007f880360803c85002ba4801a08b7479000028801608012b5004a1c80c0080095f203a6c803c060bdc003c0800a3185869c800808004fd103ab480340800599063cfc80a8cfe04c0014c38dbc007061976400bc0895a8f00002c823808064f90033cc803e130ac801ec,
  0x64d640050d0608400a808400750001cc80d608001a320c43080c82e78c001a208037a9078234832a254688015c034710004401a188008454f920006605d6bc009406500400aa1bec9800361f2a9400220804cfd0014b880680800577111208804609c8fa700000c806203eeb800040800b2d00f9c0805005fce00072081b253001c1c8034080036d093e7c80780a2f6c00148c62340066086d12f000070801c080599f02a0a8804a03d334009434b564003c8be86400de08561590000a8850a612e0401da0800a3d07ab80803c080b6e30003a8802a602b74000808025970085e48082435420004a0447bc003404934400f6080aa5d0007f8805c08016b5000b00800608564b300003480340801d87000924806e2133b0000a08000ef08002f501f465000201f3e8000c0e5780001c08000e375d728800608000530de18c8014,
  0x148e04004e080067f065df882c408000650aa5a0809005444003a80947f00166c4f0ec011c94e4dc00060bb0600024271cd80046020f4c001a02ce48003a080025900c5dc801e10b6780018080004f03628880a2080ec6f00080480e408005ad00968480a202503800b0080002f04d918c07c080033b0240f0804e74bd1c001a54e30000361a0b64000c0a3d7400360a47199000010807001e0f000080801fff1618a080103c1b00000eb7ea4c002252ffe0000808003f50178908142081439500249c835a080394d000f78812c066300020608020110295ac809630f788000608014e700142480220804f250118f881680800685008d788066080035f0279fc800e08000ad0482c0804c0801a7d0018d880022aaf4c00060e2508001e235b14000444d8ac0050080b91d000f44801606214800380794780016,
  0x84f343000168805408009ad0063f0803865b4e0000c0800eed018ba8807e05e4a4006608006550026c080280800a2101bd5081980219c0000c1047a8001e0815001001af4800e056f3000280800aa906dc8080320803f5f00130480760f9f90001a0803a2700560c802adbdcd8001c05d7b000b65ed4f4004e791a8800640800a6100b2e0800e0806371000b7480065a6098001804ebc800a00b4f48026c08202c70000d084600800c0b0293d0821e081102d00250c80ba1c4bc0002a0866ca900011c800a08004d5080051b004ed9000866f4180028080025f00a1b8805c08001917ce7c0800a0990e400740785ec000c1604cc001601b000000c02b6c8001408d3fe700004080be1c722c00a415acf4000a080081565bae8807e26607c002640f82000d0080038f03a200803008013d90035a080480303900072165b1c0014,
  0x473334000608064a3000438802c080023b00e1b080fa0e225404e8cb0084003a08000b308001cd072259005a0806c5500b7b48006080417b004d28805a2feac400140801d690019fc80420805d670011a880220878ca900009c803665f53800140800b1b00ac00802830843000180808243002880802608012fd0af064800a08154d30001e080200800595002860802a01a71c004c19debc0012080040f328a10803c0800ae5003588804adb010c006ab76f9001040447e80024080010d080011b012261011271624400380805bb100197c8012082159900107880160809c2f00591c80540800655002cdc80140802f290027a48046024120002a080016f00db24806e0801da50351108016291114003e8430880096080a4400040c70d40050081daa300022c802a08fa20001c0801ecb0073988072038d3c022e13a17805b8080037701a8c88008019be8003c493f30001c,
  0x80025777e710806e04f514001e50c108000a0ad43c0014080352d08626c80be0800095058e00809c080004306c1388026083a2e3000454800608011470022f080b808007d3009f00802a0800b570fb4b4800208055970068a880280385f80038bf5a78003408000136583808080072580001604d4540002080065b073b50802e04e36c002a08003776833a0805c0801607072f58801c01a8b0012c9b4fd801d00814473000998822c0a686001a408090af00106883d408038350108b0803c080230b0ce158806c08000f103da20801008016c3027000801e08024fb0009b4803693fd3800020802921002c24800c0800191080058f01b3750016088196d00009080740800cb3018f3880840897a00016080005902f30480140800dab0017e4801c17e374003c080023b01f3a4801e1510e0000808000e902aad0806c0801f49000e488168080011b02b6b88234080239501e1c080103079200002080077387e63c8004,
  0x8eba3c002e080b213000510800e0933c400245d5d1c000a01a808001401cc90003cb9024800421e87a4002209c15000fc08018a7001e7880186d603800420803a1300047480da0c3170010808007510237208198080a0b70019f081a22c5d4c005c1fd68c0016b06628000c0821ca7001050804e01e57c01d40802581004a4c830608003df012f6080242c2158000e08016b502b27c8036037f10009c30dfd80006584a1c002a158788002e08004070313ec805604f87000944d0628004e08000131ae8fc803005790c016208090170005b8804208179bf00009c805a080397903c3308032080208900ae44803608004a301118080300885cc70000a0802a0882f3900005c80242c9e7c004621ce580032080fadf00145480ae08063c1002548803016c0d800ac08030df01ed808606080217303453c809608a858003c,
  0x3ec1c001a020f0800040e214000124439ac009208016f70c4e8880820275ac000e01b93800300802be7009088828802367803f6080094f00250c831214c0780108100002906a9d8800a808134000c080052f45149480300806bdb004a04801e0800a319be0808024022908005c0800623002f80803008e1e00010080006b08004eb05e801401208010210067a4805608194c300025080520464c4001808005f32a6bf48026080a5d3001eb0801c3e839800260fb35c00a6047ac0008a080368f00302480260800281a816a0808e08000c708002d704e7bd002608023a7003e0880dc08002ab00a14081220810fd90005148034050b4400ec5e2134015601b49002706a48d002e808009ad011ea0801008004fd2cc4c08054074ef8000e199624000603da500004080095f03aed8811a7971fc003c080b0b1003cfc801208028c1001668806c08002c51a9dc0807a,
  0x800977157d08818646267c004809a6b400ae0803fdd0012e08046080061101f86c801e0802753002028800e957f1400220d8d680042088f54f00002480741d042c0012082c7a10001d8807608002dd007c7480180813f070001ec8030064224005a06c948004202fc1c003822061c007605d58800320800b89005a2c800a08a360006e062a2c0010080008b126bf4800c16f65c006614e20000304624e000200883cfb0000e0800a080076100b3dc804e0807d3300c5d0801e61031400320800f6b016d50808208013691d0fc4853403da34047a1c1bb0000605c934000e816a1800180a1f38004c08001672b11c0806805ab50002a080289f052a0c802861bc54001e08000e303963080320fb8540024080040f032dd4806c1002c4000408003d1253374800808011a12cd544800439162c001e5f1ff0005a,
  0x800acf01827c832c08046b100f21480a20800287262d5080a80800035080010705ef010028083488b000090801ea1406c0006081466b0030a8803c0800a93051570803c08010af0057488048083046d00052880500bd718003c0afff0001e08453a10004c4809accb8e00026084d509000284803a3067e000440802ecd011de88042114b8400460800427048f1880060802cdb0122dc800e08084e300086080725b1c6c004c0838b1900026481f80802cb700435c821c02fb74024e0ad6e000a0080881b004aa08240080d3b100516080260328e40012080009708001c106e0f100040843993000048806e7c30dc00420800175080048b00c509000c03bb30004609003c0006035bf80126081ac69001bfc801a0800611580a7880360609440028023c64004280f478003e0803afd001054800403738c00aa09110e9000040801c080079d51cb58803248971c00f042a3fc033c08062fb00bdec835a,
  0x8006fd006f908098080006505b58081b00905889000020817a0801afb000f4480c602756000780514f000d608032630061a4804ed75ea800240821005000ae08174448e7803240800a3d034230802c5863b8003c080649300a2e08024082d385000088803c0800b03001ee0800408170150001088006113f04002c082a10900040c807202dd30003a080046900b43c800c655524001e080177b00bcb880080368f8008e080063d002ba482fa0800b11001a888218146a6800a20804be900ca2480421b0ef000ac0800bcb234498800e0c6e06b00000480540833a400420801241003a308004080036dbbc428803e89a97c0034084cc21000174802408bca29000054800e080042704b940801c08004cf1f501880fe080283100245c801c0800419017c94803216e2f00046080011b076e84803e0805b1f00771881ae08001f30726fc800e021ad000100bb470000e080098f05eabc830c0f09dc01d8,
  0x8d5ba500001880020b1aac0006048238009404e120000c096e8800501f77c800be080003b080024b1383b500fe080151f012b30804e510c44004c59e38c000c08175510001a48014080b2c300742c804e080015da26b20800a0805827000354805a5261b80078087c7d5000048800208027530497b4809a212a30007208004452825dc8054080089b188a9c806608cc5d100001880180803b8900d1588002080026500db7480120b4d4000a0085cc17000180800608068110019748080d2b76400f60d911802bc080091d004d70835c417e7800160c2ed40012493a880006139134000608043a904ba50801808005cf00bc40806ed6196c004e08016ed002b7880be6d862400e408004b10303cc80f8025424000602247800f0c684b8007622a184004808007d35fb95c801a5841e8001c080099b044040801a08278cf000bd48012034598001c,
  0xb01988000a7e483c01620800cbb19c740809608007270187448092229c90000ad07f34004a4762e8000c08050770169d0800408028bd0006788078076e48000c038220003c02e8d8006608006b904d064804e06f54000784170300020a77850003c0ca858000a08068ed00e12480080544fc001663c858001a02e4e40010080050b00516c800682e49800b60800a99006584803a0f44e8002a08001bb080041b0197ad006603c3a8004e028704003e08004cd0645b0800a080377f0450e4804208007451c1da8801213977c0066080108704cd888018058d580068119e4801aa080155f053dc4806a08070c30005a0803608012d1008a3c801826ea7c0006080280d0006488068044b7800c403ca200044775e28003c08008591d08a0827c121778002e0a2205300000c807e0802eeb0130b083e6275c8400d6,
  0x395a0002c0bbfe80016bec89c026a08024fb010c688074507e20001808010211304f0808e15a434004a07f040002e09c9aab00000c80ea51fcf000860805a77016f6480420800b6f016f00807008006f10e7ae080080800ddb002cf08018082089d0000e0800c3b1238002828ace8001808906f100004880b60a643c000462a324008c20d5440010040bb4004488aa1400220800ec30a629082e41fcbe8032a080034702a53c81cc1cff8c002a0197b8001408021970287e0802808016450fbc108056080042509624480540800dd366ab44804203009801022366840078080042d009004802e08002598aa488804a93ffec0016733db8000e1a551c003a0d7ce8000208007bb60d69480a6080b5d5000258801208065e30013a4803c080109300a98c80663b02e00062319f24006032bc9401c20806b2700b3988540,
  0x38b68001ec0800025108b58802c0293500010031a70004202b1c400a208012731f5fa8801208025f7055bcc802008092ad0004b48012079720005e0800af3beed2c802c85a79400480802ae30231f48078080015100eca480d60844b5700012082a805fd10002e0800d8b0659dc804a085c7c70001a080a8080047f003350806c5fc008004808008dd032b78803c08e8f5b000010806a08001373cf93c80026ba8c8000c08019a90605c0804c080147103faf8812e0800175012d5481d40804c79001954800c110f44000c31ec44001c080044f55152c8018080090500a19480720800d69374028804aaca3bc007803181400d00b0d240104060914000a032a78002a1f88dc001208051d302085080180800101017f408030080011b028b6080e408000a702a55883c20d60f4002411a8cc006008021a1046b74809a0ebb48000223b504001c7fc914001e,
  0x8002d7144254808a0801d53016b6880780fbb8800d608122470038ac81f40802911004e1c812c05b5440016092ae9b000030801210119c007408001cf007afc802208000df013200802408004a300b17880608128c8003608005a753724c80360253e000123bf93400360800b6513983080083d7780001c080006b02d25880120940bc00969b3b0800020696f404920801b7f0550f080040800e87004968801408045ef000da0803c0895bed0000588004080035500a86080c0039120000c456eb8000cbc94f00054866cb8000c08002a5bf1b70800e0415840096986d98003a2bc59c018803242c004c080115901541482e48244ac000a08003d700a05080082e0fa000229e0094005a08003a9212928800c080018502475080a401b8180028051c78001e080215f0b00dc801a0938480004080085d0078c0811005cda00250,
  0x87777100006c804a08023f9000748802a04f45c0004902ebc006c08001af03006c806008006d90141e480b45e595400065c13f000d208006df00e09480301483bc0030080081501287c806c0803e230020dc80200800047080018d0a67fd003a0c89400018080028d0c8e50807a02aa24003a080078b00208880aa080353b002c84803008006f1004c548090080029536499c8046a68eb8002c0817a0b000130800602129c007e304be80064321ea0006c080259f0496c88042082765300009c803208000890a076082bc08003470193c880360842fad0000cc801808e584003c0801609002bbc8060084c39900017480d202103000324e7e5c018c0801a110018d4801c085549900024c8228082f363000144811423fab400026311c001d80800611a08a50801284287400140214b4001008200f9000b4c800e0802b8d001f8880060802eeb000b74801e020fc00006226bec0024,
  0x32fca0002c08026ad002a2880160800af10869ac808418618c0014080010d029e9c80d20cca1800a0090a5ff0000488002080c3950001e480100800ce505049c802a1c7d90001e0800d3d0048b480b6080013902de08803a0b0664007e03538800181a5458000619fd1c006e24d720002a01de34001c0801fe100941480182389ec03980808c8f00028c801c080098510fb6c80c6080069d044190812e0813c39000ab4846e09f3b85000008801c113ac000320b2d5c001c037794002a3e2770000c080469d00ce5880080849ab90000e8803406a740001a08008bf0020448066080008b0329c0801c01e618001408009d94b4f60801e0774ac0028133c74002a0800a8101e180803008012df01d6a0802008012230dd620805808000bf058e3080120d9284000c240f5400680803209000dc48078047d140198080030100a624841a1916f00052,
  0x733164004208003a9053cb8801e080107b003a44803c4f290c000808dc49f00001c8070435dec003c0dfc74001a08145f90009888016080061f30264c800802f7ec002208000a7080098f01765900080c89f801060801867152eec801207bfa80038080c0b50021b88024396770003a0515ac00620697a80076080101f005b74800e08000c5027cb080761a56bc001e080097102ef6881382a20e800960800b65003c0c800c080040908005a700ba85006008001c157f2c480501a278c02647a99d402261f2cc000389aa03000fa080021d080035b0162cd005a019db801e205aa64012608005030667a88004081d12b00057080060801fa50080dc800e043a3800249e15e0000408007e10b64a880200800f4f05c5a880340800a5730fd5080a804d76000305394c000ea08066890007a480060ae5a000f0022e00007409acd8021c08396000a0,
  0xc67f4c01780801f1b099e1c8048080771b01a6f4800ca0b4d4001ab9c2600012297374001e0808e25006d40802a08003371a7e6c800c031b7c0006080422300441880180c11f8003416131000600801b8305f190c0f80800283005d8080d609b31c020a080817f0063c0811c0878c1d00008882e60800397006f548002bc71a80066b7fb540006027e2000900804b49000ac0803608023e30fbdd4801809d271700001c803a080060d1fa310803208004fd07583c8208073b54002c02925400580f858c00061000061547a5880140802683008b008010060960003018ac80009c0244380090218b680182146e5400180f5894006a080002908004810d0861004808013f9000c3080182204a0001a338d1c001278c428007008027c105728880f80857b6f000248825e08216b300055c8216023b700282264bd4005208007cd01fd588006,
  0x8007d315d860802408001eb0800907007789005a0801b910015cc80120800c61017100809009b9a0003008007eb00258080540915a6f0000188036080b821000a7481fa7131880030080262700eed8801603207c0006080368f03dc20800808061f1013ff080160801367000f3c800c0407c400142bcbd400100860cf500006c80060800d550d9b78804e0a653c003223f6d800b208008834c7dcc807808002811526c4801e1d38c8002c4563d0005e084b5b700042c802c0800ad900193480120ff028000c0800d03001c0080280801d2308c8b0819a08002770b725c80e808003dfa26dec807e080078b0a311081020813b401f820a74400262fe270000c08036f700053880585dbbc8000c01ef90006e08247f90002cc801c1c0584003208645130001b880180800409019ef8803c06be3000783d448000127dcbdc001c080311900198c81b61d4d0802a0080d957000ca88086,
  0x4830400302422dc003c0800dc922ebec801248a7480024ab07f00114085356d00011880460800e35046a6480b605f9f0000c080097141256880040800337007a70807a08044bd0091b4801c0a4d08700000c80c208011a700554080a808016cf047ef080fc03495804720e040c0030193b3c009602eea80060a1c74800060803bc30003fc804a080a0db0025e88064080015b91e360806008002235f65e08176080094f058724805e51faf8000208043a500b644803a080526d003a8081582cd6b000c042c0b00006080726700256c800c16da5c0012080032902d118800c0807277000290803a49b63c0054072654003616d8c8001a0267ac007c08c6e270000848078080023300ca8c805408032a700b9c48098083b24008805dd2c0012080353b0006c08024165c4800c8080538f000728824006d17801bc08029d703d2b08004269ec80024,
  0x470f4c004a11d9080004905cd000062e5b0400020804937001900802a01d294003a0800de506baa8801e0606e4003c08005bf266d6c80360a1b3800181d45b801b0080016706b148800c08017f5000f30803801ed0000160804bbf0185c4803e882058002a0429bc00421173800028080035f08003770197d1008c08021a10043a880c608034130057dc828c0804ecd00d3a480023d747003a00600900084080615b000318809c0c37b0000e080010f01e5848048028bec00123dd2a0006c335f18005856cec8001408040b10025f0806001f690005e081001b0056348084053dcc000c0807c1b012f9c8002037810001283f534003a0801885003228806806f8f8001208ed0f700001c802802e47c00440452cc000402706c006208000a74ac660800c0801021009b0880600800829001e288016040dac0014,
  0x80fd99002e1880341229d000241af2680174234600000e40ba34004c080032b0330cc800802497c002a08005a706f158807208bd2930000a4809a08043ed00add0801aa8605c002e080160f000b40801407fb98006c08000e91801c080060eb78c00120800a675737f0803c0801aff0012b8804e0800425169ff4825c71ce14000e3e25f80010080150500178880060811ed9003c3c804a2f0d08000a08028df009f6c813e0b37480164087576d0000d083f425bb8800d49647800046080dfa300243c810a080ae59001ba080180850e4b00007080060dadd40004046df4002a07fe78000608003b303348c801e08000c7025800804808006c523abd0803e02149c003cc9f8b401680801ead00719c80f008001f30229c48006151e4000940802c390069a8802a08003d10263f4807a0813f9900143081360800617013d7c82248e7114032404d9b40154,
  0xa81f404920310e8000c080025f1ed340803a73a40c00540800f250e3a0c8014089486500003480707f7acc00361f0230003e080e4710009c480280803a1f003624808c08001bb0a297c803c081ac1500134c801634c698004e080754d0006cc805405c31c00361a5fc8000609edd0300000c802c582c3400463f47b800240800161051fc080080800a3d0026f0808296f18c001a021d7800040800685365f7080c00800029080011b07f831013e87183c05340800c611a723480800802923001954800c080fcc00300ac12c000a0800a6106fc00801208002b303404480120694080092080153d1ddc2c804e08015370061d88030,
]

theorem S0 : RSFrame.seg 52065414000000 52065414997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004014510414014414414555544504515150511514555554514555551115545515510514545555555551115555555554411555515455555555555551555555555155555455555515555555555555555555515555555555551515555415555551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065413991808 0x0 D0 7680 = true := by decide +kernel

theorem F : RSFrame.finOK 52065414000000 52065415000000 52065414997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004014510414014414414555544504515150511514555554514555551115545515510514545555555551115555555554411555515455555555555551555555555155555455555515555555555555555555515555555555551515555415555551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065414 * 1000000 ≤ n → n < 52065415 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065414000000 52065413991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065414 <= b) (hhi : b < 52065415) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065414 52065415 RSData.cov b hb hlo hhi
