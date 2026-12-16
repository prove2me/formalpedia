-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065078
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:28.0728+00:00
-- url     : https://prove2.me/submissions/9d56d089-b95d-4d58-8a2c-cd46379493a8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065078. Every even n in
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
  0x8018f5001f60801c0a7aa8002c36c67000c608024fb05a814802a198a90004608027ef001e6c8012080634f0168c08002082b0c700038c804c0800dd324255c801eb4e8f80066024a8c0020213e5c002e080010d080014b2fd781003667bc84002608040db003ba8801e08002230ada7480460801733042f00803c0ab9a800260800ad9031754843608008f576ac70825e080cca70001d481500281040032080b501000190800c01b84800240e4650005e080a0fd000e1c80020801eef0196f0801c0800c8903e118801202a3b4007808001fd0cb214803c083668f0007bc802c0800773001dbc80121155500016080378d0012cc8050081132700040c801008001cf00891c8044737d44000402112c00780805d4100036c8048080013d080024b032785009e03cfb8007e0800dd50025c480180804b3b003a4c800c079034004e0801183002348800c08262d300008080280f0bd0002c729da81570,
  0x80116f002020806a0800b8d13e0e48266204980008e08021410d91348072413b80006e08032ad00716c801e0803c1700128880640800eb1003ae08032080153d006ddc8064083a54900039c804a021fe0002880d3f000480816843002d00801408007451bd89881b6a1c2cc009a08001af009f788080ab38f8001c08010a5089700801808085a3000990805c08004bd056918817837d0e8023008cd5c500002882380800977069e588024118b3000d808002690166208012080ffc700471c801abbd9c8003602734c000602d350001c19a6e800260bd754002a080580d00c358804608004eb2c34b4802608000a7080030101f5e10016088a59500008481a4089eb73000024802a1714080008665a2800660b47ac005e08009eb38148081400801c45001000804c0961c810000188026080c02f001ec482c40811641003cdc836a03bac000123bf03400b6080795d0013f0805e02082c004a,
  0x758fe800d4081bfd900041081300cfe100396080008b095cac80ba08097b7003870800c06e4d80002080349100d2c4806c735a64003a084c1b9000108807e080065b00f2ac811c0826bb700019480420803b9b0006d080100fa9b000987a6f8000100800013080010d3ff421000e080016718442c8060080243d00b134802a08007b50f9bf0802808000df0ba7208018080012508f1f08006080009704f074806808010910030f4809c080023901133c8054080025f080034702b5ed0328080042700e64c81162ceef800820800b513c17ac80a406581c01bc08220db0001ac805e0a3d88008a022ca40080084a7c0016080013d5af078804408150a30002f08070182310002c086b635000038807c13e300000c1019b8004e0800a670042248060080214f07cdac80420800c11016b48801225e60c0002081b5930000a0801808904f3000070804c0800595004a888084080160901edb0819a0b2964003a08009ef2d56b88224,
  0x49cb2c013830fac402fe08016d3022ae8800e07e92c0058434d240012089a93f000018802008052b102915880840801a05016220818c083387b0001288130080221b000cd8807a080ae61001124800a36f1e0009008001370ac20080480348f00026080a1b7005684808808009ad08fe1480126b03d0001208071cb0014dc8072130938001415a34000280804f850006f0805008025cd018610807803baa004cc0802419000858803208062ff0086cc8010b2f98c000e0810dcb0034888078089168009c08005c9288080824608042cb009614804006b154003008002811c2e3480120800059080008b02b111001e08064db001c5c8012090f687000030807a14e63c00120826243000068800c080785900032080c00eaaa0003a080006502592c8002080035562c558803a06afa4000e065ed800280d24c8002408002d72fd3c08090080d6af001da080cc08023bf129588805a395994001e,
  0x541a400060801655006720803008d9c0001a4e1fb400180800b9900bb3c80fa16d238000208000fb0151e4801c16a28c001a08003f5004d9880cc58fd20008e0808ac100189c8066a12248001e3b3604006e08001cd010de081ae080c641000d7480660801c5500136880a44cb8b0000a42d62c002002b19c0066080060700d4b08034081dcab0001f8800e0806b2d00bf1480c4b92be4002c08001bb06ee6c80100801b230c564c803892b3b400540802735002114800a095760003603435c002c342f2c007e08031c7014120823e087204006e08003fd05f3d8808e080015d080020b03a0ed00060f9f60005c053d2800460337ec00421bbce801740800ae702751081100a44b000168df024000e16430800340801247005be0802608006d90045dc802e0807d1d0001f880140805b6700301080b208011d101f4c4805c23118400d8,
  0x5d1d00084080049d020fa880fc0d6850017a1fb2ec001808029d5002eb4805e0790b0000208004490d7e24804608004cf0cbe8080362f136c00240805873000bf481680b3f4c00268026f0018a082a5b900006c804408d4f8300006480d608405050000a883b408024170ae30080140801e010eb0d8803a7379040050372e54001208010510149208070080001308001190c60c1004e088293700009c80560c9b380018080f107000608800a0b765400841fa00400660800335005ee0802abcfdfc004402c23c002a0809e47002d10801015d830005c2bbba80024be4ff0008419dd68009a037f2c024008005a737cb0c81ce0800f434ea578803e7e019c008a5f058800608ec028002a01b72400120800199080061f018af1009608000c50189a480101b5dfc01ac08036af001ccc80820800c6d04f338800c025950010408011f5007d3880be,
  0x8006f107af00801e0895f7b00002c83b201fb6000620804ac500030480120802aeb000578803408001910165f080322e338400104ea44c00b6080025f1d74a0800c080033da9a1388010080001f081828801a080562f011bf4809422e0cc0038209f8400fc8c14640082080009d0823208080080014b080046900dae10016080042701296c8002039e30008a080510b0311b480300812659001e1c80369e2850009c01abb800e203372c001a0800c3100172080940eba88002a080023b00b70c801203324000020802fc3002774804601ce3000f80827a550001c080640800a8b42dff884bc0801999038b808050186fa00058080147101ebd080020833e71000064800c080dc61000494802a325240012a0a4694000c08088f30019bc8024391d7c00b608296a7000220800c08073570002388036d46bfc0028080217d00207c80020804289000938803a0416c4001e0802f0b004f088014,
  0x800665076254802608004434efbb080540800e750a2ab8801c0b1270004e18a2cc003631d088009c1d691000840800dff001578809e22edf4000a21a368007206fbc4001edbf198002608058a9003c5c806c080016f019b7c8022141690001e080010f016c8c805661eab80034080018d77c82081461569ec009c09bb9c0054080b94700023c800a080c3bf0017a0808422cba8006804ec680132080123738ea14810608125090001088188080edf10001e881a208001cf13dd8480e602c28800b2080135d007a1c801408045e300107c802208004b114c29880320800c2f327bb4802e0800a81001c98807a055204001608023090a3ed880180800e5d3f4ba8806004f0980068040348002e083a55f00008480f6080e73d00078083020802e2d001c348040080033d03f4d4802c080563f0025f48010856224000e0815c8000a080464500042c803c08003d71c2c54806e,
  0x8002a5019208c004158ee000260800551008c8481f203949001f80c4fc0005a04e0440040080153d0175bc828a08002510712e880b40800a7b0035b0801e08804610000f48016704478001e082741500012c804e237a500042081534d00075c807402ffe400160828b430000d880021d9f6c002208002ab0e40f0803e080022d006e3c80180f635c00280800115080029504551d002412af5c005a0800515294d98801e08012533453b480d20f8598003008017e1007b78811c7e670001ec01db48015c098b300174139928002204b984005a350fd0006608002b3025e5480a213278000960460a4007a08003c7096520800608005ab002c74803c080da8d001234801e09bd2000700800905300b40801e080042d01001480080801105002a1c803c0e540c000a08009233af908800c086eaad0000908014080f2ef0019a88034080007116554082a208067910116148220,
  0x8a500100002c803a0839ac70000c080d8ae57300024080142f2dd5d8804a053ec4001608001b10a1dd8801408011470a5be0814208573400a802a9540138080048b0c9684800208009f7001628803624bb4c01e60805395005ea080780a1829100001083a6080045d01d97c806006bc640006080028d080040901abf900020803ee1026b5480600805c09003cd480f6080555101f8b88010080a76b0016f8803c216330000e427abc002208083b90005d080020996c40078564e9c00360807e3500067080c4080017fafcb4880300800df327ddb880ea081ddd3000dec803e08006d9054298814e12d8b400cc0378b400260806703000c088048080033708003cb01fe890028080049301f0c88012062b74001e085915b000078805c08019ab0286a080d20801fa5094f64801c08005776e9ed4812c3ea3b40120255204002c0800c772e26dc80ba2b2b600042026a8c001e080285b0014e080760802807006ef48026,
  0x4a2ac001c2e16ac0018344fc4003808019a924188c813614edd0032a080098502b5fc811a0800191a4875880203f8288000a083ddb900006c8018187e84001408d16ef00004480180816ef5000fa480061c92e0007e258644002408001b10d3784803008023ef000d6480220800fb50013c8809c080076d005400800c5f8818003608002ab6b7534807e080006508001c105b6810050080c697002120808a0cef440018080c179000f34800c2babdc00467bf0a8000834b7e80042080004f08000892ecc7d007e021c08002808000e508001c90276a9008c08004c103410080060950bf9000014800415474c00720d5078017c349f1000ae3843a400760800727015d38813a701c6c01ea0801381000d80827e6fa36c0084080179b0015dc8030065ccc002e08004a9112a408036037d1c0038082eac0004080159100a3a4801e08000e521d32080b005c8c00006,
  0x150f98003a08001b1092784806e8daec802380800dfd79ff3882e404cf30000408003773380b880380800971002b1880960322240010080016f06d284804e08031d502f7308014031b880010100000dd4683880ce04eab40040c36abc0006152b2000080819c1f00011080300800089080024b16e4f10012099c7bd00001c802a10d678008259e9bc00720811bdf001050834801b540009e08001cd02fbdc80b202efe0000c05e848000c080e0170021f0802c080a0b500182880963fae04006408002c54419248158120874020808000430760bc809c0230c4009202a2480030b74dd8003c082386d0008b080120802ec10050b480a8082dbfb00005c800448c384006606fd9800ec08003cb08006c50068b1001e0803a6300422c809a080001d080045526b021002c08000a326dfe881f608006f10763a4803608090070019b080d88d23400086b7d3f400040810a8f0007ec802c,
  0x80355100092480489e8134007e08136430006788042080010fb81a2480440803aeb00055c810621a230026c08000ef08001cd09cdb9003c0801e3d00e1e0804630f66c008005ba7400fa1c06e0002608003df0d98dc802a0803cd1000c4080640dd688000c7f5d200060080144d30d0e08216c59ab400560800b7b1c0f48800c0806c8f0011f080480820d2b0003a08024287738001e08b3fef000014802213edc800063ceb140072238f3800140801273433e4080ea0807eb9004dfc80dc080260f000abc82300831ead000274801608005ad01f6f8807a3e6654009c1842ec000408bd0e90000848044430e7c00308bb9dc000408214cf0002f480aa08048cd000490807008045610010b080800feff0010c03982801b853aea8000c0804327032b108016080003b0ab60c8060088f98700003c8020080614b000a6c8034080072705fcf48032080567501cbc8804e096b6c00d2,
  0xb92c17000004808a4c0e2004300363c0003808031450016d0808a0806f4d0007b4801663a0b000960800095772dc4806c099229500000c80742e2904022e0800751010c7880160800d8d05ff04801208a79710000188024080085f060ab0800e0800b9300154c80069e3b18001e08008c3003914804c053b8c0018808974009064f644002a271ad00164cd2c3800c0080595d00da688304080094d154440806c12c04800020811ed9000854801c080018501a33480140855439000184815608002839fb3c88006c75d9401540805399031074810809812110000248038080cc910007e4801c753f0c00140800dbd058bd480ba08013f9001570806004c09001ea080004f08001e742b815005c0802a1d0418b4802e080048b1ba338801e08b01a700002480903becec0056034be0002aa4d5e400d0096bc4002006886c000c1ac0cc0046031cc80110994ce8006a,
  0x24fcb8017e18aac4006606de000048c952b000ea173b8c023008046a900531480360d95b0001e0800eb700b7bc81320804c9900d270800a083351100006c802008001f70720ec801e682ea0000c080014b0407d8803a0800f5b05f604800e080fb1b000478802e080226300245480300806ceb00048c80387d00bc002208016b52114588108084ae0f0000d88128865b88006a081090d00375c806205e0d0001208061e1003304803c0805a0d019b048046080083f11b728804aad9b24013e041f68017e08049df00428480c84e64e400ee05bf5001fa065ef4004803686c00aea6f9d0002e080472900da348030080f30b0004d4806601fe78001408005b3094ca0829e0804b59000834803e2eb8f800066ad7340040080a0010002c4800c03048c006c09ba24000c4b7734008c020ccc000443be4c002cd350440174,
  0x810b5b00404c85080829759000144816402d4b400100725c4000e1177580054030b800010080051503486080ae080050b00a8cc802a0804d59002a30800806602000d8080029501f030803a02726400620ac558001c08053db0049808002080037102849c800c3791a4006c080fadf0011448004080044300b4cc802c8248c4002e0800dab1058d0813e092c9a300000c80260801c8d17dd88839cb98db0021c070598005816b6a80014080667d016fc080d07c88a000800edbe00144048b08006408062d5000750808401b88800061d3364003608096c100789080184daea00024833ef8000e072674000411c5a400125a5cd0001408044a50023c880180806c9b00051880280801e01061bd880260ca1c95000004804208009a98044d8804c0a72800036a6803c00b6180000508000e3d9e2990142085b4630001148084049d1c022a,
  0xaa46c003608514e7000330801e926424000e01ad68008404a4d000040204d800020800cb32ce8a4805a3c0910001e03954400900b982400640800cf7001b84804e080a22f00e4f0800808023a7001180805808123cb00027080600801d410082b0803c08219970003a8806e08059f3005dc48096020590000a0affbc00680802351000b8c80fc08082c700058c836409285c002c0227b4001e1fca0800580801cb7167628814c0800d810013d082e002cdf0002a08000c50256d480121db9980018a042c80044080296f0639208030bf50c000240800b93002d088058329568005c05bfd0001c0800397005bf88006038d540018084a31100009c800808001cf08d11c801208013bb003128803406db00003cb128080110080092b8d3ef8800c31325001ea08398e300005480185be75c00840801a350c588c807a027af0008a,
  0x8d44d300007880140800e3b00cbc0802214439c00248a1d94000e0804e35000328805408004450583f0802208048a1000d44802408048cd01286480f2225100011a0c27ac0502080107902d0d88074032960003a0801aff0018fc80a4080655f0017b480280800ec311bfbc805c02ce6c00180800821d4810c801008019b103630c80240800fad079464803e0242d8003c5abe3000520264cc0030043adc003c0800dbd00194480480aed8c004a0e4cb0000412ad8800080802149001388802a080291100836c806a0805b79000390803c0899ed10000d8802c08021c10229a0810c0262c8000808005c90385e8807c0801091018b4080440b47580022048aa400320977277000010801c08000c1135d38805c04642000b2087bdc009c08012533ebc7480c8080042701b374819c0803383009aec852a08cb88004e0800f4d001e8c803a1c168800480801327016ff88036,
  0x4aa654005661f4e0009008046c703e68083a8080732b003610801e043a6c004008014b706852c80141a1fdc000a081f861000a688018080281b004c988078dad5e8005c07e0e0000a080021d01827c809e082e3b100085080468fc03400480817267000564806e02f82800a008033730045d8812e080565f000de4800608000d3080030503eed10028080003b43a8e0801a080045d142114800a026658000605cf1c000c2d0a74006e080021d4a6d58801008137b900370880480807835007e18800c08002870678308002098b9401780800851068394800e0b4e00001c08003df33a2a880500830eab00033880840812dbb0003e083d022a88000e40807f4300097880ce09d5f5d00001c81f02f6d5400bc0843e23000034800c080015b080048100bc8500466c98a0001e08043f10007bc803608017a5001b48804a0801e17002354800c97c26401240805cd70002ac800808081b300044c801818ae44002e,
  0x801feb14a524800a08e41000860800599033cf4805a2fdad0006003853003180800067080026b058fc100160802b9900c69c8030080033b37e7a480360800da300454880141f832000e2080bc23003084800208008bf4d0f68808a413534003a080094f47d390806822658001240800137080059f014b99027005c778014a07ffa4002032d50c002a0348d0001e08033c1004e4c803a78d98000120802add00afec800e344e4000c092f5c0002808011f50016b080ae8c4cb400c8080195b00c41c8160080009502fdb48176085708001c085bc7b000060802a0801fa50072cc803c01b6e4001a0805147000460803a440db4000e1fcdf0004208054df0228f4802a08038c9000a288118d8dd580044080315d00bf8080ac0808341002aa8803e782ac4016603f2a0005408007f7014238801808007c9004ae881ce084509500003c801808002ef04bd448044abbaac0034,
  0x800107045cd081aa080c1150010b4808827d52400422bbfd8009659973c0078080019100b2d4803e16ed30002808007551b66c08060087600000e080062300352c801c90bc94000c5d213c00300802135005fdc803208004550fbf90801e373f340054080108501ca14809a08008693e662880fe08001d30078ec80ee080177b0023a0800cd1d3a800260804fdb015b6c808a080068329b26881ba080fe1d0003fc812c080055700d50c802608014b701235080840812b35001b08809013adc800d608004550f11f4805408d9159000024809802d184004208001b7128ae0800408004634df5688038029ab8001c7bff9000384d240000545f8ad8028208310e1000424805e0afd28018c748380004a0801da700087480360800167080036d0107810096b4adec00460283c8005a0804dcf00045c800608002e73ea318801e10002090ab38480060800cf729e8c08020495680007e,
  0x800c073d353c803c0829cf300039c8014b35d5c001202cfd800300822a050002388018087147300005880d8039c9800364d73c40024381c5c00160800241af0758801808298750007388056080076d143d04804e0801b9d0446c080340811fab00025880e60803b450160e480e4080268f006134802e01a2680068081ff2b000ad880c405ee30000e02b4d40036040be80066083c4210000c4854015e24c000c4b4f24001c080078b001f74800e081d86f001670804c080044500397880b436ccf0002cb897680016080038b09fabc801e4d3f7001140806f0d001518805008263cf000488814209bd2c700000c8006a167a8002c0807fb50093e0801c080003508002cf05c7d9000e32fffc00540800a7b02d73c805e080076d005a1880140802173001a8080342e9a8800da3c899c007e031418035435cb4002f208003b91cbb0480120812a4f001a5880060800b11004a1c800e,
  0x6c2bb8002a1ffafc003a0800c91131be0803cb43f48000208006ad1382a4801008005b3c3c38480600800709007bcc800e0809947003a2880040901e000500725000046255ad4056a080467900b6a08060084379500036080789a6e9001bc08089d1009258801a30fa1c0028024e7c00061e2b9800e0dadd78001e08053db000e6c805a08003b30185a880420800aaba14c4480300802e5701c7e480b808389630000fc80020801139005fe08012080916700057480060a487a7000010800c080051102622880160800a6f2d510c806c3dfdc400260804a030009b8803c08017b309fc5080d87de3a00166215acc00a8080658d0004ec8050081ca5100125c8072066680000608175e100080c808e080062b01930880660f0084000808168fd002df48042080032b03c0f8804808030a9000fc8803408001a5019200800c095067700001880a80247f804860801d530034bc806608000a708006a302c34100d2,
  0x3e1f3800960800fa700c8ec801004c6bc011c080265902c78c836407c83c02000805383001cc4816c086c1c006e0809271001558800408005f3622bf080483fae600026174f2c001c3ff3cc00448b63cc002a08002cf00a280805208006c5007af480020800b7b0fccc880e258f5840012d3b690000cc74778001e08c328300003c8014903904005a080cb09000140800a080303b00378c8008070394009a080019908002f500dba90014044440001c0796f8003208617a700006480ea080fceb000d3085220800ddb010124813808061f1000e9c807269ab58004e080e42b000914807003be740054028bfc00184ef84c0006083965b000318801e080f89f00108c801e08003471fb7e080420800c77311c4c807208daa290000188018bc9e380002d5f62c004608004fd4fa988800e07cbf400340854bb100003c803e080178d00af488076a2d3d40032,
  0x82545f00006480a844040400be0801c8d140f5880fe080016100d054802e080008908002bd06e5810002080023300e68c801c082b7950001bc800208001b10698c0803408a64a7000018806c347100008c9073d8005a0800557002b0c80ca07c0e000da0350d40112080bbcf001938815e080159b00211482e2902e4800280804b49032fb880023b4d4c0024049e1c000a478c68003602ba7c00382ea91400480806f3d00c1dc8046266760000802e9f0002a02e6fc002808005a702afcc80300808ee7004254814c0481cc00c408000bf080010102e14d01ec02789403d25bc4700018b77d4000140eac3800420800b9b0090bc80660314480016034ca400b0080060d4324dc80221e3018003c08001c11b3c0080c01f0980000e6c02bc000a080048b00bcd0803c08f7d800207b73e800360bbb6b5000004803a0812e870001f88020,
  0x80aa1700c3b0800a080003d08003731081ed006e4d0ce0000c083e6b30001e88004080080f512640801e84495c0090080004708001750a61c502a80802e25002434827401c0d4010e25fcb000e008007f7288550803a08002bd1f50e4800208072a3003068807815eb2800104bd18800185f4b58001208065390133d480c60800139080017522fc69001808003b90f2b088072086c56500009c8020080059900e54c80340859dd90000e480261889e0008433df580024080014b080016f025a91006a10d874004a2ba16800180e58e800240803c4f011090802208002a503420c80a20800dfd017418807e080064188d4fc831408003e52dd81c831c08fc34003c08005f3005c04804a14abc000180805e1b025ff08058080191b000960801408f02fb000028800c1a1c20000a080132d1370dc8006204c00001e34b36c0002080017f0391c08046080002508000e92a2575005aa79b800012040d6400540801ee30041948008,
  0x6cee40442080051104e0c0800c895e4800148aad00003c094058000c2f54b00010425c7000180946e0003608419cb0000fc80380801b2303462480280ea7ec001a081758100104080300a4320009a303eac0024086ab55000024803c080007f0a641c801425a8540004080c69700048c803c080017b0ae0cc801a5141b0003c178918000a080283d001c7480b60861c19000028802a085dfe900003480241b8ef400349e4bac00540800683012dbc802c086e55100004c8048080ccd10093bc80040808cad0002ac804249b76800780804bbf01ef78800c08098150001b08182470524017201b43804822397dc00104978bc000e15cbf800163ffb04001811151c0068080349d00de2c8042080246b00125881c201bb140022081c9c90004508062091e19b00001480540231c40036080085d001aa88034080025f04be108020,
  0x52fdc002208009891814a0801e0800cf100330c80420827c0d00042080245b46b80078024888001808499870000a8804408003d12d6170801e06ebfc000a2924a0001423f338001c08006fb0ee200801e070b84000c08003a10329ac803c089bf5100002480300800a6f00ad34800c3760bc002008002f5128bdc801c0800d21001d34806220e1800082080010d00de6c8044c18d0403065377d800120802ba300328c803408005ad0040d480440801c2b000e7481d8080e8e10000fc8128c5f25401e4243c24007473943c0052080003b0dea8080121a30ac002008296b9000064801c0e9a9c009809cd34d000014805205a1500012080095904491c8012302aa8002a04077c00200802c2f02e034800c0a68ac006a0830cf100007880140802f450334a080a03863a001681da8d0014c477c88004c06606000320807b1d00025c82dc,
  0x8000ad22f8188068094258009c095135d00002080d60af0d4006208005d10a2e90812a25aebc003208050ef0143188088081c48003c0804be300093080c808007ed1168a0806a2b57140020068e4c01180a6e5401fa345458002a21a2dc000c0cd5ec006a08003733f0798802a027d44004a0800ab5003b80804608108c7002ba482120800fb500b5f08126080134f0f1334818a08013d92050b080020f2194001e41a830000a0edbf400060211b0006808642cd000040801c4931280020026f18002e0842eb700003c800c1347cc001a0815f67000520806a1e795c0014080109d0ee2d4805e08007cf007518802a080431f0006548020080023310a51c80120e3b700004026a78009cc16bf002fc08014a10bf28880a8080e4230004a8804e08022390105f4801c080a5970005948072080a85f001230810a1f228400f057505c036c,
  0x800ef919182080182f1b7000740800be905777880540800b23015b208004080b50100838880d40805a1f000b50801005271000f20803b8900d4d48286998b2000325109ec014e0827c9d000060809808082810017f080b80939c0002c081cbe3000968803a51b54400203a2de402b20800709005d5080821a1e34003e080a6bb000170803c0296780004084e2b300015080201d53d00046080024b009ccc800c08004a908008050046a50008026764006429bc7400367ca568004208115070007448018080016102331c800e0818afd000868809c0a8e20033a08037df00102c815e059e70000a03d374000c08075eb00032480060803afd01e91880480802c87037a288012080015b080015d10abd5003c40d2440038080184901b1e4803a08002bd101838806208085b700922c806c0834b190000bc8028037164007208000b503aed88008080465d001bf88018080c72d00155880a6250fbc0012,
  0x80028d03fe1080204d6ed0001295a034005a908c480036192004001cbb72a400300e85b400240800773835b3c80620801145003f38801e94e4fc003408004cf040df480120439200008080986f0016d08030111eb000240831247000688805a049904002808002e308002f9005cdd0026080512501a078810208004190751ac813608008332b28e8817a0800c41002fac8164dae92402ca080052701fc1880100801c0900262880b40800649003f30800e078c5c0070197364002a080577d0181808062084a99b000064813e080038f005a40800c080092f0edb48803412ce4000061861d4006008028bb08a114802408155f30012fc8014091514003008006fd004804804203cee0002e080006b080010726622d008c27bce400ac55188c0218275d04000a08040610077708006360924001208000610382e080203f69e000040665280072080cf5500162c802a,
  0x101954001608c7fdf00001880140e5370004605ec74000608000c5080046905cda9005681a3f4000402aedc00741004cc002eb4ff00015808036d10038b08198080229f0048a0818c080ae9b0008d8855008000f110daa880140324400046247c2c001401b154000c080280d001ff480040e133c00081a0b9c001e0801843000d60805208196c001e0800119027e40801208001154c9d7c80080c2dbc00040801d710025d48032080fd0f0007a080100800ddb003480803c144c18008a11084402460810a03000438806608887cb0000548014080bcff0020cc803cc8be44004c0804ded0010d48024080f269000b4c800e0c6e00003408780d30001688156080033b38c1cc800801ee74004e08002a10112c0801e6ac9c400360800b1112a6a881320aeae4004c0803d3703ddac822a0800617021158804c080018503c1b0822e0aafcf700000c814cd1d4e400d6,
  0x404924003c080a1e30003dc80100802d1d002ed4804208017090038708038080026908002f5012521001c043638003e0801ad501fa2c80340268bc022449799c00520800acf1b9918817408005ab0f24f080080759a002c812d7d0010a85979c003405442c004408022e100085c8058a6da54002c080035b01e5ec803c42f53c00a6080b6d70019808014080ef71000748807e080092f023044802e100001725530080fc043f680050022898002408004930036a0821408045ad0008e88008ae524800040826c7b000360805c08046a90008c8800a01f1dc004e08016e5061938801e52d13c0002080a2d700038880100bd2b800681b3658000664715c007c09ffe4900000c85122b5e200100045ae000980805ba3000af080125550ac007e34ddd0001894b4a000040800577036558802408068990066f08060080010708007cd00e911001ec303240038,
  0xfab4c00400816ec5000204803608000b36aa250802608000bf08001330a5ab5002275aa400090081ef8900042080061f4994003c080010db8a2d4811c01ea9c00820431a000360801e4f01e72c80620800dc92151b081b6314c840268080550d028e6c81fa080005306f68080960800dfd0082b48184059b2c0090080669b000a2c80de9990f000240800a750be938801408001c14051008028ca28d0002c052da80030c4bd58002801a17800320a7fb4002a07c430004c0664680002080013d014dbc80e2080526d00def0804208003d7782afc80260e96c000e403c3e8000a06dc2c003e0825e49000c38805207980c008a3220500074080336b00bac88108080ac9d001438819208041f300325c81721240b0020602932c0094080394d047f0480680801f97000b6c804208007097083e880760800a6f11b47c800601b810000e08019a300bd648054,
  0x809faf0003f0805047a25000100801dd704a970800808011150f23808084736f1801122471f401ac08004c1041e7c80280803307010e9c80980800b6f024eec804c03ef94003c0824c59000294808c835f0400ae0f7e38009a0800eed00a64483da0c091000721dc1140042468428000a080252700483c80080805d4f01bc048096237f3800163c9e7c0006034620000c2174b800060e600400060801105035eb0804e0250d400140806c2900037480240800da309b29c800c02aa1c001c0802141013584802408001c934e774808c7bbe7c00e20a479001a6966a940078080089b00d90480100800ad97408bc826c1d776c03b80807e6b002b5c802c080715d000374800a080f5350002a080260376ac00160801c8b000828802408009c7083d608032080024102fecc809608000b52d57d0808a080a8fd000284802a16d8480034080193104d3408002,
  0x8005c92a24d4801e0800d4f007378803a1107cc00420802195086400805408059e30016988002b6849c00580800a75082d9480c008050350007bc803608048a1000a68814a03269401da08006f70058b0812608000a707b48c81200ccbdc02c40801ec700a74c80243df9a400380803b21000424805a5aeab00072355eec005427184400180801669009df4802a0857dd900026080420802f0900d64c803603dbb000122920c4005a12345800661a00b40004080ab73000d74805608000250602f880580805293000d68801a0815f79001a9c805a8360000070035ca0001e080125f1d9b74821c05ace40012971a1800149a53e000be04a8d4002026c654007219874000b2180001f11f6c4804e080334707314081380802d1f06cf30820608020770332d480ca08cd8fb000090804202d324010a08081df0022188012cb5a540034080058f00294c801e,
  0x80461301cba480e206cc00051eda807c0022080004308001d30df0810024054d080012055d7c001e08024f5001398800605edc4007e208230005c4c7a38008e28455c00e4c7613400080801733000b54803c32b9dc003c080d51300134c806c0802f4102690c80d20800d790027b88018080066500b648801c0c1c5000300801877018b70800202623c0076375900000c080215f008778809e0800e5d00a73c808847a3fc00060838e010002d0804e081f6ed000084802c06c454002aa0d4380030bd1778008a080092525759c8028080047f01cd0480f25eeaa00304666c18001ab02ebc004e0800a61001c88834e0806e7500c3ec80640800161014454801a0801d410007d0800a080006529a32480260852aed000250801e0802f110009dc80360803bb901d188803008030bf09b43880a20af57c002e4e9d38005408000fb011b808006080e67500117c8020,
  0x8008bf40a30480261e4a38000a0a26fc0032c2f83000042bb5280024080052f16a3a0802008018eb00a160803402f178001e34338c0006080064d05e0b080200802b4f00a210803c08bb09f000038803c022840007e062a04001e2a19b80016019bcc001e080025f045f6080f804bdd000e808210b30001e080907887c000b0353fe005b851d4b000820c3444014052ae240010093188700003c8036068820006203a85c00460595500014080cf9b0001d8800c0801f7510b3d080069e3464003a084f459000030803c08051a3000858808608032e90035148010080213503c8c4804887b78400c008010a31aeb3c803c080015d080033d00c3e5003c8098440002042cc8001c940dd0000630cf2400722f6a0000027a270c0024b1d604001808bfcbd00002c8094080040f01428c809208008f52d05a880ba,
  0x81586900050080541e5428007c0202e0007a093fbc700001480762719800036032e44000c0800f4300d64480300800443146304802a0803b0300eaa8803203d87c0018247f1c005408051f5001ec48082080a81d00670880300800095080028305af7900c008223f9000588804208011ab00276c80242af534007e080014b1f1b2080180943a0d0000308114080017f0214f8831408009a3002b6083520801369014a9c806602b4d0003cae1de80018587aa80086023d1c001e0866577000080803608211b70007848010086c4c000e0809bf9001b28804c0800a63a953c08056939adc000a069d80002c64eab8002208004a302163c80261b12c800a00800e9b0025f8804a0800fad003c2c809c08024cb0012d4805a090f097000028804e09925c006a0857cc500004881641113e001d80801ba700b910825e08053230050ac82cc08aa6400540881a270000d480240800b7b002584801c,
  0x82a9830007f4801e0c00b800100ff678001201df3400a23829b000860800d8105b12c80045d3a1400c624c1b0019a0f948402dc0270d4003c76f59400765020800096080006712717c801408002e300b554803608017c9076f40805e081edd500051c8108080dd870001d4806208006d91b1d90808412f6f8000a08003f501a364805c08002a1bf36d4805e0801d23024060803c0800083080025701cfc900509ee528000c08008bd0108b0805e0804bdf0057cc8008085546b00018480300c3b2c00660805a670130b880601e84e800160801b47035f3480b456994c002a080035b050e50805a0802239029dcc812e08013070043c0828065c7c001142beeb800a40c3070005a0e800c0022080dfb700037880360803551000954801a13c37800c0a1a338006c0807ce5006ce080360865d910000a48006082dca7000088806683dcf400965b63f00078,
  0x41d8c4005a08854e3000060803202404c00ac0800ef900ffb4803209d58000a882db30004c082595d000af88026065624018c08002f529f614857008003fd01023480121965b0001e435b8c010606dd58002c080f4630012d0803a080e869000234807e03c720000c02e24800120800779005b44800e08010bb000ef8804803429800220dfc5c00480800ffd06390c802a0803f7d001b9080200f11b0006a080163305517c803608003f506237080180800935037560804a67a0b4010e0803aa9041ed08030022d30002212b1fc010408016c3000be48088080014b175d0485f40801c19010c1480f00800425022944803608085b7000540800c08040a300052880021034b4001208217c1000280800c033218002a1be2f40018084ba4005433199c00240d1f84001604c7e800021b876400a2085c1fb000080804002040000e6,
  0x2602f400640801115001a1c804a02d07000282ad740006008049d30031808180080015100cd80853008001b102bca080161256f4004e0800a9f0045d8802c4235000006080139f0fa8ac80c60247d800060dc454006a080883d00034880681527880030037718000608008bd157244801e08038dd00cbb0804c4329d80030a46b08003e0820c110004948040bb584c0036083175f00009080c608015f7095b8c80180800cb503470480ec084d0c900033480120832f1b000128801e0801f49081fac80340818251000ec4802c02639c0004080365900147c805c080002508006cd09f95d01fe3ee54003fa056b2c012e081823900113080340372780042080035f0077f4802a049c50001e019f8c0080274234006606c548000408001c904f3e0800e0862d730001dc805a08016af075590802e08002658bcc748008080069d0b1c8c80760800017d6d41880080801d090299f8800a,
  0x8191c00664d413000663dc2d4004c0e9ab400060800257071460829c080032900c028803c080175d082a30810002ee300014080073701601880160801f0f05724c8050cce674001e0eca40001e090e689000014801208004eb04c42080841b11380094080046909039081220d57cc03100800cf705c85c80a2080008b15280880060848d9f00003c801208010a509eb98800e0bccf3d000004806c058e4401cc080917b0003fc80aa0b3218000a07137c00320804aed005000801e08043250003ac80480801f1b046c24801008272e300033c805cc62ec400543ad1ec003c511d2c00600848ec5000154801e080e2fd0008c081b6083c5b70002d4807c207edc003c0800259011c0481040801b3b0081d4803cab2ecc00160800c2f0191288056080060d0800649005b5500dc0805579000c6c80900801a3504800c803608017b307db988002080c685000604801805dcec001e08000b508002650633b90036,
  0x8207950008ec82160342a00042080263f0b632c807008097cd000b7c80b6089e4b300007081cc05dbb8007e08000ef01cc7483485db0040038080083f001b8c80360802b6904ddb080041cc7b80050080079d8ae7e880240977539000020809a06504c0006094e60002a0800a21033cfc8014080042d199984800402069400300802f7d010134802408033f1028af4805c02371c00840812ed70000d481c8047474007c71b08c000808024670030d4800a04de6800cc8182500038080586d00028080900830c7f0000e0803a080112d072bf4808c3a4f7401cc24ef9403000804f8700272480a208009e30737e880445b7a70001e07caec00b208000c7034050801a0ba7dc000a0849e050002e8801e8c007c001a0f7be8003c080ce7d001ea0816c12cc4800ba0394a4000e9c21f8005e08000672cd234803e05aa00000403be08000e,
  0x319200090a05480006208006a105f49481f60802bfd000b708162080157d000e7c8158028a440046080041b1e3c90823a307e0c01e60808dad0016b0800201e7e40016080006d08004450944a100021a6894005a05f128002252dcdc000c080009707407c8050080036d04066480341061dc0042082e0430000c08014080103f003fc8801808279ef000428809c154430006a9e2c5c001408001b1080085d00bddd0012ad4790008808001c9012f00807a6622cc008208000950431e8800c080008908004d502d09100140801d2100b5a88058080010d05c8c880e0083ba6d0000f8865a0800827822a1c807008717d90000248012080018d019aa0802a0800f6b000ffc804413eb9c00120d1e60000a081d5b700063c80065dbe800008032d50000a1bb3dc004211617800a2080022d7defec804408002933e391480824b50e8000c08009ad00cb70801e08009a3002544805cc8d68c00d8,
  0xa8092402fc080046301f024817e080035b09abf0801803b0400032080312d005b34802208022db004db880480800295120228807a08029210b068c804e79d2b80016081e079000084801a0802f7503737880420800d4f0145ac809a0800bf5028c2080c048936000204e5ba0001208b0fe70000148096080040964361080be08000e5080026501e3fd001836a89c00bc08079070072ac801e424d5000760636b4012ea8d04801841800005afed208090080011b08001f7014d0100ae693c6c00ce2759c800960392e4003608000a70cf050802808985070000608110902e00008a371f5c003c06d62401120800907003330801a0800c730026cc827c0803c970017548096270928001c08001910101408012080114700279c802a08dbb8002a19b03c0006218838002608bd740006028f1000100803d790013b080e60802dc500a21c802240afa000360812037001a34802a,
  0x280dc00d2092c06b00002880040800d8501fad080b00801e070ac670801208a104001e5b267000780801d7b0a95e0800a536c3400b04a14e400f008047230397e48258080038f00679c80ae080016f080021d00b8410010080bf87000720804a367ea40028080007102b40480964d40300072025e6c00600803c6b00fb4c804208018ad01eb28801828e108002c083e31500026080c6080403f0016e4823808003fb0079148018080aca9000a5c80305af3fc002a049c800032c2779c00340819fd30004a4806e1caa08001c79026000260806df700060480eea0cc9800a401ac90003c0811ce3000268809c0f818000cc080425b001f58804c080089f0af170802a5f1f540044080676f00938c800c093404001c36303c008608049370008c88030023b1800640803b45054150803c440b38005444e050012208005930289cc803c39cf5c0118,
  0x80047f00c298803c083e58b000070804c080006b02ec088042022ca4003c51372c002a080006d05c4d880122a759c0012080006108002ab0a8d21003e35f0fc003c08007510e0344802208000b50984d880080c8f48002a0947dfd00003480c64528b8002e088887f000024806e08000df0ff80080f4a647480170080788b000a7880e808000ad080010d0382090062060af402800349a4002a08001f700945080140c3f38001608007b5004e6c80f8080997d000254802a0f5308000a080556f00b0ac8018080abc50005f480325620f001aa080756b0025ac80fa08001391ac9288198059b98002008006fb06f2f8800a13e1a4001a0807dbf000230800a080051b0f33cc807208078610009a8804402cdb0001008007cd032610802c0804ffd000428806408024850254d0808a538cd40062080037109740880640807d3900363080d20814e7b0000e480660800151015cc080e60733ac00124110b0002a,
  0x800e6b0042dc81fc0cf36c0012080ea4d0016f8803c080003b06789080261db80400286b6ab400549c24cc00081d7b44003459ce440032635e30001e1f7dc4001e06185800e2080002f062e7480aa0ad8c000720800959153f7c849008182b1001c5c8048898194001e084aefd00003080380800e570fb780802a0802773000d0c800424720c00240800ae55d12cc80020837fa30003c8803ab736e4006208011e7005ba080280806b2d00b7f080860801c81001f1c8042065ec000fc0803703003b3880160800e95027b9480500802f0b028fcc801008006171682048006b539500026c831f4002e08033a1004c08807e08001af0e05d480c20aa04800820801d630084cc80060800503010ff8800808000b381ae588096080bc8f0002fc809c0800295532664808820000030800053d51bed407e645258026008022e50027f8805e01fb3c046a080a75700021880464dd5f4001a,
  0x55368000d80803f8b035d90800e3ab25c000a2dc42000060805827000384812e087e47b000088802a08b3aeb0000bc80760809a7f0010f8800626b1340014725014000401dbec008a082a3ef0004388014c8bb80003a080b495000324806008af87d00009c80121d128800661bc06c035c0db16c016608008dd00b05883a2059cac00140800fd301b41c80162433c0003008099bf0038a0802608036ad0030d480ae081a53d0003c880244d32d00064080071f10cdb88062080085900baec801e0800fd901b178800408005ab00732080128608440008b89e64001632d84000322ca5ec004e082b6b10001c080520800577005334804a08006790069b8807c0801ab9004d70806808163db0007c085d0080042702cce080a84590d00040080020b0b7330806c080004708000713d7c290018081f907000cd880068ada0400120841651000468800c080010f06090080981fa0500066,
  0x800f290079fc800a093498002c024ca0000a8307b40038081a0e70019cc801c08022731420d480bcd229cc000c08030b907eb2c80821fe39001200800c77003b1083680804fcf00ee40800a9ddb8c002608006fb12a2a080e43665d800060801979000c74807661c7a000301ef3c0006c08001914ba158803c0871b4b00003080020803ec3028dfc80fa03bbc800540aebd0003815f220008a08348e9000344803c1d0d74001665e2a8000c58c1700060027db0000607b0e4001a26c4b001569765dc003c03c394073206afa8001e0e6404000403279c004a056ed0004603f8dc000208049630007a0803a08c574000c02b17c00120813edd0005108020022d5000040db258000c096c30007804ede000540803aa90024d8801a02c614001c0a326c0006,
  0x276f400300cfbfc0432080b5af003e9082ca168b9c000608018d1060af0802e3bd06c001e766f38004e07a58c006e3e8420003608026830977ec802e08aa54900001880500804bb5007da8812611447c002a0803c6b001078801c01dbe0001a0806f6500ca04800a08001f30d882880541c221000300811c710000f0802a080fd550008c4802408760e500015c800263fa1000780805abb000a00800a080011508003e50301ed00720803b9b012618819804ac28018c08018d9001440807408005db003218801c120ea00060080008908005cb0290a1007e0800517004ddc82aca3d1cc0162080065b00b718802a2ab2d4003807de24000c080094f0cc3a4804808013690ab934800608bab0000c02a0680016080025f018d74803008007e1108f6c8038136acc00780c166400240803b450025c480b205292000500ce20002920804ad5000474802c08090530006ac803c,
  0x8009492781088102080037765ba3c80e4080017f02a184802a0800bb901ecc8801c080058f00465080e604ffc4001208e6fd5000040804008000c1a66140805601d87c02d608015650028e88046080152504c83c80385c8d5c002a0809f89002f78803c0800a6f21376080340b38680006080008916bad480120800f2509cd6880200ed0080012188eb400180d9604000acd79a00030053e80004e0801f1b003864800208006792c70e0801201c5c400420803373006c6880d008001c908001fd027289029a0800b99022c5c8174051c8402a61d0a30001805a90000021e6f9400180ac87c005207f87800140800097d93000801808007792433b08006080031d536204800a08021af002df0802a3fa3140012080042dd114388032290aa4009411c6ac002a080015b014d4880ae0d10dc00b4080952d0056ac805008025cf0032fc8006082515f0006b8800c080085f513c50801e,
  0x8010af04e06083e60801ca3008c3c81f20dbb9001ec081f90d0004d8800408000970ad850807205df9c00140877e4b00010c80480805d790010cc801e08014bd048f08800a080125301458c8020082154b000284801ed7d2d80016080081500581480380800b935f189c803a08ade6f000048807e021dd400060800557003930800c0811fed001bd88042060114010404194400060480a00090080006d080063d045941000c8fbad800580916b19000048800608043250023f480b083345c000a04ada8001259b1c400180801367075f0c800c037cec00e440edec00240559a4002a090588003c080002f0800053303811001e082890300012c8462161fd000260802d0704d7c48052080032b08005f3009e4100e4080023b0142f8806e0801ac91a3d44801c080855d013224807a080131902f7b080487ebf200016086db3500002480083c950c003c0467ec00340806fe3000f6c813e08001bb080026b026ce90020,
  0x803cc70035b080a81a92a00258095a02d000010800a15eed4000c2ee39c0018081a9a70007ec80245d956400060477c000260324f40028392cac000e037af8004c0805a7701911080ba080020b009b7c8018082fe0f0001bc80ae080417b000f9080201c46f0000a04e9cc004a697c18006a098787100000c80e00802a1d021e24801e0815221000448816c08090fd0025208278080648d0026f080180801b371219408024a32f0800100800f070035e88030080015d017928800c02a12000da0801741181bd4806a095d71b000018801e9dec9c005a0801a930188b8808c0fe59000365b2d840286080293f0076f880ba5bfb6c001838e164005403bf0400540800cb501410c8008080373f04838c803608000d308000ef03495900a608010f306adc4810e08001012cb500800e34939400c6066ba80016899fac004a1ab658000c0800b570066808070,
  0x3d12e40468027f94003a0800e274c5d38805008687670001b88028080dbcb004b78801e0816f69000384801202173800980280780034080028104fd1080bc0bc1380036db6f7c000a080058f009cd8801402941000301e089000240f102800220800883005b4480240808fab0022bc800c080006d5b32cc805a03dd10000807232000280802ff905f2508098080007f0380e080124aca4c0016080f0a900357080440805f3b01ef688088080177b0c47288068019b880708080124700b5d880c40801645003c30801a080058f25772c809410c74c002a080f607005fa0803c0837387000078805c3cdab0000602273c0016080501b00124880300800463500358801a1315ac003c6abde400103900e400508cbacc003406e4e4003c058e2400c601cd4001260800be100147c80b0080103d491fec807008630400120802f09001d1081d0,
  0x2f4ca801340941a7500001080162ebcb4009008058bd0017f4800c08000e503807c80c649b48004b60825bd30001448032080052f01ba10803a080023903ad34801208002a10136c8800804a4c800781eeac8001663ac2c0054080024b015d2c80d2080011b181c20803805b090001208014b102d9f48036080017b06f9e0803ca1594800487f1398003c0732e0007208033eb0005d4800608009eb0106708022080042500c66c80240802f050074dc8072080ce4d005ac080200800373004880807602fa2402e80809203000a44824c080496300738c802c01ba0c000a0805e1b001140801a0800cb5021764808408015250058dc80120800655002c60800a37a49c0084080016f0411b4801a17c8d00010085628b000270803208006df023a7c8096080195100d3608094082a2b1000318803047722800441a407001f8029ba0000a88fbcc004808003551c75ec80d82e5c0c0068,
  0x1161a0007219bfd4001208003cb5d3bf8807608000ef0162e480500dfc7c004892a78400700802b8d0055a480bc0802e0d0008d4800a061e9000c8081037f00014080161ef48c0006093798002408009552ba940806e6f70f4007e12608800401610b804822ff02c031208023c5056bc08018080040700db50808801a2800026080017505cce4801607dc88003c080020b562b30801208118ed0030b4800628ae2000381d7ad000b8021a80000c01bdc8002c6cd1b0007e131a140040080025f4815cc8032b26a900028247ce0005a080024101f9d48008080195b05452c80580800125080052f028f1500020800737002528800a1c10f4007403ac9c00648cbbb40006d00f08003007c9c8008a02e98c000c0802c0903b544803c08120f5003954800608000a34c7628800e5985d400a0414b7c002a,
  0xeb0f800300809b9f001c9880202393180012ae82c400c60828169000148803c14b480003c081f7cb0000f8802e190ddc002c035e4c003c0676e400600801c3d00184482bc08276bf0001ec8026080b38700096880580803bad00403880b6080b62f00022c82827260980178080015d222f1880fc0ae7b0010a09ae8c0006161ad0004203631c0040045e0400080a97e400960682700010080024b3deab0802ccb0848000a04479c00444576e4004008eadc0054080363500057c803e46c41800ca0801951001fbc809608004a9c477a8807a08007ed6d822c80dc026274000608029e90047408008515b1000520a5c6c03de080014b1c2c30831446866800640800ec300702080a40808a77006598801608c277300006c80061d02e0002008037ab00b620801208002a5015be48018081d111000b74800a0802a4f000678802c,
  0x39dda8001012bdd8003e08ea5c5000014803096bd1c00060801d3501b6408018080037304e7308028080092500dec0806e76c79c020a07c010048008009d916939081500a2c9070000108048069e60000a08064ab004bb4800c083455b0002f480384bec0c0028080064100669c800e081c7450000b8801eaf1b3c000a66ecb800240800b89007b0080c02800003080008b78ed81002aab7f740050160b74002a0230080058026448002a080029501250480420800f0b00c7b0805a080485b003a5c80180800ae5002ebc8024cb75dc0012080083f02d06080206116600436080813b0045e480200800a8b0ebc1c81ba080015d010b00837820d870000e0a36e4001808e0b7900001c8022082b5ef000180800c030678007e080075519dfac80140880b69000064806608002e3006e08803457d17000720800b5d0018fc801a080042503a5f8801e11f30c001e0803ba700a480801c,
  0x4e1c8000560246ac0042080224b00b590805a0e90fc00340be3ec0230086ab650000bc8042077c50002a08016ed015ff4803c35a05c00580801ea10cd5fc8078080006d067224802a8e59900062032164001008000c7019ee4800e080288104f5d0800a042894001408b0fc0060080055d0e96fc809a0707a000ce08317c500007c838808017e900113480de080dae7000bb88044912b90002e08008bd0038ac804a10f48000040800da3113aa8801e0f090c003819410400180802c69001afc80060801d9f00211080963a1b5400100800137a9641c806e195f580030081649b0003c8808219785c006c08001014e546c803e030bf003180801b2f12f58080760801777001104802a0800c6d8b7c40818609934a500002480ba2d03c000980801df5003230801c15d6c800a2084d5c0078080013d26f0c4801a3e6d100040080003b08004071247710014,
  0x461b80003c0800139165a08801e08ebfc00b40810f33002634803208000b3034d0081d8080031301353080060800cf700354c818008026ad0006848096079488041c0279e0002e080051701caac804e0800199013908801e0801549003204803c0904693000024803c08159b30019d480320a82a1500000880241c49b000060800da30015a4805a0800985034d50806c112e08003c08080ff000400807808037df0070f0802a080b66f00148c80760851a390000308014863368001628e5c4004a7a05b8006c189fd000100800edb0afb30805a080177b0044f4801814c69400b413d93400f26adb4001cc0805d170229388038348118003a080092f0057cc804808019c7040d9483ea082d1fd000120812078df20003e0801021000fac8052080038b120d8080127a0d0c000208395b30000888018153c88001e080113925bf64802808455d500042c800208000950a83b880ae022084005e,
  0x800419455b50801e0800d3d017a848020080588d00db5c80129a2b3000340814cf50014b8801a08005d503ba14802e0b8758002613088c001e08181f70020b08012086838d0000dc802a0800b47002b28801202bafc005a6962c000de0800161080017f066b2500e20805c0f001740800e080467f00a15c8028082e42100063c80c602b9f800440800443737740802a080047f1af734801e080050318a3d0801c080191b0009a88078080038f1843c8801808155dd000d0880080ff9880018056818001e080038b02c2848006044e3000720b537c00061c26e00036080152b0070dc80b80840cf300015c807808cc0310000248362081c5ad0013f081f208021590d3744804e0293b0000418d7280056082f1b500006481a4090bb4008a0298400010080f7a5000120802cd9f228001e01f5c40046080003b361b00800c384e8800203aefb80048082b04f000418804008036cd007818800c,
  0x80489b0368d0809e01aa5c004c080044902d984801e07bf60003801c39000460801db7006324801408170bf0012ac80f403d14c009603d93803600800ae7004728802c08017f302347080dc080098f1b4488806eb6386c005a02ef78004604d66400bc080489701690481560801d5301929881ea08006a3121fd480080aa6cc00540cb44c000a02737800080d647800300fbd88000a083f7a900003c8012116a300032080011500de5c800c08000c708002330e6d5d001c7283940020080363705f4ec8012080247f00c4e8803401eff00032080444b0101bc809608015c50ce54080120801b5500092c802207d538001204a31c00300973d9d000024801408058df00aa5c800c1ec6ac0078431e6c003a033330002a0800287005eec803c15c624001ebd71580050228f58003008219b50005f8826e080121f00ca4484c208002570b7678800c,
  0x80052708fcb481545b58c400262b90c0076808001016207d0802e090847b00003c802c30e2b400042e9fd4000c080019902ccf4800c0292a40032a28f2000289ce6d000240800a990d14a8800c0805b67008430803224357400180800c9d01608480540800b8900297480182c7e44008402fce4000408166af0000cc807e0806553005d7880380cda78007c080067f0023108014080033d0cc518803c2d043000b208082cf00825c802629b6c0003c08025bd042518803c083a58f0002308082156d1400a20800f5b0145f88038085bb5f00027881c857f3e800300821ad5000f0881b008010910036b8825c0800bc30083d08002081154f001cfc805809c6cc0002080cb87000b6880c0080ae49004b5880e20800a1f010c74803811f644000608b56250000288004b2d2b0006e080c0d3008fbc802e8c15b8004416c93000220802c2f0082a4802641adc00028,
  0x3d9f780004d1f490009008001fd14df3081f8023700002601f93c004021caa400560801f5100cd28800c05d310002808004431403a080260351ec002a0800dff017780801208066eb00152c80361fe35000360801d7d001de4801e0837b9b00026881aa2acfd4036a080076102b9e080020c5404006602a1d000e8081d9e1001380804a24fa24001608000c50800139017ac100021800017c590d4801210a018000408005fb3446708024080001308000df437bc900e408007e1037380803608004070e12c4806c080d49300279c803c08005150057e48032080b4950003208096dadaf4005a080f5d100028080304ca5a000460864bdd00009c80480806965003174802a08001a3058470803e115e1400061256380034683dc0000603ea8400060266b8005aa0ff2c001a242d40000caf0dc800c60803bc3044ffc800c08013df095dd480660801e010008688042,
  0x8dab000180800f31005c40800604413c000e13b328004208001cd03248c807c08002090b9e8c816e080006b022bc0841c089e1800e426f6c0005e31b84c00a808018fd08af0c8248d4ba4400400492540038080d5670004cc803a080074b19d040801408000fb08001cf0239090006028934005203e7d8003c0e25900018080235909c9c080440800b6f0ae778804208017d50a045c80180800d2b00157480e479f61c0018080d0c1002084801c08123d300084c80660802b6d025e78809e080037311c1f4816009cdbc00e00808ddf000854808e029c7004b23b3114002a2279a8001e080d2610073ac80c64f0030008403c2d8007691b654000601b570000610800c0018228b7c001e080002f08000e905cbc90018085a4a500004880082c57680018041a38002e114aa4002c2ddc9c001c2cb7c4001a9c73880048,
  0x826c8f0004c08024049e5800821884cc000e0800a61001f8880221550c400780200c400240806c5500372c801a090218003008002c52c4ba8802a0804ffd009f4c8012176a70000c08000b308001b7037a79000a40c5cc000c29391c001a0f0538002a03f41c0058080078d0bde1c8006c412080018426948000c0800b653417008030080059f020ca0800e09cd7c006a60da70000e02a3d400ee080011b015888800c08380d700006080140802e3f0a22c8802401f2100006c33e9c009c081b473001ff482ee16ab70030c080009502537882460801b6511fadc802408005510800bc80060340b80030080d4e70008a8801eb9d8d4004808049550007c48030080080f00e824801c04b03c0018080c2ff00822c802408002cfa552bc800203d328006410001611165508030086f9b30000f0805a08074b90030fc80a80bfae400063fc6600018,
  0x1df190001e05ce44002a0800c89351c00800808007cf0b8430800a035b44000808002e3052db4803a080013d0800239062a19000208020e30429dc803c01ff04005208010bb0bad6880c009b2f41000018814604f22c00940a3bb4000608083330005b88036080032b2a0d748014080b5df00050c8052080101f007bc080186a497000180801139003d2082a8aa6510019033c03002fc08010af24f458802a9c040400360804f49002d98801e080a7b9000304802208009d90043c8806e0800095035ac4800a077418001a080568d005e1c802222d79000060a405dd00000c8048081e83b000ce4801494e1fc005e03b8b0002408004c72fbea8800e84b3fc0058086814f000174809284db880016030264000e090ebad000010800a0858f910000fc8030082824d00009c80240800c316da61c803e080097100c00880a8080132713223880780801cc900c2088034080008b095970820a08048b900207c86ce,
  0xd2db40004e0801d4b05428480300806b41000974800a0800239016e90807a24c77c027c02238400c002d26c01260813f5500026880040800059080048b08c97100482a8fa0001408002f9023f7880783ea968001c06b4f0002a1c974c006e0817b7f0006e08076038e5c001e469188000c0800067080015b1b8fa1004a034c0c00d0769104018e089d500190073050004e13c9bc001408002870410548054085291f000034805215dc20009c080457701dcb8803605a84c0120080017f012a8c804208001a5ccbf58803c0814e61000240802c0803979000458800608004270573748016184a70005c0801951231bc8801208003292709ac804626536800a83c4c0801be02bbf402ac080321502a94c8178b30f1c0036073b78003877ae7800241c8310007808052150060e080528cc3c40026021a70019e08003f534c81480b2,
  0x38a2cc001c0bb65c006e0800509c410a8808408001a300e7b0803a08003130bf34c803606147000080800f2501a960804e67d8c4000a080adcb000690802c3bad280004080179b0015f08038028d6000a817b850021008062830005f0826a01c22c0034080052f00c9cc802035f06c006402265c000802b4e400520800407080080f0042d90012d4be6c00020297d000340805aa9000888801e24114c004a026ab8005e251bd40060436fa4000e0cb8c0002e080014b024024802c08040f9000574804608011a117d780803c0a28580032080bf8900019c80b4080025101ddd4828608001370109b0814a05973c00320819fc1000e78800a080083f077a0c800c1662b4005a0b3ad8001808003730b4e58808c279470001e0243ac008808000c7591ce48156080025f01e91881aa3c56dc00e6082a7e1000068808e0800cb300198c800e,
  0x6ef0400060811d0d000120801e082bbdf0000cc80246e9304001206e7d8006c18a920013a0801cb700160c80d84a8abc0012307d18005e0412d400020802173005ba88030276328001c08046010012c08018080047f00cc30803c10f2a80018080017b08002090209e900026af3c40028080013d00d674800c084202b00005480120600180054080cfb5003030841a080094d0228fc809c08007db7f5fe480200800469030ca48042081933f001a0080463138e400c0080017509d92c8140084b0d10002bc8070080337f020dfc801e080510700553880080805ad300377880840809e810016408060073b8000060cd4df70000048004080337900513c801e6a9290000ebb3b34001e080166f028eb8802e082226b0002048278215cb4004e0800bcb0051d080b804188000de40a6f402cc08062e9000e9c800a0800aed078438803009d969f000018800e08018fd06a064803a0802333000e88803e,
  0xbcea800b21661dc001a0802479000860803c819fb80082080332f0192cc81dc080247f00418c8016084f00004808004ff0030908090704250001a02258c0024080540d000e9c801e08000f108001df093e69003c77dee0009408001d308fbc880860803bd1006fbc80c408000a305d924826408016e500290481940287cc00580811f510005ac8002090595b000040801808005db003bf0802a3199e4004608039a10183308044081123f0001e880240800f07000f20800606cafc000c0803095005d74806a08085ff000828816e08014710032ac8120085c8fd00005480de043fb0002c080580f0003b8802a3f46fc002a2210b000641d6ad80008081557d000208803a18245400364a821800500801da71361f8805a0d9bbc001e08010a30f12f8800c08fafcf00001080400800dc700b4308096078e7c001a0802659017990804602eb2404640801ff304799c836c0373c4001c,
  0x3083fc00b40a90e4004203ec600040080c2d500552080320ecca40102bd3718028c6fbca00006b846c4007a5a48e0001c08001af0800359021f49002a01dd0c0008081a02f00058c801e2044780004895680007208006a3afb09c811a0801877119dd880daa1d5d400f02a140c001e0801e8f0049888048063b7800460800dd5050334803c080031d07748480aa0810f1b000550802808107c30005a08066083352100063c802a1b9fc0008a091a1c00060800a570326a080500800043396880802a02db2c00120803e65000ba880f408003c700cea0800256940400e2051d3800f0080864d0038b88066083e0450002ac807e080006b0d92908236028dcc0028029f94027c080041b0168b4804a55dac8007e0249140022080606b000c188060080551b033018800201cbac0006080616f00087880cc08bdf4d000040808a08008152338f4805a,
  0x809d970012548062193f7000580800061080071f02fe81002008580c9000140801c13f5780498d43478000e53f14400160e69100014086b0a7000028801e08000a3080035f09b65500662004a0011408541f70000b882a0200be800460801591001dc4805a02c9e8008404f1d0001408199d5000358807008088510012d8801494e980001c080a7c90085f8805603f88400060801073005810802e081d3690001a4808a08009fd0093608024020538002618b00c002a0a26b41000008802478131000840c7ca8005297e51c004a3bb51000340351d800de04047c001a08089f5001f5881ba08002cf019a6480309332f4007415f2440028080075500a4f4807208026c900a4b880380801d210475a880b2080acab0001ec80ba23b1a002280800611002670800845bbc0003c098ca800160800e27031344803e080007f0800101035ea10024080674500f3688006,
  0xf7dd4002a08b1e53000038807c0ff4e00060bc4de0003c06b56800a4028ba0002208005f31f66ec80d266d5a8010a08052270374a4826808000bf08000df01c015001a080103d20026080460801a8710145480a80800fef29eaac82ca0800101080058f0131d100d4029cf8006a081e7790014dc8002080015d0f20b08012080016f00edbc803608001370493a0800a0800c2502ea4c80a80d584c007808003e501233c80080bd95c014808148df0001ec80320800ddb02d358802208049e10017dc8014080a9370031f480881cd73c00060def00022408000c101e808805a1ca6bc01541055dc00b6082051f0013f08270080811d00fa70817808008db03e8e0803208008050166e4811e01ab80006c081bee70003a88002080146f0030ac802a0290b0004608007b5008d6c8012080016f01b8a08044a76468000c0800e8f002300807c08004816b95c8801249b8340026085efb700002880220235a40030,
  0x8005fb0032a483940800139080028107aa9d004e38c40000800806023000500801c033528004a1a503c000a080095504ff20804203ab54000608003d7010a10800e08cf0c00be0833947000138801e041c4c001856391c003c08098dd003384800c0800db7068304807415b38c007c08b548d0000548018080008b8be6cc8084a8ff8400c806db8c003c6103b40058a1aeac005a0800a3d003f78807a08032f9001b4480c006968c01ea387870006601dc9400aa080370300d2b080249ea18800120833e5d000124800a1f32f00024090fdff00004880a80827be300010882ae085f33b00003483220800f530028c8804e0b444400024e69e800345abc10003c08aec65000018803e9f5aa4000608004ff545510800c080158f01820880120800fd13a8fa48022b874300012080015b155f94801a08005cb01fd088100155688001e08028210b5b548008,
  0x8036230016f880200837f9300029880a80814369001b0880640528f000f84190c002d608001c916cf6c81800802fc301f94c8186080191500891881ec132b30003c08c455f000028800a080383300666c801208654d100018080baa17ccc001e2d7ef00032027d340058080384b0023c48056081693f001b1080820800ae721060c803c4de224001e0801b37000978802a080040700477c802c0343840004064efc001a2408f000940800cfb004f98801208000e518be74805a01e690002a08024cd0025a48030080413f000d5c82a20800293007ce882e80801d4b003d48810e0c640c0022080068323b278800c285b10009c01d9e8001401ddd000840801e2503beb880121e53fc007c08128890013bc806008001610285b4802ca6cf4c004c15057c00ae0804609001e60806c0807673016ba88006080a56d000354803e0800fef002e40807c08016d9017f2880740818ac70000a0804e,
  0x100000d080010f66f24100325a6e840052080026500f7f880c631dfdc014a031cf800540800b990222f0801a20a16c003641a710002a02ede4012608025cd0b99f080de01f69402f2080048b277350805601a7d400c00ff2ec000a1251300042080065b8af9cc803201c0b800be242a3c003208005938913088174083fe000540730d800460800a7f0018cc800608003df031920800e043984001e1586f800100800d2b0056b880480821713000228810208000610800089031d9503a402172400240678740082084c9f90000c0801a07238c007608012fd004f2080e4055fc8015608009a300a9448044c7289c008a88d3b000040809733000ee88048080011903d1e8801805e368003620c214001e071b20004808657f1000090800805e90000a80844641000050802a02f59c005803dd4c001408068390034e480be,
  0xc959f000282b9440001e1c140c00503617e400ae37b8c8001c080050b006330809808005ab0481a0806003e9e0019206fc1400a008003716bbb0c845e0800fbb076ac080460807b3500468c801e0d5c7800660ac1940078d87a0400d80806f7d0042b4805ab4fa380014081ed730012b080060800af1054784803a08004630048f080080800ce30425e080580805f63008b50802a256aac000808001b1033ca480060802c9f000580806c0801a3f002078811407bf8000100818101000120806c08000e3080010d04ca8900d408046e503e0e0825807a6b000180800133162400845a5422ec00140356a4006a0802363061e30802402e3080012081890d00233480200812a0100064c805a0238d0006408020470032888036080385f019f2c8032670978004c088e2410000c080802d0ac00070080011b08003a9065e210030081e817000180801408025f70006f8800617801c0046,
  0x802d3b012978809c05d45001026cad34004408078a10002448018058964009c08002f506223c804808407150002cc845c080253d00a934802a9022c00052080005912729c8006a0ec300014c7c50800167bf2dc006e037d20007c5db68800e607717400be0804d2f017220802608002870095a4813c08009c7018c84802a0ea3a8000c20dc9000480800a7503c4e08014080496d03b228813e10cc04002e14f7600024bf8c380018052278002a08087c500d05c8096cc328800265ef5dc00a0080180701fe548048080006d31158c801217602800c0080008908000f101fc9900960804efb00d67483ae06c1e0009c080280300337880b408006b912b40080c00816dc5000780802c14ef180006080032b008354800a0800527005898800e080246702abb4806c02a0ec00160835a4900004880080812ef5000598805a0800b5d0e6a74802a080e6d50001108060,
  0x7ed8800078083142700005080340800eb1066df8863273b1f40046080085d00adb880420ef73c001215ea90007aa19e540018c0b4a400540f7ad4001008005d10083c480a227222000c805d9d0013e100008312164c807e2b14c800100804969005f28802c17662000360800dbd0eaf8c800408000612d681c800c0800b3f037fa48018080804700150c80d8081757300009c8006080010d1a605880540801afb000840803c127c380006080037701f6bc80200802659000d4c8142080069d8ed38884220efa2c00b20802d61002df0802a83b5240020044774001e080098f3a9100807c01a508005a96188400020804339013150801e18c3ec002219f650000601b8dc003c0874ecf00003c8032156ff80016080179f063294802608024190036b0803c082e4cb000208800c080148d0132a080101ff5c0002408235750002b881aab63fdc004e,
  0x93be180022082beef00020480786c6294000601bac80006081c2c70001748006080009d02bc50800208016eb005b9c8058080136736699c803e48746000880374d0002408068c501e6d88008080017b080041b00c7b9008808c4ad50000488038080413f007d3880425a77ec00be12ee6800f093889800660537e40020ca73d4001e0800761002cf08010080015d027c90801401c5980028080009501f338801437f4b0002208a03c01521d721803706b494801fa0803b5f050e0c8078080018d00d7a48046040db8003208028c1001bd48018387f740052060f6000600862dcd0001e0800e0839b3300013c8064080127101062c80360811525003a50804a0800d8506af24807e02f74000880805abb00ab30802c5026180018082562d000b78800608003d100725c800c0802c3900094c802208072c70158408054075fd800c22ec57400880815a5b0012b48002,
  0x81abcf001ae0803009c64000460800151080040f0322d5003e2497a80030080028d006b9880180809d270011d8802a08063050021dc800609986800e408000bf01f5808072080085f651c14800a08008590f5ce8800c02d9f00054080285104f398801e080047f0701dc805608000c1153ca0815473288801088f2f08005006def8042a02604c01c258251000080a9720002e5a8a9c000201c8400028116430003c031f38006866da18007e080828500a7bc8004092d32d00000c8026151898001c08000a7059a6080b608031c300a39c80122232b0000a0800ddb013704802a080015d08002e3012f79001a02efc4003c0800841006b14806608037d50063108054080025903d6e881720c0f84001808033410088448050044b7c00340800e1d1b4be4802a0cf978009801c238003a77ad2c0074080122300172c80400638c400f8080cc9b0039bc853a,
  0x80a0750002ac803808000ef080016106f11d40840359a400640b577c00061de9680086080335b005344802808007cf08009f7001df50024080a21300069c80200800329008fd4809a0804dfb00945080140800805007568801c0818d6d0001b0806208005a701276480301a701c00280805d17002004831807d0dc0386049000019c08081bb006b88801a02a6ac00ca080003b08006bb05070100080804417000f50801c080ca73002178800208028bb014cbc8018069314002208651fb0000c0801e63a2fc000e198a280016080eb310012b480260800977003ef0808405bef800580605e800140800a13037fd08030080154100c85080180800373113300801008024f705e1a08026080161900487c84fc080277f0017f4820408035e701917c81fe1d2d88002c0f66400060080089f068380801c080008b03ad88805a56e6ec0006080337f00484880120801f510053f48026087fa770000288004038df000080800d811ada008030,
  0x800de500459c804408069e50062b4804008001b108001e7008ab500ba01dcd0000e16bd9c001e27adc80042379bec006608037ab040498802a48b42c001e080444500a2e8806a037f74016a66e95003c40307f80012080f5d10002f4800c080363500105c804e09b01000140254c8001e151474003a080095902dca8807a202f34002e09adf5300001882c66860cc00044099140048023cc400380809ca3000ab48028160b840050080023900e5c4801c0c1c2c00143a813c00600682b4003c0227b4001821611c001005985c0018080045da0ee64800e022190000c4d8508003a080040708715c803005481c017608275d10000b8849c21d6e0004a01beec005e3def9000a808015672398808066638dfc00e4080010f00e0c481220802cb7000758801205181400640809bbd00033c8024,
  0x1eaf90001e10bf2c004608008c3201108806208003010076ac8048ad1a54001201d15000521a5584000c08575cf0000cc8042180001308000352b4671005a084939d0000b4802a08de14500001880aa0803fe9004bac808208004430655b0806c080149f0cb4a881ca08cab5500007481c8080121d00451482b2080144d07a410823a7f63e4002208006d30041b880020c829400942d5bd400900bb44c003c08009490893c480385a8f240028080229f061c448014030544000449c92c003802f09c008408003f51b9ff4801608000b3208680804408135e5001798802808011a7005d488008080016f0dc3188016080074b00792c807809f90c00960a4d3000540b587803ce021af40022042a38000c0cab30007e0820e61001554803021d9440006492f18004a0800f5b04c10c801e125dc8001008003d700e958800e16d98c024604ac900172,
  0x800cc70f4074802006d264000a08008db006c7880300802665000f7880260832fc500019c803608c7555000020802a080502900037480040838cb900024c8084080015b02c13c800c0801c990007d4808c32d93401860305000232a325ac001e0260a0001a04b5b4002808c457300003c801208034f1000468807802755800720801d9f0011f48336032e98008a09dca4003805c7dc006a06c120007208005f30487d480b6084ba15000190800c08002f50a7c98806403b670000c01ea0800080840b8001c1821300002179bf400060252800090081dcf30008e0802a7519ac0030057214001e081140b000e90800608008bf8370c480a2080015b00abe080360801ab901b89c805e3d85b801c8080a673002b3885280804207007c68810204ab740002080a03f002b30805a080307d000c2c800613f5b000460804801001644806e504448000c,
  0x80042d01ba44801edb2310001211994c003c080002b0800035775225000208000c1080015106c2f100520800679007fa4801204d238001e0800745008dcc802a080ed8b000be8803c300ba0004e05706c000c094704002a0800b9b975fa8805408068ef00d1d080b408017a5072108802c08079b1004b70806a0806e3300168c806602b11000a802a000000208007b50aae24800a0fb478003c08008e9087ff0801e080031d00ce0480c00800fbb1c529481523e2d30016010b2700024081417d001e1880243b87400024023118012c0804723015ea08066080138b002a3c80aa0801e8f086f00802408022a3101938801608003fb32f7e4800e172510005e0807f6d00663c810a08000490800071aea16102ee05a574003a0804bdd0029d0801a0804a4500263c80460800ceb003f90808c08043e1001048811208045e3000d1480bc025454028e67454000c604f52c00700801cf915fccc800877c0bc001c,
  0x86a8ef00002c806c081047b001e4c80060827571000088802202cacc003819438c019c080008353a87c812608339e9000060806c0836bfb0000a8808c6f62f000300800a853ffc5081720807a110003fc803208031610395088070080017f0180a8802606f824001c080060d2a1c2c802c08089fb0002ec804608066b9003b4080560203840018481d3c00160961d1900001880420802f7507470c800ebc706800040803191066bd0803c0807d59002fe880180800713909ca88114080062f012540805404a958012e06eaac04a40804f85000fbc800c0818ca100014c804c09a4340062087400024610a02c006c67c95400160802bbd000690801e08004270d05fc800808018670455a480100816669000174801a080069d0068b0801c0554b80020040bc80070080baaf00088880260225ec001e7d3ed0000c080d28b0019b880b20800829003d2c80080532c4002e080015b00fc48807e,
  0x80524b00d604806c5e5c14042612cb7800040800f25027de0802064a960001e08004075085d480280811c9b00030c80360ba67800604cdda8001e08075890002948018080ee49003c9c8032080644f001648801c080090719f1a08030520080003607c1c400180801a2f00087c80200801a03000c1c831eae46180046086e4c7000174800e61054000421adee4007008014331086b4844c08000610706ac80f008003ad00ffdc80460615a800081be9d80004080004361a340801a08528dd00014c802208012cd1936c88060b5b9a800360809b930025148038019b94002a08174890021e880ee29469c00361699b0001e282fb4001a08011ef002ce08010080023b0b670080140805315001cd880589e67480030080003d052e1880120800841126cb4803e080e52500110880280a7d78003c0800d1f0826e0800c62e638005a0803eff00b8d48164035a9401c8,
  0x305a4002a08000b508001cf07af790064080018500a950801a5192e4001cc8fbbc001a0803f5f01903080046d27c8001808011630bcfb880262a0b5c004008008cb0222fc803008000ef07910480a2026ec800606ef0280066080096b001fbc804e206ac0004812e4300048047b2000440381e8006008006070153e8804c0806965000240806017ca00004a0d61fc008808004bd1d20a4837408003770190f480dc07428c01700800d1f01853c80be080004908001b726a4e100300800851078f00804e08089510002dc804808032a704ead4805c448b7c00420800dd300135880647e7bf000e01115900024080af090028a88046080102500435c800e025be0004e0800ef900224c8022080788300414080067b53f4000c1001517008fdc80420800377007cc8800619f2b400b008005cf02ffbc8030080974900028c8016079c20000e0808153003c1c801e044438001e,
  0x2bd98007254784400220805a29019b308048100000b08000e94ce3010062080066541d164801e08019db0062008012875f8c00760800d69005490800206aedc02dc0800f530dbdfc817404c304004c08015b50017ac802a0802cb70b2920802404afe800240809aeb000330802c080038f01122880040803d2d000b7080120800d8b23e86c802608001a508001c9013a0100160806b59000b04808409d6bc0026080c4a5003e80810608007cd0049a481680800443022b6c80920802605076a8080101fa16000b008000839ae70080040801c270371e880260e77c4001c080014b089b5c808a080042d009120801e038754006630fd6800b40b4ff000366cb9dc005608198670001b8801e08033cb0014b4800c0441f4000c48f5a400303536b404c20800be100eee8805a0733fc0064081402f0004ec803085c14c00840806f9d0173f4809e08006170d47588226080020b00d914800e0800679004f00805a,
  0xa7e1c0166554010008c080075115e84880b8080202d007578807e0800a99004d1c8002080013d19cd38800c0801343015cb0800a13485c0074080130d19ace4807208019970a8170801cdc16b8012008005179be038826c08005e71983e0820819ec90001208012b301242c8078080015b08001bb012edd00140806da5000554804003e13c006e0800c5b0039b8804c080008b08002b3032ee10014080058100288881562e9ec400d00801ca5154a7c805a0804fa5006e88800e08000bf0800251012cf500d8081bab10000bc80ca0802089008b38805c080207d01166080a0082c4d3000120801aaf5e0c003408015412bffd48014815bb40070251d6c00608365a401400805617000e548226081a56900081081a4080ac37006a38802abf3c7c00360d2e2800420801bd7001374800e080163d000e1880040de900001a0800bf502117c80640801387006ffc809c080445303ff84835602b4e0002408088eb0019788028080118100a4888068,
  0x804bcb001b3c80560800a7f0f16a0804608006d93d545c801e079128003e26ae6c00843b4ed4002a080042d00bb0081a8066810027c920c2800148f1e90006412550802540808c8100046080ae089597700005c80b2080064d00ed6080600800097620ee080b4089d5f7000018800c372c60000e080009508000e9342fa5002208017bf14ea40801a0f881c00180d336c0024080388f02d89c807e166138005e2027ac00142ada8400a608003770c7998806e080152b00f7e4807801bf4402dc080032b08eeec8082227fa0008a08004d5060504808c080564b01b634826a035720023208af3f300003c803c08000a328745480188000f40008081544001208040a30123e0801808000ef08001a506ba71002808022870094e08078080341b000750804e080035b0f834c801a04e820000c0800acf003278801608007b500291c804808023ef013c74802461ddfc00ea28959000da,
  0x19ba7c0028097824001408070bb0002448012080033b00fc688016433bcc00620801fb502e168800a04919400180807f1900b79c803e083003500068880068a17540084387514003c082847b000134806667703000a80800d3f4b5e40807068c52002e8073770002a030f0c005a19b1f800624029740036030538001204dc2400721ab730001807c3a00216081f579000f3482e60806179000c7880360800bcb0081fc800e080036d049d60805853c190000c03253800021eb4ec001808025ab001f1c807c080067f0031d4804e05d390000c080055d02d498807a080de5b0001b48024097b591000014807602bdd000a208853c300003c80500800161169c0c824608228650007a0816e080138b00622c807c42330c001408ba971000034803402cfac0024091e6c700003c8020080142128d88480060800c2f0020c88142081883b000c6c800c,
  0x8005bf08005db00337d001608006790049f88024080092b25236080140b7cf800780253480052080030106e604805a341f7000c0080132d0870908008080151106dba0802208001c9080024b00ef95002c0805527000d048064065094008605d6d000347365d800bc7761b0001e0eede4001c347484046e0800013080005313860100aa0801d35002ce4835802358c006c5b437c0042080e035002520800e2c7ba4001e1651780048100006d767438802a08026c9000b0c8028081ec0b00018c807808039bf000c9c8030238b9c002007244c001e06c3c8000608e187d00004c803415cf840012090e10002c0802bbd00113880120838a89000064806462c7e401a608045bb007ca08006a9f94c006006eeac02f89460bc017a0820897000930824008018eb1d8b30800e179bdc00a80248ec00d0080109100ae3c80660803bf5000ac88026080637f0038fc800c,
  0x80060d06ae5880640804c0102187080243892c8000208008ad00256c809a08d3855000030803608939e90000548090b8044c006ed8c29800d00800821003138805028485800640800bb900b9a0810221b42402a208002c50bb118802898698800620811cdb0025e480520effa002d6082939f00059480a4080906d0003a4801c080d415006cfc80260808bfd0001a8806008194810001488024080335b06ed2080727a51bc001e0800257a0fcc0804e0ba8cad0000048010080707500225c808c0800ad9012e5480ac054f240062080cb29003fd0801808a80cd0000208070080015d0114c080560800de5001acc802201d670006c08bd127000018804e08006ad181b54800208003b90110688064081e67f000e7080662ead3c03ec041bdc01140853173000194830a0800449049a1080300801acf0379b080a8080018d12e28080240805d5b000408801808292b50001f880200805a9500e58880480a4048000c08016e502ae208006,
  0x4008801920763c400fc0800c1100203c80b4080f01d00028484aabe2c70000a0801b2f0069fc80060802ea300213080180850f830000c0801818d7d0005a190344002a0801de1001f38805464d82000180800f5301ccb08006080157d0dbf3c800c080087104be4c80962680e0001201bcb4001a0899c8004e01f204003c01c8dc0052080881f0001b08024080e86900124880304cc03800320804333003dfc80543a5524001c0800827009d4481380c35f40048247914003c0804c7300b124803862beac00580847adf00020480b40800b570027e4800208000c508912080ae161eb4007815d01c004e5780380046080146f006d44803802fb1c001808001f3114c6483480801ddb001bc480421d05a8028e398e0c00524d9fe800560803835007e04806cad3bfc001632abb80030080013300c2b880560eb7a40012,
  0x2a563c033001b3f4038a08e4b7b000028804e0800443069d0480ac030cb4002a317100004408001f36123f88036080c2030001dc802e2000005a416f080180801f39000a80808002de80002e0832a7700018c804208003f5015660801e020394000608004cd006e28805c08026ef0007a080a2038f9c00100611ac00ae0813561000ba080060804d2f03de3c80120829ca1000450802020c830000a080020b738bc480120801bd70553c88036056d8400480e322c004e073560006e0b169400d208070790057a08786086405d0001e480060cd0e8002801e8b8009272c554001e082ca890003e8806408053db02e950800c0ab378009607e8dc001e100000d080008ba56031005603bec400100806ca1000ef4801208013f9025020801e02c454000208006df0072a0802e080565d006d74801e086ab2900007880181e21a80044be6ff0010e0384ac00c6,
  0x65f1bc038e6f33a800d408016ed003a40803a0805dd3004344802608000a7027e00803c0199b800040800335080059f008581000c1c25e8003c08107f900027080060806803001914804a08029e300095080585f08e0002a081a5a50002ac810a0800d1f07d9d8817a68c3e4005a08004930035508082080169f0511d4805c08058c7005b04806c2361f4002a0816d75002af880280800b51003b8880300316f800180800c41005b9880d8423d9800e008000ad08005ad03099902a0083a37300060881620a2fa400701e396c004446d2fc002808008f51a32ec804a11eeb8004e0806887001a2c80160815787002ac0804808000f10d3ad08030080042707f0b08002080258100067480280802d1d0048b48060084854d00003c8048042b4c003008000bf080017f0fe395002a0801525010ea8808a08000ef7cceb481a608001d302f4e880460809241000324800802119c000c0818311001ed48042080074b00b060804008003cb055ce08092,
  0x800abd01ad00807808007610a4430803808001a509f3e080180438d0002a080041907f904807c44574c003808077ef00ebb4804608a6d802c609bce63000014828e765c8000763da604005c083c3a100004c80220800617005ef8802a0800d0f001644804a4b931000366ebc24000404235400a2080038f014178818e08032f9014a7c80300813f3f0000dc805a33b8280016080686901da54803273784800343b06d000060801ca30007bc80663f78d8006631bb9401700a8bfc04060b2740005608046250009bc8004080005302d8dc8060149d24001a08010af005f9880300680a80138d13e78000a118c7400360c142800140815f230010608006080ee0f0003ec805e08059db000af880020c46e4003c0213f40040032004003808295f1000514804002033400185e79ac000c01c32c00140289c4003c,
  0x80bdcd000fd8801e544d94007e0800acf029220806808fdd000109c2f70003e1ea004003a08023ef01f2c0800c080291100b9e88002070b7c000404944c003808541a300005c803a090c085000018805a0edcfc0006080076d25b82880180c42d8008c080356f006190801008256bd000510807a083243b000154800426ac6c004208019490044708036081dd9b0002348042080013707116080540465d8009e080181d0dcf9c8084081aaf700034c803c514fcc0024080028302dc44800a08165010005a0802a08a2abd00009c80480801da51644248090122f7c0072080b7d300064880a20800d69108a2c83f006e70c03020800c611b0650802e02e65c001e0985a6d00001880480804b77004f38801408006bb120e8080040869029000048804a3864c40004080028300a13480500804531013694802e075ba0002c0800f0b002ea8803003e3c800525cfff400080800305004dbc803a,
  0x122aa8002a092f24d00000c80322098000144bf0d2800880800209080045d01e5b9010a1264ac0318b4d6fc0058083c81500003c80321a95f0000a278274000e6bede0007e080a98b002d64807210f700007c80ab280018368448001e0808687003744801208001df7f0788808008049d300062880340802d3b02625080540800313080043f01144900622839fc000c0ddb0c00b80800f4d0010bc8006997dd001404314700024c5168800f001ed48008e8ae9c4007408a5fa300005c80340802329007a1c80025e0f18004c080661d001e6081220241f40582080160f00dad880100800c070023e8802c0800e1d001520800a0a5e97100000c80420800287008988801408003b9062920807c08020ff0008b880542973c0002a148fbc00420802b7b0007f8804a2d8bdc0046080247900085880123dc77c0006080259f0151388056020654000a,
  0x802f81070e548194081cf01000f94802201ae68000e0807a5900298c802a18cae8001008006530118c8802608155fb001bec81d205fd78027608031ff002f7c80ea056e0801e010db38000e0804c3300d1cc802446778c0084b890fc000a081ac6900214880020803c8900529c802a07d06000b2080e6390002f480260806bdb001bd080a03ab8d000b626cf6c00460834c31000048808004c3d80064463a70003c08002930090d8809604de2c002602e10000542e1f6803040802543014250810a08006a313a7a480b20800fb5001ed8810a080aca900047c801c0800b57017514803e0801273112f30804c089d18100007880d2080017f07acc480aa2dde8000127d113401f608019450bdc9080c80aea60003c094f69b000028805408458450000408094080166d017c8880026d295c004e0454d8001008b448b000018800c08006114ac040802a322e6c005a,
  0x2eee4013e080022313edb08026081456f002b8480a808010870146fc80220838c270003308026080cf070017fc801e080007108000df18e9a9001808155d70034d88004111690001e080031307bbac800e6d62e800101449a8003608015370036e4805608003ad003c408022081babd00060c80b60801529000d30801e0871c4500005c80760803551000768841c080017b07ab308024073bb8002a0800641063554802808003d101242c802a146730004e08a4ae9000024801a090c3c1000020800c084cb110001b8803402c3a0001e9ab3b400020829eed0009208024082d4d50002a8801cad68200074210ec800060801381002b0c810208000ad121a1880be080006708000f123583d01eebaa9d0026e02406c0024080003d08000a70558fd0012080015b06edd8805a08042d302d60c800cbe94ac00fe08002bd189400802e08026690005dc802c02f9bc00600cb3a40012080b14d000ea8801008003c741e008802c0a58f00106,
  0x85f9cb000028807603c48c0078148ac400aa08013490012388270080e401000128840208001a50319e480062846f800042170e0003c0802ccb0015d8802408ab5570000608042080ba4100434480200800829006184808e34f2000042529194006608005091679108008039b200064080015b080034702b09900780823ac5000168805a0804cfd00308480360dc6080044cfb14000120800503013b14803c0806bef0012d480d61409b800500260a80030080565d0074d8819808005ad1e6838801cbdbe500050080503f0068f080043e1d98004808029bf03a2a8800820c648004c08000e3400710c072097764000c0dda3c003835848c009607d3480040c6bc8803bc24da6000048df13800e4226bf0002a45df5c00b008001bb125d2c8082080017f00aa28800e3fd85c003a080eaad003e28801a0224a400100801169001e2481a4,
  0x804a7d019a64802608002f9005c78804c0893b45000030802c08006ad2d4e588196da103c001e02ab1003d8080147100a0e080b4040bd800960800cb302c70c80a4088e6df00003480880cb5ec0060080afcf00131480320804f49001b70809c080095f25e8d880b20820d590012cc8066080050b044b38805009586b7000028803c08002a513e250801e0e888c000c08026c301de4c800c0806f65001a14802e1f8fd8001e0bf0040044364474000c1800007664d74808a0800b290038c8805a73fc4c009a086b491000090800c203a48001e042ec4004e080138701a10080560800d8100334c849808046c701146480c4080599900c33c818e0a798000040a8468002656219c005a03fbd800580829f80038084f8e50001d88058084db8d00004880061c911c002408238e50006fc804e0cb8f8000c83d360006222aa340016ca9830003825e2c0003c,
  0x8000c504fd10804a071a1c0010056a8400621660180094027c90000c080cef50004c8806203898c00d0080037100ffcc800e2faa28003c01a7800058038130015e08064c900049c80fa08313ed0001e0817408041e701aaa880480805c0f006a08813a08020b100176c801814446c001e0756c800160801b4f03201c80180291fc00b00800b9900c02c800408002950062dc802408001850800373038a0d009004b2c40066080058f004dd082b42e0f5800e2c2781c006e0c2a08001e0804bf70067948144057c940106080161301d3288032dadd84007c1281fc007e089f4db000060800e270b2c007099a3a400260803cf7007ce88136380afc003608003473604808080b60f800004080619300649880b008019790e4ef8807208009fd03e384807c8453f4001e0800071029a0080200803a150088408054080650b01c7f88102108e6c00d0,
  0x75c0c00ce0806d3101ee90800a08074e100093c805a097d683000018800e08000a7080051503e45d0010080055d01dc4c803201aeb8001823eef8005a16b074006a08003774721d080123b3a5400560801e0100dd808004080021d20a048809808033c1000da8801c0803f67002eb08120122eb002240d12a80064080def5000240805c23ecb8001e0800b1b0402a4801c03da9400d418dd14025008009490240fc801e080023904395080660803e0501dbec8030087ad4002608006df00aac88090706cd8001c080076100e640800203020c0030c64d2c000608003c7006010801801c8a0008a27806c0046080002f585c00802a02859c005c23870c0096080a64b001538808208245ff00051c80300818f3b0000cc835a08008f9a1e23080360536ac000e08006a324e198806408003df0e48a08014080028d1b1b288192513de4011a080013d00d36081c808000d3045fd08010,
  0x53c134001c2406e400181b630c001e0815221000240806c080002f0547f881200801ad50c87a880260802cef00136480e8080025100ba54803c080043fbc898c8014080234502795c808a0809b9f0016b880360e8d24008808008a508ca0c800208024cd04bf288168080609d0051b8804e0801c33000fbc83900803ec50100cc84260801319001480800c080023b00e668801c0800035080020b0c10b1001a08088610074448004364c44006069ff6c0024c6afec00122f98980062083818900008c8022081cce70000c08026262bec001e0800aab012128804608671d100006c803008098bf001914803c08000c50a3584802a08001010853808002051f74006c08002950638fc8052a6b600003006876000486b8e90001a080a2bb001edc800401e33c0012088c87b000030804208005991266848524023c54004059adec000208008590fb860802803ec1000d23f915c00260880a0000a,
  0x8000c1018c1881520491cc01f00805c2900c50483380803d790070ac802808002dd36fd8c801a558880002e08174bb0000b4804a0800c5b1616f0810e2fe0dc001e080111527ea28802404d030000a0800cf15a7044800ed345c0000402284800c204f0ac003a080004f89364080a808000470800151418dd1006806d0a000460800da303a80c800201de30002e08007bb008214818008088430026dc800e098f38000601e214003608007eb020c2080043236e8006ecd7444000a01ae38000c084bee10000908032472f3c005a08008270097d880f40806c970003908020080042716da508414080041b00e57882b008271010002b8803207516c000a080025f0453f0802028e050006a08005b3002d3c806208224ef00077880060807ac003a08020470099788056245e1c007e0800251295f70804601c3d4001805a81c00a20800d5505523080960823dcb0001a48020,
  0x8004b100b9c880282de4480012cda9f4000e030a880048136c4800181e0748009a08001cd01203c800818923c0034080785900b994812803164c008e0802f6f01cd4080867f834c00180807bf1007afc805e089787f00004880060d949400320d283800160803a4b057774803e5fbbb0001210000294ee47c8058080022d018c0c809004d1540078571bfc014006e3cc00a2086f8b1000068815008bb621000028802808002c50cfaf881b608007ed0fa3ec80e00804df9012fec81d81e33fc00242dfb0400e40808fb900024c80980c23bc004ea3ef200060083b5930005e0803a08075fb00906c800c0acb9c004208004d517a930802c0801433005038802e08d147300003c806e08008ef002f80800a3fd98c00140828ac009a08217000421220dc0008376c940034415e9c00360804d0f0002e88014081d72f00008080c4,
  0x80016702c808802a1cc0d4001408025ab00083c8042c027c80040080ec4d004f088030080538301ebb880a208005b30107c482d8095b587000014812c08011c3032adc802808028510cc90c802a0802dd3000888806e08bb1b300004c801c080150b05feec802c0800e3b00182c82ac07501400160801bd9052698801439fbc0001c0e3fb80086080028d080037700d2f500705510c40096080085f5068508150080144d0e6730809e12b7ac00a0099884100000c8020080f3c1005e4c801607c098006608a4677000054809208001eb0800305012ea901d418bbd0006a08070c7000f848044c0b654003408019ab04517480440407ec00580801b5504bd5c80320807a9f00415080be08001af10db14800e0a484800100802b5502848880120a959fd00000c80721b49b00014080bbed004b988070081268b001de8815e0b7f4c012608000d30c00e083e811451000200800b2d016030806c0802ce9008cd88022061af40026,
  0x1ce5c007c165ffc007e08001fd00ebe0812e0943c0900001480be1a1fa801b60826d610001d4803608001cd050f7080020801d890520fc803c080552b002edc82c4019a0c00a079fc140170080049d080077300503d004e7b0a30002a08073e500fc44800a29d2b8005448036000500205c0004019134000c01fe3c000844c7118015e23ab4401200226b4018409ce940024083660b0007748086080090714666080040800c25003708804e08009f75c73e4810201cb1800020800e21088054805417f86402680318e400da08032f903b258802a08003d120a2ec80121baa9000cc080215f0d50f8801e080cf790002a4817e08007730a41c0801a1af84c00460800133237a8080fe06ba7c00cc0865a4d000034800a0800aed02209880060369e4005a0800977010cf880080b6d38025e080c7cf0001fc8028085e8830000fc8006080043f14c0708024,
  0x80076d03e9f080060805c0f00105480044c1694002408015370025bc802a08003731ef24082ae08023590029748088046344000808001d307d39c804c08007519cb7fc801e0825ce1000090807e08001391618ec82420804f87000830800a01b30c009207a2b8019e08010a506703c80de3ac9c00024028988002808012793594188002040384004205756000700800c5b0d6ec080023d667c00460bf67000c6080154316a184807a0806863004bb082fa08026c901187c804c082ec4900030c804e08000e93366d8802a28c56c00306a8edc001e080456100463880f22cef34000a092d6000680800e75047b70821a04ee04020a08013af0069d880360812907000f6c804a075068003a120d2c00500800a7b01e0dc800a1bb16000080803a5100215080220803841003ce48074080a0db000ddc80c4080028d00ba3c805002752c003609009c9000010801005f310000e,
  0x8004810cb61080a8080021d041580803c080059900a1e8801e08005950032f4803c080357700050480660801a6b032f2880bc08000bf01fc308022080016f080019901ead5006002828400c20803631001a7881c21b68b4031808005cf018964800a080283d0009c08018080036d0ad1f0802c0800097080017f05495900280804c6700775880120800ce3047f7c800e346b68004c37c35000440804ec10068088046057b0400060802f81005430800e0807fb500205c8010080298300d5e4801802b6a400180ef4240096080055107ff38803c89ea10004ebc0c64003e080114508d8188094100001f389af0804e13092c01880a0ec4011a1f31b000340418c8000801d8280006081d0f900064480340800b6f004ac481080a9ee40042080008b08003b9094e31001e080004921d20c804e08040670035b88192080033b00d1c482e2040c5000383696e00012080013900e75c800c1cda4c00181a07040042,
  0x8017410018b0802a73792400b40807063000754849e08129af0027f8813ebd896c00700827d79000c84806c14610c0002080033502e28080220800d85121104800c542acc006208008bd67f2e080220c0bc400260816f6100037080400800d4f064530800614a6cc0012080009704c9208048080001f11be308090080034700b49080540802c870053b880482f15e80014063bf000180800a319f626080580845833000090803c0801471076158816a044cec0072080a27d003800815441233800ae0817bcf0000e4811a0800d550056e8806054bf28005c6434b0001c080ff710036d880021a6edc006c07b1c400780e881401d408026dd01f55c820a080c49900019080340892680074080041b41cec080280800be1038cd0800c047ce8001803337800240315600020080ea43002ea08058285ff000c2066d7c012001d6bc00a8080051100c0948046,
  0x20f55800043427800062021bcc001006189c002a0802359009498806c08003b304daf080200f8110004604cd4c007a080490d003cd080340813b29000288801884700800180800509006f788002080b11d000e4480b808008590262bc806e08031d507b7a8802a080019905a62c80460800611003318801e08006410c231c802006c0f40064080d2fd000234802008762b30000f480c4080082700297c8086064ee000b808561c7000330800e0e73bc06ac0839563000474802a01c698004821f2b8002c1ef98000820800d810c7944808608003fb00491080061583fc0018080903100666480340acd09b00000c801e0800355222150801a51f374000c0b946f9000004802e08327310007388006080360700072c802631c990006a2b74b400420800b656fd368806008002a5188f58800e0827e9b00005c800a080056517dfa880e0080074b045e088034080d2fb0001e0800802671001b0,
  0x6540f0004a0804a7d002ee4802408003fd0922fc818a080001f0cea00801a080017f09c4dc80acd7187c01740804339000f248008152b64000692bbb0005a7bc4cc00420800191246ae880100801aad00250880b408001b7281e5081340801a7b04fcd880823dd96400240634ec009208039a1002288803a0800265020d0c804a07223000d808205c300056080dc080159b013de880921eebe4038e27e9e800180bec38006e962744006a085e2790001c88032142ccc007608251830000d88062080986b00076c800c080363b02839c805a0648b800160a347c000608001bb010950801208020a1003d5c80200801c55005adc8096080c641001ea080d0781b00002008000a308004c704eac1002a0808ee70015648016081d13b0000c0807e080006d0af104801e0801b6b0062e880840800ef90e82008092091147f000034877a0a43b2f000008800c0800cf7002810800a4e6bac0006080085d6ad3d08014,
  0xd4aac006608136c70014788046134b7400480826ac70009b4800208097eb003da8802e08221c900030c8048598af400242cac6c000c080009701c23c810408009ef0cf274804801e23c005a08008e9003b208058080001d080006bbc52f100a208002bd051e9481c812c9cc017c03e21c000a08379000380800a85436820801c0800949003f78804e0810be5000b04807808003c71926fc83e65794100042a5dff4000408024bb06eb5c801a080074500dc10813208028d500394481604e1e3c002602ed6000662e8124008e0a852800120817ef9001134807408260ad000094808e08006537149908020080624b0003b0801c08000e50236b8802a08aa2c00200827adb0001b4803601d2d8000a03cedc001a0806da501ab9080600814ad9000410803a08012fd13041c804a1b99380124080049308004cf00bd0102520801e3d002ed4825e05e9e0008c0800a1f005d5880240811365000dc08028,
  0x8003050800397018de901320800cf70046648004081fedf00086480ba082cfe3000438803e06914c000c122e64002404739c0034080258d00381c800c08093190001bc80320804c57002ba8808a9360bc00b245e7f0008408016d900a548803c01c470007e0877c17000114832019ff4c014e09ad4e7000018810402fb90004c1315f8002c09c8e000121c9b5c00340802bfd001b9c80a2080096b0c417080ba08002ab0b6f1c80a4080406700122c80220807d450039f0803e0803e87003cdc800c08005ad00fa6c80ac22e5f400f61036c800260800a99001e2c803c080a2b300040c803c080622101615480960801b590d1a5080281b0600005c080092f008ea8801c080230b0006f080180800bcb91ab208060d0e720009008001b10b490080560922371000044838aa199c001302809e0005c1102d8000c022db000460802653043d4c806e080145907fa188016049b6c002c,
  0x80049336cb6081363c9b1c005a0228c000866a10cc00166f5aa800960801a11093e64804e0800cf702f7c081560800025080010f0a8d5d00500804fa90004048024089d1e1000064809608011d7013880802808001b10096f0803c8d8808000808003b92ac83880de09697b3000014844a02ab0800c43c64b0001e02106c000e0803f5f049298802808200b30001c8800e01a404003a080006108000950a9d590002c3805400062eaea8005406a2a000240a1007300000880600800a63048e78809408006178b05f082d208184450000a4802208039ef000828808408229370003c08014080094d0089a8800a1992cc004e02f358001408001cd62ce4080160800bb700da348248040564005a080122b0016f0803a08182a50000cc801e08004c70e25608032080096b06e9cc81682c9f8c009408027b90061bc8350080269b00b17c80660d1498003404af7000020230fc00c61abba0000c,
  0xb089b80012080009501c8c4801208004b1218fe080941113d800320809241004bac802203bdf00056080a9eb002b6480160800aab015888800e5e8dac00060907461000050806c0803d1b00bae880b40800ef956aaf082ac050408006613a7bc0010bdf81c004e08245390000908066041e7400440800f5b07f39481ea0893f290000a8802c08006f1029c90802e07ccd4001a040ee000220800427117d1480ae09f90000420807b3b001c1481880db7cc016c66924c00082c7de400880802a8b000bdc801a0c17c00096020794001e100148002839586800260c9265f000004801208004e101e0c880580804723000dc883920348bc006c02f56c00280800ab50ae81c8032080303b000b68808208006df18b06480f817bff4002a08018a70095b0809a1099a40086045c10002a08000c10800139018a4d000a080753d00070880480800a6701027880ec,
  0x6956bc009a080269b0a7970801403854800fa5592b400240cbea4028a0d09d8007026ffe800f00800053083b08814c08093d70014c08118134c10008c080038b0faa48804e0800ed50c6fd480961567100022080534b0008048024080025708005b3009025002608004cd00cb68800c05fb400018024670005806cc6000ec0470f80016029784000802a1dc002e6dfb90005a0746f400960cedf0001a0800047080033503d2d50046267c30009624de84031a07f130003008004d57a9990803406e0e8000604f59c002625219000b4080b6e10016b8802a04ba640046024f1804c201f95c00d8080c253002f4c8006027588002a080044502229c803e08072d7001358802408231d70010908016081a9750001bc8006080b82b000948800208010f30021348066080010d02d0e8808a0802ce3008a5c805e0804bad00583881b8,
  0xda092800504e6ab80046d649c4006608047b1000e10801408a6ec7000028808a20c0cc01da0e0c8001c8080015b01a1b08052149b8c004e0800ce30102f08056080110531bb248042080009d024b80809008001e7280720801802ee10001008002510e35b0807208b8621000054800c030624000c04c68c001208019b10e9fe8806208035bd008474800a0800607002700804853ab10003e08223910011ec806408035810086ac80662f63a0000865039001c0080410b036e70828e71310c00c6019ae80096081ac1500009c801a084481f00006880f6164a4c012c0809bc500064c815a0800ffb00717080182674200074080326b000d48800c0800dbd013d608064037608008c0a4e40001619aff4000e08defaf00003880880803aa500cdf880620803745007a5481001efdbc000e040f480010176f580098080033d024d88801c08013c3003f00815e,
  0x831e1f000084830008002f5182acc80262668180006083e3a700013c802e70260000080800871016570800c08000df021ea880720800c6d00ca04800608019151898688078084008005408018d7011090801008003f500ab90800c080042d2608c880620cb0fc001e04f448001e1a5054000c17f7ec001e08090250007e880303202a8002a49a75c004604fab8004206d4dc00240800335039da4803608017f3116df0804a0808a23013d24800c19ab9400460800427479718808a0806f2f00090c81ec080017f273f84841a6c3cd800560800493006284806c0200d400607c58cc000a071d60001208005990cccb48030080042508004a900eb15009e0800151080026503faa1000694ec040030082874d00079c801e080a7fb001a98800a049e0c00204b80b4008a01ed3000fa23ca24021ecd45a0002407cdf800300802c090056a8801e0801b4f001da4800a,
  0x8217f900015480047bfedc0006080001f0800059239629003e43c9b4004c04c9d4000e0c0f88005a08067c101616c8042086596b000040802a064e740028080080f6f822c808408034570023ac801a084d9050000e080180801253005bd0803c080045d00f458808e0a4d60100000c80da14687801ce7a54fc021c080def500217481c20292f0010208148af000b84807e0800a310c62b080040802027000a98801e30c84c001e1048b000c008000ef233fd08008496c0000167cc53c002c081027d000d1c800408001b108003770169d500ba08006559daa008002020ef4000a0cf828006e0800e1700d37c803c080177b012e6c800a08002ef01ab80802a1437540008084cee500035c805e080008b036a2080720800d2d004d4c8002080028100f2f8807808006ad374df8802a0800be9687efc80281a466c001e0804091021af8800808000ef0311c88082383844003203b8300078080003d08003970805c104c6,
  0x800d850044a4805e5e4bc800380ae282d00000880480381f8003c3784d0001c0808cf30010c880780e6688007ea99134001a08082b1003cc8800a08550c0030080008b03680480140872b9f0000a480dc0901a7f00005480020803ec3034760801c0800301021e88800c357ff000300691b0000c02d70800840800529432f3080960423b4003e0800b1ba40a0880220d08e4000208002690060e0802808032cf003ed08032083a23d0003ac8058081190500153c8048081a6b3001fa480a22a1788001e08004cf1695e4801e0809581005c708024195df8004abbc864001c5f616c0044080b173000cac800414967c00240a1f4c0006021558003c0800bcf1335c0805a10b0fc0012051cd800c677390406bc080036d005314800430768c000608000f1c8fc70804e4d460c002ab2f26000120800493123f84803e88d0c00042,
  0x800283a56930803008007b504e930800c6ae3780042044a3c001a063700004e0806929012a9c800a089c01f0000308002265694001e4c07b000120802b8d005aa48012080076100845880de080044f00384482c208257d50000d880f00800dcd002fb880c00801ec100151881920801ff301688480b608c7880058839c2800120800955275a24801450701c001e0800db702f4e0802850e650007847bda0002a080074b216c3c806e0d33700048080016f08002ef046ca100189fae1000f027e410007e1eb114019e38cc6800e808004ff059e9880780b8c680098080385700fb3880a65945c4001e0808c7b0029a080fe46e16c007008003fd0069fc806c06966c00f80801307027614824c2c55dc00602786ec006a0800287019230801214e0bc001808015050a089c80067ab470001408034af00150880c027f35800e406290001fe,
  0x7a1fc001808011f5000eac80060801357016080800260e6ec00520800de700cbb8801a080026b0082b480340da1840030084a21f00003c871c02f7c4000c0800a7b00e39c80104dfcf4000202d208006452c1a00054116f58006813f07800040665a000320802f410971d480460801f39072a5080320810505003284800a08bfc8009267937c005a4fd660007008000973d3b00802c0800d8117dd788072081176700011c800a080217d08d1508060028dd00012080157d1a94548030080155f1c4f1c80360800043077400803008e02004ee18ca24000608015d7000a28802a083dd9f00007c840c080f25f0003cc80240803b39000894801e08001af08a198801e09ecf6d00000c800e1d88d0003608010af02792c808e0831cc10000488038080004708001b122b5c9000c0939a000c408183970000a8800203a2dc00181bc2140006039698002208020b100d3bc8012,
  0x80038f012b8480780803b03001dd480900804333000364800c01b35c004c0537b400300a0f5ff00000c804a080103d00daf8801e0cc9025000004801e0801951029f50806008002d70070f08106080043f970d4c80200a7d5c0046052578004e679b0c00180359ac00622876d8002e1e741c000e0818b99002150801008036070004508006080a17500bfac804208000fb01e5a080120a3a70f00000c800e08ae289000020805a0462dc00ac6b451c001e1633f8002620aaac04c0080048b00f6b480b00835f83000314800a080085d00f4c882180801a4d022b28800a02a24c00120803c29017a9080723b769c00326e4ff8000c4b20500022080100f20d174801a08038d50004788004081764b002bb08020080146b00e51080220890ea5000024801208012292510888050080387d003dd880f60800853d93094814205fe380084292e90002008017950039708004d40b680066,
  0x81824700014480240801d7500cc0c803608002d700cba080785c73f0007a03160400040813e9100011480360b413800383391e800100802bf9006f7880420b0acc00301d15f400140802a6502a2cc80040804561015cb480485751cc002c025e5c021c08027b30158a4820808012c100ceac802ccfba140016088d4250000308036081ecc7000354801e0805db9000558804808005510e6b68808cac7ce0001e56287c00280820c5300120c8036080029303e92880081c3cd8001c08014753755a0803e080898100181480f608048a100fab8809a52f2e4010208000df08005cb0111c100120e625c007a08012bf185c6881ea0802c5901ca348098080010108001f301ae6d0034267bc40014080928d0059bc801c080238f00522c8006219a50002c35d68800f6087f46500001c82be080029308003370081b100dc08147910008e8800208008ef47a56c800a080009d037440801e080a28900015c803e5ca0380036,
  0x132ce40024080261504bc24800e1b96e8006a0df914003698ad08005026511800e20804a8900285c80d80802897010d4c804408039cd04b8cc801809688d700001c800c49789c0028784014006805417c000c1a532400c02b5ac402e208003474906d88034080a3db0015608026086c2c500017c81564cc35801c208002cf0498bc806c0802ea50332fc800474d1ec003002acb4002ab03cd000380c076000400800b2303ada080600800067051ae08014080098f0b1ff88004080c1010067b08018080022323c340801e08077d50003e4803208000a708001eb0279a10052da136c00c008000e308001f7013aad005a081034f0003d880200800607003928801c870bd000c00800c2f62dc30801855ff20001a08001f30bd71c81d40802cef0084ec82dc040f0403480820063000164801804cd6c000a080011503f6a8800c080001f1f04a080540c24a800060b7f84000c,
  0x801ecb006d90801208007e14b305c804608005d16f4e60802a0800d0100207c80200e0fd4001008002ab6a6cec810429557c00b2080050b077d00809008000b308001d3162de100aa01cd4406520261d800020804801037c3480466cec2800060809e5100027c803808053230038e4800a0801cc90f3588801408005fb061d2080d011430000622a95a4006c0802b6d00075481180803161007524802aa316a000620800f25002c148066080016171f1b0800c0438e8003410197000060802f0b025f4480da0386b0006a03fd8c00380833240130097312900000c801a0801b250121d8806408008a5004fb080c2080a23100851c827c61f24c00dc03852c01880803be100095c800a08002a5013b488012074d9c000808395ed000164807e0822a2f00009880120a1b0c00ba10000250c6f50802808002bd0800425019e010042080025f0415ec8030081519700020482b8a8824400ea081cbc7000af88006,
  0x80ba2b005ba480080811ba50000ec804c0ae6fc003808001c108e774804e1d93c8001691a24400781f50cc0036b85360009e08000e902c8cc804208024bb0009208006193a54007c08003c74dde9484707f8fac006483094c00da40e7c000e208007370f03548018080111502a5c48038080900d0045f4805e1b6420014c087dae9000158815a080069d077844805a08004cd008520805008002cf05e100801208023ad00273480061b98f000b8080148d0280e0803619bbac000808003f506f7ac8018314c7400060800cb5005708806602cb0c0030135e0c00460803a2b000870809e081794500083c817e080004f08002a1076ea903ba16d3f4004e131778003c080849500303080500800dff00a510802a01c66c0012080b9e700522880660cd9e4005808001cd039a14801e080187d178260800801cd90005208e614000809568c0012a863c80054,
  0x270398000606a6c4004008000652add6480b02abf8c017e0824cb3000e1084fa080040f13a8348294080065500245c807202cdb00018080011b0b48808016374fdc000e0b15283000008804608000350962048024083721d0002648006081843f00061880144d28d0006408002517f8348801e0800e4b073dac801801d6ac001a0806b59002cd8801e02f24c000a0804159007878800e08002f904eeec80a00800577074f34802409b604004e08001910800355056b990018080009d0591a88038337a18002e0254c400e00805945005cb4858e0a79e0021a0803419059694800608005f300e0a0809008011830549008048080026b00f690802c137578008208105670005c48006080044f007f088008081e7150008d880220805dc10004bc8062024d10001c09594ed00001880860803b9f00077c801601b180001a0801163013eac8028080132700189c80540cc9b4006e08ada800120804be500aa24801c,
  0x8c78c005426ebf4003c9bcdbc00220a969800320871f1d00002c800a01c77000661d24f400ce08003b900822880040803dbb0188a080448addc80060027f680106080229f000ce48120052bcc00cc09aecc00480859acd0002f48018081e9250005048032c75df000420801bf7025d2c8012083712f0000f8804e251ad400280802c8100899480aa08006fb019438803c08046a9000b9080180804c0d01e080803609bfa4016e08002810082a881a80803dab000918802c0f877000fa0741fc0096080715d00183080020483c40064081ed850000e480ec0800727003854825808008bd002b0c81ea08004fd082758806808055b70018288028089b380038238b88003c08000594e41c0801861e5f0001c0a2498000c08038e3023c4080ae0808c270002ac8024247cbc00121a70d800307d5578005c171f20013c0834a890001088068,
  0x80a09d001d60802a0809e23001e9480240839f31000494805e480e8800a8080022d0ef53880c002cf5800f2081708f00112c801c0548dc001a4db56800900800859167ea880520cb0c4001a08391c1000050807c0804b6d037e188032493804001e1cd098002436a9700030130eb001680803f37000a60843e0916e4004608001af08001f7040c0900081b8608004c08003b96351908002082049100035c802817ca3c001208b008003c0802849036e408002080009501fdec800401eaec001e02bf38014a080109d01f59c804e080244d000f188038149738007c08006fd8b7e2080087dbc7000b24194b4000c0800aedaaf3ac8030080b0bf000264801a080037721524080542705c8007805ef48017808126f70001c880620801369025acc81560a2088000408001858856c080540802a6b00271880320359d400fa2cbd400308cf02500042,
  0xe892c016220524800f805bc58001612d14c005002ff740132080033708b858818a0800683010c8c80e0080d3403700e09f400380801e0b008ddc805808037a90050048096069dc80002080235101530480120845431000290800c2e4a88001cb2cfe0003002b20000480801b590a833080084352600004054d9800560800d3d25428481ce081d0f3000490800c01bb7800ba0800161cccfa480ae0a50847000008800608006412b334c803a080076d7a6dd88018204fd8001e08580c00022a4ef80046057b64003608004cf01d7c080380239500108083faf90004c0802e08174290000fc80560801afb00381880400801bef0556c8801e08002cf00d8b4801224f4f80060084a7250000a88018080048b0042d883363674ac009e0236c0008428328800fa03c06c01da08085db000270805428a538000c080121d0074708038,
  0x3e814400400b4c2400421ceb580018c05a48008a023604001e08517e1000078808c18e5c001cc08000110df548836e0807ea700e5ac81c20ff09800480830e230007a88028080006b06b238c00c08013270016b080060801e49083a6c805408002b31c6224800808005a7002ef4803c080cdd300166c800a08000610800233263b810050080075700c9e080a8b48950001663b9c4010208470e1000060805c9a2568007003d3c8001a0c3c7d700000480240806593001b5c80821bcdc8000608006df011ae4800c0c5394008a080024b02bc50804a08009d91d53b480580800b1501e66c8032084137b0005088160026bf8006c99f3f004225058d401300800e57001adc80420802a8300ca088048080194905e36880805309a800040800aab02b3508032080e31100047c80040e6b4400fe08058f901847880060803a2b008c0c800608000ef040c108010080927d002850800808009fd00d8208052,
  0x802f0b00502485ca082483b0000c880782682e800401c2be8005a0800bdd66f7d4800eb44b08000c090d300058080010f150a80812c021d0800ae1605540014080050900fe6c800c0865b6d0000a4801e230350002808009f57c9800804a08a2f7f00002c8006101aa000040864d8d000228804202a45c001a0800089024d60800a08034a500cabc80440c5f2f300000480420801b651a6d8080880804819018ab0804aa9738c002e08020c5115080801e0803b0300828c8066045828011a0803f3d00057c80081e720402e004ad54021e272ba800900808f4b0002d8800a04014c001444abe4003608f1700034096078000e0dc45c006a080010f01d628808c0811e3d000a00802808009350800955001b3100322c707c001c0801cb501812c807423d44c017a044828002a080052902a8a480c60801597009928800a0b43b4003e15b2580036,
  0x8037f100dd7c8044082b6850004cc80a00801459048174805a06d4b80056080127100189480ae0dfa00006a080033568ef74825201e13802160490ec0008035e6c006687d880009608004d5003f1c801c0800eb905391c800e077e0000b808112130005d080b408080e1000498803e043774000c0800b030cbb9480240804dc9000374808e0d683000260800d8700106c8004026544007e080094d174960808c037f58016e1067cc033408041f3013a3480ba0805fc5023af080fe0800e21099efc804e0801a170500f8810c63e520004808004e108009050035d100b408001a30b7c48800c4d955000089abc4000c40851a5b000198805c0800e8700910080400800095023b80800e080d315003f7c802a08715fd00005080300807381012190800c080010d080015d1ad2690058086e68005a33945c000608111350044b880080801039031078802408000970925f0800c080b1e5005fc88004080aaef0041d0804a,
  0xcce38003c1a06f000be096e821000024806c7b7a6402c6080e4af00091080900396d0005408164170002188034080006b221460800e777b8c003c080246b003c74808a0a9b77b000008826a01fff4009a08020a103c510806008000c1042f9080301ebd900038257e60001e0c4844000401a67c000e0929c000c40c4c38007e080259d0c04ec80120803d430005b8800c0eb200005606a7fc009004cbd400a0080044f0081fc810808000c1080011906b70d0122089b60020e0ac35db00000c80440805cc30008bc802e080043f017fa0806e08165f700023c801808021c10ae33482b008034c90005dc8080080e94b00048480167a4018001408002b3156b20803a08011a700cdec800608002a5032ca080560823e81000c94801c6270fc00061dde70001403af88003c08008ad002b90801c08003590271088026329efc00120a2598002a36f40c0028,
  0xb6de70002a080076d010e3c81742f643c003c52cf44002a083405700004880f608001f730dfa480a4080624b0008a48010044b74005c0240dc0012080f367001298801c0800d8d1f0f20800c0a5528000e34ce94009cb6ed7400ea080061f13b8e0802405a578003408007c3003090809208002230800295045af5005408013ed0335748058080205f0724d480860802063003668810806ba6800f60800aab003b8c803a5887f8002008677210000f8815a2f12dc003608012372845c8804e71c874002a0803c5b0692e882040817ec3000960815c051e88006808201ad0000f8804639774c000801a144002a080025f0393e880460800649019c7480480b9b44006e0808777005ef0803a39210c0132080042514dfd881f818b6e800660801ca3004aac80086fc25c00120803a5100cff8803c6df510000a02cd6c0032080848b0004d8801211e3dc0036,
  0x80041ba04d0c80140764a400820800e2f03e970800c0895f8008a06c0cc00480259a40036b623c80024080008b09fd80800208f6d7f00004c807e083c80006612b90c00460806d2500250880866fd8dc005a3aa55800180820c93000728813008001670800469012f7900c80800b99018d288142080046300509481680807621006714802c0800c6d013c9c80ca08007ed08329880c601e95401880836a0300079480300808d7100070c8016080568f00672080f0055500000c0d59d80014160540009408003df033d38808c08002dd7f9b80800c0803dcf02504880120340e400123adda0007c081934500028880ba0801cf900086480ce75047800ee03a11c003808549e9000044807e0804327001610801808010210039208084080349703e0f8800c0804505004a8081540805deb00103880200855481000278801c03fae000c00746a000cec6e4a400de77cd68031c,
  0x5f2e0c00147172d4002a09eb51f00001080100800067280230806208037490026a480880800dfd01004480626d2758004817ada800b802e4580098343d9800d00cf2b8006e17ba84000c08083a700097480a80814237000394816863367c015a4a65e0009c185808005a080059f008e4481bc0809a4b0005c48024080008312dc5c808a0b2260000e3c2a5c002428d684006608005bf00fd7080dc080015d00a2a881380808d41001b18806c080017f240db0806e060bbc002a08000ef08000fb05a1c1009415529800660800c310036fc802608026f500370080a84c78f0000c0256e80040029208006809dca0b0000088156388f24002a8091f801ba47db3400680802a130161a4818cc61214001c06afec00600f6aec00b00805aef00030480760291780116085055d000104819808020690a750c808e408f30008a,
  0x4fa7c00080711ac006a113178000e08005c9009124802a08003e500519880dc26f67000089e260000060814227000c8c8082bd1e3000480800f5b011b2081b20e344400d008d94ab00005482e20243d8002c083eddd000040806a5539bc00180584dc004a096428001808052bb01d7c8808804bd08000e080ce510005d480e2a84f6800684b2ea801ae08012791496c4805c080078b045d548090080689f011b6480360da3d8007008ff7af000018811c080014b02ff008154080ac9d000b8880ec0800529182080815ac32d3c004ac2b478004608011630118ec80260ce560000a0801a7d075ad4803e0b8130000a080201100570c801e0800eb115b280806c08000f1080014b0db55901ce0804ded038afc80c60800e2700108080c6080001d08001bbc0f24d00a4081182700029c80dc39a5fc00320800af102c7d0803638c3140022d6d2e00014180c580046,
  0x800b5704289480243d4dfc000c0800cb50344dc80a8080c65500012c801266d63800203271480046080030121087c8050c93d94001c0800119020c6480060812e390001c880380800241121d088076080003b11c9dc8032080298f0459c8800c171bf000162c8f2c000206274000460a3a7c00a8080b95100053480208b4bf4000a99033000085000002cc9fa0c0641c6668004801f008002408301d50001e080a2ae8244000608008bf52119080020802ea30019b4800a080501d006a68802a0806779002a24807e0801ce1002748806608003a902bc8c803c0801c0900c60c816a080184d01a5d080dca2e6e80302264ca4022808189290012f4806008ed84500006480b81300a400600802c17005b2c802a0810e890015c0800c080181d0588d88018080151702449880a295282400180c11f4006e0f42880006080021d0c06ac80162757f0000608000430800083044eed0024,
  0x485f54002406fd7c001038e8e4000e0eb2e8004602a8ac00660804d0f0011d08180080552b02d5708158901e20002404b0b80130039a9800a4172610000a377a9c007408003051b395c80520805e1b00c030803212b7040004168e64009038682c006e01a4f8000c08007c3002030806c080007116a9d8847e080016f085914801a0c5b7800580804f7b004ab8808c080015d0446808052073ee4001e021ea0013208000e925b71481b60810e17001530803803bea00006c61f2400220800175009cf080180810c1f000de0808c136ee8003c08001cd0101908072080028700859c80060800599214420801608335ab00012c803247261000163279b4004201e4e000200803a5b03656080040800fd9537d0880b009738801da02b814055e0802ce1001b3880843bc900000405d6480072080327b000fcc8024,
  0x5f87340078080e0e300140480c80800151021634843208000b3080013901490100fa08016f701ee048032b3df3800120803091002ddc804603f4f8008c6bd8200004c6c7980012080189d003cfc805c03d3cc0010080004f3dbf6c8002025ee8007e0801ab1011ccc801808013ff05f234801eb613b0008209717c000c2328e4004208368ab0000f08086080280d015844819004cd7c00e06b2fe40202082422d00012080f2080062b03346c80107eedfc00508cba2c007608010c1063b70828a1e0a3401ce080002b0ad2a080160800611015d14802401e3b40002080118100336880340800425041040802608001b708001d30b58ed0054112d74000a08126710007c8800e080181d24fa0c80340b4474001407d17c0046080016118ee80800c08001c90c2388802001a318007c427a100018080008b1a160080e60803bf50021c4806a08108d90002a0811407b3480026,
  0x515604005a069f90007208022310f9edc800e0801843061270800a65f6f4001e0802da10055e080300800151175d40805a08070270008ac8008080144d16a00c800c08805670000dc8016100001fc3d42880500806421001aa8801c080024b080074500852100260805c77013eec801874a8fc002a2fca70001e0807591001bac800a08006110042c0802405c5080054360f900360cb8650003e08002410604dc801c08225890003e4802a020aa8006608013d9002e1483300299c401500800b1504ca34801a6c8108002a08038e1025054802a080e14f000c2080a8064fd0000c0cbe280054229f900024080032b016b38801c080653900a0b080260800239080055d00a49d000406e814000e082c7c10003a080280800139014fd0809808007130038e080d60e67fc018248701000580803fad006600801e0800655cf897c8042080052f14fac0800e8c82ec001008033eb000714806c54d1f40024,
  0x8016cf000fb4804e0812409001e30800c02a91800140801ac90175708016080015b02af24801e0800269012fd88006284c34000e0809469000260806a0803ea10019ec80f208745af00002880940801105000d808024080c6a9000558800808043070041688070080028711ff8880ec23f050012a08014a109855c82540851e1700005c83c009823c001802084c002a05cd5000340800f4d0011e8800609894c009006c954001208000973cdf988032080074b019834801e2357f800220800593139be480125a0bd001205d59d000200e97d000340808a490098888008100009501d698800608027ef0027f4808e261330009825cd60007e0800a610204ac801008005ab004374802408007090122dc80200a64bc006a2cc8680002b3278400400803eff02283c80ae4a77c800c008001e7080033b04c249048808006bb680c1882ac0868a0001e08012370032a4803608002f900a018806a,
  0x8034570007a48024080033501476c808c03a37c026e08006a308ee008240051480016a080004706b864800a080047f008d1880aa58d9b40046080059f785f28805001ca980126395af4002e0800373d485f0801e08001cd008d54800c140b5c007e0800eb9001f208066ad1b640036080bf0b0006a88042080011b513114800e65fc78003c08017e90172d080184c9ee0002e08003f50f798c808004da04001c080002f04cbe4806e07db900040080144d00b790806e080003508003b905660d001808166db00014c802408019fd06668c806020577400a208004813f659880660e02e40708351a3c006408001a3d363d480303881f4001a081085f0001a0801878e3f0001c080835d000618800c0801bef00f660802402c98800ba08002d725bc6c804a0800da318d4f0802e0800407003c9c802641300800600831e49000448800a0800529019a7c8006169d58004e34e8ac0030,
  0x2df2a4000a08000a30800335018db10026088ce990000f4801ebf1e98002440676000160800dab00f12c80180806d3100042c80141b71d40018123fd401500bdc340132020a0800d612a5e400360816bfb0005d080c8080002b08000a30acdc104440801c5500165880041031d0003008004fd00d410805608445a900052480040892bcd0000248008470dc400725b3d780046080684d00078c803c0e3d6c001e0802bfd0008588008081348100161880280810979000228800608004a908e1f4803208bede900005880160804109001c5c80840fa7f4001e0801d4b02533880ce0801d3504523c816e03047000360cc364003408007132c01b4810e08000ad080031d032641005c0345e801020800b6f86117c800a080028700645080086c7660000408001e70578e8800664c05c0042083cd630000488036080269b0c8fac80500800ac1001c54800a0800fb30079c88074080b2010001c080760802c77008d9c800c,
  0x338e5c00140800503052ef4802a08019cf008678802e08034450039cc800c48a47c004a0800581015a60802426009800220a1cb6500000c805608004d5004ad880220c95ac006853ecfc054a0805a17004980812208028df00529c803a08008a5005d48800e0800e170026b48046080115938ffa080e0130ee00028063e10003801976000060800281034b34801e069758005e08000c5972c0c8060080139f0086c4810401a41400040800fa10020ac80260801ec70044808046080060d0050f48060bb419c00ae0e9058001e0809e6f0002648140080156b077cfc801208000ef051f68805a5e020401721573e0021c0800b2900160881020800be90220d4820c080393d002b24805a135c08006c0278800030089aef1000020802e16eabc002c85dcec001608120170012c0802a08007610026f4803c0801b3b009aa4801a08001dfa96340818a0801afb0025a480ba0800fbb0049f8801a,
  0x106fbc0002081533b0003b08060081d3950002f0800a33027c0006080384100063080360800dff08f72480202eed84004e080132d006b6880547005400096835c4c043e080300100062881c6081a66b00027c801208006a10172c8803c17c910003008db455000030811008007d3006770800c019fd8001c080250101b120803e20342c00ca1852b0003c08220670004c88062091d931000034801208002b30055f0802808006c5db7fe0800c142608008002a32800460322bc0014080007107966c80160800335021918804207d5d40068039e3c000a18960000500808a790005e08024080671f0009c8807027ffd8009808094b5000328834844ccc802bc0a11000056080e34d0004ac80d80f5cec001c029f94006003dcbc003e08033cb0057d080b40802653004fd8804608291370001a48036519e70009c08932800361166040024,
  0xb77b000300c8070000c046e18002c0801faf001580804808009ef12359080ca08017ff1a1fb48246accb30008c5139b800f0be3478032e0e15ac002a08009491b46088026d7ce4c000a0f6ee8000e088230100003480160800751003d8082480814e73000cb0805e03273c0006033708001a0214c400060800ddb073c58800c09211000103d5510004208056e70066fc8008080035b01b7b4802a0806ae7000518802207386c0048144aec0050081d38700008c805202ebf0007e04157400020800293089210827403043800320828f4f000d94820eb291b804820806e8100362c805207b6600018084f391000150801401ac08005a090f640004a17f3c000e0800b2900d73080101960b0000c0317b800269db85c006a1dcaa8001203b94c0002021650001e08fc440010,
  0x828b2500037883448bdd20014e0800199012b9480668d71880260031a1800ac0801517000d20804a086a55500005c80420800029080016f06123900b441f1e000300801a05003740802a08d2f790000148022080033b00b4d8805408003a9038a00800e041a2c000a080259f005bb080300809b950031b0800e0d99ac001208286eb00029080460802065008484803c0f807c0030080006708000e34f1c9500080800e3504ce3480fc9c2e1c001608028ed015498801e080cabb00780c800808008e90ef61480ca0dca58008c083e0c30001608100080199908ca6083b6080038f24076c802208002bd12a17080c632fc1c00121542c0009c01b6a800a8a5ad5800d8080911300d338811404f6e00018409bf0000e08008ad00212c801208000490b5090804e02cb3400ae08019450014a88076080031d01cb24804a080385f0005d88060030778001e94febc00b4080199311083c80040800fb34cb8c4801e,
  0x22379401d60972bfd000020801008008a50078c080bc0815a51000388802a08cb5cd00005c804e02112800340d0d700056c91c9c003a7dc25000200800107010e50803408001330148c8806c08005570a07d080200804109014dd0802a033904001024138c00de0800151500d60807a51e7ac03d066bd54000808017e9037bbc8022080289f009bb8807808007130081488012081a23100012c8068086ff2300002c801001ad9c01ec080021d2c3fdc8026080003d08001bb3149310064110e680032080228701f84c805a080881900ce9080220ac245d00000c8086080354100e7a080f008003f101ebc080ea08000ef169d2c801208003a900471880b4080135d0033e0802256583c009608069c5001110802c08187c9000148801008001d330c978804408045ad009490801c0800d1340945880620d35bc0004082ad7900018c80200818d150000a480460802a6b000de08054080025f00a5d8802408006fd068130808603bc6c00be,
  0x4a9dc041a0319f8000e080040f00589c8040abf11400c608005d5002df0802c08008e901355880240812efb001130805a48088c000439174c00140800af1002ec48004080275500081c800c0804be3000ec4803e02a3b0000c04aeb800300804c01000548800a0f32040044080015d08003fb019d5d002a08092e7000808807e0b16a4002401bd04003612ffc800c00d068800460802a65002db483c008004a31acb74811003149c00120801d21006338804e08006c500b23c80ca08001cd08002e30088690002080281f00061c80f04aa61c00a001d16c003e2a68f80010080276b00fca8803e20d1840042080bbb10037e88036080a65d000214807008000b32c54dc804204d8c800cc02a810001a0808e1f00051480580833a250000cc80242e70f4003608004a90039d880020f5834001e0822f090005c880580819e7d0000d881800800209080030501e829021808066cd0004588136,
  0x83f94300006084e00801279002760808c9478e8001e0802c770b082480fc080bf93000574806a080064933d5c0809201dfbc002417e51c00820800e2720535080020568340024080016101e82c800a0571b000d224b424002408001a30a1bec801808080e7000354803ec0c268006c08004c1004900802426e6880046ca8624002601d1e00070080006b08001612f6d010008226df0001e0257fc00103a92fc003e1378d8001820b46800cc2da43000160b726400a801c4dc02f4,
]

theorem S0 : RSFrame.seg 52065078000000 52065078998932 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410400404110500514014114114100414414514414505105501154151545114045554100555505155144551051500554154155154105545450555555145415155144511515555155515555545515554544555515115555145555145055155555555515545554555145555555554155555555555155545555555555555555555555155555555555115555555155555555555555555555555555555555555555555555555555555555555545555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065077991808 0x0 D0 7919 = true := by decide +kernel

theorem F : RSFrame.finOK 52065078000000 52065079000000 52065078998932 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410400404110500514014114114100414414514414505105501154151545114045554100555505155144551051500554154155154105545450555555145415155144511515555155515555545515554544555515115555145555145055155555555515545554555145555555554155555555555155545555555555555555555555155555555555115555555155555555555555555555555555555555555555555555555555555555555545555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065078 * 1000000 ≤ n → n < 52065079 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065078000000 52065077991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065078 <= b) (hhi : b < 52065079) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065078 52065079 RSData.cov b hb hlo hhi
