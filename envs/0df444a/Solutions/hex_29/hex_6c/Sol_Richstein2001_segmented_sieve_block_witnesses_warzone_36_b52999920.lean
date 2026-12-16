-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999920
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:27.657292+00:00
-- url     : https://prove2.me/submissions/3301ce12-3a0e-49c9-923c-b04964993704

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999920. Every even n in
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
  0x80026902b2f0800802cb60000c0810a110002a8800c080a9d900c7f080340800c895e82e880421ada74008608037070013e8802e0801b8306032480840801a6b019bfc806c100002513fbb48008080084100cf7c800c0800ce50025e4807601ff08000c0817a3b0000f08008060640003401f8d800300808a790001c88020cd575800540806c7d00bf50806003a1b0003608cb3400360b34f801e67efadc03940886b4900003c839608054eb0207a8800c08014b1000b408032de0094001cb43abc00f60899c8f000048801808002ab021f7880020800125080018d019245001821026c00120805435007430800a0802da100078c801415227c0006081762f000368807c191d3000840313c8007e080011b084ef48018ca322400142abec400240801f010f026c801e08000df0c8050801e10a1940012082e11d0001f0801608001f7da325c80180800d0126d5ac80801735fc15ee,
  0x2f9c0004204ae7c0028081afdd00090c8042080107902b548801408007d3022c40801ca5349800023bba1400180849bb900019c80ee080010f08001b701c2a9039e01f564001e08004b11d3b0080467ab70400b601c5e8005809254010000188060058c38004a0800641087f1c806008004550a1c44804208000e5380540808e0a3c96f00000c84164cfef80016080008b08003b302727d000e0784d0004c0818ad90001688002c25bac003a08097b70001e0804408f7d15000038800a1cc914001408000d3034924800a08006790528d8803c0805395000330802c0805323009e388048025a18011e080d4f5000384806208005b305928883589e3328003cd2c3c000140806f2f0040e8805a853f34003a0800259749970800605d23400387f269400120802d49008810808403b37800048e3d40005c04d5a80076081cd2900009c804a08035bd076ee880100805f5d0002b884bc,
  0x801537000b6080040802333012288805008002870ade48800a58680c00260801b2502d1b880180b2d38001c7485f0017a0c167400e008388450002fc817801a8ec000c0800eb71ee214802a0800a2100b8e0809e044834015c081f5af00008c80ca080052f04b55881a401a43000620800abd0046dc81c608358e1000600800e082500100038c800c0804e3d002e04801604086000b008000a75462c080240801b4f001168803c25f48000062868c400cc0802867016ed480820800b6f00cc18801e085044d00006c800808000df014df48048080025f0eee3480b80902631000054803e080403f0205d08004080332503556880780806fcb006a98801e02594401b808009f501d8dc80ee08091670033f081e20807895002804800608009eb65b6c08058bc3490000c0503e800aa08002d705547480580800eef004d64842608070bb0019c88072083bd2f000174801808006f7023214800271c87000a29b5b4c0006,
  0x1fe3980066082dc4d0005fc803a080119b078d98802c0806085001d908078080397900188080045c6f58011433465000e00885a470000708042081b4a50015dc802408005950415dc8036080045d04b26883845a02900172080130d00762c81f809b5d2900000c80ae0800233080026b033d2100060800e1d0287c4801453c83c00160800b890549c08062080107b00f4f4800608025810069d08004080a8d700be088038c362f8004204568c0018029c54002e08009890164b880500801105000ed8801c2f7cf0002cb79c58002e89918400240930f0900000c801403840400360801b9d00f70081360800883188f6480de518358013808021d7023d18801431d8c001000fedc0002c2b1008034812830801aa04518400180cdabc001208012730272908066080010108003df01459d00880be8e4002a6c6d80008415d488006c9ef1600078434c700008,
  0x8002e3bf4474802a04e1800048080033b01d19080500b9750003c080b04b002ba8802e09c39c004e1030e0004828c710001e08113ad002f1c802a0844d9b0000c0808a08069e300092481580e3e34005e08013930597c083440860ff5000068802e080006114bf2c806e01a680000c02336800521bd344002603ac180024060af00042080e95f003d248006228da0003408a6933000018800c080009708000c10764a1008c4c1e7800720802e570064cc805e04d9580012083276b0008ac801e0800377008fe8800c3f4f50005c0802db502105883585d2c58035a08066b500132c819219bbd0006212dd54001e080bc030021b08004080007108000df2228e900244c6aa0000e08064490179b48102091b40005e263eec00545d2874004a080465d0112e8800a08006d900897c802608011a5061058808e0800bc308dffc80440802b6f00fa3c801808004930ce8dc8006,
  0x80066500321c8056080052f9e8fb88048080005342e15880a802915801b629392403c60b4b6001c804b2300048083c4f700038080580a587000a4080094f01b62880109886680062080031301717c800a080161b000b108002084800700008c800a196c9800a859f0b80018348be8002418bf70003c1b8b08000643e33c001851671400060800b5d01c1d0809212a3cc00ea08012790066288060351448004e258e440088d33494004e04c2f0000808006fd04c5e0826a080289f0009dc80220803d75001ff8801e08001c109ffb48066070ec0002408008232b5b8880fe3b140c00ae1e9fa0038405a83800780800c41002a28805e2d2c1c006c08008bd002a6c802008005650146ec801c0808771007134803c08017f5008cdc8018080e615002afc802c04b86c005e08009fd02fd60802a2294dc004e080136900add0804e,
  0x80da8d00055c80120808d9b0115188634a986c0000e0829f570001fc800a080027700a4d08032080940900151c807c1254fc000608a50590000d8804e89c4b4001a0800e3500116880344a6cd00032080015d6b722c809a0803be305506880300be78800200ed2c8002e080dc0d0049d48012080001f1015c8801e080295d01431c803c080564b0033e48032083395b000920800c080028d01146880340802fdb00282080140800281080064900a479002808047170017b88456111d140420089bbc016e08000c508000c705772100140875af7000058800408aff0000e050a5c0006093638000c08020890043d0804608031d5082884802a080181d013c50802a080175d037ecc804a5e4708004808b0855000028800410fbf0003834b7a0006c0800b6f0045f8801808007eb4d3cd8806c036740002801e0f0003c080017f00e8f8801e030ffc003208001072762088030d634d8001827a9180052,
  0x80e789004fb88010080394d00838880564af9e4006c080cd1500133480ee08506d700007881ec0b8d4000b604429c0472080284900c57080120800623004b3c80689c6dac001e4942c00006080040f009b1480220800bcb010f50802c113338000a0e8ee40096088db15000048802ad71b1c000c01de440008082ca430000648036080826f002a108018080019100e1408214080004f08000fb051889001408c050000c08034e1035678803c080122b001420808808000613b76f0806608000c5071ebc81c202c100013408901490000e880900801583038de882fe08068bd0004d4801e06a740001813431000500542b000120818c890010f4800408005b30296348006080e423003228800e069544005a0ae0e4d00000880880801ce10281b8800208862400124d3ff0007624716400660800347021d6881e80805e2100bd0880720285340028069bac007e08010390179e88056,
  0x8098dd0009a081a208008c315570c83780652bc015e18b11000d80212800004369588002008003b38b46d8801e0dae1c02280802cad0060ac803a0808641001d88801232dc9c005a1c76a000140804723013f78802e10ef6c002408000131ae8fc801e04fa88001e083fa7300021c80142770cc001e04ffd8001edcbaf4007c0d1a8400c20804e9b0004008090080095f00206081d404995803280804d950008b8800e0beeac000c08000c7052294802e5be7f800360800f3101044c80241a499c007a02ff90007008003a9299670819a0202e40024080174100490c800a080026b0800329015541008a18ce7c002c080183500df3c80580800f5b00ca448032625840005870515000482dca8001ac155188001639d71c00180533c40044080229f020b24801c100002f060b1c80209b870c00483d39940012,
  0x9cc47b000014801e080022300b54080be0800a212f2fec806c073bfc004a0802a9d02aa48803c754060005208559c017a0c62b803366aa094034e08001390254408018080013318e19080060800cb37f35b4804e08007730274088014563cc000a21af84c0004044664003808137cf0000dc80340800b1101e894803e288b200006080028d1dd094800c08006230120ec801c085976100003c80200802db30068e4804601ea3800020826ffb0002ec8072080011b0121908042b95ff4007e08003df04367080d60804d2f006eac8698080481d00ba7480120dba10000a02826c0008080003d080015d664115002888fb3c0014950da400240800b7b002614805a0809acf0029a882400800859075f08803012a7d8000c080058fc7cb808028034170003e0804f3f000f4c8028082c7f50009e4802a08025f7000d50803672fda4003c080322901edbc8078034c44000c2210640002,
  0x3d448000240802e8501e898800a0801039008b74800e37eba800220800397122a0c807a2cf830000409217ff000048801a01cafc0070080bb3d00255c80a2053550000602100c00140653ec000a0df9f8014008003290322a88078080158f043a088028081948002a080121d039f54802608da3cf000028805a29cc140040080007f065f34803815b47c0034081d3db0018fc801e08000f118a98080060800b6f00f0fc8146025d48015c03325002ec0280c8000e0801d7b0046f480720349580082080050b04ac34805a08000c108002650766e100aa0800c770013b4805208dada1000078802602545c00280801093021eac80f263ac18014409388ad00002080b808012fd001ad0802a080281f00102c80020802eeb000ec880be022ecc001e93efa000c60800a9701ec6c800203709000161c52940026080011b265e688006082d9d90001c480280266940020,
  0x373c0c012c0f22040004080019100f594802a0800f3107eb58804a0be3189000004803c08bcd7900001c800a081098b0002e8807e08000bf1a8d94803008001cd01293c80020a05c8000c250ae000420691c4001e08023b10023e0804608000830718d4803c7279ec0018080221b00f3248038031d7400d208037ab00fd888034081b9830004b0806c0ad3e8005c959f20000a08001fd0886bc808408024f5007d34802402c2bc007208029f300577887383f41e802601ee9a800460423fc0002081f0b50001b8801212f724001e080052715fa88802e08207610007ec801a9d3d48006405e1a000500fb540005a4d7ed4000a08000a30351d88020080144d114ef88010659e0800d86066a8001408058f1000ac08022447024000608014b70097b080440800f590317a8807e0805633004ce4815a409ba8026c65632001080803cc700367083a8,
  0x800047080008b0619d900040821f5300108080120815683000fb4800e0803871071cc080300941287000020800c080095f002f48800608016e100125c81841caf640060425c7c002c084fe6d0001648324092f6c02f47166fc011408002ef03c734801808000a747051c804c66e40c004ed24320001e080758900192c800208006830cb7e080040d11480032080dbc7005234801008000c508001370188c50038c8ec54007c08040b7009d14803618ef40005608385cd00007c8030088fbc7000034811e0f0ee800020808b57004a9c80f0085b7b900008c805208029d702bcb080240b97d8000c080001d08000290e6731005008032f3000af0801808016db01afc0804c39d0c8004e0531cc001408001b104bc74805e0802f57025ba880f60837e410001bc837e029c40005610f2dc030c0807853001294800a2c3988003608021350131f480384961bc0084080d0bd00332c805e0c12d800605e7b08000e,
  0x801fb502943c8008132c940054085f91d0000bc806c01d0240036083d06f0001588118033948007890cbb8030089a3480320080cb1700029880600b7d780096dbee24011e0aca7000440800209015b38803c0fe990001c08001d30116e8802a02d18c000601f398005006e548001e7e8e5400cc0353bc00121e9560001c080373f01a328802001dd08003408006d3021540801a080011b00d41480ba080cee3003bf880100801acf000ac880de080eac500069c80ce08011470b8ca0802e08013c30502148054080298f001f7482120828b802bc080327b00090080f008001fd11e26080ea2c5d64002008001cf0154fc80463dc0800008073810000c08003351efcb88072080116f001e44802e08113b7005148801e047dfc001e624ea0000e0813bb3000a4c80523e03a0000823c330001008002511a511080fe04c10c0096,
  0x8007f7cdfc08804e0802cdb00185480021063280052095d54300000c8042080042d98142080920800bf58f28a4827c081b56900015481020810b5b00130080f0080032bbdf5208066080306700d44480040800b4715a0ec806e82aab00040080038b0053d080240a4e680018097125700001880900801a9300f3a88026d96f0c002831c02c00a493b72c0154101a3c00ae0229b0005c08004d5009808800a95d6fc006c024fe401b885ceac009a0830c11000798801405cf000030111520001e13252c02ce071f8801f8125e6800080def08001611c79c007808016db06aa1cc014632d340118080019100b0648102080006b0903308014080003b1c95f8800c0b39f000340828cbb000978806808013eb249db880400805b250002b88026026e6c00040803bf500057c8014ca43bc000a083f46f0001c8803008007cf03601880801f4668000a,
  0x3a7cc0016080178d01ec30803608039e50120b480060802653003d68800e4725bc004005f4b4006e0dd08000401cfb0000300801d890ab360801e1d9ebc003c0800779365754804408967250000c4803618e618005208000f108006a301425d00124faaf0003c080005308001c103d2a9003207b7c400300803dc900274c81ae080016f3ba3a8802a08001330313d4801e0800925002ef8819808b5ee3000078837e78366c01be572ce0002a083a1cf00032c803a38fa1800020c8727f00000480162f0fe8003608002395f85248048080269f009f9c80020324c8000c081cbf700011080105bb2100014080150b00aa78801c03753000b609552eb00001480180800565131b64806c08808930000348064088689700005481ce08001bb05839880740801c8b0230f080300877900004081e6fd0000a88002080321d001444803a02f43000bc4a7bf8009462b8f002c602d65c008e,
  0xa310400500803541000c2c800602496800944078e00002020aec00280800d85006b64804a047b180046c65de4005612cb000198080012505a830804e08019450e923c808a080146f001de0803c024868001608000b5080017b26172d00a808093190002dc82e8073374038008013c30174d4804c08019310d05cc8024964614001e08001f76606c0804808004a92b2e7080e40400380030084b58d000048800e0cfd7c000c1131d400be080274d0f2e98806c307b00009208001b107a99c8046032970003e08000e9080015d07781d003a1dd420000e18c88400101b306c002c080017b01aee4803a0800b570a6e78800ec1481c0012381c58002a0820ed300023c80060800a1f003d1880660802ae301d99c805abd8ab8027c0800097192dc0828e0965ec010208043e703aa2083c00802fc3003020801c70a838001a08037010019c480c4087969100003c8008,
  0x85cb64003a0f85f8013e08028f70060cc836e158480002a08004eb0c1174802a05cf78021c03652000c40814c6500013880a40805cc90012d0815094339001b0022b50000452b2e800180804d65003498801a08005d50706c4801c274c2c000862c1a4007c08009590064ec801e53c478003008093d70030788008040948002201b57c0042083c8ff0000f0806808021f5045fe08010080008b056f4080208ed180000a82b924005608020110560c0803c08029650013a880f408010c100b16084a6cb458c001008146150034d4805a080025f08002e700bc4100b00803f65014120800a0800f6b01dd9c806c8b15a4007808052450195e4836e08005cb034af8803a01dd54001e08001a509d9f880060818cc50010d4803012239400380820540006080dd390006d0801808011e70eb360802a0868ae900008c80840806a6900cdcc804606e14800140809e5f000790802e,
  0x46ab1c001c07dfdc00e61a1418004e71adac004c0800f95022a048072061a70003602f60400320dc160001c080008b0800617022039000e52b434004608085a9000e408008796a50000606f85c001808000ef2688dc80ba036680006a08004550201b4808a0819b79000fa8818208056f300193480dc08000a3437634802011731c00540801a3f1699e4800609246c700002880640800061027f6082f66371cc039a080005308004d5038401002c24113800b2212fc400240801a17012dd4800610d3700018080011b4737c0805c1df218000c0805855001850804e044d04001c1beb140020317b1c0046080044f013a1082646b9d78002408227d5000540801e0800a7b00e6348020026da4001608001b700b328800c48348000066cc03c0008d47eb4002478855400360801a2d01619080640808b5d0052688014080420705444080ba,
  0x80035502a0b8803c0800f075e8b608034809ce80006057fe400260804f07001660803c0800779110218809008003d76bf578839634f9f400285db2a4003c08b77c005016a594000408008cb024d44801208071c30025988060031548001826dc18001a083b36500005c801677c298000c08003350082e080260800c9d007594800a406c8002600805e390005c0802808012b5004ad083720e040c00260801e17146140800605b64c000a4e1620002c01ef0800520800977001e3c80a8b0ab04001a102620002408002831e3598811208c2bf9000024800819d2e4006605e118002208000f10e79e48042582f30006e0b9b2010000048004080010d049c4480568b750000540484a800400800233013fc8803c526e60005008110f5001e40835a01ab1c02c808006494044fc81280855b650000c4800a0813c750026888072310fd40014,
  0x8004072e88ac80e008010870096a4814a081a9750005208016db4c14000ccc7dac004215a21800064baeb4001a080a355002b488018080070906107880580345d8004208069df00024c803603e808014007052800c64a21e402a093377c037208013bb0061e880640800e8702d330801802c9a0004a08059db00e444803a08102fd000f788072957c9c009208034bb020d50801c08001d361f098805a080124704ac4c80182ce07400c820ad4c0024370a24000608057b5002590800408004c76565688066080944f010af4800242f86800940800a99033270827001b27001943bd4d8003629c9cc003c0288ec00880b9b8c000608038b7000c48808c08007e10099d08060080064d1072f0828808020e7007720805e03b154023a03e1300030082522f0002d08012ae6d140036080005910e90080060566dc000205f0f0000c,
  0x5f9a00003808215170001f0800654d22c002e0805bc902c17880980800fbb53b198807e0804e1700031c802eca33e000080811bdf0000d0804c110a78007244583c004203dc5001bc08000e5080031d01e7c900d40802fab00295080e20801b05000ec4824e01ff90007caf3758009c0adca001e008026050baae0805a089db4001426bd4400220801edd052200801407a3480024080063d003c50801c3dcab8002c0815205001300800c0937b8009608019cf00695c81840809acf00692480963b287800146444e0000608015f700124c8018080028156c794800c2114540042080009d03f188833c1b8ad00004084868b000138801a080bb43001bd4800a08052e501d34080420888ca50000248086080076d02825082f40b1ec8000608528e900006480400ebd4c0042080035b0ace18801808342770001c8801e083953b00060c8054081c9010019d480b69171980022,
  0x8000b50800269023365000608060bb022ae88018151c9800d270a8a4002a25c41001c8080055707eae080080803367002d70802202a00c0002087d5e7000088803c1804d00004081174f0006d8800c0800b150026708198080004308000953ada0100ae51a8cc000804ea84004608002514d26c8803241611c0054acb22400b80db174019a03d078018008021a107b178800c0873a0b000040821002546001b60840f7f0002e481441b50ec001008001e7080021d02dd5d001208021fb05a3a8800c080006708006ad024db100362f5d340036080d5c1002b38806008007f700811880621ca2e40058491754003c08000e5056bbc80480802eb701a28c805c08000fb40eba4803c64e9a4003608001910892a08018039550001e3082c404c203719002ec27a93800600813cbb000f48802c080015b00d2408034080092f657c78804e0a6e0ff00000c81100800df300814c802a080094d4aebb88064,
  0x4d79f4004c0d434c00266afb70000c2d26f8000a0800067024e7c810a080010f0257b0805e04ff4400180801d990131f4803208a753100008080840809bc5000c58807009394800d40802e930016f0816e081ce050002e4801c08001cf00afd480064f1f70006e348dc40078028e0400d008002b3022f44819208002936a4f40841008000c108000e5024da1001c03b7d800249909600002a09dbc00165a3210002442bad800020800065080006703df05001609d3f800d2081a4790004a480422db070001a217e340028047934002c95344c00486be07c000c081c0fd0000bc807608001850097e080120802f57000ad4801a043fe800040800209011400805008006a10242e082080808b5700237080e608037030191fc8306b8a278023a080013300dc5480661d68180042080101f00959c8004080505300239480b008956c00160800049084420801e,
  0x800db70edab080061cca1c00d22aa6e000320801b2f17015c806a0800be10074b880a2019e6c0006026e9800500b5780b000008803cdb2840004626fc0400e6080315d01f8b8814251f14403900810f3300357c81ec080014b2331e4822a08013ed04d848800a91b1d4009801cd2c0052080dd6f006b70802604180c002a4bc0700012080163300a744801e080076100b95080b208024790016a4803c04b7ec0014041d14004027b004006c29025c001e080139d001e78802620f88400060800f43182840804c080033d8954b88050981728000c08005fb002930802a08071db004d248078322b7c005a0761a804927244d40022341a3005000838105000610800a05679c00380800199080040701c815002408000c113478c800a080a111001b3080125944ec00180800595003edc802417f43c000c026994001841406c002c,
  0x84da4700005480a40800a6786676480220fc960006c1aaa6800080800083080009514b3590088b50c6800080801bef014e58806c1fc70000900800119080023b032fe100f055f40001d43d1188004e026a34001e08000651844808004086c88d00010880722f7e4c00ec080bf330099ec804c0417e40008080783d0061c48048039184015c1f59ec015608002ef00802081660805551016f748054080101f00942c800c08229c90008c4801a0c6ca000120800bb71033848034080073714eca48044080014b0e584c801008001df00b574800652e3600026038d34000408012b303ec7c8602020d280034081bd1b0002a080b602f374001208001c1012eb080760b4a8c004a0801ef7000770800a080044f02a5c48012080062b5a3df8802605b84c0030041494000a0800059029148c06e01ec64004044bcbc002a08002ef046d288030082d6f10002b880300800ef90aaa78806c,
  0x80038b16858080100800ab5002a60801e08010f3231f9c8020080103f007ef480360803dbb0007788010080090501c36880020800ddb2e92c48042376c10001e0f7de400520800223335c708026080dded007b8c802e560268003808000c75a8ea8803a0801b2302850c801408007f70a2fec8006080b4dd0009d080247184c8002a08004a300747480105a19ec002008b9891000064804e0942880004350c70009208fb003000044800a081fccd00037880201de1d8002a3cc4c40030080008908003fb06f11d000c1b3ff400dc0816e730023ac80420309f0004a080c0f100013c806a9b668800980800313005bb8803c023f0001240818cdf0001f8807a0214f4017a0804b0b000670815a093e8b1000024838006b5cc014833dcd40102080d73f004c68802a2e1ab4000804874c00521a1d80003208001df039b24803008005c9198d0480be0800ceb0bacc080b448bb380036,
  0x957a800020800c0b2add8480160800fd1129bb8803c0300f00008a78d20005203d2e40002ad1f98005a1fb5fc007203ede000ae0800c7702c39c80060840b9d0000f8800a08007c9007d0482ae080121f00909880040800d010032408048080405d007710804403b24803663049c404800e8a4400120801843041e2880280801183089bc880140f73400034080003b08000ef322789000c0800c95002340803e08016c304ef4c801035fcdc000c05c2d400323a1398001603ef6400066e0af0002c02e7f800120888bc000c080269f003fdc803a0801e251109e881220f3ae4001c080a75900af8c80300800b29a7d75c800e06e45000be08018b9013f44800c080ba5f00066c805a080a993001398806c080024100ddd080d20815f790002f484da08068c50055388360080114702f838803208010bb00127c806008015c51a021c8036080101f005188803c0803079068f908018,
  0x1dffb400ae080f9a9000fd0803c92058801a25904fc002c0800089080016f02cd2d0088080017f02c2a4800808005f301606480720800185080030100c48900067d1efc009c3625dc005a020200015a08214ed0000b481ca038c680232080041bd1dd8c806608024c500d5d8801e0801357002394805c08003df080044f0039dd000a05688000928dc5d4001202a4e80018035e4800c4076680009002e560001a08044830009dc804019e4ec0002080258d006bd8806c0859f930000d08048405040004608003c70e871c815c4dfe8c00060800821009030800208009d93d070c802a053a58003a0800ffb09b33482e2080e9030037e083900800029080061f057e41037808001f3128490800208ca1400127386280018081fd210004b88012080033b1b097c8004080091d00de9c8008a1dc640066024dd000b8169c8000320851a3300032c800606d090006a1e864c0012,
  0x802f75017d3c8024080aee90002f48162059d18006c1c539000480803a5b01b54083485f7c3001c84a082000020800fa3098b34803c4f432c0048080051b08005e700514d00160a44a8001207b8dc0038080042700befc806608001a309b398802a07c3fc000c089fcc000608006a1038450800a0800a858acdd4800e080085f0174e080067786fc0072080018505423080540917480466080034700ca2c802608001e70baf50806a08087dd005274803e2148a0005408009ef20d218806a082f29d00030c806c1cbaa401080807e7100dd94804e08114c50001e0805c85235800b41e164000b2dc56540002080010711f8b8801094495800b008018b900fe08803c09e320006008100c3004a6080b20800107101004802402c21400ea080004f0485a0801e080675b00075c8056075f68001c151380002a42e07c00560800e1d01dd80802a08450910000948060,
  0x186bbc003c034e7400062b52a8006a08008058683148018080009d038d0c807208002e70800425009bd100061f9cec00808c4cec00340802543062094809c08000d30320dc80ae04b5e800aa315b5c00ae08dc8800d208002ab04d1f48192080035f0800469011e9101380d2c20000a0811a1f000a2c803c0800089080010f132a8d0048c866f4001401e9d400a608077ef0011d08012080001708001a51a35d5002a081a30500034880300800be900e4d8802408000ef0129f08036080098f0d0e548020b0514400940df97401040607e404e6080430f00092880fc08021e90038b0801008004cd6f54f08014080618b0249c880161c0284001208001af0084a8806e791c9c00340822e650007d4801e08000e50800445037159000608006c5007af480249cde3c006208080ad01156080ca080cce50006848078080006b08001150b1dd500361357b0005c496858003c2ae2c00030084320002476796800b2,
  0x821200004078eb8000c08001151c32c0800eda07ec002e0811ccf000168806e57911c006403d5540018080024b006b4c80c235e19000280801471014e208042041b5c0024080048108253c8054d3fee400c2052078007c02df3000e4130f3800d40800a5755054081180cec10048631329c00305d4e2400381c948c003602a9c8000a933aec003208232a50006d0800c08023ef009f388022a1085c005408079b1001f44800612c840004a0f0d4c003608108d9001fc0804e02b8a40004413d2400320801849033fc880ae05db2c005e080030106db6080b00800aab0aa6c08262103b0c00f0d584e400420803c89003ac8806e4352140004080a54300b4cc800208000970343f08034080183b026f28803e0802db3001e5c8006080008b05e4c0800414329800e63e11b400d80ba11c0300,
  0x802a970072d8801e0802f51002bd4802008436cd0002cc800a0802b7b0023e8806220c1640040080028d05b17c804e0803a5100067880b4080080500a0e08582080b50100015c814a090c3ab000018802644b4fc0046080a021000a5080080453e000e2080f0f100093c80446fc47c005a09419f1000020801c08b218010e080013d0a82dc802609ad000016c9f93c0026370328001874fcc8000c080038f176d40802208004ff011a0c803e02d280000c08797630000f88084193ea00010080010f00dd40801e02ef2c00bc080683900023c80060800fd9000f808018102eb0001033a0500044080156b0b9678802e064704019408006d3003f74800c0d8b84004c0616d4003c08001cd01f9148014020134008261fad000502631d000121d323401e608003ad32b8408294080d4e3001da880d044a2b80074080d37b001c1080ac08003a1004998802c,
  0x10a0e802a008027ef008868808651ab2c00280804e8b027b04802608000b3080037108e931000c03029800180802bcd0565888024080138704742080e408015d7023af8802ad31744023808003df05e05c807e0729a8012c0800cfb7bd200805c31d0a800540800a67068de0800412b058005c04d260000a032334008408019fd00293480140800f290036a4801cc0d62c00501d2cac003001cdb40078034f540006d2b0d8002e080e0b700182480500800761871dec806602f5a0003c03c7180060080b31d00c068823408000fb05b100801009606004583461b0006699908c0006395018000406c9f00050080fee9001330803c3c47d80024489410004208002bd15dd0c801c2e242c0050080669b0002ec8010509dcc00140849d7b00014c80520cf9180096080024bb33cc48068080398300052c812008017c900f59c803a,
  0x80153700317480622e63d00018080028302000080a204fd2c00181faec400a008178f1001494804a080366100303880ac081ad59000a20804237f884002608008bd002890819008001cf00acb080660801e2510dfc4818e043318000a04a214006e08008c3049058802208015bb001cec801404994c001202672800e4080ac6300b840802408010fd06410882880b28bc10000088264080008b0c96a0802e080017b127adc8054023bbc001a08091510087c88004d5bca0002683059c00640c05ac002408003fd07c47c801a08002f50104b0800a42a4f4001454fd64000608002a503ebe8800a080034734989c80ea09a6e0001e32946c005408005179e8d94803e080f821000dc0802808000ef03b01080180b3940003608a8e81000024800e08ef9c3000058801c0800025067980816808001b100d6b0804e08005994ab6bc80e006c49c003a0804ed700672080860f40b4023e,
  0x14acd4002208cea65000018803e08066b9002a44803656fda0022e08a657900007c81ce087659b00006880400800647221358802008095090004d8804656bbfc003017b1340048080f00100279c801e1f5bd000a203d614000c0805b25000534800608590800a25b5d44002a0639f0002c75617800460200dc006608000f10111c08134080f1d5002618813209200c007801de0401ea080279d009b70810408067c10009c88036080a0fd000b6c800a0801d7500d48880de08002a5011f9480127145b8002a080014b01881c80f845b6b400100805ced00045c80ec08161401ae080394d0073508018080c197003000801a0806179004574802208a618000808002d70492f880ba1b170c005e084e6af0000a8801408008bf30b8a0802e052554008608032d10019d88136080017b1d067c82d00804a4500141c8084155b2c007804a46c004e167b680012,
  0x800b2d0942e4842024a7c4007e0800d8103a5c08002151ce4002408039a704e4f480180817d0b00163c8052840f6000c2080035b0189c481000806cb3000534808008286d300007c802a080075700bee8802408006531b9b8080120800335a2b8c4800a080032908008410064f90014d160200016080029302b6ec8030080010704308c800e08003a10052d8803403f69000560830bd500051480180802ae302f324804c08158ad000a8c81d006758c020e14262000fe0cc64fb00000481360800df301f938809208000b50cfbd480b8082745d00066c802c1055bc007e080035904463080107e8d300062073c3c002a0800137011ff88070660138007801e31800200800c61024148800a089720b00006c802c081d66f00007c80640801c8d02fed48054085e540114313c14002c03f95c008e61365001dc08023c900264881ce080045d005f44800605ed500078080044f1df48080a001ca40001a,
  0x10b414009205367804fc08000d304e750800204f03c007007820400420edfa800080d9528006608027c5000a6480642918dc003208019ab0013608070080041924750080063714cc006ed46fa800101ea12800600801733002aa880540760b00038080aac50015e0818008007091bc0e0804e08003d1005a048010081ce400240801a5100134480544672a4002008005f31118a480ac084d95100014480c6080010f0a7df0803608053b9000774808c7eddd400a83eeafc0340080161900ed5483080373ac00280804025017e44802a579618001a39886c004002ca84000c0991c6300000c800804860400100801271005b8c802c0812ec000c34f16c0006080006108000ef1233b100be08020ff012264800e0800151080025903395900c477b050003c2b5e58001817c418005044c72800ae43426c00a60453c00162,
  0x800655022a4c80020800d812577f88012084454000a030cf0003c11488800087fd9c800480800355c1be48802a60bb7c002e0801acf1f9ab8801e4d9f1c003c0800fb5003dbc80b6080747b001888803008011fb003b68803c080236b0046d080cc0801d7d0128d8802e08001e700d8b4802a0800e09002f58801e080d661007c748018084b0350000e48162080013d080026508377901940803d430051708024224978008e080266903b2a48002205718001c08155e3000e1080a2080069d02b68c809c029b5c061a667f60003008015cd02bd808052080006503366c802c0800d2b01c8ac80060bdf380016043e84003c0801223000dec801a01bd60000416234800084d898800660800853001cdc80240db9a4000a019fe0003e12460c03425c7b6000940800c3100a9f8800c08001a544ce20803808026150d9a3080040e056800180816fa9000408804a6a42dc013c,
  0x980863000018802a08014cb001d64801e08046790034688060d1ff88001e0804f91000564801e0808eb100c30080500d20a0028e03bce4003608019cf02d308804009acc800424e405c003608ba38900001880440813b49000820805808005154c16d0800608003a1244a0480ec080a5c500d2dc800a08000d3066be880500800a3926b178800408087f7000e708018080025f025320804857d5f0008a08000e30105e482720802ecd000628824a080011b0832d480b488442400020dd91800460805b3d0026f4806c080ab0d0053ac8050020abc00480f2fa4006a08002770a99b08006080033b0877d48006b922d8001802f4a80038080133707a9188018178e38003008000891a3878804608005db00420c82d61d5230000c03d8d800140850111000050806c0801bd112d9d8813808003731ecf5885d406d2c0002407f818003e0800097080015d02dcbd006609c53b9000010807e5159240034,
  0x80003d0b3ec0801c020088065a0801e711a6de481082873f401da080a63d000f30801a15c9d4001804ce4c004608002ef111ea0803202f1ec006425322400020801b47017a1080061197ac002a0800fd1064d9080480800e8f048b00801e081123700326c8090d0e0f40016080258d0d978880020800f170022ac803c080a03f0039ec8034080097119f77c802c080e017000fc480168ed9100020081313b0011f0803a080022d05a834806e574b8003700800923104be081c40eb048038a023d2c000c08008690dc76c801852fcb4006a02e24800308adb480006cf7a7c002c080545501498c80421255a0002e080035f00468c80300421d40014080317f001114806aca7c28001a2da76c000a080021d012de080140801ef7039328803c426800003a08008a506882c80840383c4001805befc002c2c444c002a0363f80070,
  0x8256bd0002e4800a08000c11ed3e080da6b618c007c01dbbc001e365a78001e0816d290000e4800c08003710fa76480500c03603000004801208002e305de60800608017b3030f64800a819b40000c702a38006c08040eb02a6f0802a08001df09d56c800e098e40b0000208078026690002208268c10000e4801e080013d0cfe7080140804bf700f058802808001f70140b88048080299b006018801807d62800ba08002a507ddfc80a2086400012808a2b0023e1f059c01e604de9801100266d8037009c798001450fb40002a3e9c8c0016080486b0039c0801205fe2c0030080285b0092f4800e02cfe0003a03f1d400240802ed3000da4806082179c001e080349d08260880080802c93020a288012308b1c004668cbf800020367e400840804d29018f5c804e133100008a0bf75c003002a2d4000434d1b40062,
  0x239e10004808005ad33b98080602d44c0002a0801183003cac80340803d2d005d6c81a4189d5c00120800a97005e98808008202c70011f8805a021d7c00184d03e4006c08035dd0037f4800c17a47c002e0ac4b8024e026aac0022057078003808012b90706e8804808229630002688028218688000c08000a70c2fa08008082490b00049082d00bcb90012c0805d650220b881fc080011505fbe0802008124b50008e0803408013070982c88012080d16b00014480480803f650009fc801a174df0004683ba1c00a2080008b131f40804e0800f0d002364800218f9a0008e0a0ce8700000c8038080015d080025700b89d00640801f0f01a43c8050437c540034080065343dae48008022f9c0040082987f000114806e081f8c50000e880542d34900072080179f024a3c802a01d1580678086fc1d000028805e0804c2100959480060acbc00086027b7400040817d71000234805c,
  0x80229f0bf01080722b5a74001a080541300896880b408003d7005b708004037518000203712c00360cbaf800220386f4019a080002f09d1e0803608004c7026e64802e0814d730015d8802034fcd8004608214750012fc8018080145900e064807408001a307c75480340329f4002a08002e7008a188036080045584d734800c08545ad00003c8008080345500083c802aa33db00046100004319ff8c800e08011d100c8188040080035b0069a88038080220f07f53881f008074dd0138a880e6080215b0074cc844a079768019c080001d08001010e31c10048901dd0000c0803d030003d8804e08f0d81000024801e100003b821dc08006080457f00957c8068083880700031c801c0800c11878b74802c14d4f4007e08e75350000288036080065500a28c803a080b3e1008118805a0800d8719167c801208009fd0bcca0804a08a267100002c801c080025988b36c8062b090f0005e080062f00adc48012080574d0009f080322a32a4001e,
  0x8015b51eaac880300796d8000c085dbcf000140802201d64c0012094ff090000188024858ab000200801381093df080c0080043f00e230801c1015f8000e080013d080024b061bbd026a08e2d3f000058800a0803cc70003b480060800293141558807e080238f00105c821008014b1015594813e391a70002a16e12c0030ad49cc0012080247f000a0883cc1b6480003609b7b4f00000c801408001330130fc801e0808c9f00ec5080f6111c14000c0c0e37d00000480300800cb501ab9480a2080049300f0f88102031bdc00d60391f8001404273000280c3f600078b91c90000e080134f002aac802a71368000a88c6ab0001e080030104e0dc80160802b13003138809e080478301f72480f40800bcb001ee4803eaacc180010080042701303880500802b4f006158800408005290059a0804e03141c00c619c00801880830ff1000188835a080063d08006df0047cd02e808047cb024154800a,
  0x870e65000134800608c6be1000068800ca4a97000760801fe101cd4c800219316000160809c3500ba9c805a08000ef0b0a0080ec080fe9300530880460800d1f0f473480145dc97c006a080002908000590aaee100301ed8c0005008032cf000fe08060091cd0500002080a01a20e0030c1ff9f80032084ff9d00004c800c08038c5012c648018033ac4000402ffc4001e0803373004ab88036096656500000c80240a26dd500000c8036020f8800ce08003e5077abc8196077550029a08004c1c1a6c480142654e40028084faa500003c8002080024bdd4d00805a0802fb3052c84800c08875cf0000a4800a0e4ba0000808078d900031080ee08000a7b3bb54806e7a49c8004e08036bb00aae4812408006cd2b3fa482be08074e100b6e8808415f6f0009008039cd000b10800e080060d43828c804208854ff0000b08006080037309da3c801e080095501c07880180800af30014d882940548f001080884c1900008080e4,
  0x800c310080dc804e080c56f005b80801202bd7c004e080a35500024080140a739800709672d8001e3ed6cc000e083aa0002808006cd006ff08108031e0000fe080f0d900353c80b411d61404a40db86c00640801583000b7c80807d73ec01241227e400123c1da000a210e03c000808103270003f4800428d2ec006c08001610339b4800c0c2d3c0006c6e1a800020672dc001608000350800151057d990012c3945c003e0348f800100849817000048801ea44b34000e08019810c2980804e080055700f8d4801c08208c7000e1c80201bc40c01ce9f5e90004e0c6e6c0118080bd5f00704480c2080cf4d007180805e028f5c059a0800ffd3c2370805c06ae98005803406800062d8004001e1241a00060256ce000360800cb3002afc806e083adf50000b8802e3ed6b4004201bdc80002,
  0x48ef08000a08008e9046f2c800c080fd550004ec801207a388001a7b358c006c0b6794020a0800e9b00123880ead39fcc0078080335b0055ac80400219cc007e0801dd7001c38804a91f82c004e081c3610000c88004477600006c0800c5b00466880480800da303046880ced81184002a29550803900806f9b0194c8818a0831d8d000054800c08051d30105548002028588000c0800287009a40802e08059030003fc8048080062b00759c800c045d2c007e0800ab50d2b4080480619b0001e0e184c01c80800059080024b15f90d00ce08027c50611a8802e0800c731d4e948116080016f015ac080060848d2b00038c8040132e940002080006b08002390ba59100540805e730010d880ea63b1d4015a0800bb760d80080bc0800241027f5882d676252c0162080027700a138800a080290500d4dc804e08000470828488050bd0d58000408023e3001bc080802708c0001c5b56a80036,
  0xa74ec000615799000040805803003bb88006080076d01faac807e031ec000c808107950005f0802a2b57e400700800d4f3b64e480240801e9500549c803232a3700016080062f13f9a4806c08000b30addcc806e080565d007850801c101b3805be0809ce3006f3c804a085f3c3000098806a082386d00006c800e50b7a8000c0803b2d0093a080b8b5df70003808027c10037408036082149f00022c802a0812d25001400800a162204006602d6600024100f3800140809725003cb0802a0800d8b00c094800a08007c933bf58803208008f5122a1480183961cc00108ee8c4012c01b06c00143fed6400e808007510cd9148114080014b080027705d5f5001a08077e101a288804cb7b3d001f40803f5f0012988048114b9802fe081210f0001ec81ce04e0c0001408026350e98b880a201a01400580c518400200801b4f1cac2c804208033790049a0800c13b5780030,
  0x58a2ec0020080cb87000f8c805a0802209019618802a27645400ca03d140001aa0f514013e080320901d9f0870c049fc80024196dd0000658bffc003c0800bcb042eac80140813e3100103480420800c5b1a1800800a08004450079a4800808013df002d4c80160809e270020d0800c08002a10a5d6880de08048a100389480f61c809000360802e190015e4800e0bb8880034080001d08000951437014020080067f06df40803a08001fd080026902be6d000e04f850003007bc7000060858fff000034802a1599b0001c08006f1090078819206453c00a20800d2d004f50810e0800013080016f1e822d00aa0828ebb00022084d408090310060c8802e34aa0c003c380ab4003c0842c77000054805028b91c0012080082300ec0880840801fa50e8d2081e407f1b8000c08000c12925c08014250738000a05814c002c550e640036040dc0024008370f70004c080040813d150024d8806e,
  0x825e3c00280800101694b24803c08100510031d4801808042850079bc80203ceac4002248c12000785720d000621b19cc03b20578e8005441202000480802363049bf08006080026501a964806844c4140078c10654000a23c970006e401c0c004c04052401b80817681001504801e080e7490002308030080c2a7002810802212cbc4011a0800a7b00328880060800be94a2eb4800808016e5193a44801e08006b90040a080242bbb080004097ad000561f9f6c003aa9c410000c08006fb006fa885c604be140010085f0b300006c8048080013d0104dc808c080d34300445c801c080891100135c800c03cf3c000208004cf9ca930807008002591c8ab08038080005308000fb35f3e1005a03082c006c86c18c0082080043f0e9fd08114080102100862880600800115014b68804a028f6c000a080095f2cca008038080018506f6d0803008002d7080035f00ba11000a,
  0x26d64029808031c705691c8110080640301c4a4805a0800d81001558811208000b301b714800e5991f8001e0828b2500005c8028081cbf700042c80440800841002e0480720805e210004c080280818fad000330809e08675f5000074800a5db4600060080009709282080180506d0001e080cc6100305480120800511006bd0815e080148d0053fc81cc01f7ac00261438300040154e90005c09f4471000008810808078850159f8858e044a5c002a0800fa7001e88803005dbd8002a5079bc001c08001370d580480020801e95004e588052080089b004fd4801408abefb0000748010052cec002a051bb8000c0a2330001e08039bb0084548036080021d08002bd00793900c028ce18008a08043b500e184802a08095bd001860806608004b1013aac800c080015d029b8c800608027d1001770805c060ad800160c7fd400bc03b4c4028608002ab018bb8804209dd1c00125200200002,
  0x1b18c00f00806b75010a64807408000c10d375c801808147d1001b8c80880805f570158c48002080c37f001e8080a80800f4f00113080a008000611e6bd081f80800653076b0081f873f710002a0800b231a6544803c4934dc0002085b151000040806608003c701fad480064e5e58004808010e706234880480809c2f0034d880040800d870033c0806808030590009d08334ad4e88021008014991334b8800e9b593c001c08004190b6f64800829e85c003a0800cf1017c70806e0a39f4001609af380002d88fa40024080c5ef000bec805e080221b0030008020180000d3e8040805e81ebd4019a08553f9000070807204b9ac000a3201a8001417e730004601b57c007a08005290806f082ce0801e890071648050ce38cc003a0804e19000780801e228b3400180803e870275ac805a080016705b3e08038226a5000040801ec1009528800e03bb340088080c4b7003f6c80e0,
  0x8002bd080035f007069018c1e88e00026151c3400226edc90000808002ef005b40800c0859ced0000e88010082439d000138801401e860002a6bc3e4005a0912e23000028803a55f05c0186877728005c080658f002120803c040c1800e408037750057e0803628cab40064080da29000e94800c0812c25001a4c803202b9f00064075978009c0800a7f16f8f0803208008bd001c0c801202b768002a0800f7f01a7d4806c08054d100181c80240a6a5c016e080930b000488802a0f7aec006a080016708008f500ce110092990c9402ca08042890040a8800c080020908003ad024d6100520800097080023306bfc500560804fa503349080224ff29c00421466880036080014b98a8f480420e0b98001808005d5006b288012062214004808006bb07bdd4805091d1ac01500890fc02da080074f10a700801808021c7009f3080120e3544001808012c1001fbc803808014a10b72148040,
  0x80206311d140804008000c1080075501e84101760803d370099bc8040140f1c004408d0b550000148028360eac000208005930682d880a20606dc009a12ca80002a022fec007a9c2f68000a01adfc000808bd779000064800413d31c00568dd7e00004572838010809e148046a086c5cb000214803408008db002634807202c7d800449671600070080039709f54080060cda640036a5316800180801b41001038808c080094f028600801808226610006d080168bdab40014080b23f00817c807806f28c000a08005bf23a19880b00398780046080028300b34c800e0801fff1467d0800a0852e3d00005480440809ac300037c81a2606f3000d2080044f04520480320292e800363299e400788e3ff400ae08198650016f08024081f385000098816c04ebd0031a02ad0c00240811197000134802874af3c003602932800c0,
  0x808fef00065081f00d7eb0004a5a587c019e080fcb5001960800a8506bc004208030550007c8800e083937900011c802808023950094bc800c0810b9500576c80200800737008dd480e808001514db92c80e4082a1550000848006080035f120c6080140cbeb80004030b7000140e5c2800120991831000014801e08075bb00cc38809664a1a4002a08009f7005eb880280566e800089c8858005808ccb3f000018803c08001eb0bade0805a0801e7100674480200e7bbc007608002410141c080a40803fad0014988268080016f07d9b880f20800851002c74802802d384006c080208900ebd48020080026b0103c4801c27b10c0018080059f01886480920805281006a10801e22a8b4003408002930800301026a850020670fdc00160800a6300714083a229a0fc000eaf9ea001e65b9204001c08090df00135c8048202bcc00a43be93c00660acdc80028080a3a90003488014,
  0x1c6cb00014751cb80016080cfa9005694801208057a1004a2880300800e3b01f51880b4644d30008008005e700f610800a1966a4003208903f10000588070020418005008042f1009b7880781a178800d0081a7a90007688002080733d0078dc801c01ee7c000e056c30001e4bc0d400163c3828005a0809b93001bb480560800d3f00a348800a9f6dd403920812e69002050804c08004490043f8805c2528e000160812cf100027c80300711e400f005b1c4058e100001145bfe880360806cf5001c14801408237830000bc80105a33b4000e0286580024b618800046083645100005480600e1dd4000806b6bc001808004cf04526c808a4fe520001c9d387800020d3054000c0800ce5011eac807e08006830448d08052080050b0662c4803c5239ec002c42ac2400182913a4001808015050253f480ee0807a0500c8a08428,
  0x132e0400240800511ca047c800e6a57300006080120d00e4ac803426b8fc000c0303b400ba080024b011850808a080010101173c800c080132d084c24801e08001511936388030082b3cd0005888006080062f0192cc8038080009508003ad0726dd002808001390d5e1c80120464280014080020b011b30803630e3ec004e0981e1700002880280218b801220ce19400e808031c002608019c7006dd8804602b3a4021e082e8c1000610810eb91e44036c089d67900002c80c00875fb300008c80f401fd1c00060800ad90e689880140800577d4a440800a080032b08003cb0056f5002c02d8bc008289b410000608002dd22a574803c08035ef000d5c800801aa34000a2d00d800980800b2300791881bc032c0000040be4e80024426570001217ff040044b2307c008a081382300161082d603027404f60800c9d09745880300d14180020080204d006ed88094,
  0x451a5001b00233b000ee080005308000b53b7325000c46f05c001208002c5015f1880501648d8001204376c007e8b73c8004c0800481003c00803c08000fb0b42588030331e780054c5088000de08697c000e0814cd10004288118a58e98000c080028708004250067210032031a24018608002bd2b7e1082ca080b4170011fc819e1e43a0005208002d700740480780802309031fec801408006d306a00481a427e584013008000f1080010d02fb2d001804164c00320800287184148805a0adbf4002a94e260003422edf80084080bbdb0002108032081451300286c804c0803f37025fbc807208000651033508030a3d2b0005a8abdfc000208001af2191b880220803c350307bc802a08002930d8ea080303635400060248700002c0c90380024051ca001c007a160012e0800e8f1d9dec82ac0319c403120801337184a3880362b1a6400c4,
  0x809535005c80800a080186701d22c806e08ad0e7000050803006fbb00066080401b004e34803c082719f00006480220811a2300022881d607b09404b61ab99000ae0800293015ae480100b2ee4003e2bf808004e1000029d6a1148052082d5930003d880125f94fc002008073c1006454800a080267b00a7a0800c6c43680050724168001e08009c71de60480b8080010f08001190159850054080127d177c3c802602ae68001c0835adf0003308020080002f2819f080ae5597d40040080be21000a2c80420800e9b0a2510802c082d94d0003088006030cec00b22018e800620804723003ee480040800b2900336c8030080013701260c802608f17ab000050808a9f6a0c013008079690015fc80d8080092fb84ba4838607e2c0003608105190008748010080040f06c17480b41dbdac00feb427d0010c7c18680002080052f00c284800a0ca5600080c3eda0008408002810a0fd88024,
  0x8009f51bc414802608009775c9f688022080102b03720c800833a0c400760800da30a64288084080b56900036080080800af30252b080340800b230686b8803c0800e1d79f29080240809cd9004248800e080008b3452d4806c080016101480c80045badcc00900c384c0014080750700e89c80ac0800097080009d64c6d5008a080010d0800223112609003602190c003c04dde4002a85f50000060803277000a8c802a087bc170000608012081228f002e2c80ae08003a930ada0802408000172c58a8802608752450001c4807e0807beb012c10805808011a1006d2080da081f5890000dc84b4080057700884481d4257b4400208e714c002890c474002c08067c1001d6c8054080440b019e3480102283e4008c08d2cc00180fea14001020dd74004a7128b000785f6c80006a07bdbc005a3b3118000c4a9ca0000e16eea400a0092ae01000024805607f4680028034ff80104,
  0x8000c708003710277a900161ba40400262f72f0001e1feb9c009a0829e7900006080020800c9d01475c804c08001a30800287030625000e779588005806535803860800527005f5c829433e37401c8055a3c001c4921bc000e08000f1041ea0802e024cb4000c2726940026080f503000a6080828e96ec002c033154005808018ad271bcc80a208013bb00333080842323080008080c56b0010d8801c032dc0000c08000c7039018800608001af9a32e480b6080040924e410801815ee00000a0807e910002dc801839be7400183e4c24002401b69c00240800647063d14802422b6cc0012a9c7d0000277f114003420c1e4000c08002b319db8c800808000e360407c8016063810007208026dd011bbc802a24aab8001e080a70f00030c81021212d800fc080004f08008c303e3a1013a0c0a68d000004858261670801f8d6d1580022,
  0x80049353f3548004083470300018c800e05b618002273848c00120800067080010f1a2f210054039e880044034db000706212d00290093ad00460080e1b500681080e403cd08001a08c88c100001c818c08013370474dc802a0c4e98001c080a5f70002d0802a181224004e080036d539760803e2e25a4003a080071f6f6b70802a0800139080024103360d000808011450013248028080010d08003b9022b3d002037d21c002e080e2c9000420802008006bb003520803a092a86500000c800e080086978f4308010086634700015080900a28d00014048298001008014e3038fe8802408014991989c0805008009e300bce08010080037725a58080b6081ad13000f94815a9cfa2005dc02224800d4070300000a0994bc00200801b830c65ec80ee080006b022830800c16a8f8012082ce18006c30ac20002008c42bf0000a08012080069d14f4bc8036c1a7100012080051700526c8012,
  0x80064900cedc805a0282f00002080e657001684803a0a3608004e08006d3059b8c80480800f0d001e24838c0800c77001acc83462255b8004810c09800181a020800140804a6b000740801890c290009a121adc0012200000308000497205890018144be8005a04503c005408004090114e4800ecac2b0004208002571288cc802209e9733000018805c081b77500085080280800e3b182c40801a0804bbf01d20480fc080cd670005d48024080aa470074bc8060081351d0000d480a808033c100211480280800269017904805a0802c9f00112880c80db898021a93ed9c0012080a300386080079d35e274831808185ef00248c8078037db400580800e9b00128480360800397d34ef8802c0802a5f00d4b08024080010d080055701449900040c98a0001e080008935718c80425fade0001ab5f66c00040800515222e04809c0800137080015d011b5d0014aee714004e081e72d0000e880460224c40098,
  0x82060300007c838e0652e0000e0354c40004385224003c08073f300af2c805608036af01d87880521866cc001e38dfd8001408004550054b080220803d37034674801408332290001ac804ccf9a2c0054080045d00bd3c80440be82c008408209c00463778680018080025700adb8805008003c7014798804c08044bf0175e0801a080144d0045ec835a4ac168025280e03c000c0c97f4004008036110033fc803e125480010e08048070019b48064080005908000df02a15d0008050cfc00040db2ac000c0800f0700450c805a0805e8b0031c880080804a7d000ae88010082048500073880180823fc90009788012080c0b5004344801208740e9000030802a0bafcc0078102624000e02fbf00010080094347a630803005a6300036080026b010b0c80260808fb300d9a88070081aa550000a8802ac0668400ce080049dcd9b2880d208009f53b7c5c8058092a6c0018,
  0x8022bd0a495c803a08002e7030fa8802a08010fd08451c805a5ef470002008e13001a26d9b9c00e608000353af52080160802f110008dc809e0804e1d0120e88030060008017e080002b1cb1148398079004001c8639340162022b30004204beac001408008ef2dc5b480180e7a6c00062eb368008808004558d6b58803007f338001a06aeac002412047c0058939594001e080017f02cfd0801401f688007e03427c0006080006504c300807e0814ced00053c8142bdca8000080801169002f30801208212ab0004b480a6080006d25a4008074080037700bc9881ec49064000a0080422f007200825a080fadf00022c80460275400038214990000a08c424000880ec04006008006c500d1cc80ee05f430004408007570020f8803422e5a0002a080009501a3dc804a08026c9012e78802e080009d0182dc8030083cedb0000848020,
  0x82309500006c80261450f0006c960178009a081653d00027c80260805fc50004d8807c08001eb1b6d808114080108523a258802a08003f10e730c800c0804297034fd48014080263b0038bc80242275cc00f004a2f4003003313c00840800f0d004b1480b28cd270000610314c0014081272100205c800408082f100084c80021c52f0001607a784001a080587b0025f080420800f6b002764829a083dc8700057882ca21c554043208161b3000b8080061787ec000aab9de0001a5cc614006c08005297672b4800408058970004d480060801867002040800e080006506cdb4801c080049d0288fc8032080694f014ed8800a100003b34acc4804e11a8e8003c2f4c600092085484b0001e4802e08003fd68a420801808004b10234308074080a0010014c8803408078a1005760802a080047f00780c8024080e6ef00012c803608011a500ae788012084db15000204800c080134f110f34800e121c00002a,
  0x800035237bc0800c029618003008467950000c88036080006b53d814803c08045bb00070c803a08000bf06bf70801a0801c2705c6cc805a08044290073e8801626e9a4006e080025901478080520805c8900492c800c2b96bc000e02f848004602bdc4001e080026908008210070e100600800c0b00192081340a2938019c04428001340211180156203a2c00060800acf5042e0800408003cb10603880600faa280096080033d007b0c844676f5e0008a06ba8c004c0800053105eac803e033f68001c080c4cf006a808032081bab10000948028098847f00000c805c11c3bc0016cc11e800080888fa50001188058080052f03d9f8802408042850065a080aa08024c500b654803c4ea0240030a8a324001c190884000e08007f71e0fe0802408013ff02582880283c45d800360cd23c01aa76f728003e08003fb008aa484c0081890d0002ac81d6080041901fba08022,
  0x8c26c00123c31a0002808198cb0000908072080509302a2f4800608033830133e0805c084143500011880480862dcd000088801c08004a303c96080660802c5900180c80300800a1f04a40c80201a932c0034081911500048c80a808040a300368480660800b510048f080260855f4006008169df00023c80720802e93001780800c080d289008938801c077c1000322ccc6c000a0803aa902c95880bc08006df472fc0800c0801aa701368885505d085801ac080c25d0002308072039a540010080006717127c80080538c4001e2f11a000820fd2e4000263f038004608044510005dc803008050b701026c80869f8fe0010208039a100058c801c03ad1c006e0832bc30000988004045e4000de087bc1f00015c80740331e4001c39732c002a080df99000c30834809ba00023c777188010c08007eb01059083140a396d50000088046062f64003c08001f70086948002,
  0xfd00c00341353cc003e08016bd000c28804e080119b1698f4803a0802a5f0048a880ea080183500336c80c26fd390001058f8f00006080189d0722f4805a0805209012b10848202751400100803a03017b74806c0801d3901e2ac801a08016cf0915408022065e440018759684005a7187b80020080fb0f000458803c0801c9906166080721a8544036c08018ad041efc802264bf600024dcc998007e080016705669480080801cc900298c806408212a1000084807415916c004e0209c0004e080217d003fac8052080049d00d8008026858a7c000a08082cf001fe0802a083a0a90002ac80500211ac0006081e87d001a6080220a9574700000c8008069014019e0824715000170804c3599b8004e082adb70002c480d201ac280144080136d013c5080e408000c15fce688230080f445001b0882440800c772265008012080403f003f54811a080060d03fe5880261589a4000c,
  0x9484000ee0800161a803fc80aa12709000ac080f241005b68802003f2d800de02afac00e2080ab19000348808c08004eb07ac60c0480803bff0006d080640801bef00b0e880488cf7780006080158f0069b4800e4737b00022095244000209717030000288082063d4400120800cbb08e920803c080207d000a38802c1bdd9000a61a406c001408008ad010d0c814a0292d80142122514002c08003350ac29480880817527000294830008a29fd00005483ccdb296400d20a42e00030080266f0be80080029efc14003c080238300bb1c800a0800a67030cf08002028f1c00240806343014edc80227ff0e00024019f98004a080012508001f70df1e5002a027bb0000a0804a7d0059f4802604cf7000a004d910001e0803edb00063c80980800301b1a85c807c2ca80401280ae9a4003a080141b000f18805615da2c028e08016071f38a08102,
  0x80098f424704821808089b9000a7c80b41c1a7c00880801a4d01d0048012643aa0003290a67c001e080010f5c5f008046ae2fc4005605a778000608058b5000a34801c09183c003c080142f0034748026195640000a045b640020b90d1400340ab9e4006204ec40006408092bf000408802a35bb24005008006d30042d4800a08010f32ae19083f8080007f08002b306f681002808000e3040bf0841414e3380012080281301a304808a080010d08001a501b3f1002c0824b470008f8802265b944000e63ef68003c080036d01ab6080e4aa453800041f31100024086448002c0eaf70000408009ad003ac8805c292bb00028080004908003c70943e1007808002a108003a901f1d10008744e2000160801df90e390480360805149019c38800e5aa16c00167c434000080c9cd000520eac54011a01e048002a0825bf50002dc8350080d2fb001b048012,
  0x800c770052f080063ec474002e080160f135b588102067cd4001a88e3b000520757ec003608001df080024108f641002c08009a90045988036080031d00ced4800cb5c7fc004e0802b3d0084888058080128f1e47b880120804e05007c5c803c096174002ad55778000e080993d0001e48024cece1c007cb8a97c02600b5c7c00a60285c0003e19909c0066126728004804bce800a00800f0b0062b880ce12c104002808000ad024fcc807802b41c003c081f9c00200b72440012773350015608032e901a1dc8024dc1df40040a14cb400d2081165f000d0881160801849000adc80220802327007b7881400805219029078813008001396eb3f8833ec56bac004608003e50222008014054608000c0a6040001e080056505cc2480360826599000698803a08016af00ee7480840716ac000608000658fd27080780801e49000960811a,
  0x8d771100005c80cc09c3f400240800ab53865c4810607c9200486080146f00c62480680801ea101ede48006063bd80024081bf910000b0801c09725a7000018806e05aa940010035874001e12cfc0002a0202ec00685b642404ae08f940005008838930000208034080550d007a888038195f28003608000f108001511d975d000608bdbdd000050805e0809ebd00018c800e8e3238001e0806b9f00ed04803c03383c000a1a2ef0007e02dabc0072028a1000380815ea7001ba0802ea9905c01fe0800a97037668809e05561c01421000049613fc8809808019a301e2c8800c01f78000b408005150152c880240ecf9000186182e0001c08067df004398812c3012f000080800713536600801c1b8e080048080336b0015188080659d080018437618000c1fe1100094080008308000b510bf790114088a931000060828e0ac194028a,
  0x9018cc00480800115080037701476d003608003f5019ec0808a1e46bc0008080d0401a80825cf7000324803804a254004e020740000c08073e70031d880186f7ec8002203d1640048083bf5700003c800cd3991400e63e5240001e0866faf00011c802e06a758008c2edb90000c034288002a2283a4001c0800e6b0032dc807a12cd88002e08000bf16a6f483f60801a17004ef085a20801327002da48030083408b0003a4800676100000401d5680003e08083d7001ab48030532d9c0006afedb800240806c190129b080120803afd00476c8028735e94003c0800a490041ac806c0242ac0020896b84001c08103ed000294801e0b4168001e080062b01737c80660801e8f0b12d08020022eb000180d8be000100818d090000c0801a082a3c00044e1f8c003608004cd4e826880480800b51016c388036903fb40068,
  0x80549d000c9c850409e182300000c80184cf95c0056030c80007c08000ad1cd7d8802008002bd21a4c8802405a50000183057b000066e341c00366513e8007e08009d938831c80300805bd50032ec8010084446b00027c803808002e700940c8046080038f2d18608032969614008208065f3001e7880020e2d1400780236440190080a10f0091ec82220800125157e6080a208016b500e75480360803929001dd0804420d9c800fc08005cf1498108006096c9400d20802e1900b2c083b80870b4700003080f2080050300352480186a8494001e080063dcba880800602b2c4000492c34c007208008230510d8800c8dedf0000644064c00a808005ab081cfc80360800185235e1880260800bc300724c800a080d2bf005e388008080509300041880e80820a65000078802c03019000540e84c805341000059222400807c4f9d28003651a944009c03c5ac0054,
  0x800a9f7c1c4c8170080229d0038a480820861f000360c7df400320801e1700c6e080402f71e0007e08000e9080044f010045001e1baab8004421676000c0081dda1000b20800415424800ae080767300042c8020668c5400420807c0700af288004343110011c0800115080017b0102c9000a0bec1400a40815b4700163c806c08006dfca22cc8016080524b01f938805011c4f80012080346d0005b4869a0806ccb00ae6080a491a64800d20286b400580805ddd000354800608003a9080051500e6e900320bca26100000480885b830c007208115550004e08024440f58000606fc0c001e048030004a0863b9500005c80420978380012084d2810001fc800a0806a6900a680801a0463dc001008a467b00003c8008086065500013480b497e7c4007c01a8a400960804735000cf080260800407674c7480120681e00070358a4000c0080048103f6c080b4080835d0001f882fa,
  0x8000e9c579008102080074550096480ce080130d026620801608075d10009248008080481900055c8042252860004c02aaf8000eb25cf40018c8f4d40004086979f0000e4809e2ce228004e02a4b4004243629800460800869002de48008043c7c01060811c77000150802c0800d8101572880421633240036080f529002c18843c080189b0e1f90806674b644001a33e870000a2f8f1400261764d0000a01c194003808403d90002ec804008051f700d44c8056049ae0009a0277d400320699980084080165501d9c08058c2b1700068080327b0007c0802410b62800c408000591c48b0802408002a11d7798800e3e725c02ca080049d00dee880c00815133002a588048080214900800880160c0b7c0006080007108002ef02e7710012080beb5003ccc80740af70c001c184efc03320801fb5002a08802a311024014a0802e33070a208046,
  0x9f73b800ba1382140342080033500e000800c090fc45000028801c0801bd7000f3080a2080789500459c80620dfdd80022081d9e10005ac801e200bc8001208009fd0e991c802a08000e902bdd0801e0819ab7000f0c800604114800480800853b695688030081d8a90000d880b008010c12eaa98805a080898100031c80400424d400aa09ffe350000108042118874002e18000530ac1708212ce098c0354080254b001f84804e183008005808010b1036af88096080152b0081b4802a080008b0564788090080455500211880a808025bd00082880260c9af40016080025f16ba50801e0800115132e348056b608b800ea0800fbb0178248064035e5c00962ec0800012089f49f00003c804a08005ab004b68806c080024b1e53308034517de800360813feb00051c80560623500006080023320b03480cc080aced0021c480a608032cf000780803c02c17803e088974800464b7b5400de,
  0x20934000688a5e00032088d9c00a001b15c00ae0800de557efa0801a080134901203480302c592400a608021b5001080808a080edf500015c8012b8729800ae100001708000974ec9b5007e0818589000870802a02eb5404b204cf88003c5ed24000460863025000054800608000ad06cc78800c08084ef002f70801ad3af240016080ffc7000e10801808296c300018080a40805afd0206f8801007ccc8000608c32dd00003c802608794fb000040800c080067904625880342d8c400012299ab400182ac48c005008148df000124848407f6d400260802f75008068800a080169701e66c803e2d21e8001e1ec9f4000a01add800300800445026508800665c0c400061000011080007144e26100aa6dbb2c012a0ed4980020082c7b9000578804808f954d0000588028aba878000c2142c000687446500072caaaec02920218b800f8,
  0x2e6f4c00b80a37e2900000c811a080017f184020815c080139d0a1d4880360f699c018c4cff74023c08001076574948064080c77f0004ec802033ecd400161b2568006208335c00480800337080033b00509d005808047bf011c1c801a0800e8701120080480800b2d001f90800c0803c17000ec88016080019100cec480240c060c005a080055d621c90802a080008b16cd7c809e11a760000c08033a10194f880a2bbddec034208002e300524084ec0800067080010f1c39890010ce1e5800180801ad51a09e8800609d8e400240801051019974804a08008ef5c3810800408797800680d67c80016082cd1900050480083814ac000a0806ef900169880240807633012540803208003b300452c8108296c6c001c080826f0035ac800204397000460802737001f448078022f2c003803cde4002a01bfd0002a0812bd5001684808208002f904fcf880143634f0021c08005bf1b1c188016,
  0x873fd3000040800a0800c31004e3c801a2fb018006401a5b0008608045c703c61c80760207d8004e08000291504ec8146071050013c080ba1700aed88012080013d09bbd4802c0801f670035a4806c08002f501c8a482ca02aaf00018080010d03c10084560808df70056bc800a0803037001440803c0442080084080011900ce4080260802231002b9c802a02a760000a080015108001a300b6950030393594002a0802f7d001f6880487ff3f80024080269b06d980806e080cd3d0004e4800408243f500006c8024080092f5aa77c802c21dcb4003008003a900dffc801ca3d6dc00aa0def1000a60800ce308202c8030080045d05976c80082fb28c000a08000ad08000d3c17dc1003c0697f80008d50dd80022080025f07e27c802608073ab003c28803c1e451000ae08386c5000044802408001c108001cd0fa8d5000a08001070151f8805ab79bac005a0811e4b0000f0805a08006f10fc2c4801e03516001ee,
  0x80010711610c80bc045584017a08045af00f2f880d20801e25000bcc800a0800a93006360806695ee9c0060035904000604015801040805e57005980812c0800b1109872880d237969c000647e708000a08000b5220ac4808002b43c0010dce774001e1077a8007809c5e800ba080085f32427c8026ae8e28001608025270bdeac8030899ea4007e225f30016e10d5ec006208004bd0e94508130895d7003481000097020ac0809e02768c00040ee8e4009209407e300002880300805dc1000338806a08000a308002390d38b502c40806ff701d79c80020824eef0002388018080adf50002488028080328d0638b880380800a7f04fb88804ccbb470000ed5d7cc0046080044f3f47b88068080028d00a048804c080033b08008db004c81009c083472f000078804e541554004a080013315e458801ed9b6640024438a54002a0724c000360800a931e853c808a,
  0x8509d70001d880600805ddd0017a88100080002b080032b07f5a941e004111800620d2394000623b44800cc635e90002a18cbe4007c175d340096085a481000228803002ba5800060d5aa400a25d0228005c08004c70466f08276080017b080036d00d48d00a008002c57dd27c808472b1b4006c3ce3f4002627b84800180805c7d001cd880940801fbb005b8080080fe29000580803599000840801808016f70ba4b08044085d3d7000028801202ad9c029e080c02900217880aa0c5bdc00280805b3d00039c80480800f590047f4800e0a63e800cc085940005e3dafc400061ae968000c08000b3080010f089761003c0800199080022306a069001e0800989017c64804a907da80204030250024c039488000a0800b9b9b96c48006027288008a08d6cb700006c800608000ef8bfea880180315180012080013d09987c804a0816c2d001d50801e081b3d90010948028,
  0x8018eb038e8c802c0304ac00cc08074ab01b84480ba0855df5000188801e0800b9b1156e4859208001bbd086a88020080399b000518804210cf240028080a21300870c80900a077c004e0fd908002a08f24400020fb570004c082c97d00007880020800b6500acac804e0c27b8000a08005a7d4772c807208001b78af6c0800608bbb400b6080dc3f000f98800a080bd8b0002f4806e8f6798001c080079d001fe0802008012cd00892080c682911403040457d4005c080d727002dd48060080023b0187cc80160800ffd04b5b8801208003a9008bec806808020fb01d1f48088077a2400a81c25ac02fa08040a30556e0815c387e8800020800223080022d00e4d500287041e400121a66d0000e0af18c005a02a6e000580800097022830806e0801e490f3cdc80667f1be8004208ffa5700001c802a0f2f30000c0431a800d201fafc001e087bdb10000388060,
  0x7c9f400ac01bf3c026c08061ff000cd481c808006230676248232081f5850000a8806c840f300048080ad6500030080140800833098218801c2b7be000184eb190002c08002b3028478803c0800c2f537e2080220862f9900002481a60800223007bd080fa24c384001a08003f500d4f880121818dc005a7898f0005a0812efb0003948082085306f000048805c08011e73807208012412e5c0052080002b19999880080801dc5000998806a08000ef08002cf074d5500c278e270048a08dac6f00003c813808004ff1276bc800808005cf0132a4801c94e534007408035a1000754801808002dd4f3a74801608000a708232080481206f0014a0802b7b001a9480020800115208fa8800a0800f670e5d04801409fcac0072d5bd68008208076df00759c80500deeb400a6080bd4f00031880ea08001cd080026b015f6d00200804903032f14801c32fb74003208001df018d1880600858e9700005880120322b4001c,
  0x84b5400a608a97800365423040030043314000e0fb980016608005ad1cc7f482a6080020b592d88846e0805243006474803808006bb4b148c801e0800443773da0802a08064f7003ed480160a146000140c7f48001808000e502a908805408816650000208060b3b6a0000a0800e872b266c80200800083033d9c80360920deb000020802807dc70000e080094d03ca6c8048080043f00b89c801c0b190c0002080dc93002648801c0802a4f000e70801e08b210f00009c804a0800fb3003a60810208000df0406b4814208008bd002118825e947034018ca828ec00680801b55005114804803488c001803f25400780800bb9004f04806a08d27001084ad0600024080051500d278802c0804d1b001ac0802e03bde4000e062df800584bf2b800ce16670c0082080504502f20880ec0267e00012080aee90032748010b93dfc00027cc3880066,
  0xa2800012a0821c4f0003e4800edc92500070080214f0646b08032080ea350000f480ae080c775001070808e08026c301971c808008b79c0106080009d02e9c8823c0966b00042080878f000ebc80ea7116f80094c74f70005a0801a6902cfc48014ada1c400300806983013004805e080023b03a4888042080063d0981cc807214589001b008000a389df908270087c8070000908032040f840016080015d02d5a0800c08137d50037088044021200003c0800a7b006fb88078081ad8003c231fe0003608018b3016754803a0cffc0006e0800c11001a3c808e051ee801d6696ea40006038f900076137ea401aa0801c4f00135081d008373790000d0805e1700dc0030649e840026b597c800186a59080006050d4400600801fa502a28c806013ad440048256454013e08000e50237808012037ef400040e7a440050,
  0xa5413400b434b0e400de33c9600150080006503bc40806804d890007208002b30290b4802a7980380028080245f000bb8800e0801949005ffc81c2021ff8002e0d0584003008004d500d92c800e3bfa5000660a5f7c00300728d4001c673fa400300836fc500006c801e0800305017eb080380806965000580802808028bb00099080500800dff01f5d0810e0c9ae43000004806008006cd030fd482a003cc7c00b40942d1500001c802a01f7c8005808021e500448880020b8fe7f00000483b211b020002c08008710323d88004080010d0351c0804295a354001e080161509048080380810cd3002710802a080429d038a948030068ca4004608002230235508086080149f087e5c80c405490c002a01bac8007e0800449006ad4801419e9f40004080298300a65c80b450f13c001a0362600046802fa4003c080055700cc6c803c0205a402d2,
  0x828c0000c0825277000c18804e08004c703681c806c0e8e9c018c239d540150041b2c001e0873c0000e01b7ac009c0800fd103370c803a0800097d00ab88072a3eb4c003808006df006634802408204cb0007248072086447500003880640809343000ed082ae0801f1b00fbd4833a0803e65009ba0803208002e74e3d9c802a0807a1100dcd88012dbdf1c001210c1e0001808016750535f080128b9fac0036080083300df6080dc0822555000588819405d640005e0801ec500a1dc8032080201d0009a0803c2ed9780052080132700777c803803e24c00721660d00022b8107c009008006fd00285c80660bf10000080802e390148108076080016101d844808c4c615c000a080003b2d2e68803e0800ad94750e48066059b10005e08019ed0033b480681a743c04620809c5f00e5408010080059900ea6080620d74f4002e08000970800139363c0100f608023d50335f48048,
  0x80028d00923c831c240384003808010bb0018ec80520819783000270800201a50c00060806ca1019460802808232690004b08098020c20023a11a1b401c80801039177fec801e08001c100af608022081e38f0000e4800c8af6e4002c059134001608001b17c77c0804a01ad94001e0800d1f0e729080947c7628008a08165f70008ac801e080009d080010f044a49003c1d2680001808015370104d0802442a9c8002c1a14d00088080004f080024b07602100fe09458c003c0bfa5c0042073988000a087147900003c80145c31f401fc1726bc00420800c890017d0801e0f225c021c08010b100185481b20eb6780016100002f4be22c81ce0bde1001d402e7e801e208250d90001ac800c083bb9d0000a4802e090510002a0802c23001b848026080011901dc9080363e2b4400180813fb70012bc80a20802c2f0005f080ae0242cc003c08006ad08007b5003af5002e,
  0x800e215f1530800608002bd00d2d480049622a400ba0803d9d006af88044080035f0100c08048080021d031bd0806008082c7012f70801e2a0e5400d00805d1900086480020800065025990801c08319c7000498806850dda8006a0a5edc00020805a5b003e30800408010510020b880380812ea700183881662934e4002a08000610551b880448eded0004821c50000d008002f50c82e081281a5030023e10a0c4017608007ed017b4882260804d4100843c801a1d4e38001e080258d00ccdc800629cae0003c08199190000e881181f21c8009208da7c005ecc94c800600eab2800480803eb901c2a880320489bc008408002b30d394c8010080585d0277a480a808001010476dc8066080032b024ae0802a09ff3c007a47bd980076080011501d364800813d6d400123edf3800ca084ca7d0000b480500664f400d60801945040b18818c100006d16f8008062,
  0x80014b1070a0807a0807d0901025c8096299b40004005c7c0000607e57c002008014cb000be480285bab14001e080f5db001d5881882ddbe8003c02f3e0023801e51000d408173110000b8815008006fb027628808a080040f1dd7e4809a0800647066960804e08209290008ac805a08006112e88d0801e02c5740036080121d0345488060080e80f0045d8800808006d3002de8804c082155d000480804a086278300011c802208011c34a4ee880240835b4b000120800e0570d4008a6a6df0016806c02000c60baae45000004810e080582d001408817e0801d5d00846c80020b48180006267d9c011e0812c47001cb080cc08018b90014b8809c080017f1114e08030c3c840003008026d50587a0801838d7b0001e08000c7080025903570d004203b3d003d208013490e7024800e0803d1f03397080240807957002d088024089e84b000020804c03dd88021c0823d1f0004b0806e060b6c0012,
  0x7e21c020a037c6800904036c8004a1003f4002e2e435800f00851533000048805c080f0c500014080160800649002694803e081316f000d18800428000038a0870c5340800097080010d027a39002c1084d0007c01a80800481a2db8003e08031c3083aec800606c1c000360cc8d40012d075f000361c8844004601c878002c081710d0015a0801808003739f04f08006085382b00010c802a0801b4f02bbb080844a5b58005208228d90000e4802608b8bcb000098803408003f56ea450804a080456100110c816c08204bf0000cc802a08000a308005cb0377110006a2932400c81471340028080063d6ca23c80c8093343f000014800c02a4fc00dc0807f31000f8480c8080359b084d4c81f2948c7000bea2077400b401d664007a0a9e525000008803008007512660d8804601b684011008000c533233c816e787d3000060b95cdb000004800a08004070893d08018,
  0x8191e100187c808e03678001b608004fd03387c83d208387790004b0801208022390feb5c803e081fedf0014f080221117ec00182af27c000ec28b4000123fccbc00b20803eef023b98802056d7180018080417b000ab8804c0807217018150803e08059ff0016648012090e4a5000050800c080286101cdc8803a0818377000a14815e3b2108000417e5c0002408001af00bb08808c0800355013f6080ee08000e5080016f0294850194080075707067c8006080f6df0007f0806408001250eea588014080305b01f7e080f00daf8001440bde0804020826b3700031c800a083680b0007208018068550006208000e308002830200e5007c0697a4001e0803c0102272880125f84f4005c086775300005c80126b1f28002808002f9d6aa4880b4080008b069c0080120805b0f02bfd4801208005d1889e48801e05f46c0066080332f000ff08008080c4a5007ba08006080b4f70005bc801c143094009e08001bb00d6608052,
  0x8002cf01657084ba094b540132041778036c926040000e082c8c3000be48010080014b00cbc4800e23a4b8002808077c5001f38801a411c4c001e08005db060d288012089d83b000094804e132388000408002330586e080aa08005cb0112e480040808aa3001ca4802a20ad50003e0a5274003c08003f50800463003de5000a0801b73001b4880200800cc78bb8c8802e08059210024cc80f80801aad0017748504080e8db002f9c80160800b51004518801413f6c00090060ce004620801c8d0132f4801602a45000061cbf6c001a0804f07003670802e0800a93023eec800e08005094aa4288076075a8c0030025b0c000c4f82ac00020801085075bf0803001ea30000610685c007003735c000c082f59100059480c0084e93b00033c80b004d51c0028d2e844003601f410011408030b9000e8880f208011ab002dd4801c083339b0001a48068080072715abac8030,
  0x822db3000688804c100001f0800061075c91001a08fe041000014801c59ce4400f00fd6bc002008043e70008d48028080f38f0001a480960805a010004388014722fe00072322e74006c03625c000a081c703000090803e0800a49016e74803a080877f001f2080560452bc0040080020905241c8066c6e17800aa0800d03224efc8046049fc80026080013d08002a5022d250048080110501b0ec827c652fac05be080d5590004d8801607b27c0006081e0f70001808018080041904a250803e03e2b4001e0800a630052e8801cd0a2e0001e0802a4f000cb48012c71a000054030a3800181c3b780042080065b002d6c80300800e7104fb24806c029f04001e1d9430000e10eb9c00943b88e4005c8b3c04001e2458e800426ceb0c0028bef8fc006c080005905badc802c1ce14c005208003c70093f080620801a5104852c80dc59b02c0032,
  0xf12c8008e0800abd001d7c806e0802417096b30802408006076aa5b8800c08037df00079080760800f6b6293dc80482a3f9c00440359bc005e080181d013b908014a1af88000603037c000408001257641248018080e2fd0003cc81684d5ee400980819457000ba480fa080009d04eb108090a8bcd0006e175fdc01f239b530011801d220007449ee9802f41419b0002408024df0d6588800408000476e1b40809e4e574c00d0080005303d98c8002083cd2d0002208016081f8910001d4808a0e4c6000a808002e702ab70801808002932c7660800e1a1afc00045435c4002671b3300004107a180072080809500153c801a0800f430030b080b8080387d00d560800cafb79801740813069000120802a0808c53008ed4807e03b1f0001408036f70025588130092f5590000188314088cfcb00002083640712c8006208d60f300004480165a1ab80080,
  0x801b47002714808a22bcd0002a17e44400c408006fd3b049c801808011c507e624806e083047f0000e880960819c390005cc80346efacc011c080074b43e0bc8082033918000208009d9003d04801608012df1b52f8801a3d364c0112084e19d000030851e080038b01d08480ca08013430048c0800609bb2c004a0803059033a60803a04e2ac00d804f8b4004a020408000a08003a1107f64800808525bb0001f48034080a05700039c80442e525c005408021c7005d2c801008000710a878c8044087862500004c8004080035b1afdb4804e080152900db60817c040b2800640800fa70041a081d008001750169008058080042d04827080200800b9b001990807205dca400241ee93c00040800bf5002ab480020800ffb0a205880a03b0178006e080597b0011bc8064080669b010fa4800eaf0b5800760800089036fcc800603ea6004340802681003448809a08044ab008f64802c06806c01c2,
  0xc18a600028080094902f7f080ce0800e9b2e547c837608001390e9958803608041f3022194801a0c69f8001608003350095048032080011908003fb00d7390052553bb4007e6839b80008038ac8000c08116f5000cd080484fea000064080457d00292880bc080010f0c83c0828c01b9d8018c0a7bb00006528a5c0026865388001e080b0410087f480100a7cf4006e080008b080015b3d4e01000c0806e3b000988808403a7e000164fbf0c001413983400300fdd84004232c9f8000c08000e5035e3080180804a7d0009a080540801237026218803608513c01420802add08677883d2080a81d0004d480a808004190577ec8002974bf000060800ab5001c64809a080038f016f5080020d64a4003c9e94c40006083761b0004d880040800a21014d0080502463200004059058000e55b82c004e081ac35000460805a4aab8c00520800c610097388032,
  0x8018771da90480780802a2508611c81f2da08c001c00279c0014a05ccc400260384e0001e070fcc007836857c00dc020a840036080b051000150800c0800503014688805a08175d50023948068050c24009a042b4000c80f4eb0017808024d70042c080fe3ea89c000c25357c002408038e103fe44800a08001f700c5d0802a037344006e080077302f8608046080005916f1c480980388e4027035909c01563e67c800cc0964400028080d9330003908068080009708000d34e766100460888bf500008480020803f7d01121080400800059080052707b5d1003c08006830964c8807e080e84f0040ec800e08000ef080038f079a81003c12b518000a08018c100e82c80140857269000074842a12559800260802fd10061ac8028be52ac00540832140060027da400b61c1b2800a208013ff02cef480c00802923005d4c8004036624005a2ea4d80014,
  0x80188f003830802a02e454003a1974a800da097686d0000148028d7a30c005a91c17000080804c4b025be080065828b4000a0803335001bc0802408000a708000ad0915790032080001f080033716b6ed008e084497d0000d880020fc824001c08006830897e48024080024b05039480020801b410050f0821001d4d001e07fbdd0002e45a3d406e608214bb0008988004080036d0308a080120800761002eec802a08007ed0b2c9880060807091000744800c088d7d300006c802a08000c1080015d01821100188697c00020080a7ed000a00800a0800a3d090e34802c08003fd021e5c801c0800617bd6cb480780801f0f0777b480200804d5902d65c8018080833f000ac4801601e0f0000c162a08002403819000020800137022de48036d09700001c362d78005c08008bd005290807608001e7031ee480b608008ef0021b881a8080b11d00073881628d234c008c081809b000184804e08000537dc710800405a4f800aa,
  0x800e7d0d203c80500270ec00460805d410007f8803e080058f3d2a4c8034080007196bf1c801eb369b8000808008050071c880941558b000260847cc00520801e8f0e89e0800c04ac88005a5feecc00a80800083080009d161bed02422c5700003c081bd3f0001288348082fbd30000688004080028300e070802a081374d0009848042080e5210025f8800e09f8fc000a080a379000228806c08052730007b0801a18edec0132187c18001e1dfffc009a0800edb099ee8807207b2c4004208001f705dba0800c08001af0412f8801e0800067913aac800c10fc8c0024081f7db000804801e0810d3f000d5080c80e8820001005520000b00804e8b000fa080a008023b102c2e08012349c440024080368f04017c802408006fd00407480b439fef4005c081116d000194821c081436300155c807606178802fc11db3001c6080166d0f8acc80e00e0104001e053a08003c,
  0x92470300001880800800a496af6a8808208043bd00576c8018080ede300423c80600800281aad3cc8072081589f002dc0800808031b100a750802e09459af00000c801417e514003637c9c006ea08075eb000464800c080a001000c7c804089dd8c0024099ea7b00000c803285ba28007201e2d400d608022f7098d188078080033501b70880660800f531f59cc806e08dc80001e03f044002208000c104c5008018080a4c5002cd080066cf954002a080746b0004b0801402fdc8003a08005db03ab5480361c53d800240801003008fa08054cb31d8001a0800107080016f0f5c0d0018072964006a051b40000e0802b33006a34803a080125f1a829080aa08002d700c54480a00664a402a0073e0c018804a66c0040086e3fb00002480360817e970020a08008044a70038420000056d562882140800b1b01a160806e4ea2ec00160c3648001410769000220804fcf004b54800c,
  0x8008db15e754800c08007612734ec802c08235f90001dc80041e2f7c0044071764000408038dd002784803203bf00002808080d700345080cc080015b07f188807a49c154002a608e1000b20761c40072080033d0484f880440b2300006602d4940018080025903581c801e08006553e0278802e9f76a40060080176309d044801e080143b008070806e29e8d4015485c9740044086ccbf0001648040092b73500002480020800dbd0054e0808a08003b30247dc80c409276c001e0800a6737ad18801411222000700800a1f781e008066080134500132c80ce49035805e008019790ee5d8809203962c00240d88fc009c080013702b3cc80044ea86c00300d79f4000842a0cc002acdfee8004e081497d00134c8054080075506f7e480a80cd0755000004800cd53814002e0800115036f60803c2257680014c72040005803c21001bc,
  0x803acd0144f0800608129730003b4807e07c6380038080202d01a108800c08011a70502a08024080222b001318808802c598011c281230001808098c300eaa0808808005d5849570800c080003d134a4880020842da300031c80484378cc00a608003291566488134080283101543080040811dad0003a8806218554c002808e682100003c806c08000c701785c8038080011908002ab04fa5506be08004455806b08018080015b017220803808003b300e150802a628b04001c32b2fc0012848e8000b4080da2900112880020800eb700a0b480940801c7300630c802a082babd000078800810a788000a0d81ec000c080016112ae6c80120800623726858801e080121d041814808608000970773f0803c4c9048004822e0f801a44292e0006006982001020800f17009e1480161099b0007808007eb3762c08030080082701eea080d808062d700081080f6080048b004164815c37f0bc041c55b2d40034,
  0x815bdb00250c80f60804417004ac8806601fb1c008414b4e4004e1c8ba8000a065f04003c084227d000384809008075b5000ccc840a0803ea1011978803639e6b4004c35349c0024080121f00147c80060800925466c208026627a340052080cff7000c30842e15e80c00520802a83000e70800295ad24003a04024800f608001370800161011e5d0006282180000e01da4400240802209003824804c3dd40c00020810b83000580801c1ea0c800ea0832d1300036c800857a8ac02940fa024002408092a100944c800a0bcb20006e0863b9f00016c80ba080051700d91080ae5c269c01a808005d1892b9c8012d4094000300806b110124e080420887f3b00008480548c73240018080090500390c809c90cbc400500802c3500258480480802485002a44809a08037030067c8814082a638000a08203cf00105c805677427804140439000148,
  0x5e1850003808000c1088640811408015110d956880d808ff1730000288138c40d1800e40800c8300ff50803c0700a80076084a707000144800c083b1f1000474801e0800c89017e08803008023f9001e18802a088e86d00003c821c0851d6d00003c80ae081c2e50000908024080e1610017e8800c34fd10005c07418802a60846bc50002ec82460ed8c000401d88c00018266e5000621869ec001e08000e301bad08016080a93900717c801408098b100031c800a9ceda800d408760e5000080803a09bdfd300000c8032080745d0022a8804c0806607003510802408007c90141a880080801c7301728880d00801a35013218806c69ccc001ec125a48007a0800ed50740b4819008ccef500002482540800b8d05f5ac800aa0015800a40801777038870803c11ee38003a080151f01ad24800e02b01800c408000f10efc40801208006f10c93548002080041900f02880723cd7bc000473914c002c,
  0x80210d0c80d8807813cf28037c0296d0006e785744003a0800aa90054008006080156700ce4c80240800fef043fbc8036072e4000360e2d1c000e08022030040e880240259f0000608046010023cc81300804ec100141c8014080527300d5ec80cc2c8b94004e74d268001c05cf10015e085ca19000284800c0800373521d7c804608595e50000f0812e080bd610001c4800a0827347000060800cba2ec800801baa98009c0334d000780951e0005202996400260800233016510805a20041c01e4080067f042b0480920801d87000970814e0811e6f0002ac81fe0809ea10005b88222080876b011cac802a10ad60003c08002bd028c088086aaf764000608009350018b08018080323504f8e080103d3ec0005404867800326f34dc00ba12b74001ce1e4d8c000c080023b626104800a03a84800a806ffa80012080096b006aa4802a,
  0x80132704946c8226121ec000180801a7b00e13080120826e75000174800c0807c6900489c80260207f8003481f8a0005006e300004628608c006006dbb400480803dbb00084c800808001670203b48036084d3e70000688030080984100e458800c080475101e3b0808291a21400300988cd100000c808002c8940478035b44000e080049d01ea40818a1f9734030e59f1d0000a0800a7592301c8018082a3bb0001ec804a080ae9d001da8802e0833875000264801e088aa4b0000608006080a89700033c803623e2780036080138700656480489e8f44003210635800060204a40048080b82b0003dc806a080594b001368800e03ac6c008e020a600042088d48100003c800856f07400600801da7006dfc80a808023dd00082c810608002dd0d0830834e080078b2325e4800e2f19380010080215b000bb880320800119017c14807642b028007a08002339e58a4804e,
  0x800139024f1880020812373001994803c1120cc0066080101f0a80e080d21913fc009608001cd1393d0803a08091bb0068948012089e9ed000078806608000ef22883480500a223c0066080005312b680802e0810ab70033548012080003508001af0f81010018085ee310002108006080145900200480200803215000d848016352368006c056b80001e08003f10239c482de0800bdd03db2880400831b6b0005b8811c7f17b000a60807a2d001ddc816208149db001740808c1f4a08005211b83c0018113a24003e0801d990011a882440bc7f001a408009e3080688805008003df005348806c3fc65000360800115317ec480120801f010cf08080ea0800923020344806c1451440006080dbeb00062880162d12fc0090080090502d774802c06437c01180803ee7003984802a27c72000440806377000428804c06918000122a08f4026c080321d02305480ee0800017347cb8c0c608000ef0d5a2c8188,
  0x82265d0001b4803a0800455139d4080c6080323500839480a46998840006081d2850003e080603f9ca000820802d1f002c1c800e0800abd03c08080a6262cec0072a11510000c92d5880072085d6c500009c8024080035f0800449007b85004a0810aa5000a88818c080374502ab2083840805ffb008e588294db6f50004608180ef0004748008053e34001608006a30244c8801208001251adf3c805a053b5000c008045ad007ad0802608002a1017d1480040803ea1004794804e140be0002a0895651000054803008006fb00b16c803e8cec3000520800c1102073c80ae08014e302ba108090b37510001a057ac4004c098e5c001408137d50005548054080b639000eb4802408081a70069d4800a21a0c800420801ec7000c6c80620925569000010812608015d70047b486c41b8ed4000e023c600084095f4010000288048635e28003408018d70052e080183c29d00036297f3c004e,
  0x9360bc0022084593d000138803208003df00b6ec8016080021d07cde8800e1c397c001ea40e4000420866dc100003480b808002c5770bd480380cb09c001e05e3a0001c080690d00b9b8830809c02dd00000881744f26d0037e0805a5b00f52c80a608008e135d6a8806608003f10953c48012080755f0167888030080e683000228803c07ae2000060800edb02898c80068f88d8006254154c00060358e8005e3dc0bc015e1a6d8000180802a4f0850f0801e2f2e4c003c0801b9103b17c801019766400780802ab900087c80020801b730021e880280801db3030c788014080015110be90801c080009552ab08809c025f200086080008988da04800408001d33878ac80480be85400960806bff0050d080c60819acf00123c815e08227e3000da884060815161001adc815cc17424002608005bf27f868805a0369bc0010080f6eb00453c8050089095f00012480120800167080034700c1610096,
  0x197220000c0800ed101b738802a01f9bc002402525400b007e0ec001c2de79c0062bc8810012409e1180272533104007c05aaec02001a821c00120825b47000148800cae3110001001c6b0002a02289c001e084acb70000c0801e08003590057548006080099b00a3c880140802bfd0007908016025ddc002c0800e170a7c2c801ebecab000360800b3f01532c800c0800c0b0069648016025ce000ba080768b005ea480fc08012fd001fa4802c088bcb500003487ae0802d650b6940803e080014b08002590544f5002a08023b1016a9080060801069014474801e4b7f58001c080550d0093f0802408005e702a0788008080350900f878800a215f1c000c0800a9900660c803c63b4fc00800800da30187dc80a07c3be40056082acdf000268801836ef68001208083ff0024a4805a0809d3d0037008028340e90002c08002877642788012080037700590c8024,
  0x8114c1000d2080440828e61000c88802e08008233ee8cc808004471c00f00efe3c00949fccfc008c080085f0d550c80b40800eed003b74838e080217300f8e8804492bab0000a050e8c000e080a1c5000160800612e6540010080211301ee7c801208074150004508044080152900962880ac28761001020af4c4003c17d054000e04dc18005e3b1b9401382e6404009e090b491000010813001c4100174071388007e080006b0e1a8c80020809da9001238808a01a41400c67207e8005a08003715cf3cc82280829e7900053c823a06e410003408006cd166038802408009710ca020805a08008ef1e4374800e08060650012b0802abe3b94007e046640000a0801b65137d9c8048b1ef4c000cadedc40036080c1ff0009188066186fb400f058929c000e04c490004e0802f6f05824483be0813f250002588032100000b08000a3ab3485003a,
  0x8010871ba3b080b408de7c70000488260050ac801080828c6f000058802814cad8003808078830042b880128d91fc01b008758c0190080e4b5001734801808002ab109ac4800803a07c00645e7d840098608edc01e00801525005c5c807807645c003a08008a500a21880060801c0901b054800608088a5008ee0801e08000ef05d7ec8090098ac0100000c800c5f4e34006e080011551eff0806c08001bb03155880240f5f30002808012af005e20831a0d5ca401f608003f1016bc0802603c73c000a8d67e0001e08008cb074fdc800c080022308003ad012d2d00720a9818000e3a63cc0016080002b8d64e0803e0804b0b01d4c480d0312edc00e009ff940024080346900bc5c803404269c00660c3a98000e0809e5100ef8c8064080079f32bd3480680806209015aac8262080ca8d0001b080b60804fcf02f0a4801205c680008808000df080011901af11002a08018c70916a4801e,
  0xfc730003a0808b5d0002f48048080ba650002648036080049301f800803c046008001843df880002080066500322c80820800373205d10803c0800209080038b00f79900180804c01007ba8802408007456f2ee080900801de100ffc080f008000c51b6d2083560d7b34004e9bee98006c084fb6700004080ac08000a37acda880020803b23012e248052080a229000fc0800601ef3c00860822b130003b8802204e0b4003608001a5015678802a1576a4001a0803ae101757080280e826000680586f0003608005811836dc80960801ba704e06881000800779016b188068d23c0801260800c770024ac804608004a30500d081ac082414b0000c8804e080002b080008b598445024419b6b401d60e86b80046080ea71002d54802c08001191094bc80341e2574004a080116f08c8188034080254b0014a0801e0800fa3246c9c801e72b3e8000e035dc400120b4928006408106510011a080440800443004ad88034,
  0xf5ed40006088df110000308072080317f003774805008024cd008914800a08158ad00196880784eb7780006032b5c009e732b80006408124cf001878816e080006d05c0f480420d3f0800560800377063f748046080413b002ee0809803cf100076080164500e844815808010f32566648244080189b00114c806008002bd029bbc80de08018df157d7080320802db30015dc807ed9baf0006608097d30041b4801878511400880800ffd54beec811c08112a50005748036055fc0005a0801f0100220c80960819ad50002208046085cd4700006c8050080612d01a954805e022a28006603597c002408419b10005648084644214006e0f298000d008006cd00636080a20a1db4009eb2fca0013e0801a9300d1fc82340823b250000f4803406cc8400cc0f43a402960800e7513dcb0807208018b9000bfc80580800ac144778c802002f41c013205c0f8004808014cb19c9a8800c,
  0x8000d308002e701443100ec0565b800120bcb659000004801607f008005007c0d80004080080f00b1008032080518f00106c80281dcafc00422e91b8000c080004708001cd121b91004212b3c4003c080682d00045c80066e9a18000e1028bc003608000b503b020801208011631ce10c800a2214d8004804f90800de06afd4002c0805d0b0004dc800a08007270410108048080006d080094f024ea100544427b8008a080485b0018b4800c0970579000024800e0801bef005650801605fd840014195fdc00220810fb5000e58801a08005b301b83c804808013f900ea5c80a808006d90043e48040080bd1d00051c810283b980004e0800265050fdc819e0951480032080226700244c859a0ec410001e022b7c001860cb5c002e080a74d000318805408006b95983e08066080ce4700129c8050943bec00181098a4011408fd1c001c09f9e40012080099b0070808012,
  0x49519c000a046578002c1569200012080c89500014c8034080065300536488340809c3500866480c61a5da0008c080d973000298800a584064001a0800c8300b3c0802402927800060800773002f44801e08118fd002530803608057770028e4801e06d328000608058a30065a48094d4d18c00027953b0001e0800115124f1c800a08000c7113a00804808029ab08e110801e08155e30000e4801aa61500000ad5102c0066080007f0c7ce080500800905004880800c088322d000088804e0803325074f2c805e080ceb70081f080260802a65000cf480060802225000cb8803408016cf04d490800808012cd0a9e4080780803a0300ecb080d208338e9000214800c08001190284748046080210d000ac88104080010f08001af1c340108680809037000db0808c592e98001008004cd00c2b8800c08002590259e0804e10668c000e628cb8000a080142f0aa3948078080905300024c80020801edd0008e0801e080b0cb009a7c800a,
  0x828fed000990803e103d4400580800b030074ac80a2021a20000231c40c003c10000439794e480240ceeac00a0080783d00417c802a0ccb28002a6c879c001208035ef00663080180631e000180802513008af080240894d8000e051a1c011a162bc800fa222c0c029c081d4d10000bc80220830bff000228800685ac04007808003b30052ec80380b6e9401c008002ef07ec6c82044dc34c019a080026900c5c0802e08036af0006b4802601a668003a08d93c002a080159100117080083c15400078080e3290027b080286b6e80002c052658000a080023b24e46c80360800dcd01381883080d99e8006c080006508006df03154100765564dc0014080010d011864800c0c64f9500000480480804bbb00193480760802a550114a8802a855984001e6f5778007e0806f6101962c8020080043f00bc548096082571b000c2080243421b80066,
  0x9117800460804cf300033c803c0805b25003684801a0821a31000130804208090950005cc801208002bd0ee5f880640800329017460803c13a7a80012080c07f0001a4802608f398900005880b8080beb5007fc8801208f034000202e660014209b9940018080fe4d000ad4805608006cd6585808012080376106853c808808009f510479c81d0082e62500076480be036f9000240812eb300415884bc0800d130013b0812608604d5000054803c099d74002c01eff40004087864003e04b6100028080058f0256808036b11be4006e080135d023f98800608004e12d1dd4800a08005931b8e9880080800dd30029f8800ca87090002416640800c6a6c27c0036196370000608001c1009c74800c19369c00360806949002920801008000c505a0008072080096bb2164c8114235e9c002669a23800fc08000b3173ef082e808009231a97e0851c080074f042968801c0807fc30004b08030,
  0x83e8a90004a4800e1c163000c078fbf0001839afc0001e083801100025c804c43cfd4001886b1ac000208000d308001d3017819000c08001eb077b608084080264b056fd8861208b106b00003480960af403d000008802a16aabc003a10e30000240e88d80030094d58004ec2874c012e06b42001325ed164009608000b326a290802e080079f00d16480180802e5b016c8c80545f7cfc0042080392f000fa8805408052b100045080020801b3101220c801006813c002c0fc334006c84ed1c0010774ce4000c04bbf4001208006d900a5c0803c0816c7b000228805c47bc1000340800859001e48806c20cd30016268b5fc007408007d302cbdc83ac14cf94006c08133bb00069c80360ba7c800c8080254b04944880643da1f0006208029d50015a480c01169b40046324d2000140802821007b6880060800eed02596c8252,
  0x80015d080016f00d3dd024c6e401c0034080329f002ebc800e080375d00a7c0802e08059b1023bec8018086cf350000e4800208599350000508064086bc8009008001190589c88018175878003e15ebcc000c29035c00ee08008a50354a8801e0a33a40168080cdd9006144802613c670007c08b840f00001881c2080092b0cad048230ae529c002408000b547e78c808822ef54005004859c00d808018eb016b5c8022080438b0021188014885ce000400800b9b22f7a080680800257012010804207db1c0010634254008c080011904528c831602428800ec080114501c57080341b23b8001408030e505e0408088029550006608004c7008e4480300809e170051fc804a48c1900118914dc000c604ee9402e2080014b0131d080360800649003894811a080028700d5f0803608012b3002874806608008c3004d58802608081c70007b4800c080004f0800167046565005408012af00173c8040,
  0x8006d900587c802208116590009f080bc08016ed0141b880301859f8006a153d2c005a080017b06933080d208008bd06774c81d0096c34024a3614b80158080824f000628803c1bead0002804fbc000200805dad000280801e0800199008f5c801c0811abf00077480780800935008d6c807a031a3800220800e1700507c822a0803a2b0006108006b0cf4400960858fab0001288004c0db30000207e02c00160800c31008be0802a08087170012cc801e257e50001eae57240024031b3c002c08112b700077c829a080031d133a80809608bfa17000014803a41f520001e08036ad00b84480920848bb7000080804605acb4006808602e900014c81c89b89640058083753d00048c802a080015b016d1080240802c2f0a9038800e081918d0007ac80040202d400600800dfd1f427480ba352050005c10e9e8001c0800185080019102b20100e40812e1b0005e880d40832f3b00005081da,
  0x80025f007878803e08001cf05d4fc809c0805b67004a1481740812c01000b5482500649d4013828bf9c00140800a310f092c801e08002b30591988012300af4001e095b480084080677900d33080400804e19003690803c08008cb0a2348801e55adb4001e08066b500054081bc30f8e8013e0320dc00500800c73052fe4801608000e9014b8080481e7c50008a0275f40006080010f00fcf080740a1878007805e1a800420801f51003584801208025cd07181080360808c8f002b04806a0801cc900147082e4080904300041881920800e7d001784805208001cf52c980810441de1801740800655023bd08060080046301171081d40949d8005e080151700207c80127ea248000c05c4f0004808011690028e08032044e0400402bdb5c000c082574100099c80542a89ac00183127ec00181e2754002401e42c001a2018200028080006106b610800e,
  0xcb58c1000004840c080004908000fb0d9ecd001223ebc0005a080683b0050948036080007f080012503486100201205e000041eaf98002a72621c003e022f7806400801c4f04c938801408a46db000020803c08085fd00cbd8800608012b900b444800ccdf294003a08002ef629bb0802a08002f900c774804e6805e0000608026f50161c480380800f7f64b25c8064080052f0487748054080170f019ee4806e080526100030880126bb8bc002e14bbd8000208018a70b737c801c1da24c0020033dc40058087821d0000cc80060802e6f033420801a3fcdfc004608019b5025da081560d824c02180869c9d0000948084094bc09000014802208195ef0002288032080b8c7001abc80640802ba500140481b808000a303759482e01148c40018080069d1fef0c8024053dcc00080415040016080161901f0688036080c3130001d4806e08009710609e08108076f90000c080d2590013d88004267ed00024,
  0x840cd300021881ce080a43b00d4e481740888e7100011c80160803feb00757880500804541001d68805e057b04008608000c1080010101e68100100801a93007e60801a080170900509c801e232430001c1a5db8001e08004cf00b2ec806ca09efc0002100001dabc320806a080158305475c80ae2bbf3002180220c000042457d80014081189d0000d0802e06d38c003c08028130009cc825408077f300098c803a08002090475208024080003d05e758802a080021d0149c4804a08068d7002830801008005d502eef080540804e0501546880361f09a40086080136900bdd0808a080049320ed9c804008082df00123c82fc2902f400b408006ad26068c80e80800ac129d0248014456eec00040245c4003808000f1109d0c802a1170e800820818afd001f8c806e08001b108009f5008979005808021b5082c088012080cce500480c809c112764001e080037101ad30801403b0f8003069f428005a2cf51c000c,
  0x80c6cd0001a4800e080043f1140208046080136900207c801499a88c0040054ec40014084ff8100004c800a08043a9003630801a0c7bd4006c08092bf010db4807e05b8080024080020b04a660809608417ef00021480580800283011964801404f0940010080076100feac8002081a9a7000118806608010f135877480880801fe7005304800e0800047149e0080121e922c0034b0547c00740b8cc6300000481301d0c4c006e08009d9009550804c0800c95001c08818208007c91e8a64825e0800a81b26ee880ac0800e5d0265e083d20800d0f0a15a4813e08001d3276a8080aeb8f0a4005a5b8ed00032080653f001b648006139300004606c84c00060ba0480044223060000c0800e4b0637d8801209d1140006763dc800100807f33000288800e29bc94001608015c50035708050028870004008030d7002c7080d27b363c00b00803aa904e0d4823e080023b01fa7082fc,
  0x80098f95829c80208bc5940012080006b07e77080dc05179800804f353800463580bc001a01f948007e021bec00220812f13001668802c065240007e2f47dc004c024b1c020a08005e70054a8812c18e7c0045808000f108002f908899100be080080511da2c804e080070900c04880200844e37000068800a0804339009fcc8060181e240032034d0000660f00a4001e3270e8002e08008db3afa948002080175d004e98804e53d0ec00820fe50800ba080f8cb00027c801a080690d000370807218413c002e309d500086080b3f900019c804061b4d4001a080012509ac1080542f8928002a08027d102bad4810e0d0048003a0bd8f40002507440012c0801d09000848843c08610b1000030809c0802f450008e881a4080094d242f70801808000e90db840801e5abf4c0086080a4c50007b88016080089f005c94808c081673900260c80dc,
  0x826b93000508803a7f2eac00a20801faf00bcd0800203233c005a08421f90002788028142368001a080002b0af2bc800a10af40005401a5380006086019d00012c802c01f78c000a0653a0003004cd400030080004f110760802a081c4330001bc803e0988767000010808a393034010c0849bad00003c80c6050dd8004a080060d13214c803a0800607009c90802a0802f09001f14806e080103f007820803a080e83d00012c8072080059f0255d880380bb828005402ca700010462d50003c080077914fc5880980801727048638801e0800989634c0c807e0e2550003cc0f15800d80800b5147f9a881ae08006f70344dc82e804a2d404d06648ec003002d1b4003c0808ac1006fc48010094adc004a104630001e3f1d3c00060ea74800760802d0700af7480126e14c80012b2740c007a112240003c26c578000a,
  0x86f9830001e0808408160330003d88030100008398c178802608321730001e48028245a0c00420805803006eb88018072be8001e4d271c00d2747798001808000c108000df350149006061f8d8007e08517db000084801e081e9ef0002a08026523394002a080008b0c4a0080f667d84c003008004eb01ec7c80100806803019f4480380809589007d1480520800cfb058c8080121276a402fa08080ad000a68809e080193107bcdc813635ebc000842003b80030080037306b238811a416a3c015c029004001408061ff0003ac80b2080020b015060816a7091bc0022814158001e08d984000e4e239000400806fd300051080b4041ef8003e08065f300dd5c80360a0d600036099d9400a00f1bb40030042edc00020933af50000108028700ec0003ebd4f7c019e218bd803120638b401d40802af100a1e481d829a4740062,
  0x833dc7000190801c0800b7b3cd1288266472384000a04c758008ac633240008081174f001eec80900801241009ea484802158940396080080f0cbb2881480803f3701fe788018080078d0028f8803c08020c30d7bb0808a0c3f2400b608013ff0024d08036082f36b0000ac801608004190c47e8806608004eb085dac802608007c30107c0800a080016f0f78b480121b3be8007a080136700f85c802808007e10034bc80320468200076080312d000a7480ec1f33dc00404e948c000e082b2470000808058080f911000690800c030348009808004fd006328802204d964000e08150730028d88052080089bd8833482600808baf00592c824610e0f802ac7e4f6000ca082d8d5000564804e080643900ab30800608000c108000c7047e75005008001330184648004080355100129c800e08002510180a080163e61fc0008d04ffc008848b844002a060540006c080e4190008b8801a080100300155c806a,
  0x8009d922c2cc8024083baaf00009c807e0805d5b0019c88396dd0b7400de027060002c08004450041d8805a080028700a05480400801acf051a44800e08231bf00050880820395040080283afc00ac0807ce50008c481ce08219970008408032080760f0008b48018b7d3cc0006080cab50004a08018080ee7b000130802a0800737016db480641bc6b400aa0800161080044f01090100d2080051761f6fc802823a12c007855b39c00b6080009d080015b02e1b1002a08b8a17000034804e08060cd0211c0800a2139e4004208002398603b88056080060d005a7480f003bd7401da23f0d802ac0800223006a7080129e47c4000a02d9d8012008006530032e880180806e7b0059588044080021d56bb20800406d2a8003208039bf00455c801c0808243000324804805bb0c002c08095750040f4806a08006fdb7cc008024080045d0128b8800c0445e0006e080042500393480281aafb4002a1893600038,
  0x4d1c1c0336080006503b2b882b608046cf00ac8c804427268400106d79c4004808001e7aaf0dc800c01f884002483c31c000eda02a8000c650980000a95823c0012080139f000df880aa08820401ea0800281080028d0370e1012e15c53c000a08565000249fe2c80018080f0bf0002288014270070004e080021d05617480f60b180800040800119080017b0c5b810044169298007c028b0000140812641000158800408013ed024510809008002a55eea5080d808007eb014400805c70d70800b2118a04032608012711c134882ac0801093019240810e08001330421ac801801f5bc00700800a810040bc80120800a4900ff9080120800337112d1c80201ac5c4006c021944007204e770001008006a17a4db0803c080064101f6f88078085e6510000788066080010702031c801e2c994000144c98b8004c1b0480010e032f34012c,
  0x82ca6d0002c8802408004cd012bb080520a4b78500000c80b6a45f400556082946d0006cc806608cec17000048801e094b0c00060800257152580800208001df4ceeec80700801511130584800808005f32c1e9c8046080002b0aaa008080080052f845b00804608065210074c48162080f10006c555ac8002008003df00d3788024080035b165f50802e47477400da08237430005c0804e080089f0adc3c800409e1a5d00000c80389bb07c0058084e03500005480ba5eafb800620d9154001e08094e10001d8810601f44c03e6162250002401f2f80034081b37f000780804e0800d01009bf4801a9d3cf000a808083e7006da0802434c7a801920800083074b6c803408000c708001df020b8d00985ca8440144080f8c9002024801008020b11064c480500200a40022258750000c0819169000258800e093f4c0030080a90700774480100bbfa4002a0b4708000c0804165008b508146,
  0x8013270175dc8042080179f241780802437a6480004080001723ecb08036447a5c00780801e3d0059f4800c07b324006edc11a0001c06cb58006c31cb30000817104000ca080585b002ea480020cd56800ac05607000300854665000030806c08003b9048eb8801808001c1072348801a0853f5d00008c803604803800401860a80024080001d295800800e34780400340718a4001e08046df0003c080481eb4900074080bac100033880be080721900162c8204080028101ad54801e0509b8004e08038350051248012028848004808011590fe3b8800c08096a90004208216083f86f0000e480f0955d640084080abdd00021c80204d71e4024008c9e0300007c800c08047390363bc8066d63408003c0854fc1000250800a02ae1c003808005fb002f5c802a7460a80028080002f08001fd393f7900c2a6e1240046104ef8004a08002a17e6e248006,
  0x4f4ee40238083876500039c800e08000ad08001330185990006b330140018080c51d0004fc802ec830a0000c08185f5000d988084087c081000180801e080003b08000531ae73500440800c1103e3148054080156502086c80587ec33c003c01f1f40032080109d3044988070055a88000604f614002a08015cd06cbe8805a1a0d5400621342f0000a08000b308000df019105003eafc640002e0d2a7401f4045ea401cc083d53d00053480ea080106904f350800843be8000c608008833787e484a808765dd00003c8002081d82d0001608012080006b0beb2c80040800577080074f004bcd003642d6f8005608005b312e3cc801e5059a000d008000970c6d80802607a4f4005a0800cc7001b80803408001c90145f88080080064941b4c8804617f99400260af340001813c8700028080904f000840803008127bb0001e080e00800ad90078e0802e08005a7005064806c0800b89569fc4847608015412f2d8082be,
  0x8009ef00f468802c0800c0b02d290801e958dd40022379c50005a376d7c01c2080011b25f45885a00f0b28003008014d5015d38803208018ad0010cc800c01f21400100801a1103af2c800e04fa2000c61a57d4000a0ff78000200802359002d4080c41f909800ae0800641002de48014080380b000e5c800c79eeb4001e0807e7d00422080240809ab7000ed8801208075bb000a1c8070080030518b2bc800869b2e40006693aa80036080c11500691c811e084a47d0001b0811408064490061f8804a0811a3b00253480f4080135703fd5c801a6305c800180d8d18002409f080004c08002cf08003d70206e9003e080b1f10005fc80240803ca700043c8042080902500d220801008097d900f7808008553090001e080472900d21c804c08071d10003e480a4080061171fc54832a56c30001b4080511701693880620800c89001564808e08001fd72640880c66454bc00b40834d1b00006c8080,
  0x187104000608081050003008030dbe9a00008080634300113080340809c2b002b38807a0362440030adcc9c0010094f48900002480320cc9d0009c250208007ca5cba001f80803f7d00093081fe3a95b40032081934500085080423592f40016080060d0166208078060810005c080e7df0004b8813e0801ab10025e480d601d430004a4a14b400a26b3f78000a080112d09aefc80b403168c01b84ebeac0018080f599002f2480ba75d2f80018080024b006778803005d358002e0804a6b009b1c802c6deb0c004c032a840182080358f0009c8804c08008bd34aa30800e0800e0900118480420847d9500023081de777fe40056080049300e8b8806a08003a1ba58ec80020802291005ef080580baae0000805b1b00004099b28001e0624fc003e080176304acb0815a080a3e100756c80902b797c004a25b7d80010,
  0x7ab68003213dcb400041a3f340024080279b0ee4c480380802a9d000c44800a0455100048100006bac12e0802a0258540018080189b026724803c523e6c00de080074500313882f0080ddab000e1883308d8fa8000408000b30a63e080f60802c3501a4e480201b641c003608015250c8b78802e08021c7116afc800e0805471008d708010082d4bb0002d080300800455004c5080200809f2f0005f0801208003d700aed480d60800503246240803217100400240811435000af480360800233021fb88010020538003c0a3ad000b01a0f3000180811471000f8082700800a3d015460800a03d35c00060bcb800024083604d000048801e080079f00561c801e68f0400044080059901f1c8803a0ac29c001275d860006e11a24402c808007ed1965cc8260479414023a08005e7008b008034080010f098f5880140802eb106d8d0807030b910000c0801c2b072c788036,
  0xcd9ecc001a1434e8003a6830f40134080041b00bedc80dc331b84035c081cebf00049c804608007e111b2008012040cbc006e08013bb19570080a0081a1730000c0800e0800dfd006574801c0c81cc002a0800bb9005658800207136c001e1499d8007608001b70300b480c80223ac01ae072f0001322d8814003808001a3008bfc8018642cd4005208036070038b8808408008ef3e9790803e045bec0058080364d0016a48014080004708002f9094b35000aad5ba800740e960000ac08000bf0800137038749003e2d8fbc00ac080028d2e7f948164084c5190000648282081dd2300008880240407c000161daf9c002ac354c0012805009000de52ee8c001e10aab800360bf7f7f00000481080ca53400cc06f5bc00f0080018d5ba89480e408003e50b0c5c803a71e30800784591080024081e3550003f08036080006508001671d22e5007e,
  0x8005f3022880805808003731ba0b08048031740012025500000380800fd300a0d0804e0801169001714800c1e61cc0072080199701da08800616550c000a1b0a9800263408440064cb4b9400020804ce100a1c08054080f2930009c880e8080716900043881340208600112080377f00365480ce08048010144a085b627135c004e9d9308003e04129400180802a4f02fc4480400800551ca253480140800a6300199c801058caf40014257194006408003a900c69c80240cc3e400661a73600008080020b0a5f5080480800f6b0194008030301a6000160ab6fc006e3d00a8006c080035f013240801c08d228004a080046905730480342280cc007e08004191860f08002073c4c00660800443004e40804c19ffc802600a8010300000880880c847800420800c830288fc804a08008bd00f340803c041c38001e08015410126448040,
  0x68fa00072081f0f10003e480020800943b097588034737bb000124e1bb4001202dfd80020080e01d0067e8802a080089f005a0482b8080b14d004cdc84da0801b550014f08004459018001208e34bb000054801a106eb0004808031d50173e08036712cdc003a06858000c60814779000924804e0800119090f48802a91e894010e0804c99042a68800c08011a106c6f08006080020b08005cb0159fd0006127c98000e08b1b0f00005c80160802443035f708026021fec00360800b5d0298b8806608383e10000948036080012500f8808028081948f001290803608001753ab7d4806608002a500925880a83f3d08000c081c5290009f0801eb6de94003c080305b00a2cc8008130e4c01b0080856f012104802e08035710390308144080dc61000588837408001cd01cc6081ba0802615000c6c802c082bf81000364806008dd5910000648082080036d886170802a08003770083dc802414a60c001e08007f700fd38805c,
  0x80a6b5000b948018081fb5f00183c8002042e7800c00801b910060e880120814a47001cac802202c49000143bf0680118080079da44ca8821c080426101c32082a60a8408100000c82061ecb98010ccf28b000180800133080042500e701001a028a540006080002b080039714314100ae0cb89c001018b13c00146296a4004c081e6610003fc812e0c2bb8000c080007f0800617053331005e06e1e400aad04000004605b32c002c08036e30006dc80a2080720700cec880040804f07000bd080360800a3d0070a48002031ee000100812a99000b408018080273700d7108044080013d0100488042051cbc03c60498c8023a08031ff0098a4805e089593f0001088054032d60001e0800a2100a7ac800267c12000c427544800800800ce5028d7880060806a930006d4819e0800df300e1b0806a74f574007e080031d50fdc080120800fd1090d5c800c080011b0d0aac8018080ebd5000e7c805a,
  0x79443c028e01c218034e0e3a3c00183affa4006608001af08003ad00852100780801607001950808c197468006c080215b003400803608042b5001c648048083111700073c807807e32c00182990ec00d60800191077658800209b804001003fb4c00260800f4d16fec8803c080827b006110804209fd4c00040809ea100ed84807a08074e7000af0801e081bbd50000dc800a0805323036d808032080044916086480be08000710490208014d0158803cab953d4038425f56c00362fceb0001a0859e4003008011392e8f64800c0801ad50099ac80644ef3cc004414f1ac000c0811dc00e802fe44007808002b300efdc801a4333a80054a74940000c02469800060840bc001208230bf0000b880060817693001d84803c080150500329c802813b59400680803eb900223480600aa084001843c21c003c080d73f0047ec8010,
  0x19e0f400a60800eb9002238804e08003590136a48084080079d01dfc4800e4b92c800400809467008bf881e00800e750f71b880200818c6b000118801e09e1ec000a084553500025880720804831016e84804a02fb30000c08000a7080015102a6e9000a02808c000e081267f0011788006081263b0002e4800c1929d4001e080018d066e78804c08009a302c4f0827808001194c32e084c80801367095630809608abce900001c800a0a99b0005a26880c001e081da3b0016e0800e04910c0022080036d0dba80807e08125b9000144804808001cf0dce9c800208011830076908052027e640044a5bb34004e1628f800540802e7f00278080280808233002e50805469ac38004a31eae400a27adef0002808035bf0075608014080008904bf6880220800c89002b8c804a08028ed005860801008317210008408018080654b001050801495d818001c1b23d00036a3941c0090093cec100000c81c8,
  0x80b34500840080fc08d408001408001d308002ef00f2e100547a96d8002e0801d4b000c5480360331b00020adc0f000720806d7300031480820800f9529e458805018e968008208007ed00870c808c02fe84003a08038c901bfd88044080849500d9d0806c1d6bd80016080031d02a594808a09a28970000188084032910011008001850174b081ea3c07a404f201bb280024080103d5bf5f0804a0800dcd003d94803c0737d40016080152500e8088002199b2c003408002ab1a41bc802608021970022a0802aadb1e4002e08001d303cff0802c20e46800a8022e68004e080115f002ecc80220802b97000828816401d06000486f4d500006080100300b5fc802e0800223623ef88038083bfb300039880041014f0004e0800cfb2f1aec806ed1bec800160214a40468080002908001af17673d02880d418400620808c1700393880182835b800100809829000318801a,
  0x80025f0800509008c7d002c08007090db1cc80880598d4007e2abf280038089f23f0000c8803a080051b0c1e3c804a0389e0001008001e7072cc0804208011590012b480260395f00030080098f0ad890800c094f9570000388198121718002812ee68019808003370800377004f0902fc103250000608030a307019c804015e9940062024b80007008003559ae720801401b6580232410394009208509e90000508096088beb3000104803c080c8ed001edc803408006bb04443c800827223400301e7f3c00780802f4b078acc80361b5e48001606c33c005408003cb007c4480602f7fb4006e080045d080059f003929006c0837a3500067080ee02475c0066085740d00004883621f12840042080c919000220806a0803d6f01f734804e0ddcd00060852d500056080244d0225ec805a68dcb000fa080158312ea6c805c082151700056c804829428c019e080044f00bc38816c,
  0x6defd8009c0301b000860516dc003609cb68000a08016b5005c3480d402e05400720802a8b001678800a337f14000e080029317cf08803c037130007047e050000e08741830000948022081ca2100021080860806371000cf4806c080078d001e14801808016bd0032fc827a4807f802940e6100024008000ad08000bf42c78100060814d550005dc802008aac0900001c800c24691c002e08007ed0666c0802c0ebf18001e080102b0237ac80ba0850a070000c880301c61380028081c0190008888068080330702bd98813208054df000d7c80100359c4007e0e4d68000c0d46a00048080178d06753080380541a0000a08000bf03708c80263db04001560976e400ae021a78010021220802fa110b2c03fe3d77b80024032500003a0803ae1005634807e08006d30191108044082268b000d588066082b951000164803a2291580006,
  0x5cb6800da0ed50c00300e27fc002a021e00006c0800e750831f88090080629f001808803644bb7c000a29773800d8db8958014a8d4374011c0801e710b7b3c804648f780038408003f5051318801a042f7400120839db5000220800c049df8001e08017bf005aec801c3088d40062642530000416f038005a0809b9f0004a4801808039830003e480240a0179900000c80621ab7c8004e34e8740228082188f00011c81002cb98c007a0800251108cb8820a08016a9044734805a83bcd0015c08008c317aea880043ea15000240800f25029748805421fa80002c08017cb0015388060080bd5f00a31880f40800047053b80804208034ff02f6f4801a41b748001e174a94000a08000c102cad88066241ee4002a0e0658004ad0fd0c0202080007f975e40823a03368400c008030e500653480ea080154900856881c8,
  0x80521b021c1c802a47170005dc0806d4f019be88010086e98004e17b7dc00480802c8101a70c801e08002830227408020624e800010021ea00024080007f08000a701ff390006080035b0350ac800c080201d0024e4809c0845ed5000084804210000d3059238800e0800647055b34802e4b1d40000e08217e70005fc803408006c505157c8062235858006676f3cc0028073adc004403944c0048080012505936c802808003f5066c24800c080005908000b50abd5d007e0800035080004f0c0721002a0804b7700120c805a0464880014187a9001860800da30bde0c836a3b0c7000900825e11000210816805436001ce0800f9503fbc48036047e680030030eb80042027fe4003c0805bfd0022bc808c0800b2d07c1bc800c08003df055d0c8052100004f0453d8808c091d50002a0800f53006b0c801e0801837002c0080ae043b7c00183098240058080061f00b70c80a4080916700019c800a,
  0x80037100687080c602db04002c55483c003a08059f5000d68801a080092f0e6f74805e12526800d20801c3d001314818c080150b1a3d0c80b66d0420001205dcec004208000e30efed880223dd54401560801f67035958804e08003772135dc806e0808fe100097081c208007c31615e480061109c0001c08048e5000648803c084a0cb00009080b664c90c033c0c8354000c0ffed4000408f3c4000c08007db0cb19c8036080642b020cb88012227f34007a1133b0017a21bbfc0150082354f000394803608a54f7000070800c08bf689000098801c08003e50074a080840800c0b003b2880aa22b6440040083519b000594800c029a540012080179b01c93880480811fb30007f8806c0239a000060a7620b00000c8024080004f080028d2de7cd002008010e70030dc8016082ebd700066080326359e400040a356c00900801525008c1c802a3ea180005a087f9c00bc,
  0x8148d3000108805a028fd4001a23bde0000c08003cb003cc880160eb0bc00fc0800443041934803c080313900827482b81ecabc000e08013d501b16080242609a800d004309804bc080025728aa0080360802fdb008874801405dacc000a080011b08004a303a51900080800acf00210880520fc234000e57a0180004080030500f480800202135c005a46a9980064080004308002691af70100382fc51000760bc6f4000208081c70128e0823a0800427616afc813008008230efdb48008087f29500002c802a080cd15005608807808008691ae288803c08004c1011500806004b640001c06f49800a2b78bbc000e08001a58723a880463007a400320800829011e8881c60800aab00360c805006bd5c00244edf9c001e0802069005c68801202b594031808288d30000c48010bf4b7c002a080328d0006c0800c0800e59032bc8803008dd08003208009890795bc800a,
  0xf850c0048c5ca9400700803d1b0364bc804e,
]

theorem S0 : RSFrame.seg 52999920000000 52999920997454 0x410400000110500114410514100110514514014514104145454410115454115505155410514445451455555451554415451555555555415515554555545511551551551555555555511515554515515555555555554555155555555451455555554555545155555455555555555551555455415555555555555515555555555555455555551155555551555555551515555555555555455555555555555455555515555555555455455554555555455455455555551551555555555555515515551555555555555554555555555555555555455555555555555555455555551551555555555555554555555555555555555555515555555555555455555555555455555555455555555555555555555555555555555555555555551555555555555555555555555551555555555555555551555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455515555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999919991808 0x0 D0 7550 = true := by decide +kernel

theorem F : RSFrame.finOK 52999920000000 52999921000000 52999920997454 0x410400000110500114410514100110514514014514104145454410115454115505155410514445451455555451554415451555555555415515554555545511551551551555555555511515554515515555555555554555155555555451455555554555545155555455555555555551555455415555555555555515555555555555455555551155555551555555551515555555555555455555555555555455555515555555555455455554555555455455455555551551555555555555515515551555555555555554555555555555555555455555555555555555455555551551555555555555554555555555555555555555515555555555555455555555555455555555455555555555555555555555555555555555555555551555555555555555555555555551555555555555555551555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555455515555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999920 * 1000000 ≤ n → n < 52999921 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999920000000 52999919991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999920 <= b) (hhi : b < 52999921) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999920 52999921 RSData.cov b hb hlo hhi
