-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999883
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:46.415695+00:00
-- url     : https://prove2.me/submissions/01b62bea-caa8-4f8a-9b9d-081b189838c5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999883. Every even n in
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
  0x1e4d0800040800dcd0672c0800e8e933c001608000e908001330d8c4900480800617073d8880420806ee900516c8006375858000608002831034ac8072080074f094f0880b408790000261d8b8c004c0801433001fbc8032652d48002e0a03b5100000c807216d388000c9da3a0003e0801a3500877c800a0805897005250803008023f3001b30804804b420003008000670800071042181015e081193f001f548672080025fa9f2e080220800841dd0a84802408068c500a80c802601ab28004c0800607311e50804a33712c0060025eec000a269208005008007550021c8807628e9cc003008350e10000b4800c0cfa2c00240679a40018082605d00057c80060801597013980802c0807a0500677880120256ac001608b246900004880080829203000488801c08011c504ea50807eddca9c002408286e10004ec806c088aabd000024800e08010690a545880dc084c2dd0001208024669d081570,
  0x1896c0030c080435700c6788216080802300546c801a01c9e80006174f44000a080082902dd9880543e2080001208002cf08004cd0074c5001ea4bf200026b0444c000c06878c003008006ad2d8f5c801801b05c0058080010d080035f01e33d004e8840a000720ee1dc001a08001b1080038f00b339000c084d9bf0002f080062ca3f4007e08baacf000088802408393e90000a08018032e90009008014cb0d24f080cc03924800fcad4e800018781790007c08016cf067d28802008029750008d881b622dfcc04fe1892f00012095a14700001c800c32edbc00280801a21024e64801e08000610c8f2880f0080003508001512e7689003c21b790008408099490082f88014080385302aa6080280800053080013d16dc71009c03efe8003608021b300414c804408223cd000424802a02a91000649ed498000609c766f00000c802a08005fb67f368803256d07400120802849000920800c,
  0x31a280048066288000823820802b608001bb08a72c80c850e5bc00c010fb8c0090080543b0011ec807c08034010018b4802610fb580016029e74004e08003a9058980806808016e5000ad0806a080006508002f90528b50026656cf0001008070ff00057080061912d4001408011e7007e0480703ce37c0078080406700069c804e3ce7900134032f38041e01d6ac00200801343003e8c8090799abc00160800043083d60c06c080002908000f112e539426608574400126272080046080009d0276b4802014d2240060082e48f000b8480400a5789300000c800208018d10045c8800a08002090dd73c802408002770b35ec801402a97c0034080046900a524804420b6c4008455b58c00060801f7b005fc0800403bc8800ba131cdc00503b7b9c003404f9d401680800727047a54803208002833fefa88082080a52b005ba480e00fb9a40082,
  0x936048004401b2c0002ac1ada4002a0800fef0352e880300801597048788800408013d50da1f0801e366cfc001a0800089080013d62444100040b69880078030d3801828ee194044a0809a750001d0821c0807b77000298806a0803e1d00078c805408acb6700005480060800dff001f50808a082a5ed0001ec8042080363b0005e88074caac90001015aef0003e2a8d1c000c0800be1014714801c06e61c002008ea3e500001c80460800cb329da98803608024d700071480320809887003e188018634c8800160317dc01b20ec6380202086de9100017484e20807b35000c208046080110b0023048020081a281001c1c80d0082077d000234801408926c000c08573770001c48040080926b00d4048024279e64001e08007e11f5990801a0800827003e6c800a2028a8003608058a3005cc48054080276b0070ec805c080813100080c80ca100002544a97880141184e0003008006cd064f00801c,
  0x800f0d009ff080a208002dd009a74808608007610c1ba080400801a2f000ae0811008015bb00b68080400800f5929ca0080064843740026105098005a27ea44000608072e3003178804e08028670023ec83dc080a105001f2c8230080269b00143c8052436fb0008c6381580006080c10900676c804c4f77e400120800a9700bbb0801e26d60c00081df6b400400806b110003cc80240802a5f0839dc802c080065500bd1c807208007db033ce080781fba9000182375c0006a899544005a080481d0013c8808c09e4e0001634bffc00de700cf805ee4ca004011a08009c7005928803ec02b9c01120600a8001a05d2a400240ce644000c2dffd400820801dc5091ef08020065230009c086ec4b000028802a080232f0407ec802405590c00063e92d0002808055670135008044080398300a4a8802808005c955baf8802a0800eb1009dd48006,
  0x845fbc002a080187700a420801626fab4005408034550064a480060b160000aa043f0400d00224c401a008018d7002f2480ea083953b0004a880a00801c81000d68808a06af2c006808017a501cabc8030040d74003a08000a3027600801208023ad029a2480020801279017f9880300c827800700801b23002e688084080013700f9908164d018e802ee080729b001ffc80ca08003d7010428801201ed2c018831a3bc02e83ed07c009c03aebc000a080632f000348801e080569b0003848012778338000e0800df300505480300e95ac00460800469135f608002220064000c1607cc00460800295005f5880120800c9d001bb480240801f670009b480f0080e97b00686480740800d2b001d448132080042500f0a080fc02f97800340b0d0000800ee400004c0842b83000048804292cfc40162082a4d30000608114080044900b9b88030080005308001b71b62590114,
  0x801b4702d02480b008000fb00f9c4802a1cdbc0003a059a240012859c08002017f188037e08010a300187c823a1d9fd8003608046df0024ec8022080047f02b8788042905874000c023c1c00b606b9c00060080042708004cd004a010016696b94001e080009731f5d8800c080de4f00018080c008000a708003590b2801006e0805d0b000fbc8010080063d03f444806e48ff580012080365303ac54802a0800d8118d5d0809a0acb8b500000c80189989940066080020906b5808026032f0c0078082a3dd0004348106131208004e0800cb307b29480aa090a7801b4080221b0ee0e084863df22400c00800c3100390c801408038ff000f9480306098540024c363d4002a080349d001270802808032f301086080020a771c003c04d4bc000a08018d109f5d080020807e47003fc48096b0a7a0003a080021d023634801489bfe4000c080654b001184809a0803be1001cf88002,
  0x6a487400f078153c001a02a508006c0800503003b50805408e8c5700005880583b5b78000e08004cd0072bc803a0800b030079088062080245f000884801e0801f6706f338809a0802f6f00075c80320800c2f0697f080d87a3d20018a086239900026480cc080438d0069fc83f20800989003c10801e081e8350006ec80280803c6b02007c8074826d6c00060800bcf010f9080700802159035c70800c7f51c8004256fd9c0018080012519c71c8032080014b0800623014cc10040080004903894080420800293720b94803c080143b12f30c80420800347049d408018080038b0d2f30816408040870020f88048033f580016265c2c009e08000bf1455b0803a253b5400800801d4b0186c482d40810b25000a5c80081a656c00162580a8005c18a64000906c8560000a14a48c00200800089024a54800408427810001d4803808016bd09fde480040c5f34001e0800e17001290805618ed7c00b8,
  0xcd0f00016d2c804002008037f3002e9c804208002a516cd80801c080357b038da8805a0801aff03edfc800608004092276888078081164100019880242bc050013e08007e105f97c80cc096bb4100000c805c0800257006c7c8040769824021608004eb06de18800c100009d2c3f40808a1854e400020b2d48004008fdb3100004880501f6268001e0800f2901bc04801e083a1c3000350805a08019510df4fc805a08042cb00a388806408302fb0008a080c005dde000085447b000540852007000068801e081171d004e14808e08021970904b0802601eb9c0076506b08005c080118100c3e080e2086933b00002481d00800bc300522484380f4cfc002422c6ac003407d154002008097cd00205c804247a4d80028bd0378001a1fe95c002e080074f0f63d88026080489b02ad4c8028080211300602480060800f67006ff0805477dac80054080023b01704080120800c6100201c8090,
  0x441cd8005a03bd0c000608003556b15e88026080429703ca24805a29987800248347f0003c08025010666f882bc082cfe300036085543dd2a8007c11838000600800151013440800c089791f0000788018080005304a6888026084dcf90001e4804808128ff00412c80960801a03004670801c08279e50001f88050080510d027b98801c08407110005a0800808006c50be010801e0a754c002e147b2800140286f0000a0802be700171c80622e557800061375ac000a0801a0510a3b8801e0800f0b1825d4800e711f40001001a820002a372e0400260800049334880809a08000112c8a048020080035f02ea6c82b8080018d04234c806602e8500210080016f080048b025df10144d7cd58015c0e2ed000ee080080f00dd7c8044043dec00227a2428008408024190126c0800608c06400c608749800064ab98c004a093ebd70000388004c292800008,
  0x80722f000348808a02304c002008011c3007ea4807008001c908002ef05865d0026031d08003002289800a0080059f018c4880060214740012623088002a080052f026cf4801208000b301e6c0815008003cb93c36080b00720400010096d2000200800943004720801e084898f0000ec802e086034f000288800208161470000dc8046080007108000a309661900621e3c04006008029e300296c803a08005db0222c080b072a220002e7200fc004a4dd010039411b1b80300080160f056c88800608000c1315414802005017c004007032c000e09d8e000640805fcf012af881740800871028050807808008050f0b408044344ca80034806010008c0800f5b07019880489257c800640800af101302080200d0460003c08072d900c218800407b3600018080027700edf08020080154321eb10810e08011690032ec80181a3e24005204254000140979bbd0000288040,
  0xb0fe0000a08000610800409030a5d005c0412640034080204d0058bc805408a24c005c10291c00661bdb800064080796700163881dc05ae00020224450c013e080040f5593808030024d2000b008054e9000440810e0800e7d0032448004a71d8c001a55274800300801505000e4880ca03b604006c09310c500000c81b608007cd0024908018027900002407e01800147468f0002a0809275000cac801eba2800003c08004c1030208800c080ba41002090808a08008ef01aaac801c08001330a14b4800208c19310000208010080aa1500060080a40deb380066057f2c00d00803bf5053c9480480882e2f00006c80aa08036cd0004e881803882f80108029378002a08001a508001eb016d5500108f118c000ebd90c8001c2c7990001e0806d5d00098481dc080556700190c83d0085b84002c01da1c004007392c0030235014001e,
  0x8004270468988040257b98005a08000c7014c7c8026080011500ec78822e08007eb00312480720b2ad800300804e17001178803401b450001808002ab0cffc0806808014b70dfd30808e03a83c0036c21a3800543225c00062080176300251c834809bc9df000014803a080006b0225a8810a04394c013c0800449067aac8176081068d000100801e08043eb0061c4801c080047f426b64802408a0b9700006c8032080006508001c90237e10010036540004ece50ec00020820bc10001a0801c2b26d80006080013d0c68dc802c10000439a0b4c802a0800eef370270804608021c10d34f4808a08000bf08001750b643100300c50d0046e226fa401040800371007f2480241c7e24000c08028db011434806c18c16c000a252600002008449c900004080240aa10800d20828261000134801008383c300006c8218082607d00035c80120d15a0002e08004a3003d5c8036b78f28002c3599c00030,
  0x4186ec00261d34800022080092f66da0481a60846ac500013081a808000f139a560803e080169f00b054803a083d24100009081d60808405009f7c811208025930e0be081160809b6f0058ac80220804ec100a470808608005bf05e4bc801e08092b9004b888066081685b0001f4804e080048b2dd640808808003770201308042077934003c0800e1d0056f4806e08007c9026b8881980800ffd018d78809a08005e701934481f431ba84005a1a7d58001602787c0012086928000c4c64d0007208024cd00decc80027c4138001c080085d007e3080020802b9700ab7c8094026e5c01b013c11c00c0082337d0013bc802055df14001e0802bcd0010a880f00a23e800a649391400e4081e95500018c826c080d3eb00031c80521c243800083363e80090b7d4d80042080079d02968480287a816400860ee198002a0800355004c4c8018231e84005208050470005a08014,
  0x392bb001920802333008994807a029398000602fe94000401e8dc000c0804c9300786c805408007515538b480d466fbfc006611e79000a211557403f689fc20002869513000360997bc003204544000a8053c50001e0d7384001c0800bb91008cc8020029234000414769c00360800823124c98802a080047f003714804e0cade800060fe6040006080943f0003c0800e0875d9d00002c8076064f380038189358000c08133bd0002308072b2d0b400601d054c02f208001fd04933881a4080049d0d4be081ac3c1988017ec0e4cc003c080009701e54c8030080cdfd00948c800c02343c006e0518c000b4080016128b3b8801e08002ef010e1c800409f354000e0d45480006053374003605a700011e0800a8b0020dc802011867c0052069ea0000c0806df70002b8807e,
  0x81d78001c2e3c20003c01b888000601cd4c00020219f8004608d344500003c800e2ad090006408da08007e08002e3cb334c803e11a5b0000a0390cc006e080033d00b600801c0800fd915c0488012080107904839c803609a8adb000018800c080043f007b60803608000d308004c101f53d004808038ff05463c803608000bf08003fb015f79001208028bb0ccf6c806c08006d3002094802c6393440058080e98f0014c482640eb0a40018080049d014784808c1314f400340800a93002184802010454c001c40868400726fe5200032080003d08003d703d8a5002e10000590a4a608476288d4c0024080688700506c8048080183500132480185f32fc0012080e2fd00026880522561ac0006108948006e0800565012f5c80285699c4001e9d5d50002c08004eb1b47a8807e08008c316de9c80180800061bff33c80760801ab121af808120332ac000265b96240082,
  0x27f080001801cb7000a208001cf08546c800403decc00920730a000701b870000240800b1b002208800208000fb080014b0132a5002808007db5d887480800b2ccc0112083ac0001a0490b4005201a838001808110e30013f8801a08003f10fe2cc81305cbe9c00860800623184fa883a80800db718254881e4080283d00df8081620801597001ac4803ec7834000100801f0d0023a0803e01ae0c002e080775d000888809808118510034588028080018d01d6288048080059faa53f8801241508c0018039eac0012080263b02d0c0808c01b428003a0801cc90189fc801802f30400748805a4001609d3b00062080226307cbdc80480ea314000c048e3c005ab176300276dd1f14028e0934297000038804c9abed00038083565f00014080c01de6c002dc0b9ba80046080198100395480120800c5f00c85880068583e4001a,
  0x80055d0bbd04809c0add84001a080380b01cd688030080281f064e08802a080022d3a76a480480804465014abc802403943c00b875b67c000c0e6c640068080056500d10c80820801e011103708284080b66f001628807e5b01fc004c08bcca700002480ce08022ed0144388144081f4ad0011f0808811562002b21e68c4006e080887b0042e0800408051f7001b78804e930f24002001b794000608018070009b0808a980f0c003603c7f0002e180000b330e7c805423e764006e0353f000165afe04002462db1c006603ef70016408008e902330880460802c770007ec830204fb5800240801bd70ce530802421789800186e0608006008011811215388016038e2c005a1d1c18002a1c2054001408024d900539c806c32000c029e468018002a1b86ac0014cc403c00780778f400a629f1300068,
  0x80ab0100cd348054080399b02de6c8034080133700380480146a60e4001e08001c100857080340807633007488802001b0e80474095211700002082d00d9f00007608018eb056bd4800808000e90ef254801c080023b009924802008205b1000104801e08002950126b0803408090370004988042526d3400500816e410027f48028080014b080031d0121a5008c080223905fe5480340800e8735189480148684a4004608000b508000e3026341000c080ac090009488024080007f035ee080240801b83001fc8803c0809467002d60801e08079cd002154800608001370804a8803e0800e2104e9dc80160d32f00080080b309008db0807e08001d3063e9c805e0800e750c22c885dc16d1c00042080097700270c804a0a2e73d00000880d0044fe800663cc66c002069c28400240270c40046080163d008c28802605bad4004808046b1007724801c0cbf7c00500808fb300037c805408e4fc000c4e0094000a45936000ae,
  0x12a9dc00640802e93001404807a14a7f002980812e0500144081a67413dc005e0844ae50000a8807412c7d000188ab620007c08015110495d8800c080076d3b01f0801e41da5c004a085fa4d000040806c080015b0159b8801208120790006f4801c01b054000c08000e30271148026c4d4b8008e0800f676444fc805c93953c009441e9d400207a846c0052081ae27000378810e055fec003c1898c40062080d8bf003cb080ba08010f30294bc81f661e2700044080010f018a48800a185a540038081246d000a2480f4080bac10001748200080a29b0009ec80582a5ff4001808d9fc006e0802cef0012e0804c080289f0020b881d00801867002ba880763e7f9c001e0800bc3053e80803608005090044dc80560804945001b08802a08003b902e54c8012080f7e7000550800a0800151080026b018f25001209f0d89000018807407bd700060080052900d57080221853040014,
  0x28dcb4024c080371b001b8c810e539540007c08006a319d89880140a5ca00052080004f08001b7043f75006c08017cb00ae84801e01e4f8006cca37d0002c0ef548038248e0dc00980c4e00100000480823e56800018080036d0800377006c91002c079958001c08032f90713408014037e3800180800b1b0555e880288cf6880042080059f0b9c9480a8198144004208868690000c0808c03164803b408003df0455c0801e080044901eb14804607ebe8001a080722f001db4805e3bb128000c0802a4f0095d0809c080047fc05058801408055630294508028502bc0002a080150507491c802a081f9d9000df88038cea8380016ca4ebc002402a0cc0048081e3b500012c807ac3cef000880800679008a60802c028588005808003055395f88032044cb403640444b400200800c9d001b1c801e08002f500cad080700802e33003210800c0672d80026,
  0x814e8b0007b880068626dc00400887b9b000024805a08000c508000ef01576900680355d8004e080008b08000a30e0f9d00400800c910053dc817a080733d002088820a0a4c76100000c827e08449dd000448802484e60001da0803bff00290c80760804bad00a320804e0800d8b0073a4802c5460d4001208011fb0100188018119b28007c0800355080e20802a080042d056e8c808c08000df026674801c081ebc900087c8054d94b8c00ce0800b2d0e7f9880600807a27000358801e01d5b400280800067080026b03ebed0024169a04003c069924004a02b808004008016b5042918801e05e64401d0641d34013c37218c02c0088814100013c8082080009706a14080383a85b0008208032c905d45c80660800095020d00803e081e21b0008cc806c2c2e1400823eb458000c3a4b50000c0816a81000228801207b33c008a1485c00044178028005e08008c315a4c4802408090850117b48020,
  0x80187d01f2fc80020803f7900bc3080641b8a18006c0c783000fe081b0310002248252097665700001081ce0800af30063c4801608034a501483880a8080ee49000258801e03537c000c0203040032094460d000020800a97697400080844cef00024481020814ea50001e8808e01e7bc001808000c7282dbc80067d1ea0003617de34001a080002b05348080ac08024cd013e78804204e63c00540809c9d0008f4813e080925701158080082a5950001608000a30435e4801e080125f415ed8800c080016f05b2308050041b100010080715f0111308002083689500008c8030080055d007a1480224f8ee8026c081dcf3000e3084d8080002b07200080a208037a300113480060b6490000808a07d1000020800cc96d7800340d17600044116098001c0287a000782371b0000e6a9304004808017e12378ec8018080ae9b00285480160800ae50040388080825ec80078,
  0x9715800a289190c003e603668007215edf400ea08000610800295132011001c093dc803003dec18000608018c71fd49c800808035ef036184801208018c100a1688066083cb9300007c83340874a400020800119080015d226e81006008001750143c08046cf8514006e01e7a8001c08009890688e080d4080548f001fb8803c01e500000c6813b8006a0804a03008004800e061178004e08370450000dc800a080134f3d5b58806c096ab000380608000012806cec00060804f4901e35080342c08f8000e0fcd6c001c0802a8300876c8024080b951001adc80d8081aa400080802e250069ec80a808000f107054480768d7a100050be2c5000a00800239028dd08098086373d000140801e08301c300058c803a36603000180800ed501902080120800869024b94800c080036d0046748026080097101d3088162d8d474017a08098c300af60804e080374f04775c8028,
  0x8002c500fbc481c20800dc9004590811c08ad5800540801a3f00667080100800e5d0162f0809083e1d000500800de5004b7080a20806ff700139482a4080c51d001734800276b58000a86530b0000a08001f7156d14800e073c00004e08031c300131c812a07d1900002040c94001e6c2db0004e080035f01534c802808011d721071480306d0dc40108080d01f0048848132081a08d0003308216086172d0000fc804412e33c00041e28bc000e080c029000e188016080033b080062b00551500d4026ce4003c080085f0022dc80de0a5130004212eb84002a022e28002e0c6a8c0066798e70008c08096d100d228803a34431c005c01eeec008e041790004e080079f00416482f6082d25100030881541cde20002001d7e0001c1dfd18000c0764d0000e299264000609840210000288034080017f05bf808008080021d05e3308064,
  0x25dd0002c080327708ac08803c080496d003ee0801025a100001a03e24c00122a1ce80084149f60000c01e7b80024081affb0002c08052099354004a0e15d8006a080c011004d1c81c40803c010008b480520804ccd000c48807e081df810003fc807a1b360800ba080097102b6f480360800af31534b8805808000c1052f08800c0804325014c70802645dc4c00161f0848001a0806785000e3c800c08005290431fc801e080258d0db47080be08035dd07a6ac862608002ef050e48804008009070092288002080076167dfcc801c5b46c400180a002c0008994a4400ca32a88800140803a790036708060087e5f300007080040800779020268800c0357300008281c00002e0800107083454801802c45400120800c410cff308012080032b080035f0117fd00068f9fa0002608007f72febec802e0bf2080056081da0d000b84805a080264b004dd8815c0801df502c0208106,
  0x10c9dc000c032d7c000a08003d70041108116818eac006a0d443000321c17340088080022302229c8036020bb00018768600001e126b040038080c953001034800c540934020a087eee30000388274080074f08f340809e080f8ff000a0c8024080775d000a84800a08064db0131b8800608000590337d480321300d800400b5938005a0806e9500159c802408339290001a4802c01eb5c0010354c24006e01b788000c0808d01007690801c08005ab3cb0b8816a077ddc001208009598b0ba0801c06cd38005c080023907c510828c0800aab005bc8833675bc940092083f93b0001b88004080189b004f80805621abc4004e0800b6f00702880060801e891239ac809410002a5015e4c8012428e2000800989600024b2ac08004e65e4bc00420881c9d000088801e3a57fc0004080107308efd48050080bce1000be4800c08acb6500004c8046,
  0x13b6a8001402455000420806737001c1c8036145f40001ca283e800800809c2b002a3880224409ac004e0801223002418802abb01c4007a08039bf00ca60802404346800400802443009dc88006080001f7c99bc80840804b650027fc80240801c8b008f7c8114080086902db6480380802eb7000604801e0802a4f002be880120806d930002b4800605f2280058083607f0000d8815005b848002cb5eb3000a008001250dd970803e08011ef0c0ff48202082c5e100009081320232a403080815c7900283c80480801d35030c34800a1f093800024e3a64001803fb6c00640800337007fa4800208016090c73a8808a080096b006724804205fda0006c08027c50c536880520800eb92352b480600814ac100038480020801d99019720803408011c5000dc88006089a6c006c0800dab0fd5e4801a080be5b00a3a080280800161011310804a44d95c00be080377f0064808254044918004e,
  0x8000bf9c6ef48192080e63f0074e884920800f470014048012080120d05ac30801802cca0001a03a55c001e2e40f0001218a4cc00180ecd140058049944005a08007610034f8805c0b5a00004e080cc2b00346c803008001f7053f44805e080188505140880205ec858004e0800373ceb834804c0800c11006eac801e0800f531ddc7881385b36c80012080013322ed14809213d6e0004c022128001e052224007a080152900f358809c0801ab90c41e0813208007b5005d648012022778001205c60c009a080657d026400807e0801c3d00c6fc802608030fb0572188084080035907dc30804e08020ef03cc7485228fa83000064f04b4000c5e9804000a075cd800bc080069d026ea08024081f861000448801e239a8c00c408002d71f6224800e0a71580036080235300551c802408373c10000bc802e0830c6100007880141fa54000040d78f80030,
  0x800821011954805810044c02be080011b0245b8802c0800107070700802e21bcf4012008002dd074dcc800c08008830061bc80124634b8001e0338ac00200808f990022c4808a080e1ef002ae88024081d2790000b0802e0800af106f48c801808004d5184ecc806809d84c0088080018d0957b482ae022cb8009008016b5070b58804e0802ce1002254804808111790007548054046d3c0036080669b0072088006080c13700037c806a067308001408c2d19000020801c492588000ccb9d300032177314009c080127900de1c802a020ea0003008000e9080045d01748101980a3d2ad00001080f4092bc8001a102dac012c313894002e0817b87001c80804a072d54001009633c0014080138700f094807c044ba4002408607c001408007eb01e91c8166103e300020c4df9000a80818e6f0019608028060c30002a0802089001104801e080004707b6008042,
  0x5224840048080ae6b000224839008011a700dbbc80c408013af000b7c8048523e6c0038a0230400160807885008520802608026dd00466c800a081224d001380804a2eee6c000a08017ff007938800c080013302ba40801208082fd014d9c80b40800bcf004df480440800ad90c9f7c80527c3ed801460f5c2c01e40824c3d00006c81040814e5d00011c803005ede4009a08038ff00394880bc47c32002ce08034570026ac800e0801c8b01809880b4024e8000280821a2b000090804233f5f400087f78b4002a0ae5d8000401c2c000120452c400480800107631b848054bcba9400600c5e14000608000a3182ce8800e082ffe30005d4805a035c380082023964001e0818ffd0001c8803208003550a859c803c080f599003e14804e09eb40700001083c00cc410001608023f9000d2c802408019970e6c948008080107900b1f48004069bc4002403963c005c,
  0x800191080038f0142d5003c080183500132c8068080490d00187c80420803e0902caf8809c08000e5015f50802e080214901caac801e08000b30800281019ed9005c231ce000d2080023b00df3c80469a1f1002b80d9980002c083a6fd00005880ba1e830c00660f58e8003408cb800024073c68000208002f5013934808247a450004410d75800dc06387000f034d5b000fe0805d05019964806608200950004a8801e78406c00540802f4b0024bc8082060de000421dde6400c80eee7c0094081f1ab000b9480260802b8d02d758804808013f90a928880b408007d30121a081487525b0008408001b700ca6880aa08000bf27b53480fa080188f05a3008038080023934bd30802e020d6c00aa082ac250002e0800a080017b4309ec80140811a9500041c803c11cc44000406a40400060b827800183753a8002a0800119b67aec811c0801085115afc80a0057e4c00ec,
  0x8000e508001990399350030addf8c01aa12b1b802b20801afb000bfc803608032b300a238802a0803581000b848028ca8c24007405f8fc002808002f927ccfc8030080dc75003fcc80d201fff8003c0414c0001e080316d000cb4800e8388880016ac992c0012177558001412701000700823a2f000b10809008bcd0b0000308042b927ac00320801f75005908801c01c770003e085d7a30002b480c40822df90007bc81b808f08401fe13ff60005a08151db00026c83900801e4d00227c801c08226430007bc805ad582200054948cd8002c0801093002ba0803c031e280024041b6000240a4128008e082b80b000054802a08032f302d138801208022db05d18c802a0800d13008e50805008006b90065f08004085fc4b0001388006087c189000144800604f0b00044080a1a5004328804c1151d001040811c3b0002d8828005f0e800cc08039a7025b30801e,
  0x86004001408072e3017fa4807e2751b0001807b820002a0800fa30528dc8070080014b98561480140826497000a7c80c40804ec100b454804808017a5055f14823c08e534012c0802ec300a4cc800a080af09002268804eb23194006c12a01400cc0800281080028d006dd5007e30f00000a20807c31000a8c81da6be878002c3b2b500084116f48008a1045e400a208004930262f08066087274001003cb3400744afc44000408008bd008844802c080786d00c50c8006033cd002c80800067080006b0d098100e408004d500c0188098080088301b2d8803603c0ac012a0809e6f00031880ba04866c01102f79d400640803c1700281480848e7ba4002a0813b6b000270806203a9dc00760800a8b04c86080f80800c5b9224f0804c0382f800180d8708003c06b190002c160ad80078080349d002108803c145810000a08001f708002a50104350020,
  0x8069b3003894800208000c508001f702ecb9000408000170800029396d81004a0801b8317985480c0081acc005e08042890007508048080a4c5007620803e026a2c006609f7e8005e37488c002a08007550026e880b40800923001fe0817c49982802141bfb4001104a9360026204df4c0026080184d017770803c083c71b00006880d826bef8000c0800665019c30801208040eb00151c80220802467000eb8805c0801c3312c430803627ac6c0046546df8004831d8c80026041aac002e0802327029580804203daf4005408038050114fc805408001af0268ec800608111bf00042080804cf060028c0801e8f02f5c882f603b03c0292080079f00c198801208044fb007d1c805a080f65b000720802008001f708004d500a1e1002a020c3c0084081a96b0000d48030038c3c0058080d49500047480c00803ea100330c801e04bd68000c08029ed000ba080140aa698000a01df640018,
  0x716d9c003c08012bf0074c4857c08af93100008481e60dc110002a080348b001734806e08000fb080015b159e61000a092ba4100003c8014080136d1d241480360805e130006c880060e6b54000c0801db30248fc80060ef608001608002cf047874802c1a85f40030080957500286c80580ed8dc003c18a3440032027088000c0917c000600802bcd000b0080340735780078080001348190880500951243000028806c0808209001150806a39cb7c0012d08ee8005611159c0106080e3e100078080f0129120001801afd0001408118cf0001288022080089b01f584801a08009c7015e308030081461500029085ca08092570022e4800608002dd0054b080340801df906fa38807808cc7f30000188008080074bbfb508800a53c7e4003008020ed00188480061f7058000601ff2c00320b0018002a080158f0132c480280801d63001a1c80f8080491900116c80162860980096,
  0x34384400be08000651e93c0806008010792b9200802c08086a70002688028054378004823e428005a8465dc00320801025003a30800608024790252c48016030af80014993170004e0d8bbc006c08005fb01d05c803c3de314000a0805219000390802a080640100c6fc8048080030104cfbc802a08000711be62880143fea50005a081430b000fbc80be08001070582c083ec08026ad05d1e8838a0e5ff4009c3520b4003604697000060feca400485184f4002808008693d21a4800c080059504bbc4801208003adb93328800c08002f5017d308072080022d3e61cc80020205a8005422aa20000409a758004808003e5091758802c080177b041d10801202609c001c080103d16fb0c807a056e60001e080e13500028c807e17609800040803d750236a080060868e0d000024802a080050b1006808078d93050000c08005170110e8801e0808413001efc80d8,
  0x30e40001408015bb0f9e0880161005e40056309bc0001e08001a508001b100c275001e08021b3000b1880464392fc005a08057610125e880300211c8007808002cf026538801e0803aa9004bcc806608004fd4c6cb0804e295e0c001a030fa0007809cf4db000010804cdbab78001809c57010000188038080102102172881020c640c0024080002f08000351fcfcd003c0864d6900023c80ee080db23000eb885825b91c400c0021bac012808000e908005570156bd000c1a0b7c00240431ec00040800be9001c8c800c080022d045d5c80b0080079f0094ac80361ee7280006080051b0aaf3c800a080013308002e701c459006c76c380004808016f900cf3080440d5658000c0c5030001c0846d870000a8803808005ad00e4288082097862700000c80720804aef0158408014084811f00027880600acf2490000088046080543500924c800e4b7e50005e50277c0120080fcb50001a48566080808f001c588096,
  0x2a9334000a080d1b1000ee8800c0800ddb049b608002081495d0005d480c433e5ec0002080004f080033d0a6a91000a05d2dc00200849ef100016c8034080246b024ad4800801d31400521000017312de0804e100ddc0078d1276402780847a2500028c82a6027b38036602cc8400b209e778004e10ce84001e18a590001a0802a4f000e3c803608063410251f0801e0800d3d01175c801005ce8c0008b8c7ec003408030ef00f6b48006657930001e2c397c001eb16408006e0802d9d00baf48064d9da3c0008080061769bf1480640808fc90002c4800c080121d006dec807288caa0003c817098001208000c7090b1c8006204dc8004a083e41f0000ac80be08009890060788030081e8cb000078800c080526d031b308060082af9100045080865516b400bab99b9005ca4ef82c006409bc1c000c08715b7000024800c053fc40012,
  0x800c7701ab8c8036082ea030001c880380811d77001f88807c08055270143a080480800727006570805a0828a1d0000e4800e27aa80009c0a3328000408002ef00a5c0802c7d0fa806420802f8100329c801008dedbd00003c803c08026350257c480020801d87001958804c0800d3f00d1708048199ce0002055c5a0000617f90c0028080b3e3000444803c080259d001df480320818bd500032880065dcddc003006f8140012080003b835b5880340860755000270806203c604001633864000380b2b70002a0801fb5001d9c804e01d2a0004608002d702c60480240aade4022ec83310068c0732880090080032909ac28805a0facac0034b35ddc00180db774001a08033a3002b88800408016a9014a30800c0812b350013388032080c9110022248030083ab6b00004480880801a8900125480380877e4004e0af1fcd000008806a08022f70092ac80260408c80006,
  0x8178c9001848806c66d920007e0a4571700000c8006dd62c8000e01a494003608044830058d0800a2600dc00260800061080035504b91100549f90c800280802395004458802c032ba000d6080006d030c2487be0801ebb007ee880180800107080017b0579f9000c087cf81000050800c05ce48000a08005a700c804805067141400b2055c80001207c9140002098788001e0801d7d002e548022608a7800620838d070000d480160824445000648800e06f61400ac08361c00020803079001fd0802e140d9c006018dd4c002c06887c0070080265900099c80f2080026556d1e880582343a801c493d90000a80801a05001810831e04bcdc01960804f090005e8802603860c000a0992491000018804219ce3c011a080289f028f508008097062f00002080060805a13001b2c802202f8b0008c080274d0cdec880180805deb001da880340820ac70004e08036,
  0x803e050004e0806808000ef049fd083c6046d1401c80459d4000a080001716e360803e0868f40030080029503361c806406174c0030080004f03387c801a14f2e800dc080d7570007b08018080016f04ba80801808002e708e0b080020800ac1429e84800a08000a306d3688030abb388005c08037f700ab20801e080d2890040f480100800d1f0691a4804a1d10b0004e7065f400a638575800385b8878001c080094f014a60809208738c7000034819e58024000a0051c00003c08037ab007ae886a40acc4000060805827026c2480460665e8001a0827a37000d948028083006d000054802c080079f0282ec80160838a470005a08018080122b05f25080145d780800900530d8001608004cf08006a1005c95000208005e702688880300876d0f0000c8801c0808af10003608036080048b1528748008080061f002684803a080a283000570806e08190070000a480180bb0ee5000004800a080a74d000270800c,
  0x378cc000602cbc8002c068cf0001e08066f5000c64807c083228d0000fc801e0800dd30057008002080efc3004a24808a084b1b70001a8802a08002e31ce1ac807c087bbd5000054801a0800fe94492d8801e02f33c0028a4e8540030022fbc006808092470117a4801e080ae5900493080288441a00002081c98d0004ac80300803e1100379481d8467fdc00ce0803091006c70803c4d3758001c0802a25005940800e08000c10800167018af5006c0d433c000408003d138d564801808136ab001854803c080f1a5003eac81e00800a31002bbc801a0614c801fc6eed7000f22d2234013c0805ca701dc7c802a0e41800014080127108e2b8802408001af023d1080220800ed500609c8026080038b008980801855d050002e0812d87000654806c05b92c00de080059f04dee0807a0887b510000bc803408034c900161481ca0955053000010804202e1cc0016080021d007440800839b7b00088,
  0x8017b90e9c3c804608002870e0880800816a9f0007c0802983014568810403c950000c0802b6f056038800a0800c2f009054801403cebc00063c2710004e08a67cb00002c807864d80c02be080051100de08834617d9e402780802c41015c5c80580453540006080786d00fed0803c080004908001a303f0a900260809127000c74803c21670c0058052e5400480800b3f00810c8026082e505000b18800441ac00008608002f508005cb00ee1d001e0854dab0000e8804615761400b608006110b98c080049b2d580042080332f016fbc800236a070001c3ae0a8001ebc26a400c808013f3009bb480be1c7190006ecb2474001e01c318008408001a508001c900afd1000601bf64008e7bc25800960807b40096082154b0002d0800203c404001229d8f80160488388024608016f9142eb480aa06774801fc081548d001a10821e082d3650007c480a0,
  0x4a4244000c0800f4d0d94ec801e0802e0d000928801c0800b23068280802401f3f80038066488000608017ff01151c8082022f38001208010af2516648048116f34003c086b8c0062289b8800dc225390001e080028700cdbc80840b4f3c00362f26e0000608041e700279c802a080040f020a0080b001f42000700800101157d40802a080227509429c801e080229f025830803c0428e8004e132c0c002601efb00028080048b019080802a0844f5d00003c805a01ccc80062080f1fd00041c85148b718402be08023dd00ab9080500bf450000403ac9800240587a0000e034e4c002208152ff0011408032020764002a08001a5882ef880120c3ff1f00000480400d12bc00240a07ac006801ffb4006c024f7c0012080059f002ff0800408001e731e738800c20919000625ed98c001008008f503a62c8020,
  0x864e400180a442c700000c8012080028d075b70803c039af800500800871006158813e78699401060b289003e0082329f00017082b0390b70003608071f500042c805606227800401a95f800360279cc000e0821d550003b08016055e0c003008042d3001aac80200c7979b000004806a08003df0087f080260803e1d0018dc800a08f31000180800377031f8080da0948a400180c88cb100000480360800bfb298f9080d808004a3079a8080825744ac000802b6e4002a08034970177e8805a41cb9406900ea74c005a080060d04a7108082080ff49001c2c804427aef4004c080c0d700027c801e0f9270005409160d5000018806608059f5020a3c806201fe68000a040644004807a2a4001e028c38000e67937c001602f490004801d1c000a8080026508002dd0156310036080050930435c8012034020001a0f4d9c0090,
  0x81228d0033cc8018080caed000eac801a080059500741880b27cce6c01880986afd00001480e8080a29b000c24825e0806e93000f4884200809409006b288008051ae8001c080374f020df08002080673100a874808a08052b1024dd8800c08870000121e2864004e08007bb09b6c0802808009d9017850805610000139cac94800430ab84000c0800de73b0754800e08082bd000bd8802808001b101cff88030082a02500013880fc082f200074080080f021fe8806608000ef05aa6c8084080fd0f002dbc8234127bbc003408260450000b4806208109f700061080420801afb00348480b2081799b0003a88078969af801101a96c8035822d328016208005b3003474801e3619f8000e61f8a40090082a6cd00083c800619d260001801d9b0002e582bac002408050e301c374801420fb64002e0800ed500f528806e135ed40052080071f0d6c08801a3c38bc0072089061100011080a6,
  0xdcb9c000c080134f28f014803e08000f1014e90837c0800e752b462885040802d07007050807e2e91ac00622e5550000a04fc8c0012080619d003318803c2f6ca0001256a3b4000e05c0e0002a080178d058ec48010080051707a9f48012080247f008028802c6bc5900012112484003408014751a286c807401a60c000a028188001442e300002408002ab5549188024053ed000125a1544000a01b10800862e8a54005a080160f0390988012080820700b48c800a0800443066e408032185114005408a336f00001c81b636597803fc08039af05b39083480808785005840800a086dfc0006080051b4517a0802a0800305004ca48002056678004c3107d000320cdee6b000004803c0c42d2700000480180801ec10065448012041f0000180800f7f00bc30804c08008db134b38801e080004709494480ae02106000300491400012,
  0x800d0f002164804e6fc388001608105f5002a2480089c6d2400ee080010703138081fe04707c027064868400ba08000530800493078a51000c08001fd88ea38806e080417b010cf4801e0800125011e008024081d61d000a58805408010b102d3d08024ccda6800481c9dc8000c025ea0005a1e22f4004cc2136c003618a728001235c154008c3488fc00542eb2840130176e7400920801fd30a3d008078089db7d000070802208026c3001044800c0828bd7000654812208001b10304308382083426d00006c82120800eb900d628802a08010730fd19c804633c4f8001808019811c8cd880380b6788004608011690592a48014080a05b00116c80ea60c8c0002208003f11659e480420801ea1013668800e080005307d64481189c3e1c002006af54008a586be8000483ac90002471c658004a01d57c000c0932fc003a10032750009a88042,
  0x800b7b597870808c0d9f1804b403e6d0003c080067901c008801408201bf0000b0804c377e98007a080092f5d0ebc80402374bc00c8043dbc001208023c5000d90801c08008596cbad88002209864001c08004eb0173f4800e08006d30037c080280818f490003f0801a094e9400b8021dbc00302436e40008564f6400460647d0005a071cdc00440800cb9005324800c2edfec0258041a8c017a080035f1584588100866fe80030080092500253882ae277c04002208b2871000018804205ee5400ae29f5080050028048003c4068e0002a03590c006c9b67bc00107632cc00180800d8b02bc74802a08001b708e950804a0806f0d0033ec80f015959c00340714e401080d60bc000680ec380018080017f0270188038115328002246661400a808055850002dc8006914aa80092,
  0x80022d00fc0080e00889c000280807bc7001f50803e054844008a0800a970ef62080dc19edc80048045858002601fc9c00a20801b470420b880160805f090013bc805606ad5000280800bb7001b60803608001bb03f8ac80020803379002e1080061dba140096082480f000118800c01e4a0001208016ed001bbc805216d7d8000204c3b4003a08001f3276ae08030080008901e000840e080078b01f164824008013eb001c8c80e40a552b900000c8032661198001e080047f00763c811e084776d000240801404962800246c407000580828ba7000c60805008011d700c70080a80802273000910802a0cedf400240802275000de4805a0280600036080128f001094800a0214e00030080001108004d52e158100440801d53000f68804012bc58008008001c1059c1880fa0ac134003ca2579c00120dbbe800420a622c500000c800e03f4d8016e039704005e,
  0x801039180f60806c08002cf015c78802a08000478f12f4805008001eba49df48012080165505ce30800a08004c100363c80060804f670328b0801e965874004e3ebc980044bf8e7000700837c6d00021080120800277dd07848036173dc00036083bbf100020481f40803bf5004afc835403f91c00d0080823f003bdc800c3dcfd4000c01a0c4001a1eb140003427d788000e0801e13081b748004080178d002bbc800608002d707d9b880d2080085300411c806208003136e984081e0080130700da80806a08009e301d19c80ec0801d3f0009348010080006502d384803608071d1007548804a080574d0085dc8036872708002a080c8ed006a3480100800d55001af480268f99080022a7499c006206bf80034616f8e4005402220c001208000ad16ec48805a030ffc002c083ba8f00032c818040373c002205f298001a08570b500019c8010080100301ade4800e0800a61c32c1881b4,
  0x507e18039a080595d00036c800c080440b00cbc480380800053036844803a08009eb11b428805051080800ba0828e2f000184800a08003350053a0800e174284002402794c00220b3e38006e080307901ae3480102daefc008a080031d1f750880203bd518000a08121e10008f4804a169d00002e08043a901530c800606ee38004a31b7dc000408008ad255dec80420829ed5000b2880ae08cb5c90000248018080132d00a494800c08135c50006e4806067bbdc014a01f680002a08000df2127b4802408009fd013df4807a0804a57020cb0811a4e2a3404440fefbc0046540be800a80800469005e08801a12a40c00100403ec00320801b4100106080460800d0303867c806201b55002760805c75000e6c8058105054001807b12c001208011591e1b6080305f6400006e0800c07074edc801802fd94003a758e80000608005ad58c314802a,
  0x3bd6000900800a81072c00801a0800c6102335480340801d7b0d0aac808c08ab40700008c8280090cad700003c84be080013900f6108046c76704001a0c7970001608018f50305f4801a0b17300054080020915f4a8802e061f74000e08005cb143d50801e0c4094006a08ad800032037144008808193fd0000fc80c6080208910398080268cd49400760800c5f01e8b8801a4e9e3c000a08033b9000c00801208052b10300e4801a080b8f90017d880b408000c708000fb533e4102400200c001c6080292301490480140896f7900002c80160815b150014a0803008009234f00808002083e77d00008c800478ac2c006c0589d400480800c95601194801a08002bd0525f880c607f4fc002ab8904800786dd3c800900800b890dc3d880600800f0d00390880281cc578004ec4f6ec001e080020b070200816a080303701b92c81ae080009708002d702cb5100bc47d69800c016181800f0,
  0x802a8b07230880120e222c0034080023307731c80de08041bf000990831209d5cc00e6088a3a7000020800408003cb03d758807a03544c001208021c70304c0803c1f51e8000a0802ff9007c1480020801ec1009590807c08002e703b5688002080b11f0043e4803408005a722dcac801eb318d000480800133a0e0008072098235f00000c802008009e3001a5480640267b4003c15c174002c080484700a1d48096080477d0008f882c20739ec006e259fb802c8088af9500013881e8080875b0007a8805808fd303000018800e658da40084049564000a0817aa3000c9080741777a80004370080001208013671fff4480240230ac002a1629c0000e0801c990a19fc80644982f4013a0bbda80036080089b009d0480160811c23000ed082300eedf0001008004250055508026048a9c008209ed000066080159b0e61cc800201a330007816acc00010,
  0x45762c05e201a5f8004264b234001e023c58002c08007e100ebd080aeb55664000a0802c93013500800e0806b57003f14804898bbd400180819f97000e8c8006080c3670026a8801808000fb15d438800c03f4d0000408d8280006024234003c080623b0004ec806602ed58001a0461ec0070092f1e500003c81f40a666c003c080039700bc84809006715c065218f540003001a5e0002603916c000c7a966c001201c6b8002403e410002208002cf016e2480ea08010691a9748800608001a30a1574808403a49400200d64e4002a080fdf300169080461fab8c00720800a8508f9a0807e2c64cc00a844be3c00144aeaec006c06ce4400180800af100c6748036a1654800340800a498609708066080006b18a4dc806609880800ec052c6001380d1450023802f9400014,
  0x1b9b0001e13f2d4001e08005510800581007e59001008109570002b8803808010c116acd8800a08000e9028e9c80a414e654000a0800b15005298803607da2400240b0f1c009201fae0008a08003f50ff13c806419086c007e080365301ebe8801e03e46c010ed08cf00008080033508003770053e100be03342c0006271ba8000c08007c314ab408072055a1c00260809557000cb08070080c57700015080d8080607300258081e8080125f16093080b809b940014608008db1e31cc836cafc7e40078080924100295c804c08039410003fc804e0811ce3003198801e08005db09fb1c801e0806641000240800c576d6800360b27340032080285b001508802808b929f00001880a4080038b0040c080540806139000268800a6363b400060953b8000e708aac006a08028970389e88038080107b001c1880040f9750016aa37014018a065ad800602240e8004e,
  0x97638c0032080b58d0038e0801c08021e909628880146f830000421c3ccc00d608002816bb0b08060840b100240086d3cf0000f080080801db311e580802a083336700008c805a08000df080023b06a3d90004080011b098cd0806260b974001e08198af0013f080060d897400408cb5b4008436927c04e008000fb03236480f601c23000140806e0300257880180801ef7003cb88034080094d1c329080140801997009458800602042c0018584f2c00181fcbbc00340dfb9c003e0806f790005d8808411c1100010094c50000808017c9054040807c7b89b800240822433000d80800e0800bb700212c80120804e9b01c0c08078080007f0226f0800a080bc3b00021c805a082824f0001688002080718700127c804c54014400ea0800b3f002628803c082f6770000608212080f367001e3481fe080009508000fb15a2810184080258d1149788248083262f000128816608006d30029dc80260800c2f0210708030,
  0x790cc005856d714005401b294001a02b468002201ba140024080044506576c805c0801229005e24803c316b7c000c08003fd02e99c8052080a1a500cdb0804408015c500150880f020c9d800281081f8006604a0dc000e081077700031080b8080134916740081be0811087000284811e08002331545d880e60206bc004e0804e0500ea2081b00805f0900058080240813dc9000b18801e02d7e400b408010390088cc8016022ae8003808028ed00f7788052039c24004e080993d003498800222a164026a080160f006b208004020178002443bb700056adc23c002e080006709f858803c0808021004dd080500806fe9002b7080281da4200018029eb00054019f6800060801b9101551c8038080015d0c24348004080109315b13c833c080604006e09843d900001080e85923e0007e08000fb0142448048143cac0038080f595000bd48070,
  0x1585740020080e4710052248084080754d008ac4807e0800d7900bdb0812c0804d1b000758826a097c04025c1302b4004e08000c5080023b046b91002a3a85c40062080017b080031d0583b90034ba3ff0007e0a6bc7f00000c80240838440054786da40066080425b002c88802a080007107557c804e01bcd8002a08008210493ec805a0803b2300be808014cbe538011406a5100066080377f00490c8016080edd7000948800208021dd050edc80420802c59071cf0803a09273c0042082e7230000a8800608003f50dfd048026080202900916080661018dc00a008011fb303f54802c08091f3000efc80a6074c70025274940c045e52da10003c0800de72fa478802a0d540c0028039ec400f8c2050c000a353eb000140800d85007bb88082080087100ecac80300803865052cec800e04f77800066eaa3c005e08004076201c080180800bb9134e508020080a561000230801e,
  0x27bbf400220801ae30154388018742cf8003c08005570041d080240a17d8003c08005930e27d0806e0801e0100178c80460498d800620c0ee9b000004805825fd64007a063f40000c0399e8010c0800bf5041130803e0803fcd001e04801e084853b00012880400d2b28002008010e70073788046d8410400d2080271708d6a88002080071f009f1c800a026a9000260801acf00e3e4807607efd8001e081aff500138c802001f2d4003c080007f08000950824250160093b2ff00000c815c080c41f000ec480d40d4b7c0268089efad00002480900801e250c819c8104080ab7100c95c8028080033b00eba4801e20b08000260804ac500d0fc801c08006fb28e99c800234a968002229edc400622956f0001c08002cf00d458806e045fec001c08023d500131480206f9f8c00a20b2e2001e6080079f02d844802e08019b10015a8801a210e6c00121c1b600016,
  0x800259016e188098023138014a08532a30000bc80c41999bc00180b24640012080078d026868800c0ede10002a0801fd3060264803208066d10002c880e20800251027984801e0800f5b147828804408005e70829908052088733d0000b4801208002e30201d880140807a05007960800c0967bcf000028800a07d67c014008001011511fc819808f0740124080616f0007bc800265a1780070046188001851f9d80054089c40005681e4d401aa141d400036665a7c0150081714300031c807e08000430800833046f79001c058080000209eadbf00001480ca34b018003c83319000140811291004bf8801636f1bc0042080013315c5e8802a5c5b240012080015d1339e080146470080070080b76d002478800610c8b400020800b3f0a0b6880340802d49000660801e080035500a0d4800c0800aab001b2480ea3a681801740800083025530829c7d573801ce,
  0x8010790013dc800605d6e0006608006f10b76c4802808030ef002ae4806208001a3d5f80080183ab11000420804e8b00585480100cc0b4002408004090052bc803c02d5dc003202442801240e154000de080084101e35483140815601000584801c2ab73c003208128e3000140800c200000b1688188034081603d0000c0803257f71c002e0800713983a008014030f98001808113b7001138813e0800bdd003cbc8114043acc017e4fc518000808008e9d319c8805408f50bf000010802a303854005e0810da7001740807e03c2c40036085541b000138801e6367a400143993040048080478700094c8046080004f08004d505f5c9002a08020290ac7dc804407132c01120eaeb8001a080325d000974801e080963d0002a8803608280ab0001ac8076080007f08000df411ed1001208025f7003624801e082650f0000f0804408051b900654882be0803ba701ed84817e08c4ed100003080da084dc2700008c80fa,
  0x8014b10b154080300fd860003e1e532c003a0801eef0027908020083b100012080035f0049b4800a02aca8006008001b7047bc8801408089090001f0804009e130000203b51c00721a41d8002a5c45a400400428ac006ed06b68000a01f0ec00320e818000d008001fd02532081b008005ab008280817c08000590841b8801e191e0c003a0802923001bd880da0800de5021e6c80b208000470bb2c0807408000c1037958806a08005f3005ba48002189d00000a9115bc00620800f1700395880f06e7698003008191ad000248802208001b700a8b48002ace020000a1f90bc00900f61ec00c203f628013c0802b6909e6d0805a19a52c025809344401b20809bb70053c881420801c4f001ddc805a02c4f0001a0805df1003994801608003010e721080e4292908000e0800d4f002024806c08001071f594c80605fac7c0054,
  0x81328f00196c801c1c3efc000609d0e00036080312d000e1c805608004a90051f88034522060008a080010182941c801e08000fb985050803c083fdd900004880600802e3f089478801208001c902cc64801a08009c7007ac08028080017f3f2b508054080101f037a88800c06573000860830e950003dc804691e3180024033c30006008000970737d08078074220001807cd7000c20d6b94014e080011b08005cf01ef3104e208071f5000614805211f3b8000e0e4d1c005a08017e1001738800c0801231002a808018080051500689080420807f190039bc80181ba3f40004725ebc00aa08407cb00004080160800905033cfc8044080721100109c801688356000440270580070468408005c0532c00016080497300780c803c728604003608001b100d5f0806635774403980806f110003d480760726a802c0483e68026e0800e350017648074ac9b440022,
  0x80088321117080385d48400018550d90004c2367d8001e0bf28c00b00c7774017a080085100248883d00879f1b00013880ae08011690937a4801a0801a8701ac18804808001370338388004080078d061860802408005953c7c38802c077480005808046d500231080240854f710000a8800c0f69f00032080e0b7001c34808a3852c8007c047100003850c0b0001e295994003671786800421dfa040010a5e634006c0804fcf00132c8006039ba0006e051c74009a38da5000501bfd1002a00808c47009890833c0827e17000418804680a924001e0801517116d3080560806179001654811a088dee9000050813e0800c257ddff4800603ffb8000a07ac6400aa0802831008fe080100801ec10012c080367334c4001e0815d490003a88014892df00028044ee000800807115001ca0801c0800727078d9880664dfa9c005c,
  0x832a31000294801203181800b41df04000c208a367500004481fe080010706c1c08196080511701793480321a5670001e080260b000614801002669400743e91bc001e342bf0001c2295a8000c085f20003008011050400808048080019903c0f0801401ff180096080037305dc14818a01a2c8004e08006ad0747548002a87aa8009c08004c12313b0805e080051508a6cc807e04ff38001813eaf800440803c0005a0b1fdc00be080006508000b5087bd100da253f64033404734c009e04d3680100080dd17000738815208001f3273ee4813e081268007833e7080004080061fbf9b20801e04d6dc0012063e40002008024cd004700801208062a5022ce48010c0e94c009011e9d4004247c6e80032054784000c056a2c003a0254e800ea06a1dc0050080037108005bf0046e5002ad3d9e00058,
  0x80043f02a008808e031cd400080801159007d3c803008139eb00280c80a20500c8000a04a6dc001e08006a301993880320800233029edc80541469cc005a080d531004508807808002413149c880281041d800ea0803f3b04314c800e080020b09f668801c0800f7f02067080484b9000006001c8c0000c34e88800aecff1ec034e03d77002160809185002cdc810408013270034cc80820220f800e40801d1b080df08026080217d02deec80120800eb7001dc080540802a9d04bb3880060820cbd00046c800c080428500b89c80300baad1f0000048010080a3db0018cc802cb93b340036033bf0001c059da8008c08019990029e0801e01c55c0034028b3c00260800c89002e90808407977800640532e0001e080add1009e04804401d7f40004343e84028a0802b3d0458c0825ed7512c0052212ee000022b4104006408004eb01323c8024,
  0x225d38002c08011a10a252080180800269026ab080100803979040d7080020c961c0004b91b6400720800745312660803608000f1032274809c08013d500110480b403e7fc004808011810023dc80f01de8cc0020080107b01b824804e08001d302a328801c09d7700032080008908000df043b4d00060dcf6000be03507c012008000710690fc8074080143320ca5c824008009a903b8f48234ca3afc01620800cb50012d080120800bcb0038cc8016049e0000147d5328001615558c000872b77c008208077f9000858802a04dc34003c080015100c7d4801a02631800220f25a4004e196e48005a1506cc021e08002c50073b8800a0236c4004ead143800060800257149004809602f82000420800125080017b01032d001ad7c378001e0809a4b007f1c804008076550092948026156ce0004c080150516510882b4080364d00a0a0817a4520d4002a,
  0x8028c1000728802255ba5c002c5ca3440016772f800008071d7000280815443003120801e11f69400120af14000d4102e1800fc06c920008a0800f2900178c80ba0800a9f01aac880041d7d5000240800a81010398800208007e10965b4802208001e7cf9000809020e92000320802141000e2c810808006074809ec82144a8794003c081ff1b0005f480540800fbb00315c803c2d11f400240805dc101b81c80080800fd3018e5480300803a79002e54830a60b0a0001e30240c008c0801c13015364803408001f70273e4805c080015b734f5c80060811eff00022080540b517b700000880840834bad000170802e28bedc020c0800a6101a07482041a910400e408024af039fd4802803cc8400060806817009f30801e0816d2700048c804208195d10000f0802608e3a4f00002c801601abf8000802e0880034080058114da20805a08004fd007c74806e0807771002990834c,
  0x222e4c01dc29d10c004e08105f5000ac0800a08000b5080038b016fd5001e029b50002607637c003ac308d000204d43b000702649f00026080006b08001a502c435001e08072950006688034964f200044039f580070068508001e080250705040c808a0800af103bf88806208004a9a6015c80229a116000b40240d80228080c8d50006d880360803d33041e14810a3796b800280804337005ce880741aa95001a80800a311c5120805004e10000d0080025f00d5608008abd150003008016db1a3ff08028080039700c2a0801e080dfb500633c8072099d8002227f7acc00681193e400124acc9800182e430800040819b670005d0802c0801835001408803408007b5006a5080a4cf4fd8009a08006110128c480ce08002f90f80f8810608000bf08271c809608ca00008a080033b007b24819a01f7c8000c0807a57004f6081a40800125012bd88108,
  0x800cbb02c484800c1201d40006080236b00a278808c08255070000b08004080618b00d128801404a32000100b7780000e0803a0300295c800a0c0db000b608000e908001f715df05002e04bca8023c0c187000600800f5901bb3080884c2cc004708458a000220b199c0050086622100016c81000241bc000c08018491a42ac80327b5300001008000ef2e596080540b1c180006080027714c33480b40800f0705b80c803208003051b886080541dab68007e08129c70000d4801e131680008e08000d381108c81b608029a10ad7d8802c08035990071e0800a0802669000954803c039f84005c08cb0c001c080150b05c0f480420805003007ce0805c71a3b800a27cb2ec02ec08009e3935904810813e84c016849fadc010e038f700050080b3000720800a63014dec802a080903b001b58802a0800425006d0c802a0800f1703f770800608649c30001548058,
  0x600f90002c02dfe8010c08001370162c080f8042ef0000454f52800260800c5f35cf6c80ac0813b6d00131480140804f09001b34834608005cb006930826a0806c2900201c8012afaf5800720802ec300aca48056080046328742880ae658ebc0012080aba7004768807c0e2a70004408080410003288058312c480032080044f02ca7480fc08453bb000254803a879b28001e08337970001a480b601c5400060081641700010080480804b1300b59080340801391011a488092080103f06b14c81b4072444001408919070000a4800a289bc000380e515000160850e250000fc8038080b54b000364801804ca8400a808002e705943480e8383634001a09476ef00001080720824163000764806c087915100008c8162022c30036008008052e669080520802b99001c5c80360805d67001020801208016bd0fc78c806608032f9000d508006080023900a35c801489167400ee7fb5a0002a,
  0x2f4a8001808915a300004880020804eb3013a248012313f900016080026b0e79b480860804625003878804c02e0e0000208138230003dc802e0817b850000c081143d94e80060080015100ccd8803008004a3021b2880660801ce1038004809002858400320a5e857000008801c081e461000510801a068c24011209da937000018818c080010f015000802a0818f2f0004ec804a08018c101eec880f614fbcc038e0800e9500753080a2080570b001b548032061e08005211c97c008c080264b0143e4801c81d494003005c1fc00320800e17008a7080120d89bc00180819a27000d9480460345f000206035900120103a3000f00800727002bf0802408001fd00db08800c20b1b00034425da8008008005270d2398800a08003a100ce04808c08015b5003bec801c081854d00036c80a235e800006608004d5010efc801270d1900012baf30c005a08006fd004b188084,
  0x8032b3002730804808023510111008030263fa0008461b828005404e0f0000c080222b04f30880300f0fd800de183e7c001e0a3980002a08001af00a194801209b208001208003fb0c71048014084db270002cc800c080914f0002bc8022080686b000420806808003c701a1b0801008055ed0018f0802c0800d2b003d58808e084ceb300003c82f008007b5007834823a0801ca3000ec88094080229111e6808018080009508000e9742e9101080801a7b003540805c080187d058318800a4a7234002c0802e7f073e94804229e898006c2c7c40000a159f84000c085b3f900003c802c2c311400c4080810500099c8102080141b0122d0802a08194e300030c8044d0e76c001008427e100006c801e127d88000e050abc007e08023bf003e20800a080174101b69c809008017e1222e1c8038088544032a08004a903f3f8834c08009ad3d989081c408005ab026098800c08074ab000e90800acfdefc002a,
  0x80157f002e8c804408086ef00026c80ca08002a59a67b8843a080377500644c816c0804bcb00786c800c08004e153cfdc803001f4040006080085f25405880062719ec002a2c45280060557e980002081f1dd000c1c800a39d410010208004c10030cc801e0806917002d30804a08004090096a4806c080051b047a2c80760802f41000cd8800e18a10c00b4080152b04ba548076086709900007880081e2848005e4a96f4004e0800851243f6080bc08302b30007d8804051f648007e02c70c00d479c994007804e64c0360082a2cf00079c807e02979800340800c95003e7080b008085a3000590806a080871700975c8018081dbbd0006e480060801e4d0d308080061c749c0002080033b00953080880803611000f60800204a3e40004212094004e438af8008408000ad6757b0800e080321d001094807e3c4228010808029bf001618802e080078d407304801ec64bf00030,
  0x65b04400480807cd500062480a21eaea800300802573008f58802408025d9000930801a08008f503ff1480300801b91005a94802410e55400ca080011b0b7480804808b2300026083517100080c804004b36c001809d6a40060031d34007208026ef00a8f0816a081fac50006f4802a0b22580052082359700036c80120b3220001ad0bfbc0054025cdc000a022b30002693eb6c00b80801e1311f514802408004ff046974809e0aa09002342a21e80316097802d00000c806c14dd2c00080b0aac004c0251dc00360803ec3007a10800e0915a4003a080013308001bb197761000e0c585b500000480ee080103915bb68806c06a59000122356d4005c08001cf00d7b4803a0800af1c34800809c08001af0105d8800e08002a54ff5a480fc080433700c56c80460800089033e28803e08334ed000664808a08002f908003b3007be900cc080022310d30081620838a9b0000ec8004,
  0x25298006a08002830800551009c8500302b43ac021208f7a59000010800a1de62c00120802065001608800e924454001e08044c90030e080ba0801093377abc80220805219008808803c08015d709b4f0805a08000f11d787c81b2080172305aba8812c1328c00052080023908b164814c70bfec011a085d30100007080101d1ff0002a080041b0737dc809c08016f904f5fc80863f3fc800300801a510030e8802808029e90048a8809008000970dad7880b40804f910064e08030080002508000290bfd010042052674007408054550040ac812605213800223f54240024080d73f0002dc804a08001ebcd001881920803623001a8c8024d09d8c003408017e90a01ac802a0800259391800801877ddb0007e25baec006216fab0000a080259d000b94804e14a96000480376b00038021c2004f808125e7000230800a0802777050064802a105078001e14301c000602d0c0002a,
  0x413460000c068ad800084885b80250080062b0342d880687163c800b80800b7b1db6c8800208055b102056c800c1e3554001e08009ef195e0080b43aacd8001008054eb023fe88024052c5000fe0806fa300738481cc0803029072c84802007b91c0022080597b0184f88006090e91d00003c8032041668003a6d19dc009808086090015048126080018506a6b88190081e7ed00019880240800bc345ef70801e0ed2c4003c081123700012c8054146ae40026080076d0023a88010080393d001908800c080000b7026f0808c081dd5b000118803a067074018667aa180122081ef8b001214800408056ad006bf48002464918002408009f509c7c0801e6d2ff4009ab2bb70002c21f9b80048062728005e080605300071480240dd1e4004a08000f101909080d208035ef01cf64803a9c9dc8012e08072250004dc80903388cc00ac02538c018e,
  0x82746f00027c80f601f6080090080156500cc78803025012800380802fdd0021388018029348005a0801f510baafc802408014cb005b9c819e5d163002401c3370005e1b120c00d205421002880800e59388920801e3ab204005a0800259080027702fc1100180813379000d8080e0ae7c40000a08c331300002480728c206800a808007cf01ff6880aa6fba94006c0806d6100f5cc80160800517004560802037d6e0001e090b349000034800c081b4af00040c801808a334007e08006655453608054080836f001f8882aa08011a501ef3c8014080e7f1006464801e080048125760080c00800a4911cc8080160800d79107274806e080011b00e6d8805e080028303321c8374070e1c008e134da8004a426004000a08060bf009870800e03790c004e080565f0237f880040804be9021630801e0805db90009b480780831fcd00027c80500808189000acc809a08023a7001410804a080293f000b74802e,
  0x9e766c00180803fd306083480325d3c5000520800859002b5c80a2082263f00019881c42cbea0002e08997c038cabbaac0052270768004a0805a290006ec804211c83000043a96c8005a0801ecb001df480060411180002083d3af00014c807808017ff01d5b4804e09b758002208003356afe5480ba08000c11b8fa0805c083680f00005881ba035cf400a87481c400445577c4002adc37f80024030080000a0926dc004a877628002a0810f69000494801056a66c010e080015125a418800203d034028c0800d3d11660481c2081ce970001f880360801229001344803618c990003e05af44001804fc6400f0102e5c00048b7dfc003e080044f480c4080124f60ac00060f961003340800ce307b018804a079db4000a08006bb0e3b80806208021b30033f4809608001196a5a908054072758000a,
  0x26fbe8001c025020000608061e1009dec804a0800455003800800c05dec8009c070850000403a8a800360edb1c008c03bc5c00402941ec0074057a8400480800c411c68bc810ccdfd04000c08002bd00a53c801e08005ad202ec0802608000590f6ddc807e0800ae7005ba8801808008bf3899a880040802ecd0039c0803e080040905932c808846d3f4010e0fa84803066ddc340026080028300874080060819ab7000cc48004080076d7fbbac801a0800287049678805408015292ae4d080280822627000c00800c08005770059b880540800925001bc080200801c4503f7008012399c7c007202363800fa100009d0193a482d60809e950002888072080026b00978c805a080011b09c6c0802608035e7000bcc800c080307d00128c80061ceb50006608960e900008c80480816ba10003dc815a0800647009e408098155d10002a08b2ec003008005cb07871c8040080340101f8cc803c,
  0x80139d04e9d08012081110b0005e480a608000e308007c9012541004205f94c000c027a2c007a030590002e084fa2d0000b480020ddcf000a0080051b0128708080080006b0244f08106093f0c001208000d3080018d031ce10026080e4f500011c80549b45cc012a081076300016880b4080002905703085ac081825f0007388002081d093000cec801e08000ad01c0b8807c080e287000ae080182503b0003e08169f100023c80960fddf8000a08009fd09e5a48068090d78500002c804208059f5008ae0801c08000e908001df0a2439001a08011c30030dc800617ae78004e0379e4008e08002e70135f0803208000d302b52c800608005d501d24080040809517001668800e0800685007a5c80280800f4717a594800608825a70000c0803808008bdb2381081660261fc013a313d3004120a4cdc000608010fd0122a080e00800b8901cbe0807c0252180032080017520a35c80040800101019734800c080224f001704803608012af0100f880b0,
  0x1cc1a8016e035d6404200805cdd000eec83de759400001c08005650059e88036094c17100000c801210000c7048378800808025b10089c8802e1ca1540006040ec000320800f5306e5dc801808db8c0088080259f008f3480540803ca7000dec80060839899000078803008011a136bdd8802a08001613af23c806c080222b00078c80688982ec0016081883b001ce080120803a150183cc8006304650002a080009514b20c80123bab8800020807019005adc801c081f2dd0007148050082ab5f00011c8090638144000c0800ae50017bc8018080134f06d94c809a081b7750008408026762f14001807af9c00fa080003b833eb0809e0804f490012948628154bb4001e0804577000dc8801e0800e8f1be46c800c261ccc006c196c2c0024081ed210007d480920800443005050807808001cf00aa00800c0347f8000c029350005a08189f5000724809a080353b000678802a080049d2060ac8032,
  0x8001bb080024b01300d00880aa0640084d1b59c00c608010c1003e58800e42c22c056a087f40f000118816c0fb190009208013070067fc803c080269f0c26b4801608001c10aafb880980802bf90292d8801004567800081370d80072080306702c0b4804c3bb284003c0801693003894800e02b288004c0803ee700072080360800ab5010f5c8020d8ec2c001008f1c8d00003c808ac8fac0006e03b56c001e29235800a632289c00260800b570044f0801610b2ac064412211c013029414400320808639000248800c080013900c100807e08015cd0fb6bc801c0973a4002008168bb000104801c080044f40c2e480d80801ddb1838ac801208000f15806808048080102b00dd70802605c324004c0806b05002f648066083431f0003c0801408018c7063f38801c0800e3b01f620804a13a5dc000a022ed800020802fb300083c803611a0e800400804a410023888038,
  0x5e0e98001c080037300b100805003af600036135ddc003c095c5db00002c801608003fb080044300b7910006080398300210c801e080029502d8e880260542440016080274d053d90804808000e5080015d0132010048026a30015c08083b1007bd8803206a45c0024033904009002f824006a0b77f800320802beb0027d482b608003c7007d58800c0801fe100225080600fcb70000202f3440070085651f0000e480386be43c000c0825f33000f4c803a0b17b0006e591d84017208147070000f081ac08096a700036883160800ae524fa7480240938a5b00002480500b5dcc0042b372200064019fc8001e080018502871c8050180074000a13bd98001e08d3240054080194500116480500ac73c004c080b9dd004524804a0800251041068802e080b5ed00729c801208077410005e8801a01c97c004e5ea908000608004272d0ee4804c0206dc0014,
  0x216da8005234806c00201023dc009c0802add008e94800c3576dc005a08de35b0000408012081b7cd000d3480666e2a9000d014dcf002ee36c6e40018086ba4700018c8008094398900003480160911ac100001880cc7af9700024263b38003801de4800660ed2e4048a30f34800ba080006d036a74803008075bb0011348006331e78002c08044bf00038080540b1e98002a2bab1c00060803be1000b18804e328544003c87ec840048080984100521c801c08010af0fe4cc803e092ea0006408018350124088036455904001a84c7b80018080222b0323d8809001c7980160080002b08001af18ffd9013808a72cf0000188032038b3c003a08047a5008520801408005db00a4d880465b4a3c003e07d4d000c61dd81400ca08044a100639084ac080680301c298802e0800049080006b1af575001208004bd1175e8801457d090006c,
  0xa29f1000040805d550023e880d201f4ac006e080119b3df868801c3800003817f9080020c0591700000480100264b40072080028d024918803c0800dff08ce5080780ac3e0011008077cf000a40844a08136f10006d480be08000b501f650803209c48400480818841001e3480b22388a80060028f98000c080045d02b200800808746f90001108046080142102bb5480360870153000048800810c5e8001e0802cdb00132480700800b150dddfc833c0800c6d00828c800e045e380036080038b268214800a02ede80018080010d080011504dec90074036ee00070080146f017ac080c80800e6b01045083a00488d0005c01a108002201e6e4000808000bf015cec802e08017a501a178802a01c8cc0066023388005001c148006c080077300c1708004080035502ba588008033c880058667308002c08001679bc830808a08c742300001c800608009f700b0b0804c0801727001a288038,
  0x6c7b8009c0c7120010808003b3011110804c0824ea10003788018ba0b2804d42fbe60008c2a03f800060e60ec001808035dd00263c80240803f3d000404804e24cc08009c0800dcd0046d080c41c71d800a408075070080e0802e080151103e07c804a0803991063e50800a0800e1700345c8098082594900008c80220803e6302098880440922335000020803406faf80042080006d05cf1c80120800175380070802a0805fe30060cc805a080199901b648806e080380b06d31c807c31bdec0032021c700012080682d00047c802e0801b550a485081e20c817c01a4090434000a080031d0766b0803cc5bae8003c930a80003c79de98000e08002e705b66481f8675db40414080876b0006648012080033b0800377009831003659519c007c17555400140ce59c000a14f970000e0800af124b05c80ac08001511128fc8024040d1c004e9079080014,
  0x2888400180804c1b000324804208007cd0f5cd0806e0b1b8400725b343000126de0c4000a043e4801100fc598000a8da95c001801eeac0158d1ebbc00301156ac000a2ec110000e080316700ac0480061eda98007808008dd0066588004080002b08002950646b100960802c2f009d5c80242202cc000e0883f7b0000e080640df218001e080ca4b00018c8342d272a80078080006508001b72c6e99032421cba002be0c264c00300e1e0400265cece8003623365c001208014210172e8801008009350028f88020080018d010748807231f57c0036477dd8002409a6fb300001080540800edb005818800a075a74001803a5e400060800fbb011d48802c08000c701ace080d809624330000108006078a9c000a842a90000608000ad159474800cc32a24000808c7d2900001480120800e8f0f9b08801e1ca5640072,
  0x8005a700765880060450c40016080092b02568080122941a400a4080165510e964807203eef000a20800821028514801e5368d000904e02b00024627c5800040800713005940804408012290a81b880460807e470016ec808a04e5e8002c0800ceb001fc0808a0838b73000764801c0800065080010d05b98d003008097250018e4804a088d04d000080828808000df3e2c9080ea524bfc029208024df0014e8800629226c000e0806641004a9080ba08030d100066480e87570ec003014d5f400380800d790cbf748010363bac00de07a460007a2226d4007c080085f0040bc803c483984002a080332b023e38800e0a7104001c46740c00f2becf900042313abc001c080073700680480840801d3909441c804e590a3000020803a2b000d3480340800a39076b6c80c64fa268003e080031d0047b4801c028bcc006e0822d51000b68800cbb86d00616,
  0x8415c00980ab1b40168ac8afc003408aaec000e0800359004ac0802208007db06b43c803c080c9bf001fec8026565dd80054080085db934b08058bdd3e00078080045d0057f0807a08007d300551c804066a0ec003808010fd01a54c8316080024b0452a080a408080ff000748800c080009d01d600804608011694e3a2c80620804879006cd080180801b47010d80804c0800de7002a18807808fd7801380800cb500250882e4c80140001c0801d99003498803242fe2c001819354c008a0d6ba000787b0890001e080006d0a139c802208024a1008e50803c252bb8000841c128001c6af770000c08003adaa4cd88042080244300284480562db8a8008ab42a5c00a00a2144001e1f8be8002a080035f26391c80120804dc900b0a08104080375d000b48806a42aa4c00c816e4fc008808000d3d2432c84aa087d21300003080de0801279001be4800e,
  0x80009d080011508cb61003c0cd83800060c3f14001e096be0002212849c002c081b82f00103c8034081908b000294804a3c8a2800241db3c0005a0800edb05959c8040080002511370c804a09d778002a08001bb02abfc823e080d9f70002b8806c081dc1b00015080fc08003a9021ac8826c0801aff003400804059e380004884189000440801837007d9880485f2288000c4ec5c0001008017f5178da080149d78480006080041b0368cc80729cd7c800340f32a0008008008f504766080660800abd0044fc8036080cae50002d88060080138b2361f8802a049204024408000c5038f1c80620803a5b06d85880160810d2100048c815e08037030009e0800c067f7800220803f7900c4ec80ea080509f000b70800c08005e7426018804a08002ab2da12480420801525235fc081d208000b30635c4801806a674007e0804787008610803208142b50002e4804008005950800647002a85000617a480001e,
  0x430c800360e4bdc004831aea4004a057ef8007205a8ec0016080017f04bd08826c5a4930003c080028d0ea418804e4907cc001e0836965000160803a03294c003e08000e30800151012d31004e080e61d0013c483780807bf100088c81420806caf003de0802aa4a5340014c473ec00160800283033fd8805a538d0400600800883013fec8054080099b22fe2480420803277097e78804a53776400100800e5d0020948066a3c1280012255594000240de10009408006fb60d038802a144294007a0801073004f40803631f2ec000c113fb40016080a913000330805c080059389e7d880105d5ef8006e6717a400367a5db000940800abd040e7880a203fc2403e4080006708000e55a95c5033c04acdc011a08000ef51f090801210e87c0002122258009408001250587408042aaab4c00080800095080033502d905005a14d578000c,
  0x5cf9d000145aa9a8001008011390015d880560800065080015b075bfd007232a5a80238375a08010a08010870055548144080060d1c7ef48012086e669000028800408009fd00198080540800b29208c98806e08ae83900007480c422e2ac0038080010f0911cc801c1f650c005a080038b007728805c0800727cf68e081843bf118018c5c40c0001a2cce64003a08035bd00a2d880362e6f2c001a0e56d800180827e230008a88010080006b17551880360640a4002408001913a4b1480180347ac0062080071f29b3008012088fc5d00011c8028067884007402974c004201ebe0005e75bff4003208004b100760080b418426801c2080092571e16c8256b69a480344080bb610043a0816c137868002416f8c000206dc180000a080189b001cd480121170480006035d3c0038080357b00062c80406fa1f40042295f680030,
  0xcf7a8001e340cfc005e0c2f7000601ff4d000541a599800662f9e140002080116f0043b88016080013908001d30d614d00146c646c00ee0800b650193f88120080131900d54880500836f80004080004f08e680801a08006d311bc6480b427b8fc000408007ed0eccdc80360801ec1007470814004dff000040800167b897e8802a0777fc004208007c3006db0809e080aa170037ac803c080a3790004648132583ad801fc080083f0525008314080006708000e99231c901d4082c5090000d08052080032b005a3c80c23dfc280004058b000002081d4910009c48016080010d014c7080ec7054280024091fd6500001080220801e9513260c803c090df1d000054800e4b54c8001c3f1ce000303504c000361ab2e400140804efb001e34802e175530000201e71c00520800925047e68801208674dd00012c800c08065e3011244807808002090162cc807e0801a350109808078,
  0xbfbe6c000604c87800b403162000b408003c74bb71880b4678ed0001408071510003888016080060d013254802608068c5004d9080840800c9105c878802a11cc0c03c0080ce4700028c80c00809ab700c914806a080079d9777008014100002b080008909de690064082171f0002d080140800bcf007eb880c6080a9eb005bb480161c4850000cb08ed8002a5e83e4001e08048f70016388054080d973002d608032080322904942c802a03491800582d0d680006080042517eca480a403930400223f01200008080bd35002b70807c0f9288005408003470800445004f5102b405d868010208091c9006afc8016af6c98001203ed0c00383ca6c4005e4313e8009009d8a8034a0801ca30016f4810c0800fa7004044812e080aea700092080580c2130001a0824797000134801e080b2bd000200801e081352b0007ac800a17cb5000021e9efc003c12fa0c0036,
  0x800841278310806002d1500072555fcc001808106550058ec80065aec70005a9bc4fc003c0895a4100002480020801e95001cc08034080011908003a1015499001e0802be7005c4c80a25bb498001e0b96dc000608013272c83508030702b7000244b1908001808009850f75d8801a080195107cf348010080028703f0fc806e088fb8001601e9fc002408001a51c4574802c087163f0001c4801682e4b000720800b2354a974800e08001bb02375080c42483e800060fd0ec018008038470021b480060f549001b606470400d8080f88d002f4c80560227780036606c5c035811a0b4009c08000590800617039e7d000e080bbf70038d88042083aa45000104800c0815dbd0005d4806654d190000603c49c0052081039f000360817c29eb58002e0803e1d00348c8032208e5802f20801391338214801201fc20003234bee400121c2d280022,
  0x2f1f0001208002c502745c802ca3b32c00101d991c003e081db8002404cab000460802c9f00e4cc80020824197000820805208014e31ca04c8026080cfb5006b30803a080789700575481dc0367ac0286044ef803a40481300006081cafb00083c801e0f64a8000c0805455000b9080400800469689fd08054080023303361880d2094559700000c803808155290002248022080095902ac30800c082068f0008e8800808000b508001cf0445d9000a0b334c000604540800b003e7880090084e1e50002c880064dc18c0004080246707224c803c01a6c4003c0800301447b64806208003df031a808076085235700003c80300800a6f009b7c800c7fab5c00a80808215004ddc802c086d93d00002c8624050c3c02222abae80016080048b00e97c803e0805b250013c0803c0809215001ad880180d8f280010c446e800060800f43005eec800208034970158c880462b70c40006,
  0x49980011a752e44038408018d1079164821c24756c00083f8734004007785c006e081b1c9000ce0800a081ad7700081c806e0802485013450802408028ed035db8802a080cc5900061c800c0807d63004b34805e171b4000a462f6a8003a080771d00e9ac8032c9b4e0004e2c9c6c00900bf8c9f000004802408c32f900004c8006080049d0119f08078467a200046080025f525c6c8044050c5c005208a588005602df64004008059b100053480cc080718300104480d85b4f04002c0814fad00013c800c0965140016080c829000138803ea85f9c00880294b400143e489c002a08001cf02d590807e081fa2d0002d4805a0804207033da080d2080702700574c824a0800dab01e5e8814006d6a8018c061fd0007c08000b308001cf019c99004a08016db0039f48066086b280016080223900b3948014082918b00007c800a0801d410109b08138180000d37332080a8,
  0x10000132c6f8c801c0800223615f5480680aa56c0046080099b002b68801401d080000621bb34008e08003b30090d8802a08036370026c48138082515f00027c803c08009a9001a9480a8081aa2f0019ec803e2431300028080003b08000e38c970100140cf988004208030c70a38f4801c0817f0900009c800c080138b003bc480303d524c00ce0814c39001678802eacc16405120801e1700239881f82dfdb800be01f26c000c087493900006c8006080049d004c68800805432800480800b1100b018802801fba80054414de00038180650000c0800b0331c678801278e0ec007008001390144848030037a6400ae7a4fd8000e50c05c004c530cf4001e08fda800260803923001c9c800a08044ab033708800c1e2f1000620802fcf000c6480b2081e053000078804ad954e400725fb6f000fc5db8a800a20806f4d006de4802e021ca800fc,
  0x801b310010248024080068511af448064651bac0008202094003405b464003c0c6a5c0030056a6c005a0db4e00068119710006406a63800320821d910008548016080020909946880ce08004272e3c5480127c9dd800dc080002509af8087be0801505003d04801e01cf4800400803ae501c968802c0849a870001f0800414d3a8001a0849f8d00019c802808020270bc58c801e0802e0704dd48803209542c00100df83c0042b733600008bd5810000a0d244400020877b490000288018071348003092a9680006058d5c006a0800aab07e828806c08000250db45080c608004cf09d1ac80268eec08001608001a330cb7c800e080187f0058f08036111e74006a08003b918c3f08044371c6803300801a0305daa8844408005db0038e08034bd9d98000808244e70006b8800a0c80dc005a0847cb30001e0800c08005150082088026,
  0x80122900172880840d1b50001808002bd011fa0801eb74254003808000e30800191221add00040800e6b362c6480060800c6d024ae080a201b7d401340819ac05680806dcd01536c80120d3440001a08029f3000a94800a0800b6f98c688800631308c00422332c80008085559500005880184fcfd800282400a8007e080059f00471c80f60804d590007b08086af65ec003415840c0020d5923c007e0803cbf0059c0804c08000f1026ce8802c080963b00b830806008013872b9f70807608000170d4dcc807e0813711000c18801e23aa44000c0d3b6c003e05ed48002a08049e700a8f4806c1da4940006097e04b000020808e08005bf013ca4810801e6fc00786f350400081a677c00dca82bd40038080393d003364805e080666100ee5081642080a800e8035d1802fc08021dd0c320082a40803cd10018d8800c11bda000440808f1d0021e88072,
  0x80006d08001bb08fcc9007203a93c0004032ff400060800557061b90800e744af4006a88ff200042080017b7b5fac80b40ca74c000c1c739400500f9ebc001607cef00042081387d00297c8084080566b00237c80c808bfadf00003485c40815d57000d1c812c08019310bef848016080028d0404e880021e833c001c539d3c000e0800c3100379080a001b930000608004090095c48036080c115005da8803c039ea0001a0436840004083a3570002ac800e819c58000408001b1080022d066181004208003f50824ac802a0834853000438801e0806f1f002e2c80500cfc74000a0854f8b000258801208cde4009c02de1c0008080156503a924801608009ad05eb60805008058df00038080040809af70002b880360801b470b439c8060080016711760c801808011c304e6b4800802bb4c000a08137b9000348806802b91800940800a39035d00803c0800a6300bbc88060080a7230013f88078,
  0x8005171e20d080540800dcd02b578805608059f500cea481841f9fd40006080269b107b9880a80805e1b01a14880b00800e1d000ff8803408018c700681081b8280b40003a027f54008c1dbd2c0060c4ce7400a608000975a52f880500802ea3000a7880f419d3a00230aab4c0008a3c598c000a08090df009fa88024080745d001230801808000a35f1060801e08001af02fbec812208012b91a61e081202f71a0008a08000e308000e9236f5d00400963cc003c0800c316a9ca48008135d1c00220820363000180803c085909b000108811608018a71675ac801008000437ff2848036080003d0470d0801e12b88c00440e7784002202e4b800ea05375400740800c5b02f0b4811403ce2400cab5a9100012080028717ddec8008080ed1f001624809a13aef80020beed480292080028d5895b480f808002d702c3e481801ae1bc01b61ac3980024080014b0105a0800c,
  0x803bb9004eb88024081546f00028080d207286c0046022830005a0800137080033b045895000808004fd0082f4800408025b10d8a8c802a0800e0901cd10807203e61c00de0800593002a3080320800e5d0466f4805201d508001a080f8cb00104c8064087a2c00020867c930001b880780869e3b000028805408029750060d08022084d9bf00009c800208011f5005078801817b018003a02aa5c002401a814000c0829eed0000b4804e082ec15000228806ed8b09c007e8b883001840891fa900004881980372a8000e080049d11aa5480044eaf74000c08012710016bc80a808005bf002a2480c006c1ec019438e41402ce080bce1000738805008095e900e248806a0865141000024807808088f30002348014080490d000314805a08039010004e8804234aa2c004208008530d7d20800c0800871001e6880600801f0d0007d880163c549c0008081480f000914805a701cd8001608000e9017124801e,
  0x800191127a588026871054000c0811c77000194800a080017f0be1108092d132dc000c0802f83001f04805421438400101a322c00320739880058080d4630007c880b60d979c0102080229d000d28804c0868575000090805408288c10001088050080b6b100491886300872b83000038801c07deb0002608085db008b7c802e08739bd0000a880140806df7002b6080d0815dc00006080944b0010ec80200800049100b94805a0800623004240801c01fcf80006095b39300002480240801a6903ff0c809e06b7f8001645971400a2081e359000678804808005ab0cb268801214ab94008a080018598ea4080780800a6f0ef790800e084b5590000a4800606ebb800640a5960000c11ce08003c0800bb927f630803c01c60800480802eeb009978809e080028d00b3cc80960800223026ea0805802f670011608002bd185dc48546080410900b8a8804003f3480030080035b04f8a88068,
  0x8003a148405c80200800c950040c4804e025280005e0800f0b24feac81be08118fd001318847408019ab0048e0801e088bdc0016080236b00f618804a08f83c005e081357d00073880e6080118d03bb34805e080035f01422080b660337400120802e390174108030080108708d9508094516018002a08006850093e4804e7b80280002080205f001ff480b8131a2400360818b6500091880380fe6380010080023308004cf00f529009838aa480034cb6e50001e0cf5040006193ea800080322280034080038b4e3090805059cd1000580806b27000300803c0800445080078d004639009608016b5010f8c808411466c000c031a6400bc7e160c00280b331c00c60806209000468807e0ad754051008078e50025bc802a0807c1b0035288002080044513ce34800a080050b00606080680e58b00028882cc0006008000b5080012508bc810026080422f00e65480060b170b70000088040,
  0x24ff4001832e51c00580800185020fc480080900c73000014816c2de5bc00300cb10c00d20f1818006208a55c0040080097706aefc81aa080063d038d6082300d13800198156a70005e9ffb940014052cac008208023c90016c8804e03924c006e080064700947080beb16084003e0800fb3008cf8800a080095f040b6c804408077ef00850c802a034ac800c0080ca75003a18818c0806a69000370803a01e27c001e080150b0039c080060809043002a9c8078082ac1900005480060805bf100aa28808a26a18c003e08d296d00002881440802ce109fe6081da080413b003224817425ec3400a208001af155140806aa916c4003c035bd4003c1196dc00361b1770000c57d338000866f36800520802ccb00df44807208000c11025a0800208001a50800301017e950016082de170003f0807e08000bf13137c804278c2d00006080013300e5ec80e4,
  0x80021d0195c0801e0803f9101cbcc802408076b70008f480065a38700006080051b014424803008009c7006354807456cbdc01c008003b9b6d41480d40803dbb02b4ec81a408006d300642480540aa98c00485b8d94009a043b000042080230b080e44802a0800647002fe8803008000ef0dc578800c32f8b0001a080247d00169c80a208b4d3f00002880120819db3000bec808e08003590155b8803c0816fc9000780817008e391700002081b47fb9d800560801e2b07f2ec8082109848000c0800c5f007650803c080cf3b008d78809811bbe8012c0808eab0004708216051434010e0800409036b1880280b40480066424104005004f664006407c1dc000e08019fd0058b8800a544eb4001a0804847004c408040080158f011040806c068b68001e080033b1ec1ec801a190688002851ba4800020cd1cc003a3fd110003c044268006e080134905cc2c800c,
  0x8001f30775ec80f0083e0290004ec81b203cda8000a08017f5000c0c81bc0800c911485b481b806835c000618f3e0003036bd40007801e89000283e8980008c083b9bd000458809c0802b3d002a108064053118007a242ffc000c0a8914006410d364001e0800595005b98800608a498d000084800e03d5d0001c065dd8001e080080f0322bc80c80830af9000064801602880000aa02c3ec00460801df90038a080f24aad9c022e0bc12002fa080150b0eb7fc801899bbcc00520ef5380090215838000658de14003c082218f0001a4800c0ed20400660801ad500477080540801a8701567880020f75440270080247904765480540809fc700088c802e080008b021000803c08041f3001f3880140819c5b0002208006a92824003412b454000c0804465003f248006081d567000258801808007bb8bbb88801a070abc0052,
  0x7e25500038080004304e20080a8080024101fdf081da0538ac007e080028317bc00802e080092b01422c80720800277008c40805c01eb1801420801ecb0215dc82f4082fc5d0000548068080127103a61c801c0802e570029f4800c41253c000c04197c00ce0804789000fc8800c06305000a80800f250091a0801604164c021c07932c00bc081e87d000104800a71b0b000c20813a030000bc8036049d80006408054e9001008803e080013d080014b0351ed002a5cc9c8007e080b22d000a34805a08017e90039c8802e08003f5008244809c0803e6500102c808608003ad08150882340840fa9000070803c0804291002c4880600802cb7004078802e080467b037dac80540860dc003608e465900001880420f10740014086b0cf00002c803016c0f400a808001af00c27480b40800be901c4e4801806583c002808004bd00dca480420800db7060cc0800c1e67680102583c5c00daca07300142,
  0x57de8009a0805ced0064bc800c080039700549c8012031908004208053e90029c4801495e51400960858319000070805834a1600026080079d13af74800c1aa79c00240bf87eb0000048054083328d00016480780802eb10005cc802e0801d2304a40080e00802a83001b408028080351d04bab08012080aa4d0003fc804e08005bf00e8508002080134f004f24801e073af0000c40cbc8001206136400783dacd400341829f4001208089810044e8802a62f394001a08156070002b080700800083080020b020df1002a08002a520c01c80d8097e5404da2014f802b4080535d018530804c10ced80056080040900509c8058181b840002038128003c0cf640001c08028030005b88066080011b08001fd092e5d000608001cd01bb7080120606b4003e2f1610004e04f9f400180746d4006602d4180006ac1b2400cc458d4c0082080010105511080f0,
  0x800119ab3e108032080877100443c803a0730f80024102bd00090080c2210043b0802a293064000e01a02000163e1ad401160803ba50345b8801601dcf4001208004430181388038309818000a080238f004af48008080b70d000c7480640800f950283ec80200cac540078b82dfc00be080051babb5b0810808045c7022c2080ce07146401da08060e9023b7081b0080137b00edd082d40803d3f0097f8800e080103f0b754480f408257230001d4802408008ef0052d4800e01f5a0001e03449c003aa57e90004808005813e2e608092031f3c001008008bf0d78bc80141c57240024080676f000f1480160800d21001b008012080055701e474805a08029a1003f4880964acb44000e0802669013120807e091654001c5a0cfc000c080089b02a33c80180816b170005f480d82d4e840194176a64002e080016129cf708026a4b3e4005e0802a6b0008b88548,
  0x80149902ef2080620de424001010d25c00200809d27006a0480480e062c000c01e88c00104edeb400785842ec000c03b52c0006080118d0029a08096113f4c00060800e7d055e488042080351705742c801e0800b890063d8820a08005d11d391c84ca08015170016c0812608001df04285480d80f8cbc002808041bd004a04801a091cdd700004080780a5770b00001080040ac2480054080026508002e7006ba1006617c964003853f0fc0076073308003801d1e8005808000b50577c8802a080980b001164800608001df05d228803c08005290a0500802c77d9c8003008045bb04494880162c85540032472888004c080569b004560809eae3afc024a0c4f5001b206c544000601d320000403d878005c080ae9d003b6081c208006cd002cec826471dab40070073194006c395e5c00060807489000510800c01ee880054,
  0x800c613d475c801808020690036a4807820756c00fccff91c009c2261a4032208033cb00be6883c60a8a1f500000c808c080b5ed00be9c802e46c3080030080238302de288014080d4e10008e0800608001153f7dbc808e9b1108005a080007108002f5033b95001808006bb00d44c805026a35c00cc0e48fc00062a14b0004c092fb8001808023c508b0f880b004deb800280808bff000438800e064754005a033788001208023330104a4800c5f22040046080341b00114080560818fad0002bc8048080229d000994800c080495500036480640a467ff00000c8150082b1d500021c821e0810753000ad884e00433280004102d8000140424d800ae0a468400040800fb30191ac801208004b1072e7080080804f8700634080840e0fd8000a080959f00021c800c60afbc00267349c0006c7d4e08000a1d96dc000c081650500210c80a40800dff437c8c800a,
  0x90e868005a0801835003e1c80180820275000084805a083ddf900006080a82c60d0005633f2cc01ce4c7908003c080197912c370804e080214f006584802208007b52871f080307c9a70005408064850010c8802404ede00054080a993006bb880060801b650726b4802c03bb4c00102785bc005a0800f6701c5c08008084c68b0003108022cd6974023a0801e2f00f498824e1e457c000a0800ec300217880480731e800620800bb701d5e4808202433000140800955006458805a080118d0dc3c480340224f4009c0800e09167c04802608030bf000868800cdd6990000a79836c003eb3d280007607551c021050ee24007e080023918dcf8804203357c00124aceb000200802b330165d08018069b6000540800a5701e878809c08205ed000080805ec3edcc009c080016f8a62ac80060801b55018d8080083e09b0000c11c308004e,
  0x809041002544804a1fd120006c0801c55034498823a033a3400120e08d0005a119aa405a008014b10c32e48070080025708814c8012080dd150009d8801e082c00900012c80c008018130084b480060f27300042080025f08005b300b76d009e08dfeb5000010800608a992700007480100c201c001e08006110183d88014080103f323d20802208087a1001dac800608005c904db50807e080077904ce3c803608003ad095c28804a08016af04930c80b4080d16900077c800a08010a50340c88048991128006208046010047b480465efbd8002c080085d6ade60806084fbe00498080266501e71080f6071624017440934c000a080dcf900049880266985ac00040800c910f65c4800e365ca8001e03ccec0016020490005a080564d00ab54800e0819f4f000f2080b29a1b14003c1453ec001a08000ef017c3080100803bf5010b908042083054b000564803008047ed016434800c0807a0f000744801e,
  0x1a2170007407c438004c031fb0000c47e818005c0801b65006380809c08004d5054d5880d2563524032e034d58016ec8f2bc00966e064000440802b8d000bf8801e08009ad04885c805e080328d00da40818c08018d1159e288036080058f00768c80026ddea8005a080a3c7000c048040080048b0c2ae4803e31c838005409fd60006008049ab0006e080182d0890001808030d705eac0807e08532b5000044805a080041b0067d0808808002f9007800802008002a1015140801c08056e7001428800811bb68006a0804c79001df48182080184914b9a0801608018b903a65c80080b95b4005a0aa69002c416c11803d0080044300397880c608005094ea04480060800679419a9080140a071800462023d4012280aba8000a842d840038111ab4001c0eea04003c081c051000114802a395e500008081027d003fe0802a08003cb006724804c,
  0x28510012c0b08e7b000008802e10dfc4000e2dfe000046020964003608002e3027d68801402696000540800f431cf198804e0800b890029a4801c0802947000d14803c08001190242dc800c0a97f40084080fc400b00800f4f0d88e481383bf9d400e801a24400120468480008080684501c528805408ebeaf00001080060825f3d0000ac800a08ee1ad00003080480ff1e0001208048a1001cec800e1031e000960c8a44004201ae30006a0800527003aec8518083022700023c81080958b9300002c8016080004f08000f106639100120802c57000504800c08994630000fc801849806c003c08436db0000548006344280001401f7d8001008005d1007ff880680608f8006c0933fed000010807e08075b900a45480ac40b6cc003c0802047006edc803208000a30ab0e080280e2770006611276400240898bf9000054800e0801ad513e3a0807e080119b0c7b2c800a,
  0x80089f017f20805e032d5400080800cfb0e311c805a08001f705eb20803c02b8e800340806e770138c0804ea7657400300800013080006d1c3fa501580800047069a9c8036082159900017880720802f7d03462481b61bc628050a8951fc0046080ce150005288020080cd97002948806a080511100408c802c2d8d6400289ace54000c080033b064efc805419f4ac00a20800ed500967880900800c2f15631880060828e110008ac8008ae1e94002e5de8e00008100003da618d080060a07ec008e0806c5b001518803c0800ffb008250801803ff0000142122d800b8104bc80050080ef4500072880d608005810119dc80c8080043f00d16c800a2b7958002a24c63c0014bf66a4002804673400c65b38600264080010f015618826c0800329018f80800a032bbc001209282e1000018806e08021fb05633c80420801ea100899880520800277956244808410152c00b6,
  0x8011d728d0c081380808ab5004030829208001a5011e2c82f092778400780800e750152e48028080a91b001e0c8024024c9c00240804e6700159c8006080001f091050801208010e7000fe480600835465000054809c08340e700065480120800fa3001830801408003f511b928800413ff800002080544100ab4c80760800eb70041d08024080151f001cf8803e09752c003008179ed00194c800a0802c090a5fa8801a0800277080062f0069d5000a0804207004e90801820d72000c0081a0cf0001e0802a7981d4005608013f9004360804801b8f000f0080064d00e510808a1354c4003c0801609003ed4806a42273001e8080320900194080ac01e1980644080136902f0e08006080357d05fffc803a54e2e0003870da1000220800e35008cac801e08008596794d080804b45b000aeab0ed40006b828380012080018d023a948046cdff38000c01be40000c02d738002a087f4330000e4801a,
  0x34352c001008085c003c08019ab0dfcec80422ed5b0006c104e0800140801d890652d0802e087c79300015c803208fdb0000a0943215000024803c02933400a46a924c004608005db0cf6f0802c0aab44d000008801c0835e0000c08006a1034f68805628f4b4001008005993ea90c80360800067025e3080de68991c0012abd9b00018a2a38000740816ac30006c880220801ef7001a1c86aa080c64f0035008006737164001029f4b40008082b717000c2c80be0580f8002a080336b0004ec8012080074f007c50802a22da6c012e096a7b3000020801c0a1bf8001e081aa370001a480200800b2908fd148028549ef400420801b3b05923880060806d3100168c801a7b8c98002a02fb64005203e2e0003c262e48001a08007cf118514802a08007550023608012085bbf70002e4801c08008a50046a4818001a634001403715c004e,
  0x80082100200c80fa2890f806c0038da8003215082c001c0a5a14000c0801e890018cc805c080062300ed8c804e080c4cf0006d08016028734001201b1e0000805d9d000184237600060023e60003008008c3015e80801860dc30002e06786c0006082492b000a08803808044ab00d1d8801e0806d7f000514803c0ba70c01cc0a3f5c002601f8a0001801cc1000240845ed5000038800c34d2300016080a379002ebc803c080017b065de480480a0b0c300000c806e03c1c0072cbc4788001c0800097080033b0181b100203f3e50000c0809c650002688012080017f08001c105bedd00300bf17c00044c3404001208000a301abf88008456ec80028041bc80006080a88f0001bc80d208178f1000108803c0800c9d1b25e0804a58c12400040814a1d0008dc801e08004630342a88008080906d003548803c87eec00046086d95b0001a48044,
  0x818f6d00039080180796200012080024108003c701287d00f82d513400181eeb7c0010080163d000c2480ae08030bf020be080241c1e6802840544d0008e080475d006cb4815c0801fb5000d7480562ce99000241fd888004620895c009008000e90ad8ec806e080011b0dd48084de3ef73c001408d1fb700002c800a02d67800140696a0002402dde8000a080006b080016f047bbd0014080683f006fa4800ab76858008673316c0018a1776c0016080023307d0a0805a080f4bd004bb480180801273004014808008169df0016dc8028080257301d46c80060800d130194a080ae080107b003f6c815e0818e83000098802a1ceb6c00ea0801d530459a080427c36940064080a7c9002cdc802608004430772d8801c080002508000950f8251001208014a100552c80b40800425009504805008005c9055ccc801008000bf08000c10372fd003c082190b000bc480080807ded01565c800608295990001108022081095700072c8020,
  0x834f1b000144801808031f70011ac80200802cff0031dc80400804e79002754801808021c70006e48060020c7c00b408005990037ec80420802ba90056108030b8ca1000602507d000ae0803ab700d4ac8060080107304aa0c8092080c2b300211080a008002dd00fdb080600802429024db080840802273082998801ec341f4000c0820fcf001614801a080015d01856080d201cf3400120d23f8009608013273257548010d7e47c00326f4e6800b808074b7000d68801a36f64401bc080a463001b8c837008000b508001c10bc16d00245ce314001e0800301059f288018266988003cbf90400018080b40d00bd908020032e3000a80815fa100038080521837a4001e02a7e000aa080c7d50034f4803c0802543003a04813e0d6688001c2185e0007a0802d8900137c80a81884f4000c080048b42491c801008007cf03eba48032080c7570005c0802e021e4c001e080080f164e3880cc,
  0x5c5d4006e085fe13000038801208042cb0432c48028080546b000c6c80080262f400041b7f44008a0bfec8004408010f3003440801e05e4a4002a0801da701211080540800a7f004e28804607b4d40060027eac003c2219c40014080e6ef0003348078048f94000c0c8ed4f00000480300804ec10387ac803408029d700a704806e0821ce5000710802807bae0005a0213b4001e0808699000db0806024e2b0009808002e305c6c0805a08075f50016e4803c081c41d00062c80820801eef0013b080300bdb700078081842b0024c0802c0b5b36f0000088048087dfed00005882bc084f5b3000060806c1793880212040514025e08005290583a880de07cdbc008a0802acd001f5880cc080015b020240802808005170085b080082b016000220801087009cb480140800b8912e194800408122ab0000fc802a080066509ad58803c0802eb7036420800c080277f0121c880c808093c7000338802e,
  0x80164f014b1480903f476400240a56ed700000c8006081b5d70003d8801a08006790171ec80180b752c0012216040006608014a109e56480d6330738039e0800c6d14b9cc80220800dbd0921d880060cf75c002c24ba74003c08b771300002c807e100f70004202015c002208001af00df08807808f46e70000188090099588001a080c48700827c80220d19a00020043ee0000a034b840030080193300d4c4806008040430004d4800e080101f00d63080820801d71011d24810a080048101ba1880a80cf1d80034080768b00edc08038080090701595080960802c93001a2c804e080018d020a28800402c40007080800139011a9080080a00a0000a9ecfdc009608008e10cb520800808004ff613990801609cc84001e0800c0b038dd88008190478004c729180000e1b9224002a4767b0001c080005302f808802a5f21ac01d00800aa901f66480d0,
  0x7be42000ee09ff0c003008000bf080011b0885cd000c02c424008c08b6aef000034803a172500000e8eacbc00a01542b40086080727700021880a2085cd2b00008c80a00848dc002601c0780066152ffc0076029df000f283e94c00481b8cfc000c64bb14002e0800c5f56dee88012080e90b001b0c80d80803eef00b67c802c0a9bbc0046088cec30000908096080016717634c82f4048dd40026082a99b000130809405d04800500807b770014c8801e43fc9c0016081250300036080aa0a619c02620802e37021a6880200a6dd0f0000088024024f4000360b7344003c08db9c007808e977100001c80f4080094913445481566ded68003c080055d7d712080080803aeb007f70800a080011503501c801a655ca80036080130d001e1c80240800c0b001de480f60803daf00075881de08017c9000ffc80360802329000cc0801e08012530033fc8024,
  0x8038330014f880060d24e400160800419008e8080361e9bac000808013ff00ac5480100801039009354802a2238f00018615ae0002408001b71f6c38800c48b400000202ab9c00400832b5d0008c480320e7fc8001608016330060cc802a08042d3003528808a08316a9000a14803247afe0035435a5f8019c080014b09f6c0819e080352d04edbc801a0800517031130815c100004f05db18809c080edf100052081e40802d1f005658801e0805c33015bf48008080035511524c801c8b251c002408fea8b00005480060648c0001208007d332322c805608951130000d0802e05c09400500802b1300c88c800c085f1c002e0800d4f04ad00802a080026b03744c801213f5a800140802f05000d6080d6080af8b00231c80fc07293c00f061ca0400440dfbf4008a080042d0328c080640800af30223f8802008010a500369880a676ef3c00189035dc00de1f71000410,
  0x80016f0506b0805e0809d5500b514801408004eb0138348010080649f0005f4802a0541c8001456d1f001301656f0006814f4400112083ea400420812407000e2882c0020a68001c080499703dfe0802008028810c15e0803407687800a808004490800883003739033604d0dc000e5f2d2000a214a44c008e08002e30072008032021484002adac878002e08e9f9900003c800250e208000c0801cc90334908022196224000c0800445ac739480620416f0003602a6ec0076082f3e30002588018080026908002810083e9007408000bf08000d30193c1000c1e34180094080015d0f3c00804e0805917000a5c81d609f458002a0bd68c0036bda438027608011a50021ec84020a5c58000a148b24005a080c72d0012c0801e0800b8999618c80480800a310dd13c8066080045d004968806208002ddcb2a84801277efc0002805f55000024a2e74005a,
  0x7496d8007c080015100d500805c0866d7900017883849f764000dc0c8e08003c792f90006808006491933c080880800aed0050d0803618966c000c080041b0041648008080a9870001fc802a0801b3b005a28801c08006a300cbd08006133d0400120800101080010f05e8610008c01b10002a081e58f00133c808208000ef015b2880d29b9b5c01283a060c008809f57a900000c80120800373080067900a47100742e1e580106127974006c080db3b000234801a08f23000c608185e900127481c8080020b02c78c8414055cfc002807cecc00140820e2b0002d4803a080191500636080540800c770019688014b56370003a01c134008a11e248002a082750f000084809e707b7800d00401b8016eccc7ec00240800d030bc82c80620800cf75112708078080b111000a4080241cce580022080028100750c80140800449005c74801e20b6d0001608013eb0cb64c80da,
  0x53d34001e91f7b0001c6e83380014431ef0000c3b3cf80004080031d00ea90805408136c900037880240263a0000e080082908914c80c0086b63500003482ee1bc4d800180806d730006588042080460900fbb480040e1da4002a08006231d779880125a6474000c080013d080020900cc9d001225ae0801800d9b18004804b82800141b5900000a0800445005cf4801a08041f3049e5880280ad868002a0803a870004148012080b14d001ef0801213fc14016a08000e50b60f88516c272b40060575bf400540c370c01b0081402100055c80221362c000363724bc002431bd44000c08002519c9a14803c08256e7000b7c80261b50b0001e14b3cc00040800c110018fc806003de9c0038072c1400280215f40006080045d1deb6080360800ed100b6dc804e07a358003c08000f11531e0801410000df065c788060,
  0x383f04001e77f610001a0800dd500b2f4800608001b1080029301c7510012090bef500001c80040d7a24006e081d479000f6880c4080067f002dc085b4d64d3800040816d290022508002048b44008208011830050588018031cf8000e080143b00505c80b4082a76300019c801e08508d500008880060a3e8c000a03de4801aa080028100b9ac800e020728001812d77800a6375e04000e0805dc70140b08052080013929e29c80900b4f84002a0802a6d000e8880620bec4b500000480a6080121f03c558804299323400180812f910000e48008749c0c003a1ac070000808012cd0430408082080138102d2348068102f9401b69d3000005808071fb000930800c0800a49010ba880120a002c011a0800d3f003de080b4404ef801ca0800ec30c9f1483ae050938000a082914d00047480800806db70005cc805e08c8363000018801e08001e708005930091a5000208385750001888096,
  0x27ec880038036d580126088ed650000bc80120af756b000008805808006b901baf880300805897000fa8803e04dabc019e0448100082080006b057414822208b03800ae095b15f00000c8080d9b5cc002495ef1c002a080976f0047908040080b1f10074108030080227f134910809c0819ee500049880560800fd9001d44801c0803f8b011c34805631d43800460a63f4100000c80c008002697a9e1481e81d58c400040706a4000208001cf7250c080f4080325d0005b880200d0b38000c0841ae500008080306bf620001605ce5c003808030fd022d848190080b9e700057c81be0800b110201b8818003dc5800d84034f8001220b4b4001c5b4064003e74a3200064031c08000608135400d817c61c003c0552540114081a22d0017ac80fc0ac9abf00000c816a0802659019ab08012080014b02c2ac80b489f3d4003a080005308002bd2487910012,
  0x801a7d008fa0806e08019b111d25c818608003df009de883d2080491f006d8480be080042500ae4880305d90a8002602b3e4003c0b5154005408061ff00173c80ac08013370612fc801e08018350d9608803c03dec000120c0c6c00420802ce30018a88038a3100800400802b31006078801804d20800488147e8001a08091d90005b4803a0802d3b02c04080f20341d4010e56554001e00800af102210080820800493006dec804a35ba4800d8080481301a88884328ab3a4002240d3700048080001d0e268080360809355000264800609a8a80084080015b080016701d701001208002dd152e4480120800c1101c8d8800608554c300006c804e37e270000605a8f4006808018e5015cdc801208006fbaf09108012080170f0161a48022060be800080826aeb0005c8800a01d84400186c6c3c001e08001850232988042cfc6b4001e08006a3047ec880026092b4008e,
  0x21e9f4002a08592f100030080aa08006a1002dd482748ce1640036050e980024080107b07f710814c0801f0d00096880a002473800bc080022300b2c080300804c990004a08040084e071000360803c0803775005e98805c12b1b00040080100f0056108014080a72900284880720801bc5010bf482680859479000084802a0e100000141f6918002808bf39900007880aa0ae07400220804e35000f90805a06021c006c080052f029b748134080161b08cadc8384078eec018a08009a3136620800608007e118900c80084c7fe400100843fe500048c800e085a74f0000b880040800199080065b00a98100120e1474002a0802c6907b168801e16b8c4005c413e8400220802e250061b0807a9890a4004e972440002a0b386c00580936cc00500802fed0005fc80220829093000798803c080357100d1a0800202029400b20800d69001458818808007090230388018080358d000568804c,
  0x801837059430804808000296dcd4080144390a8001008001614b4038802a12831c0014080021d029bb4800a08001cf5956688012080065b0f9d44802624def8002e0802beb0038348006080042507ca1080a8080023300b34080a20bc55c000c08000bf543dd487c40800e570dc1cc800a08001391a2f98804401e1c0002203e664000c080055d00633c801a08010a54ccb10800a081abe100099c800ed1e580001008009c72e1ee08078080074f0022b08044084d915000098800602ff2c000a062208003c080169700a770802c083649f000368805408e5c43000010802808000c1033c00801401c2e8004834016800fa080095f473f34801a0802cff051c20801208017a500212c814a08005bf0400b88016086de401b808002ab26acdc8036024ca00010c15fc0000e92ebac002e0800b3f503ef8806225d93c000c10e42400de0808cab000bb080be1c9e9c000608002cf08006490079c9002a,
  0x8036b906f3c8804c0800053080023b26bce100120801ca504f4dc80740800ae50c77fc80300800e95003094802e08009e30047888038085b44d000268802e0329c4000e080038b008e70806440aa48001a0801a0500175c80340805123002664801a11d2980004080be79002cd0801a0820d47001394800c08a46c002217a60004320800bdd008394812808136b100045480ba261e980016082ef8700024c80021b2d98000a020124009008001eb9e001c8024a87af400560813b25000c808012080094d0108ac802e199500003609793db00000c82360800611003388807603252c0008341da4003c1859d4001208006d90232108006080fad9000434809605b3280012082994003a080107356e140805a080006b02970c807808009fd0f6c84815e08003a93be8e0849e47716c00280850bc100006c808ca64f24001e07a380003408032ed02cd48803808100b50001188096080014b060dc48016,
  0x809dc3008468800408062dd000300801a0ca0cc003c03524c001008001370333248020070e4c0096112418002a080025f040774805401f09c0078080015108002ab02848d003408034e1020f94819a081675d0008c082f8080801500c030805c25a5d8001c01c3e004045f8c58000c080015d00d0c0801c2f11f8000e0800f431a08f4802e0800907057270800e0f4a1400de09e2411000008801c0809031001c8080020e9bcc0030080da0b00250c801209ff88000c080135d07c16080340aff08007208097f70060b4802c01a9240010080149f00861c80cc07212c0042263d000024080014b31f0688026080e6e900029c801c08000b5391c8c803e09d43800480807255004958806cc4d7b0000a0205d403bc08b131d0000c484ba08181010004508020080ffc7001f90801808009f557ade0800a0800425013944804a080d4590029a8800a0803419000f0c80183974c4003e,
  0x8023ad027180852205964c03da0800a8109312880180832a6d000058803a0841ed500003c801e0314e80054080040784f000800608000c5299d0c80140801db300157c80286beb6c002c08645a10000d4806c2b1b9c001003072c000e080055d013a50804813028000420802969026624806c0248a4002402fb04000a0349f8003c080a855004770802408013371c78988014080065b01aae08018080003d08f41080a808014210e302080e4081819d0000c8801806e5180036080758901522c800c080090500242c80040807c0700bf4c800601b3f000e093d390004c080011910a29885ca080078d4b4b54804e3569e8005a0fd7dc00785de2ec00260802b130006c8802a0801d23001e14808e08003296e09e881a64ab414000a085bcc90000a8803c080753b00045080540ed8b8000235a73c000c04b11c00340800abd08826c800e0800407005e488034051720002c,
  0x800c91001430802e0cc75c001a0800e350db140801e09c2bc000a9be110001e080052f0df1048060080577d0003fc8020080aa4d000dcc802e080082921463880060cf63c00540d87bc006e08029a100ad3880fc08055fd0004108046059f4c00a40807b1900100c80820832bb7000138808c0803e6300a2a0801008010af22d940800c1c70e800300821fe9000078801808018df018828801208d92400f2080069d06cd7086160802683009564809e0507580004b20560002c0817e570000e88028081f37b000b588056092b040004080d195008814803c08011e7105b3480364bdc20002008053f3022220803a0485ac000c080016700dc44803c08012b904b054806887c3ac0028080918500332480200800409065af480041b804c005008009770018d4800a0800b15003d8080b00833b690000a080180800e572da990801008000e908001d301eff1003683777400060802c7707f8788008122f380064,
  0x80540d001158802c080a0d90001c08054080076118fb98805208ea77500003c807802cb1400a208000174f2e40805a15cabc000602160000b0080694f0002608022089d50b000024800208003471f10a88072db4cf400647610ac006829153c003c089ee7500001c808453ee7c00b41cc9c4000a08000890aeba0813433a3b8023208458ff00012c819a08009fd0a1fe08172087473d00003c80440800cb5498a8480040800c89071d6c8044851f2400300407e4009a0805147006570809608011ef16fb9c802008384a10006ec804208002e700cda080d008002bd0ca140803c04aaa8001e968cac00240800aab008d0c803006daac0002080427d01646080220801a3f001a34803c080004f826c74c07a08001990120708012080095904ef14800464238400382cbb9400a20807f1300023085a0080035500aa5080d20800aed0091648156080440000a080346306e25c804208000fb0243a8802c,
  0x83f4f9000048802421483000862b012c002407f7bc0114337bc400580803f67018384800c0800985016d6480360800d2b03fe4080240540d80120912b28002c29ff20003a0833c1d00021c847c097a3c00a2080215f008a70819e173744001c27222c00800802f4100ab7c800416ee340026085c90b00005880300585e800280804739009588804808fa62b00001880241257600018080260f000630804208878f500008480480800025341214802a0800cb5239958817008005b30043588094080062f029940800c25924800500805441000a2880040a3f80003008265790004e0800c080a231003a6880140800ce3011360804e02f17c000608001c901b48880240800c95001f108010057b7000080811c170005c0818a081293100143481a408486830000cc818c08001c100939c8302073a9800b4080b82d0033a080dc0801da5006ca88002068114000c5086dc003a,
  0x800dcd00b81080780814ea3000500805808003cb01b1b080ba080006102aec48054c5922c0072080285b0007b0802008103e50029b0807c1374a800c2127544006008000c74ed6dc8052083b1590000f0800c022c38002404f4d0006e080059900dd9c80a64294c8026abbbbdc0032092d033000010804c080be21005418802a081ce5900012c8002080009708000c7027b81024aac36ec00327a3af80018080061111d7d8801608002f501785c809001f17c003e21f2500066249344001002891401581b4804007e123b9800420800d8d004a8c80120800b65010570802e299e8c00720808131000ab08002080003508001df0525c5001c080065b03ab0c80309f5c7c002655f228002401e22000963d495400421000025af5eb080580800d3d021d80830808001cd01abf081780800551851880801408034d3001838801608023b10851dc807a0802627078c88803c08000a3080013d25d9c10004,
  0x30308007808008f9213a88803402ab70001e222b1c002a0800089080016f1af701015005ee6000d4203168000a08006d9a07db4806201da20011a049d54042c1f44a40016044ef8004e0800be9001f1480140800745068084809a196410002402545800141a1ac0000a167e8c002a08d88800a80808eff00d96880180939eef00001880440e5010000a08101a50040ec813a08139f1000238805803b3880006080e0d700569480720887dc30000a880020718fc00101cfb24001408184f30001cc80d208051710005c880a2080922f00030480ca08001f306fc6080380800a1f00df7080400cdef0000805e5e000600803055004660804c084a855000228815e26516c00180d508c007008004b10da3f480cc0839f59000114823a08002bd01fa708018080051519770080680696d0006a606444003e08000b50800305024221003008003d1009f808048,
  0x8058ff000ca4802801beac002408002933a67c48060964a7c000808070cf00296c805873aeec003e08002e700c088811e0800ac1049d34802c64d42c003a08001c90c9f90803608000c70a5edc80a4154f9401c602aab000261a1e2c005808340bd000174801a080539500586080220a854c00060ced300056080018d08003b3029645001c081c8c5000e1c80b408060d902598c806008337f100054c8032080f8d7000fe082800800ae70017a0808a4d6c7c001a080337f0516c88064042e1000600dc2f00092a8a9e4008aa2e258007e0802335001c54802e1773c0001e0800f170ac7c4814a48e130001403f548000c03f650001c0801ca50c39d880320801a4d07696c81200840b250000bc8034080008909ae0c804808151db0008c480500b1eec002e08011fb28332080c004c4a0002a084a2d3000444800c08013070120b48008060c8c002408063eb00aa84805a,
  0x8001e7022038801e6f9564001e08005098360d080c20803229016bc4804c08098e300f9248152023110018c0807895006d488100080037100e8f8806c0381000066082b26b0004ec810208110e10003308066080002f0800053052ecd0020080b14d00016c808e081707700040880b00808c8f000988809608001fd394cac80180fbf0c00242777fc00180fc95c007c0800ddb2c72dc807208061090015488140084bf800100800dcd198bb8803e082deff00006480580831a770004bc830e08004b100f73080ae0801bd10c3e148054087766500002c80160800013080007f3593a10012059b44001e0286800018080040f01995080241a81e80054080413b025f20805a0800209080061100be75000c0800dc92249ac809c53b164000c0800757056664801e080031d0098b88032082740d0000f480168b5e88004201bc9c006208003e5364e70800c08004bd005488804808000c5012b7881d4080065500e560829808005db193650803208005f3049aec8030,
  0x8013450ab2a88006080177b0bd84480be08000c704f380801e08046430004ec80020805d05000940809408000fb0281b88050409048003c080d40500190080e408000714a83a8828609dfec00da1668e80256080a76f00065480da5360f800a008011f500a7e8800c05f640001408005e700bc48803c01dce0000a088c29300003c807a0800e570841d8805808004250f9498801e08033ad00648c803604cec0005008cc5c30000208054ce94b80028a03a2800180817cb70000a8801408051350064108046081f9d9000324803c2922fc01880ee85c03a008266d1000594802008012b3002c0c813008004c10f6c54828a22e2d8003c1825f0001608ee6ff00003c802a0810549003690801403d40800308a2168004e082f5370000f480342667cc00320afd20001c080518f021eb880067a86ec0032080cbe9000508804c94e4e0000c70fcf8001a080101f010c6c8016,
  0xeb9e000140818875000568807c0dad00001a080005909ad3c80de08007370135b0812a080374501b20480b0080d427000e0c8006070c10000c085c62100003880c60800ed15194c4801e0bcb10000a0800a1f005064803c080afd5000ce4801e080079f990a98800c0804121020070808c080058f00b648802808000ad080010101a6b9004408004273b7d60805850af30003e1daa4c005e0aa5f800c20802e0d00129481ec080013d00e9d480121163080144087469f0000b081b408012cd00202882ae20ee4c02020800a9703a78880021ad394001c081209b00177c800c0801c4f000dd48008088ccc000a08091f100c3908002080c5db00841c803608000e301ab00802e08001f70402cc805a08003c7a061d0805a08136c006e0800493006d608046a37dfc001e0801d87005b688008080028103780880220c1194003c096b79d00000c810216e3d8001e08000499a0bb4809e04bbb00016080c7070003fc800e,
  0x82dfe5000b3480180801c330294848084080016100a37480080800b290044cc80060800e21021578800692e69c0004080034702a69c800c080bbb10001a4803605700000240801d8003c5dda4000787084b004580803ab70012e08402080370700a96c801808da27f00007480101e75fc001404d3a4001e0811d310005388078080fa3f00050880de08218dd00026c801608008f5003c908024c85d2800060a5038100000c80305191bc004808012df003774801813580400140802bfd002164801811f9e400de3499d8002e01ac3400500800f0700bdec803c08002931d9c3c800408001c107406480540806593000cb48246087ca800d4059e10002e045bc400b6422ea800220803e5700647481bc0801eef02b44c8042080534100046883920887adf00005c803408004430403bc80480801d39190e3c803208070630008a8801e04533400425e790800485e2608001c,
  0x207300084c69738002c08003b900b2f0806c1320c8014a154534006408004a9ac55f4802a0804a89000d38803c080094d8899508074537f2800b2080120d001a64805a08013ff0059d0800c0806e170016f8803601f77c002c0800a1300163482580800cbb0a669c80a6561a98009c0800065173f4080200800e3b541a80826a08022a300152c801608000d304c98080620808d3700fcbc8004081eeff000f9c8024080021d0b519480180804d2900287480141843ac003c27b90c000a06b898004497af00001c080de5b00025880e0b56988007609f744f00000c805c3e7004001c03024c002408002410c9ad4802c2babe40052080480b000b58830808003b30be2f881d82f8d880044080341b020c60846e02f6a4000a08001752cf55080060805387016224803c0814765001d4c801421d43c001c9b030400320800223006868802447ede00042080035949f2148058,
  0x1762bc0006080100f02d3008024080042700949880184ab548003c029d30003c080431f009d68805616e43c00b80844bc00bc0be76310000048012080006b43cf60830408168dd00055880aac09b3c037202e8a0002e080148d09089480360800083021c48801a08001251c357c807c78d62c009c19d21400140365240040080028123bb248006080139f0021c0802a09aa83900000c809801a86c007270f1f80036080f8ff003be4801c080008308000c10d8cfd005a080574700960080ae01a364000e0855193000068804608000e917e2cc800202db1800220210e400124007d000120807fb500021c81d008111fd00010c828e080335f01b37082ee2cc924005a080008902432080043b7fa8001207c7f4001208000f1015690807a12f19c00a208007bb05f5e8802a0800683008c7480b208000bf1e1da080063bbd4c000c080067f0c588c80b4080037102727c8012,
  0x8004d58c4f24802ad4b0f8000606f714000208009f5099458810ecf38fc00120801367049a3880600d2ad80690080025712d6b88022418914008c0812ddf0006d480066c614000100800265007260804ed9f2540020410974007cd55964001a080a0ab006bf8801c156d20000c15db7800780807685006b58801808051a1002178805004ed480018080424301cfb8802a16565c0012080327700b120806618f1dc007008038330006e480060801a69010c3880661a7264001808022910020ac808a0c71b8002408004b1199f50804a08103f90020a4808a129058017e0808077000b6485d837a3a400349032c4004404463c008ea5be5000300804223026f10801a1663e400180800bb90017b4805a08027170008a8801e02b364000c08005ab1117dc8034c60aec004408052bb009e5c8072080486b003950801808003a9ccbde0800a,
  0x8051a30085cc80060f90b00030080366d02c0f080420ef2c40018083431f00004c801013659c00080389d400fa0805f3500a5d88074080146b13acf0801008054e900897080420801af3060dec8032080067f0060b880f439a740002c080020b00711880520a5dd4008a083f481000210800e5ccbc4001e082bced000478803a08043a5002c4c8012080101f1f62c080503dcea0001865a5b0009c7097a800be0861cc03ea0810e47001068817a080088306179481b00890ebd00003c802c070ec4002e462120000255b7b40006037d500072080b939000b0c80584259dc000c0d3e9c00240815fc500045c800208001c9021368802a4fbb6c0006a028980010082308100097880bc088f6a5000020808a04d5e4002a0804d0f024fe8805a0800c9d0f7acc800c0801b6500223c806013883c004e0802ce100313080240800e2f0c95f880040800833006480802a,
  0x257088002608803c500004482c203a9380062d3f6dc003408a5bd7000024803c038c1c001a110350002a094cc40010080be2500339c8002080100f088928803408000b34eb430802a0804337002eec801e080014b080035f0364810042080031d43f4f4803c0800779019b548188081dbbd0001b483005042a40138026fbc006a08932cf000030802a180001d1bc27c800e0801aab0037c0806a08002c500bb4480866c3ca00004b4c708002a0801a5100111c803208003c74dc9208052072abc003c02802c009607402801c208005ad2c442c80021b6670003c223ef8004201fd24000a08000672a1d40802c0a17e73000008801008011a101e8e8803c08004430105908026080d9a5000bec80461f3728006618eebc001e0801a7b000a5080686a94e0001e08008dd3d853c801221c5c000941dc748004a080307d077b348286080004303a9f8839808002a1405d588036,
  0x8008e1889b408054080004f03a5f880060813171000e7480660800d8100364080c406de180048080521b037488808c080118d0106d080342750b8008c05b210008e0c4674006819d29c008408055c9000adc801c090a5e700002480781341fc01dc0806f85001e948466034ad000121cc554003c026dfc0024085950f0000fc8006080085f0025808014086b2df000028806408007eb14d750804a0803a4b000ca48030166e8c004c080c2a7003ce480320801d63161120801e08011e70059fc81002da5e4001a0825339000230803066b23000406e565000127455cc0026080089f0111e0800c153a88001e0839bbf00008c801e08001a54d6570800474b9c80024090600003c0800f430090d880025a9a3c0138085b01b00023c81660801f67000fa8819808000d30800139022b7901560802dc70067ec802002392c0042872cd80198080194900096880600549f80010,
  0x802867014948807e29738c007e080207d09184084fc0713b803020800ce500148c8052096ba000200807bef002ae08010032640008a90cc9c002c080d643001f84800a31b84000600801537022680801408000ef024cc8802408041330022f08018080bc5d0002608096080e6530004f48010080328d00bf1c80428a8e50002644692c003c08047b1027b5c80ac041a3c0002080cbd70015d0807e140a5c0006080615501c088803a0d49ac0002080bafd006f70803aaa63940038080d211000b74800a0df2a802ac0800b2303396080386fe330065e08019db00114c8002113b90002a0806e9500f07c80122df2f80016b76f3c000224be88003c17fbd00004081784b00049880020c94dc0018080a111000bd48028034c2c0038080c623002bfc800a0824a490003c0800808006830b25d080060a2764008808269a100021c8078080020b08002dd04c7350032,
  0x1cd25000560800167016954802a037d300012080055702f7ec804e08703630000b08034083bee1000078804a488d64002e0800acf1da588800e43a8f4003a0806bef0003a88012080014b1bc1148018080176304ba2c802406cbc400320834fed0008488072083c7b10000448040080043f201a8c8020080011b080035b04991d00160a5a3800564c9ad40028856d640086147b5000d00683d00048080048108fdc0801a0c19537000004820e084ef91000030806ea63ec40082080109d002b50800e080017b13e1548138080031d080061100a85d002808e5e4001e0809fc1002e6880980a27ed300000881cc03dc50022e0800b6f06750c803c054024000801d374000a0800511010a28803c08abcd30000c08050b7dde000461df10c005408000c70800301095c95008a043d28001408001190de170800a04f254000ec0cf800036114fd400280800d810037d4804a080017b080091d00be71003c,
  0x800fad29d954808058807c00b808028bb0432cc823a199a280308080060705d778803a08009c70078cc80741e358c005a0adfa8000404737000067a08d4008a0dd49000b6080605300154c801c081336900348c8042080004908002690390190014080bb97000f40800608000e90a6904806a0801ebb001860802a29c45400b60b186000721288cc005e08000bf28c200800808000fb0149b080a02890b0017001a4700048037dc002e80804681005d50801c084acf50000d880c008047dd0112f8802c092420001809217170000108052025c44009e080143b0014908028026d00003809bd999000010807201abfc000a9758b80030080004f08000c50a9d59004466d150007c08023ad013188809208330fb0005a481cc08006230163a4803c343bb4005a0802897000ed08060254c10009e036bfc005804059c0026080006d031e38820208001b70305048372,
  0x1576a001240280c8011a143d24003cd93c2c0050030ab40024080111500f304802e080335f007cc8808c08016ed00233080060808c7b00dd2c800c08114d30005248028080041b0935f4801e01bba000020829f4b000094800a08001cd0294a8801a080014b00b89c80dc3b3454026c08014331ab1fc80040800d850517a480800800277007d5c806608001a300bff0806a0800cb30e7054800252ac9801d81c5678008c1a123003ee08041f3010a7c80180bdf840062219ec0004202620400280803c6b049f8c801462cc1400040803eef01aa84803004a9ac004870c644005c0802e9d00947c80ee08030fb0004c880f2022034018c08024bb000c1c80121f2fc800340800f4f002850803e0c23dcf000004803a08000df93f6c0803c50a1680002050ca40024114cec001ebcaf40012408023d500241880a808002573252d880020442dc0034,
  0x826ba9000a4c800607cc30003008000619de6b080580800005080001f3c0001400e04a65c015008176e300044c8040080022303668481c2080024b35c1c08012066054000c09c020700000c801803dca4000e094aba7000038804208003e500617c8004080157d1e960c8026090e200018080c88d0006d0803cb16cf8003c0823fbf0001c08006080232700394480540803e29002234806a130f38003001ae080066035c6403867e01000178858ff0005a0802eb701edec804a087cdd70000e8802e0803b5300063c80540806d3f0065648026080157f052d78806ccf022001800800bb788a42080ee3f50ac006e081a0050001b88034082d9fd000180803218000134689ec800a080018577d948800608004a9003d8c800208000b3119978803403afb000f80803d0303d22080160801e710180b48038084b3490000d480100812bd500446480ba75d230004a5663bc001801deb40040080b4c1003f3c8326,
  0x80001d08003770ab11d0046080024b027948804408018d7003140802a08065a10081ec803a080082719b82880480800b2302401880121f956c009608016750310f8806e0800397003f8c8132198cb8004606168c0024080007f03aaac8020080854f0018ac856a57901002400f92b0000408000472ba5c8801e08010f3047a0c803e06a6d00016080058138625c801e20f0b8001a083bd050002ec807c080061700275480500ab034002e276f60005408007ed00a87880322d118c003a0800a1f005fa080147bc1b8002808167ad0029b8800c08008331d84108012080ebd5005eec806c0802f1100c5dc800c0801e070124bc80021423b8001c0800047080016105a3c100300f74a0000608088210045cc803609ff1bf000018800215babc0016080319901d1188020092cf8003a080644f00d0bc802a080247d03f090803012141000c001b2700168080166f000c00850407abc800208e1bd8004e,
  0x812c2f003c7c800a0823c800845ca210006e12c79400d60ae228000824cf38005838f0b800180569b8002408032ed02571080da08017f5016a5c800406b3ac005c08008ad003db4802e0800a9900168080c04bc900008a08017f301bb34811c2394dc003661ab28013c0804819000330804e0800107080010d06cd5d002013ba1c006c277714000a165b88005c11bbd000240220d80076088bf9d0000248324112f5c027234df3000160ddff4000e4897780004080bd9b00162080840800397217b18800246e49c001210bc10004602268c000c1f7874001e0800449067230806208008710049ac8078080103f00e16480940813f6d00051c801a469e80005e0800751003e7c808608295ff000b48804c08003b301eba08020080021d05ae608078080290502f2108064080415900c0a8801408016930032008028306150006e,
  0x8000610800223035f2904ac0804a1d000320801608010031b3bdc80240800509591ccc802a3033d800180800d3d019338806e0801a6b092b4c8010083873700012c802a334788000c08001190116408026081cc4f00169c801208000bf10c6108030080170f003d1080b46c6fc80010080016741fb98804a08360d90000ec800a082570f0000c080069c645c00320827e9f000610801c76096800e408026c909d53080140d40a800360802773039e14806c4e70cc006c0802b3f0332fc80660800af300274083820801c270093e480849693fc01160801c8d00e99881f805684800243a15100012,
]

theorem S0 : RSFrame.seg 52999883000000 52999883996800 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004114414415115015554405545514504554514554515551554504515514554514551554555555554555155514515514555555555555555555555515555555555555555555154555555555555555555555555554555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999882991808 0x0 D0 8068 = true := by decide +kernel

theorem F : RSFrame.finOK 52999883000000 52999884000000 52999883996800 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004114414415115015554405545514504554514554515551554504515514554514551554555555554555155514515514555555555555555555555515555555555555555555154555555555555555555555555554555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999883 * 1000000 ≤ n → n < 52999884 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999883000000 52999882991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999883 <= b) (hhi : b < 52999884) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999883 52999884 RSData.cov b hb hlo hhi
