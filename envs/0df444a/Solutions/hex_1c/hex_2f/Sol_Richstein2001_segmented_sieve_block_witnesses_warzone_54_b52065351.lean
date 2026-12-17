-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065351
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:19.83783+00:00
-- url     : https://prove2.me/submissions/7cc93fc5-bb2e-4934-8147-fbbc23d9bff9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065351. Every even n in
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
  0x80006714a5ac802c080064d3af9ac80460801241008e38807484875000220801e7100162c804403b81c001e1f4d98001c080108700351080320cc2d40004080188f018ffc800c092a33300000c8062148328001255fce400a80814a2b0023cc8034080025f1842b4803608001b71adc00807e080018d0131dc80540800bf52c136c80060801d5d0110d0802a05460c000c08003f503bbd4808c08019ab0271f481723d252805541f36c00048080009d08000c701dab100a0b4e3d0000e08330c10004f480060806fcb000208801c0800c2f4810b0801e080007f01ca64803e0815061001568800a01d844001e08305470004388036080067907109480420bf7480002131e34000cc98abc001c080281308aedc8014080c0050077bc80340800c1120226c801e0801709194c28804e1b91d400420e2f9800c05f4678001212318c000e3291b800582ef068002008053950308c89558,
  0x62ed400240800fe9004bfc8030054954045e080565f0023f0800a080003b080035b1919dd015808031ff000554813c0811b310001a48062084cef70000708108082049100088080be4c314c0008080352d007f6c800a0803ebd00582080125a42e40006c264900090080016701e27080060800fef10d4e480120800e4b56dde080060800449014bec800e08002a1080051101412900787c340800340806e9f00102080e0019a2001140803d0d05fe4880be08196ed000a44824207cb5803183c5fa80010080202700697880a2080006d05bbb4801e0800b9300178880440b9aa0001c0801e8f001998801802998800262d6fa40036080151729e18080100727e0006801a030007e08130c1001004814a08002e701310080040800599062bf880782735b800300ac758004e08009555ec1948048146d0c002a0801ba700b41881040284e0007207ffb405340849ff9000064800a08006d34671c08012,
  0xd352940072080240b0ce8e08014080062b01cfb8804202604400360833c8000c08020c5004f108066080017b0152548060083f86f000134802808040f900096c8024082204500069c80420800a6f0524b8804e080187f008fdc801809457e300000c80500800923001b8c801c08280e70002948008032b94006a03b28000d804641000185af420000808003e500413080120800dbd0065a4800a041d480062080109d0091cc80964916a801d80304080008084d4cd00003883068ba99c00781789e402a00800301275914801008024cb001f2c80a8080ba4100174c802002194400343a33d400260247480016031bfc001414e9f4006c2e840c00de1890e00030080127911c740800408270e90001f880440813b6b0004f0803008135f50034308016028c8c001e0801981086298801208000970aad848030080102b114174800603dc68001e0805d410018548054,
  0x603e400264fedd00042082abd50002a48046886140003602aeac0038028cc40006080011500eaf880065211c4001808003cb004804805a0850a070001d8804e0b806c003004153c000a0800607042a68800255c084002408035e7000814802a09539af00002880040804cf3002610809e04c124004e080eed500075880b80800359080047f01072901b60800185080033700ffcd02280804121004e2483140801fff002c84805208117df0003608030101700000206fe6c000a08095b700f828804a0488ec00060abc6800240800859292c00802208001e700b01c802c08039eb027ab480a60ae2280054080050906d170803c080013d08005cf01528900a450b970000c08018f50780988010080014b08001b7093649008c1410e000640804a8f00241880f00975180008050af8003c081180d0004d0818c02480800b802020800b606dc7c03be021540004808000b330fcf08036,
  0x1b7358005e0800af100813c809208009ef4e7708800406012000180c1cb000601668f0002c322cb8000a080cbd7002c94804a0801a8901f930803a08000e30540248018080253d000e1c80360445e0009c0800469003678801404d14000040801517002da8805c0803c17008980807812647000128262dc000c080032911ef04803008006bb01828c81c6080022305dd9883e00803c7100077880cc083d0850000b080400323d001ac08056b101ea78808a0803275000a9480244e3e740010080017f020b5c80020459080010080037304093880545ecbf000020764d4002e0476d00014020dc8000a9cfedc002c02117c00460808af1001110804a080b8850027ac8034037e24003e08021c7000b38801c07ecc001fe08000e50774fc801218c7e001760818dcd000784802e05ee1802a0083cbcf000078824601ebc4011a022068001e,
  0x1d57300048022420004e08015970022e4817e01de980248413578000a4d2b84007402b714003a080015100b8c88002045c04003417562c013408015d7007c24801e0ef218009408035510048908078082f551000720800208ba78b0000148018080038b016bc480540800d21097abc802a08006f101a59080400801843000db0800e66ecb400061e7ac80078080060d08b1988012af349c001261b2f0000c6d2a48000c66f220000a08002c528ca4c80260800aa90638c080608fef00006408ed167000018800e36232c000ca3fe4c004001e18c004a0804603000530805208027c50ab774800e08005bf0056308070956cd000260870cbd00013c803caa195c005ad4c55800345ec3b0015203036401440845ed50003bc804c02d51c03d808019b1004a6482722ea3480036044f8c0010080025132bb0c8002,
  0x8017630030d88146080dc750006048012082cce3000ba88034137b80003c080382100fe8880183030d8015e3026e4007e080016f028be0810c0804eb5000588804808005c90124f88014a90ab0001608265b500018c8026080038f04e68880660830ffb00005c8444080396b00367c810204b680007e080f1e700014c8022080067f1ef840803c5dd3980024080015b011b8080ae0a05c8b00000c801a0800167423c50801e080163906d66c80280801369061e6c80029d2920000a5d6984001802823c00300812c950007d4801e0bd180005008001c90144e080c406e59800200228f800cc08012bf02f78080a60802e930050dc8126080102b311bf8818c080035b0fc030805c7294e801000805921000c7880ba01bd5c000e080c3850011d880481707c8000408143690030f0804e42117c00ce01a828018a5ed4b4004808027c1008bd4813e05f08800145dc5b00060,
  0x8012b5056338800c080263b007a90806408004a308007db002fe900121ad6b4006c03e5d4001e0230d000f6781d04001e080107b10834880d81858f800b6080a057006d048028080091d05d57c807808006410037ec825e02721001b208024d70230fc80fa0801073002f8880200a4f4800180389a800060800f5b003ddc805a08022db00783880100838767000078800e30af24005808004cf729ef480aa08616810000b8803402c76000380d86d000180e9cc000241358080036080224f00077c80420800665004b2880d091cea80014081997f001640828681549c01040859ccb000044807608001eb778ec08008080057745e1108016a056b4013408032b302aae48022081800d000468804a0804df900037c8090080d661000a3480840806fd30006c481da0826f8f000238811a43993c003a08002bd04f140806e0802a8b002854802e064ea800180683e8002a5167740036,
  0x8159950001b48040080794b000f6c80380801a3f0039a48042c439b805fa0800883008cfc807208008f500e96080a608005bf0068ac801408039bb00d834802e080013903d3b0809e0e2eec00ae47ada800120802a83094f34806405472c000c0800b15071364803008016ed00380480720800dd3004770804e036d2c00065af828000e085f9d700004c80767c1a0000620206ec00340800d79502224803c0800089194a9c80c6080049d08004b10034b10006080003b08001b115780d0062089200007ea50cec00de080094d1d7a188064080161500bb80808a0800241085c2c804a0800c9d001da8849208003051cd4f482a601a2480052770964003017a3cc00080805615005c148006063c0800100801e490345a8800c6ddf10002a7e693c002408003fb0a619480543860f4004208010af0c92e8805acd04c4006e080087101272881023315f40010152ae400120432900044,
  0x80064109e074801e1b06a0007c100015b088d588048080221b03103880120277bc002c16836400580800065a1ebcc807a0801e0700f598802eb012ac003c08005ab039da4800c08000c701b8dc80620806781013bb8801e17944c000a01d98800725ff5a4001208092ab007e90800c0800347004e18806002dee8007801a2680042158bec004a0801169007430800a08023a7003edc802007948c005a08009230363f8800404f0800080142180002a0552040072980818024402b2c00614080008b08001b109c099003003a8f8007008034450009a8801241790c002608009a90dcf788036083aeef000124801e080673f0092c0800638b904003a0dcd4000180801d21006ff08080080029500d070806408005cf012a98801808238090002888012638e74002a080001f08000351c8961005a0800fd3029a84804414035400522c7e40003808018d70074908012,
  0x807f8d00c2cc80c013ce9400f016a73400722655c80022766854001a25151000280dbde0001e7b94ec0072080142f2e998080080800c615b0bd080220796140006080214f0212a080120800617003a44804808002b3031d9480500a297c031e0803ee7000a1081080621800318086432d000130800408003590118088006080703900027c804e08008f90490e0801235154c006c08fb5ab000024801e08165ef000df8801e02355c0006080017b027660801a06babc0070080e9b9003f3c803032f3ac002608181a90021a08016080005908000c53556ed001442ef14000408007790034ec809c08042d303350480020800a5700b0f88028078f18002408231af000450802a5f81c40068080139308b2ec803a08000e54e77288080081b4b7000208808a23775402400800871030ff481c875182c0022047af0040e08052c3002d5480240800b9936e4fc800c080010f2c3db4802c,
  0x8230950000708060080204d02d3d0805208008e1a5b00480320801ea100219880a808019fd024ea880a6069bac00420b49d80030080154107a6b880c2088107f00005c80120801a05031a6080cc03a41800648d5e80049a082a21d0001b48070086e5270000248102574ae801aa6f2cf4006024f03c004a0d4d40005a32e784001e081f4150003d08024080245f09d5c881008a784800140ec4a00016080708d001e9c805a08025cd002b8080124393ec00140800bb70134d480460735780002ce29b4000608002e70057e8800c3eeb80000a2812d400142bab24003c5a2a4400a20803bf5000b3880c068a06801182d0ee802a20802c9f003ed481380cd3ac01ba06f51000d2089a85b0000fc8026081466b000140800a08014a1019adc800803545c0082029178003808132a1001498802801d5980042080392300b00480d4,
  0x9324db00000c809e0801733015908803c08002a5012190800a04f92c00480800b4700f414806e0707f0016e08227dd000f6482bec23bb80244366810001208763e70000b4801e0339f000441e72980016087e8b700012c80300801bbf014ebc803c08001190c62c4800e56096800160805f3300786c804208004c100976880662f85e4008c1073ec001c080025f023c94800208021d70f3ad880420801d7d0016fc802a265ca000160851c7300036c806c588324003c0740f40176087bb4b000158815006dad8001c080348b0233a085900800e710070c080160216b40086080260b005f98803c0805bb100bc30800c79a6a8009a0278c40024080085f040efc801208000fb02c028801a080b5df00485c8010080017536faec800c08003d70d4b2c80562f2cc00022032b8c00300800a99002b5c802a080292301fd5880240800097417180803694d094003808003a10800955004bd500ea,
  0x8293bd000078818009ed10f00001880063d4a3c02d0080033b006054802a081fe7f0001388026080189b04fdbc801e1e8a200054035168003c14a1c000360c0874012408086a50001a481083e00c400c61a0a3000ce4b1bc4005e081ca800d212773400260a3598000c048d100006420cbc00220800f290015c080086df970000c0800e4b0298288084080d5f50003b0803a08039dd0223748020080a2c50075d48024d5532c00be08000530b94d8819446469000be080048b69d16480920855e77000050812a0a7dcc02ae08004ff16e9e0800a148cbc00504f163c00280a3b86d00000c807216810800ae080015108004430103a5008a04369800c0099e280012080005308000e52a3dd5002008059b3000be4806608022b7031318802409c770001e01b364000a027d80004a08103bb0002a480b4080047fca073c8186080029500d8e8800a,
  0x81c0e1001210809c0684980034482430004201d8ec00660800335411cc0817a08e43401880800f25006f04801208011590de638801e0974ec000a04e558002a042504007208050b70023108042080000d3a28ac80c2094f880072428d74001e070b5800ac080591b00d4d0802a080317f02181c83ae0802149000a2080060804c99001d4c800e08001150108f8804e98ae0c00a008e1dc00620801b41000ed8812408007cf006a5080840804eaf0007c880240800043b8fb00800e09d2dc0072080cb53000200802ad21aa4001c080371b002de480de0800e5703d518810e5f77740032080036d01f4c880de089a7400240822c1500109c80360807d3f000328822627bf4c005c0805c05000fa4800608a758d000028800408007e10f471080fe08c866500002c81240b75ac002a0464e800380804067004658801e08af4630000a4806a0820ab3000e2880bc327e20001c,
  0x8029d7010648801e08031ed0004cc805e080f2930001b0808c080025f021e1880160801669130d4c80320800f4f3ea29880420266ec003a0800419044670801e0800065d4e344806011b6d4001a01cc00001e980ddc003a01a55000180ee86000060802e9701398c800c0800af147cbec801e0800dc70891c08050063e20001e0227cc002a08053f50004d0801004e690000e0833b4001e4a4f0801d4155d10007608017b3004a0480ba03243003840dcf6801aa0806fa3000c6c800c080042d2f2b5480a80800281b8d544808c187aa4001c27a0a40036084450004808005c985f500807e03258c00120800175c94920805c080380b020d28801e0810e530002bc802a1e87b8003c7ba2e0000608003776ce384801802ec640030068344009a085cc1700009080fe0800425119c548096080f8810001288024041c2001020802ccb03937c8156,
  0x3c59c0012576d18002218d0ec007205637000363a25ac0002080867d0062e0809a080db9100024c81380cd35c008604e5b00198afb98000c60802c350019dc8046080c019000618800c08000a303051080484bbac0002c080204700ba38803401a40000180243f0002402668800546dc3e0000e0800dd300211c807e08007f7043708801c0808747000510802408017ff04f398802c0800bfb32ad30801c0800101080019906ce5902c008002ef2e96a880dc16ae8000a4082a3ad000bf880060801723028804803608006fd0691c0800a0800d21001254804808020e706d3bc802a080024b11db88808a083c1b100012c814a0ac26001e8dafc300040080da5d00795080020801ff3134f14804e956bd0002a08012cd0094248004081605500054c801e134d48000c0800bb7080e808026023434002a08015bb02026080a2b004a401020b277803340800a97af1c708134,
  0x53e6e0003208004eb05242480341c48bc02ac091f2c018008015b50bde6480809447740046080013702715080da2cbe14009602b370005a03ce5c003c08055e7010c6c80fa30b250000e080022d00d3ac801e0800a7b0627f8808208023510abfe480a20684f000a80801529325680802a0849cf90000e480bc02f86c0030080047f005104806608028df002c18801613677c000e08001070190c0801e8a108400540805c4b000a54804e080257302ef408022080092f1ca064800e114260003605f9d400d208004a9002fb0806c2f2768002a01bde40096088308d00009880580801327002b9882940a73a002ba0801cf9006514801008ae34003608016eb00e520800214e48400589583d4000e080040f0dbef0800c08002e78007f880060801a1701032480700801a3515a77c8026080033d0de8008018049a50012006d2b001cc0800dd502bba8806e,
  0x8029230068208052081af1700012c802005135c002e082ec490007208434080881f005888809a0800371080059300bf1d002a0800dcd58e5d080f8260e40004208163430012a48024037eec000c080475d008974800a025d880006023934000e08018b906b560800a02562c003008005770486fc80b60803925000a408012149074008208111a3003e58804a11166400100801fb500111c8044754eac001830fbbc0076080040f01eb408008080146f00b2f080342498e80026037dcc001608000c108000c70127510036080026b0117b4802c080023370a1c48360b7e8f4014a080092f2e51b8801608099e500060c800608000f13f5700808a056b8c002c0800ed501eed480461bfb88007a503d6400187c6eac017409f3a1700001480ea319a38001808081df00036880100a3308007e6f6f6c004e081acb70017408024080094301dfb8800e0801d4100b9d480220805f5d000648803c,
  0x8004490904808026039e8c0016060af8004e6b220c015e04eb50029e0805689000d8c8062137d100036a2cf34010808135cd00364480ca2b3c20007a04361c00420803277011768820208004cf01b90c800608004bd061b78800c080003b08000d334ad010012080068501c86c8020080013d00e90c801c0804e79000534800c08000b3083bbc804a0409b800060af58c001c0a102e700000c8002080025f00c710802a9cf3ac002e333e400048080e05300339080ea53b35c0096100002516aeb0c5220ac104000e751e1000300844623000370801e493f7c003605dda800821081d4000608000ef0800209016e190014153f10002808008c306a2c0806c1b2a78000272f6140070603b4c010a033610000608029d509fd9c801208006d3002ec080660ec41c0006080958f00156880580807dad0022f880d83245e801340647200060,
  0x6cd14002c0802f29027a7c80ac08026c9001fa4800e08001fd0800287020c0900a008001a309bad8800603b4840032080296f0a30e8807208f68ed000034801e12f1e8002e048f6c002c0b2d1401000800bb901442480aa08003f10240e0839686998c002e080aa8d00031880ea08023c9000f0c80842a28bc020a08001a506df98806c080b22d0004b08008080058f042500805209798c00080e5ffc000c8563e4002a080a3970045a0802e080073700aee4803884454c0060102854007c08005db0026c48006080205f0abbd0804e0abeac300000c804a0caba0001e06b644011404798401da0801d1b18bae8806608001a308002ef016e4d00d608c6d003081ce68000045d262800840801ca30c2f108062080023b04e4f480400394740020196a440010080657d01d844807808093b30025bc801e2770e0004a08007730058dc801c59db1c00260219f80004,
  0x8074dd0103a0804c080a7e300ba18804401d200004c08071870045a8801808000c716288881fa08414fd00047c809a080d37b0074d0800ca763b800b612853400e802631c0036161c1000422b004400ba6aafb80518080021d1160d8804e0803a4b0397f480100806ffd00069c802005a604002223f418000608072fd00021c803204db48003013ec08000c08001af029e0080700800335004620806c080025f02140880200813c7b000c88800a116ff40012081123f0000f08062080033b080034700dc25009c080cee7000454803a0635a000240802ce3003d08803e080686300292c804e040c00008802e47000f808000b30545008370080033b27df20802a02ad2c000608001c1034440801e086600100003c80020807b8b0003808006080006504819c804c043c140030089b8c00f63c30f001e2c6f21401741c831c00283053c4004208096ef0050d08006,
  0x80398b057a948082080293f0c30008138064b3000205096b000240800fb5005398800c0804609006cd080120800f5b1a16d480a80801693020944813c0dc50c026a0804ac3000b70807808009435871c0806c01d1780062080022315d43c80360800c2f1a59a880107278a8003c0aff20001e4093d400320560000066ace02c005a6e0c8000480800fb304feb08030028730002a080586d00bf5c805a47def801ce192ba400f0110494039c23638400a60803b1101fff880241f1940000e0802cad036d7c805808280d30002f481280800e5d05d65c804803d694000a4f5d80002a14ba1c000c08005d10033e4801a0800287082460806c0803d2d002ca88024081ccb100134080a0a28e80001201b054002a0820f69000b588012080092f00897c8098083efc90005ec8094045084005c881a64000608055390199d880340803571007c208020,
  0xab3240050080240b0134fc8028b781e4000e0c464800120800dc700af84804e0825c2b000ed8805408114000a0080db3100060080180800f4d081690804a0805ca701577c8052080545502dd08806204a30c00640c1b540186080037708003fd005401025e0800119124f7481949d0d5c00161547700006080163d001fa4801e01a92800b408135530003c08020080010108001c1015201000c08019450022488042080e0f900071c8018080015b08005d5018b25002e080d03d0016f880260800f7f00736c80ba1ee408009c080375d03ff20804808038650279d08024025498018a7602cc011426fb2c003208034570513b8807c033510000208007d3016fdc8006080074f2e45a0805a080020b017a34803c08115b1000104804008003d102519480722029b000aa02f3a4007c08038d5026604830002394c006c4bb6f4000618c4e0000e084273d0001e480723553a0000c79bd480042,
  0x8037ab068de4802010000bf092adc807608261a7000078814011a7880084019fd0006402fc58001e08021b307553480980808b5700065c80e208009230e57b880840800c6d0369f081f2080082302ac2480200219140060080395b00253480cc3a0544007e056ee80006a62cf4000a080137b006eb88030080246706dbd881fa05f9a4014a84a2d0000a081250500126c805a05cef8000c08004c108f250802608003d101790c804263cec000400803299000fc080140807db70075c880dc08003b900c42080aa053abc03b81683fc000c0422f40066307e180006a0ddcc0002080161b002b188046ced92400601b3dec003c0ddbd4007a0801369059c908016bfa0e4000808005e7028fb4802808002e703a76480020809d2d008ea08030031880032408024af000d7880d80987213000028801603a01400f2080006708000970d02590004037a7000de,
  0x173c7c001a917228005808000fb080044501e649000608007610a68e4803608007370216c0802a0801a69196fd48036125b800024082e9570006a880500836e0300012880221d703c001a0aa620000a08005030148a4801804029c001e152fa000240805707005fe880722ff8bc003e0801c1307041880be0800eb9001f2c802008001c108001d300c86d001e047300007e080c1c3004744802eb4d4b800ae0800ed10857f480e0080298300c46c81b622876000781423f0004632b98c009608004d50043f8811c08000971e19408208080079f2ad590807e08011630b787c8018080d94500243c800e5662a8006402cca000020801279219364801e08001b1038720808ea5e9dc003c2e272c00d2603f48012c080050b0800727003031000c08006f173b7c88018080075704c668803205164c001808071690107b480061fb278004c25299000e0088082d0000b080523d5b1c01a4,
  0x49f8ec0012039758000c07be50005eb0892c00420804531001a70800605b20c000212fe6000a616bd8c002a080232f001680804814cf70003c080012511ca7880e60807c37005114802e080059500c63084800804801008070822e080085d008ab480de0393780012095e14003e01f5b800040824943000150802c01fc7800780800de50044c8804c080037153eb908074457928002203b07c0062080075700db408024be69e800f408618d300003080123c9aec0032085b8a900002880309a5e78002808019a3007428801e94836c000e080146b301f00801202015c003c080156b11fef4814a06397000c008002390e18f082a00b0030001c0304680030080637d003048810408032ed058bb080960802627002bac81f804c96c0040072bc400487067dc00c80800fd90056cc807208006d36645b080940804f25000a988006,
  0x66431c003a0819ecb0001088026084cd7b0001548036080af270005b08082080008b080042d0730ed00bc1a763400e8080d9a5000204806e080006b075e7881e4080010d226e008018081b3470012f0808c68f3c8003407ca700150080b7cb0002d0806e0800a9332a17c83d808203d10003448042080005908000c70452e1002a02ec3c000608000295b28c0800605702c005408f4740064041d9c0036080326b089ce8800208002dd02daf4803a080215b1173608008042590000a0815b57001fa480b408005ad00648c802a080013d080065b01980100968cddec0042080af33000390807a03d50401181dd6fc00de080028d39411080de2dfe040018083d59700054c800c086754004e082b9630008d080240855fc9000108819ea4be54004a738b78006c347ce00130097c8000320b77fc02881c0b44004c0804ed1001884801484091c00a2085bf9100002880760803059001d048038,
  0x8234370001e4800601a4d0001807d7e000065bdcfc00283737340006080100332593880360865eab000054800e08005c901e8b0800a09561c00560802ce300c950805408007db068908805a080c6f10003ec80460806d0d00028880422a878400800801d63174b44801c03906c004e02d7b00020080289703949080580219000336080088300fb0480fc08000b5080026904d16d0012b28e2800441cf85000720802f83000544804e1fa9f000405867100032733dd4000a08eb9df000018811c0801951000c40800608045490061f4801c064bfc0012387408000208055270010e4801e031348006608001854136fc809c0f88cc04720802335007d10804208029c3053c4c82d0067fbc000828d7c4005a774ab8002a7d8294006008002c51357cc803a0803dbb00aec0802a08008cbdb6b04800c040f440014078e2c003a7f32a8000e,
  0x702e24000a080004908000a7048ab1003c3a2fa8002408007e100ea3080320802ee707669480061b4fa0006ab6934c00483fdecc00600802ccf0007a4804808005f3652944803608004ff007c80802c08001eb0814b8809a0801ec700318c802008047890228f481360816471000d6881ac08a76350000708076a9ec3c00960813e9b000ac880800576c80046a97244014a1101d800f202c164006608000ad2887a8824608001cd0c40c480220a70b800247ec8d0008c044438008808000e983d948806c08150b50007b08032040acc00360805047007720801008011590d0b00806e5059dc000c3fb254005e3841b001344087480276079844004c094fe6d00000c8072080005908002dd02bf81000c15841800560c75ec001c01e69c003e080792b00ae3883dc0800977129090800e0810111000134805808003f19f0c5480a4082d54004c08014e30025448044,
  0x2374e00054080266f03a9388026087e24700001c802aa15ac8002808004cd81f28880ba0353f4011c038624006a08000a701a748805401bba0018e1b962c0016080263f0040f8802c0803b3900058080280802ba9006cf080cedc2b9c02bc08006fb0800821002ff502d823506c00160804f0700d4408050b0ada00042080727f017c8c801e189ca0001c028c38000c080f0790004b08012212ae4001e08016b5000db08002080052f01a644808a0d49d80034081c6870002d080440839ca30001d8801008007bb006768807e022ca4000e080059502a7f0800406c078002a4fa8bc006c05844c000e080250100092080ba11800c001008647e10000248024080042500378c808c0801e010012d4803a080768b0011b8803e6241ac055808043a500344c800ca82dd400540800dbd00ffd4802e07521000aa080022364d08481a4080016f037744812a0a7700000e,
  0x5c28cc0024081e707001614800e080008302e5d0802e6bdffc000e0804465001148802a08018d9105d9c805808062e901151480020b3150001c08008e107fcf88020340508000408011fb070770800e0800869004264807e0e80d800280800a97022428804e0c2d0c005041ae5c008a080016f08001b701263905dc0800827003ca08126080e3e10047e480600d01ec002a08000fb0923c08046080260f000f6c806c0803e87000c6c80320800fd302a328803462085000b4080188f18a6388066083026500033c80540719f40048080db23001914801e081b14f0002588026cb6fcc000a0802cef000b888002080146b000dac802a08da8490000708088080001f5aa9e08006d7928c00242513f4012e068b9000a60801c5516820482ee08005811f66f8800e080025126a4cc801002db4c000c08004ff0286a480484572540048080e89300063c800e08008f5016fb880701000007a5f0788020be5388001c,
  0x7d6e7c002813bbdc00240adb140006d301d00080667eb000a0087aef7000030801e04e9fc000e1c2d780006054f0400ac0809ca3001464807803fffc00902ba844021208000e3043d80820e08235cf000564800c080211300671480aa080232f0013b8801201d3e400163970c8023c083d9810005308088956460001408437950001b8806c0247a0002ed6a07c006008184df000d5c8002082033b000100802a34296400221201c8007a08055630011e4801c03b0f400389fa3ac00040833b45000534803c0804e91007fa480200800137022f9c80be08013df0011d080c6082d9050000548042080067f005880802606d52c00520b769006d208001c1097a7c807a0800aa90c37d8809c0803b03003c40803608333fd0004ac80300808a8500067c8018080c06d00025c801e0266780006358aa4008a08002090114c880e83a71180012,
  0x8001f7019e00802416d808000e0800ceb006904807c080083f73485c80a203fae00006083a31b0000b4801405f26c0004517b3c007408001b7011d8c80a8080202d15c13480f030ea5c028292aba801ce0227bc002812c3e40024082d28900033c801e080637700595880481a84e8008408007510f9c00809608667070000cc8026080da590001b88172080feb3000bf4803608020b9002dd8802c0822fb1000a60808e0867cc00300800e7d01a88c801e0800617011ad880921fdc1400120868600070080022300750080060819d59001914804e080f93b0002e8800e0d1d04006408006f700768c80208ae3cc01148052dc00ae0c7210054003bd50011419b4a8005e326904000ec44170000a0822c5b0007ec8006080c8f9000210801e080078d027a44800c080257302a954801e4d5080000c04612800c8080191b002a68801608001910d59fc802c,
  0x801b41001aec803a0802263034278801208029ed00210c804a08001075064b080400e5c50006604c374012c080189d003354846e08c3b510000908026080c23f00031c80a2080139309fe80802812d11000060da124000e08001a51e96f88030651f680006076e4c0072080055d63e008804c7baaa000480800133010590800e210b84003008804c0030895ae40034b90f4c000c433c8c00e0c082b4000c08000df049da480125c15f8005a4cab0c0004080406101a91c8042c6cdc800320804bbb003e2480168df3d8006e0800313018b1484ce06adb0013008000bf08001253a4cd1001a0eedcc00c6be9990002208000832bcfbc804e08002ab00d110806208047bf0018348022080103f0162a8800608052090015e480369d6830000208084910003c4803a1a48280014a64570015008002a57070f080ba0829147000db4801e45e1800040,
  0x808a4f001c9882660804cf30020d480a003747c00900802513007dac801408002ab01ccfc81000801723000a5c8032d790c0007c080010d0a1208801e048c3c00321fe638008ea82eec002a08004690405a880260800761144254801807f3f4000603acf00012067ce400660805f11008fc080660820795000ac480340803ed70010748078100006d025824806201d45800de0801613000df4802408003f12459b480d00800d79010f8c802c2d6f8c0118080010d080024107043501162c85800300080021d009580816cbbe468012e087779100004c8022080325d001bd88020081d95d0004d8800c0800c31038290801c0260e8005a080012535b704801ed914a8005c08e2a8f000010807e08003ad0093f4804c07b51c008c08bafc00040816ceb002034800c08008f90ea4d4800e101978001e0801343003d3c802e02b8900036099b9400084dd944000623d7d80006,
  0xa62bac0012080001f0800259082d7101a4080032b01033885e808002a100b08880a808014a100bb08804a0808c3b00344c80721c5b50000aaa22cc000e5303c0002a09fdac007208009891f0d18804c08005ab00e130805050b5100024071f48005401ada0006408007eb00427880180686b8000e2adcac0016a367a00008028d30000a632cf400380800dd50a3934802a0801d350011a88016080fa7b000234806e08011c300bed08010084a28500021084ca304034001c042ce4038c0800c6d02eaa4803c080008302b3cc803437be4c0032147b08001c0800b2300357080180800757007380802c0800d6911ff4880240800ac11b0b60802408024a100a61880180801d6303651880222c02bc00ba0805e0d00081080140800301011db880dc0e7e10001408284590001d880280800cbb6718c880128bc794002008213c5000d6c8024081a55100196480168bba8002c4,
  0x81b3ad00030480100813ddd000e4c80500807b1d00d4e4803410b4d40062022c40009010f760001e388f7c006c0a060c001009b1e4002c030fc40088080018d82feb4807208001512df360808a08010c9000ec4801408000ad0c8384817e030f18012c586a7000aa1a224c00ee080125f322da0803e08026f5007994801002c37c00381a0c3c018c080007f039a1c801203006800ae0d688c002a0f120800d0095b1230000188030080018d585f488018d3d8c8009c080e8af0034808302080044f4c267481a812390c017c119f8c003c0199b400a80800427050eb48010048b7c004a092258000ac1ef84008008018b900094c800c0800f31186c2c804608001bb104100803205ef04002aa16f180022061a4c000239f80000120b692400101ec624004e085620005a080fc010003cc803c,
  0x80d567000c30802a18e94c000c04a6c40038080151f0090ec805e0800f25001a88800846722800166160ec004a080017f0098d8800a029514000e736b68000c0801cb70b14a0805e08038410047c480500802267124d9c8016080051170cb78803c080035903be20800ea633dc0004182034001e080062b00504080860811ccf00040c807e0806b5900d5b882a00a070802b008bba7500001880420800161030edc80064dabe8002caf081000040ba7c80048080004f53da6880020748f4000a080247d04ed80804e036e3400e6082414b0005c880a2020f8c01180808e69000cb4806e2849f8003a081116d000fb4805c0b0d2c001c0800f6b0602ac8012c07140001861d97000300b667000320812121003e4480b83c5c6400ba2932680008080366b001ac880b408023510008b0811a045844016c941e8c030608018d700d3388056,
  0x60240009e07ed7c0034086ed85000054841a08001f3ca6a28800e08016af0015c480600890c070000448022071748005cd8ec3000283aee40004a080250103b6cc80060348a0001c086041f0000d880186579480020194578002201f1ac009211dbf00024059b28002a0ce69c0060081b44038e080079d005238801e0804fff000dec802ab82f1800080800905223948800c0800557015220812c21dfb800581e7638000e09c85c006078259c0006080540d0138b0801c082fccf000948800604b264007e065730005408002c51b6108804a3015d400665c65d800c608427790004f48016a29f30003008013bb01d8508012744b7c0008046cf40036087e8f300011080e49c69b800400800b7b8e6218865a0804f6300288c806c08003d708005990074c5000601b75000180801eef0e9760800c080018500f078803c,
  0x8000c5048d08801401f9900024029038006a0451a400f6080003b0730c8800e53e09c001ec39490022e1698bc0142897030003c0802cb30004f8800608000ad8c08d4802c080009d08003e5051545001c4e66240014329e24000608002390800305008bb90016800fac00720800d6903b7788008080002f080044905fcc9002e04b8f400061beac0005008018a7000f20802e0802a9d0008ac81ca397a5000fc08a24d90000288486080115f0017e4802e0800dfd0042308068080215909ce8080041b3e58006e50140c001c03609c007208028030c5e80801a0804297014bf4801809f7ac0004080074500e01c800208001853c7df08028080000d080016f1bfe41003e266e7c006608019990223b8811e080206907d60481ce0800c5f1042e080c00800269040b6080300832a770006c0800c82b5e8001e2ba6dc0024123a2c00140800175010f548030024314001e080335f0018a08010,
  0x724080003c7d5638000e080078b09e39c80040abcb400480d2a4400b006142c002a08ead45000020810e080a5cb002e0c82fa16adb001800d943000a6080280d0005f4808c508abc003a03f978000808075eb000a2880220800373006a748012094140006208ef1c000a083a2b5000438803c310bf0001801bcc0001208000a3080011b04eec5001e08001993e082080260809a1300215c801e0801421006248800a12f1ec000c0804ffd000edc809e1c30900070080c9890074d0806e390f74002e08412930000d880a208007c9003084803c053c64002a0259c8002aa12e0c008a01f3200048080036d01515080ba0800dd500aadc8014c6f3f400700801231277c14801ecb42e80060d3e2e8007a080002f3870ac8004080652f01086c8006277590002c053fd800240800043085f70812c52e7e80246b3c1ec01ea,
  0xd365f80004082bc9d0000c080548fd258002408010f110e57080c204444c02f20804c550015a880488703a8001e027ef4003209d7f8009c08000e509c680836408001336a534880b40902700060033f30001808039bb0020a0800e081831f000ebc803c0809f050034ac8034080018505121c8008c04dcc00060271b80034080a5a30001e0800e1d1d3c004208027c100f140800c0804b590035f8803a080045d00567c8032081649300041080160802f6f066aec8014b17bc4001c080006508004c105175d0008060f440106080134f00d908807a02ab2401743b186c02bcade85402d808002770189dc800c0808fb900359c80d6027720003c0475f8006e08001eb0344fc810608001b7058980803023e7a000187a18700002080085d00653c8010030ffc0008790ea400c00a486c0016245490000c147528003608001990188c48006,
  0x810b83000320803a0387b4001808001bb08a72c80020800e59059738803c080030100b000801204e2a4006a080035f33eb98806e189e3c001602ee0000840800049080020908bc090032120a4c002e0601980168080443b01dc28839008000e50124f88030080aa1500307880a40805cf90093e0800608009fd00790c804c02acfc00140801c8d06559c8076144138002481b760000e58f63c000608007454d0948802a080efb30005b48034ad754c00426d6638000e0802231000704801e08c5a61000020800c1dca980042218554006601f7f802104fdaf801b0065878006a118644003e08084250003e8801608031c700069c804e080766f009f60802a086445d0000e4803008000f101e6cc804808100a30002c480440981d4000c037054004e0801835002c6080b8080d17d000270811608005fb29d97480480830cf100095c809a08011a50b3a00803e1c9814001e,
  0x947280049a0849fb50000348040080008344aa44805a08082b100067880028bdc3c000a08001b1019800800e080073702d044804c10f314008a78dd8800b40b9130001411a9e8001c080c2ff001ef0805008000e3293650803a8ba994002c01b9ec00f00800cf1007e4c804604fab8004e08004cd0f074480300801997002d8480061e7c50001e7210d4001a0856cf30000a080de54ea94001c08002c500a0148066b648a00026069e2400764e1ae801040fd46000702f4cc0003209e67a300001480220809b3500eaa8805608011471d8cc4807624de0001f408002c503fff8829408001b101961080d20d4b24002814136c004808010510052448020080d64300018480fa0625f800320813b11000aac800c490acc0010041dfc005a0800c9102a198806c080188f004ad0807ea0e534001a0802089011120816c3bd1f80074,
  0x800a75005c348002144b000028080001f1afe50801808000df0800359010c81001403c058002e084e3830000b48078082663f0001a4803e081f3e500025085460813d93000c4c80100800061030c9c827808000c1014c6c809402baf40018080a70f00054c8006080cb9f000630801a0b7cd4003c080357d002b6c80040802173000804807e3ed420002403acc800200f5458004698445c0066038a00006c08150730002b8805c49ad500006080455500a4ec801c6fbcdc004805d444000804b29c00160800fad17eda08012080399106fbc480485294dc001208004a306d878805c0802905005410801c024198007e21576c005422e7a40042072b70004e0845df7000444806e0817b910003f88198080001f08009d9079109013609908400e07e98a4003c0800f310045f4804606355800060388740036381a2000780809e1700051080620800b29027a948076,
  0xafd958004e08001c948450c801e08008bd78d140805608007bb609ae4802829b0a4005a03081000381d0f60005226dcb4011a0800eb1017e3880440802fb3003440808824f0f003ea080878f002ae4800809a9c8700001c806608006d301888080300373a0003cc868180214080460900348080a808014d51f7c1080c01275f00018080709100d380805008013eb1fd6e080dc148ed800540604800002080844f0002bc80121b507800060802c810100248018294c3400521ee80800320800925292714807008016c3000e94809e081919b000d48800c2f702000840800e95001a988006524a0404e4709b0c0002080026500a30080940818ca10000a880fc027360004a0cb7a40126080025902050080066530fc009a0815a1f001440804e083fdff00003c808a080008308000c115ff31002c07dc3800480b02a8000a04b66c004202c97000c6,
  0x629dcc013a44455000ac0822a27000cd8800e54a0340006056b1000461cea8c00a809a6d4003008019ab051fcc817618000800ee08036af00c87c8122034c480394087065b000060800e358544003a080016f02373080080800e8755abc08010080024b080029305a661000e08010210263bc803c0800cb5019a7480340800599bf23a480360801169007b18802c0800c31025060803c01b178007c2a73b0001a4dcfb4000a56aeb800d20802eeb054bc480b00800409466cc480241548ac00946618fc00140851b3b00004480660803023001540845a0801f4b0017048012d811580002080293f017164803a1de710002a120b9400380800ceb1306b4814218a848005a0820b5d0009e4838027acc40022291ab0005608056330052dc801608000c10800101029bf9000208075a100036480060800a8b04f6e88016080015b09b8d4804a059d38008a08356c300007480ee,
  0x8006fb0118f08028081186d0005a0802008004eb00746080ba0350bc02ee02185001b05a32f00064080024b009b28800c029f1000080800a1300d480804e0802329091034805a080215f007db0804808001f70774208066af76ec000606a4d80034080160f0203a0803008000bf0228008038076c30001008001df4d841080320801369008da480046f04a40014080253106973c806a0800e5906952880503594b8005202748c001e0ed5b8001208017d5009ccc806e080109d00327880640800191221640801e1435d40012550da0014c0803d2101605881b0080128f07268880100805c0f00058882a819bcf802a008000350955d8800a043224015208011d10899008046080240b11db94803803d714007c0801343002394802408c8ee50000248018128e44002a08001a30396c0801208044ad001cec800608001af2490908026080f0670001ac80280800b7b03cc0c80aa080391d00cfa0802e,
  0x46ac8008208001d342e94c804401c334002204390800204a9de8000a1d19fc0062080503f0022c0801010f7a0012801c6900042097fcc001c080022d00d71c801e0800de5209f588056721f7c005e08017e107db50802a0ba66c00320e50d800460801127003f84800e035cb0001808028d9000620805294df7c003008003c722361480d4080035b009a4c827464649401880224fc002a297de800c60801b2509f75480840800125080031d01378d02680800d1f1955c480d2452fa0002a71fafc01700368d4002e0800c2f78bf1080064859f4000c154a3400148db27c006a177810002a0811c5d002cc48018080137b014b8c80140df894005a080002b08000a30ebf1140760800d7900444c802a08bdc61000030804a10d384004c080089f003504834841343c0012084b1000380800ae7029b40801608000c501ad9c8032,
  0x800f4301183c80ae020798001e080118321f8d480220800b7b0cc7f8807208012cd00516c80148ba2ac003006f734003006db44002a080014ba6565880721739ec004e727b2800120807f63000514809640f80800120e972c000408dbb3f00006c8008080bbf7000fdc805a046bb8009404401000de08000c72cdef4821608002c50f32e882d0080ec6f0050e88158089d380006177ecc00040297b400480f8fac0080083d05b0000c480480801ea115377c804e02418800240871a0001805a6d0001e29d44c00240c9753f0000048040106434000226400800162c37fc00204b45f4003008608c00480801a2d1394ec804c9b454c00cc05c004024c6edeac001a0811fa5002e108072082ed3b000ae48556080a061009fc080de36e37c000e08001cd070c58804c08010af062bb080080856c0000c,
  0x80021d0800251032d49002c055f400022080002f0800515127135000e114ca000580800a990b5d108002358984005ac485780046a2dbb4001e080136d1a87d08092080243d0ba07480340742d4000e080029500a6e880100801e2b00a1b88032019f3c0004080f25f003a1480180801237001494801808002e31bfa8c80961d65b0008a2afbac052238c7a8020c080009701c4008034080193100241880362d225c007e080163d01cc50806e706034003c040d6c000c0803fcd0016ac80d008015cd001d4c802055196c003c12f0f40046080085100dce080380813a41000650800a08052c300285c80380800c0b389434801c0f2a0c002a0803f590103e0804a0800593038764802203ddb800140800fe9020ae08046086072700018c810a02984000a62f979c008a0812eb10004e0817c08000c11542b882ec08032cb03633082ac02b008004208001df01712480360855d8001a,
  0x8001335a6aec802c0803aa501164480160313e0007e1985ac0068080018d3764ec805e080011521406880720e445c00020802b990013f0801c0800e3b003af880420801cf3027f6c800e080116300dca8801608000ad017c1c80863ca520001008003cb0363c080b008008ada555a08138251e1002680800a81006ba081760801475195ebc806a0800095080048101c4a100a408005ad006548831e081cd1100008c80460804121042db0808c080017f009c68803403135000020800bb721194c801e266ef0000408003b9159468800616d61c001e080139f098ac08012080130d05ca3c80120804091022998809e0b93b400040804f6d000c24801286b05000325d3c340022080034736e02880800801d4b00203880520801b3700546c802408044bf005b2c80080802e0302336c80a2c06278005e08502c0272080008b07a00885ee661b5c00280808c6f00042c8002a440e80040080891b00628880261765fc003a,
  0x8139690012d880305787d8003201caec00160802be7003c18800616a3dc003603609000080d6d60001e729e8c00341eaca400180800e9b012834803602eda0002a080421f008fc48024043a9400027ed1c0004c084239d000048801a0bfee400580800dd3075fb48186a070e8002066734800420800d79001c3481620ebc700010cc9930008408001993d4448801ea3542c00801460a40004080260b048834801e0818c71000678804407a3800034080002b0f1758800e080d09f001e4c802e0801da70341a0803008153430000c0803e63be6c004208001bb0224c0851c087d84f0000f880ae0817c6500074c801608001372db580805a36387c002c080c0b5001e04801008008e9001b3c8006080018d08002f9058db90090080040f014298801808005c9002c5880980801bd70a9628801c0803979007290802a054a74000208035c3003358804c683520001e,
  0x803ff100273c800e02cbb80028029b68001208001fd080038b00837d00080800647004bac802a0803f650034d080120816eaf0012dc80660800e5d680ce0800408091d9000be88006080061108f64c8032044a98003a08016ed0035dc8126abc198000608008cb0037bc80060800089159570800802bd00004ebfd614004008011fb0034ec800809cac40070081246d00342c80b4695b7401863ffd8005ba0801855040c048004081afa5000ffc80500813f610000d4801c08024f5000a7480320802c2f004b08802808005db1d0208803208018070031e480280800e8f03435c801e080007f080064704ab9900500800565c31b88805808000a3080017510a299001236cd440014a86464011a0800d4f005c088054080357b00791080ea2d8ccc002207117800840802a6b046fb08024165fa8000e080690b00742480ee0887cf700009080065fc57400ae01a11800bc1240d002260806d250004ec802c08037490048d4800a,
  0x80411100d4ec800c080a1870003d4802a080a32b0001c080340800b110a03c88026befc3c000c080028d00f92c801c0802b33027abc812008017e110b4a48014058e4400b208031b10921908038080b495000e0080420832be700006480460806ff50011d080620f90bc0456080179b00188081fe361664000408076850132b48014184f6c00ac073e5400140248bc013c08de47300003c806608c59bf000090802008062d700b4b0802e0641f4002a08012290028e0800696213c001e081819d0001c8809009d6f80002083c0e50006148024080057727f3448004080010123f844804e0801a23002d188006025fd40002085f13d0000c8804e03cfec00040b20bc002608354fb0002a8807c080a8c7002d308026080012515aa3c8012b72aa000760863a8b000024800208021c7000730802a01fbdc021a080017f00ff788078086c0d100016885903bdb38012c0800151834b0080220800ef900f804803c,
  0x8cf29300004c8048052dcc0012081619b0000b0809c079c8800400c8a4805b408ed3000bea0cefc005008017d524fa4c800617bc28004c54a8900078080010108001af027a2100428cb11c00540813987002304801e4bd758005a08003d702ab6480726b2fe0002c0801dc500b398803a0804c8d0029f4800821d684001e9ebf48002467d5c00060080049d02b7008022180001f1a49548030119b5c00080e7dc40016080135d071a60803803a6d0000c080b37d0002f880965cee64002208003c72845988018049218000c080835d0001e0801e080025700713480200803ad5025c0c80d00854a8b00003c8126475f9801da0800bb94d87f481a00802417074c2481b6080dcb70008f881c0044b3800480802b690018a88096ac626c011a080040900dd288018220d88002a0801cb7000924803203c140000c601d98006408c6a0001a,
  0x8009a91065f880342ce05000300800bf5100950802a080016704d34c805a08028bd0213a88008080085f02c4e8805a080285b000cbc809a08000b51abb90803649df340014080bd8f000e84803436beec00120803e77007830805408144c10001c8802a4d51c4006e080011bbc79e8800a080276d01641c803c0800e09009d2c803c08020ed0fa91480240803d1f0061bc808a080e5210013988020bf6fa801da0813ba90002ec81320272e00058083d3003300800779021a5080540805efd014bc880500874180034080023b00db6080720802fed010a94800e081895b000d60805a10315c01960801c8b05c04081400801459043840807c4176a800028b4e1c001e0947edd00002880182bc498000a8cca0c00420800b2900e4c0803c01c63801560484ec000c059ae4003c080254b04a46c802c055ffc0006422858001008061cd00034880b610eb24001268e408002a,
  0x803ca70013f88032081000700021480f0142384005808004c705d084803c08979c0014053fd400666e6a8800ac08000290580e0804a5706ec000408007eb0022bc805a1dc1f0002008003f5070930802808026590f6a80800e1d53dc000404f494002604885000de080f1a50001ac81f20806c5f018fb0843c080194906994880a808084830090a8804e0cef04001e080059f038a908008080c07f0001c08004080a44d002fb8806c5ca4e0006c08009d901594880e00227c800ac080c6cb000150805402af18000208082bd005bf4809608108df0003988012a3d25400180801e171ab1e480060800509cbd90880100368b800300800c5b01fcf880b42deaf00014267ad800f0701af8000a034af4006c044ebc05120d0b2800420800f9501ac74803603dc18005208000831972748020080314300c4e4802a19b7d0004608000c1a449fc8056,
  0x80363703aa3c8048b605940106031878003027b2f80036067e9c0026091a5c9000040803a080135700774c807208005178881f880181bac68004a0800ddb052dbc806c080236300080c81740a1f1400160814cfb0000d8806808032cb00795880460810489000864800c089b18f00003c80080800397080040901825d0072c113b000282b6e0000424b3dd40264074f04030208006231812d0801808004cdce3a80809a080141b00879c804808490090001a4801e08009050d8180808c0800ed5301ad880dc093990006208005cf22217c804808001a502db2c801c08004930da244802a0829255000690804808010b148cfc0803c3415c800b606c5e40022080038f00862880021708f400ac0801b650c63b4801a08000a31e89d8804008006d305d67880084979d8002a08ecbf100002c800a1384b00048137a000008081af0006a0a487406500803229043c7c803c08002c5023ad48076,
  0x9ef82c003208024af0f692880ac080843b0008d0800808018fd0012208030080131905e0c080c00800133080021d0d28c1001c080044900ece8819a081f09d0005ec80e86bf97c00c20802593002600806c081a0c50000b88070020dd80134885be0002e2603ac000608042d300b4a880181ec4980002080048b01c78c805808000711c1b2c80ea080325d000540816e09743d100002480023a80e00028029e50000808001f73a0580800a0803c6500507c80920c3a5800b810d058028408c0c07000070802e01f86c0032082d0fb00035080040800bcb10b978807a5179cc00a606c5e800145682e001120cddf40092042e7800a280ed7400120801e3d04669081cc080010d02fb9880120802921001bfc8036036048000603b52c0038cfb9d400941451c4001e0806c590011888008080029352f5f8808410003b300f2f080662afb9c031e080cdbb00015881aa,
  0xd81d8c000c083927700005c800a0819f7f0007e080960800a8b032c4c8066080006d1038188030836628000c15d950002c08003b30061b880280800d3f03817880d4080092b01b26080540c0ea800f6080062f073a14832e8a4650004a081531d002aa480660800cfb49ea308046b9eca4004e080127d023838807801bca800320817f09000b5c80341c5f84000e252050006c080682d00029880a60800e8f1240a4805c08039eb01331c80a012d20c004e08001f302f7a880c00800f3106db78801e082236f0008ac808c01d81c00120800de50042a08022080d01f00582c801aba965800240802441000ce080a00833bb3000060804a6c0c2c01cc080055d01cd1c80c208000430583f08516081458b001e34801208014a101eca08010081aad3000480802c0339f8006c05a5f00004082049700010880360676d4002a0800e350ed918804e080166900692480060bb7a0007e100001d080008931c915003c,
  0x81604b0000cc803808804910000ac814e080015d2d885081b8b0992000dc08006cd1263d882ea3b500c000c0800a853a98dc803408012472f17a4802a08003df004980807e0800b5d00bcac8014100006117fda48082035778008088b5c800063fae340036094bf75000020807008000b31b8a0080543a6a580024080006d0791d080080847d8500010080280b73f000a412e5e800be08010af008bbc801407c43c00060805579000a1880521c4364003c088240500003c80320802e33005668802231ea8c00bc127fac01ce083ec4500016083f00835707000100804e50134c000a08035c3000ff0807203e3ac004208000970800107038659001e0817a530000b480660800cb30266a080788aecd0007404f2980048534ff80034069f3000120800b1b00387c800e08008590573708012027c8c0076092f4001080d23f0006008007d30c1890800c02e8180026,
  0x113a8400a80c684c00081fdb3c0066080003d071da080a008003fd8e43a0807408014d507284885c40800fa72dc5f0819e0a5e5c00280441840104080044f01d8c4801608122750004b0801408011c301d218803c0c8f5000160800aa90196448012180000708000612565c10066157cec000c0802c9f00bfdc8054080298f08f25c80020603b0007c08000e3013878801a08004490073648046082c4230003488018080be79000378802416b48000f00324600032080d0ff0047a48004b1db6c0056080220f000b188028080503f000438804e585a7400380d011401020801a2f012b68803a080357d076f5c804e1e6528002a080245f070b0c802a0800527002b50803008005ad08007c3003ed1000c033fd800260800cb300eefc81c008011810b3dfc80fe05e85000fa08a4ac50000548002080007f0445d8804203406c00220808ff90014d08006080fa9d00030c80320a4600002204b93c0030,
  0x8054d10049ec805055e1f4008a0800527006fe082106668c001680247f001e60a9dfc00cc080061f0200a48004077ba400264a7d88000a03663c002ada3610006c08a1bb10000788008117bd800100800943082068810a0ea0ec0028270c5400120828747000240805abbee340024080390102f5d4801e0c7158007408161230000a0819c08006fd04a4d881040800f29002aa0811a1ecfac0082020cb800a4ad102003e4a4dcf8006c0801a050059c0800a0e54dc005c0800f07001bac802e080093506b2388048080131900a998800602667c0002086ba110001188034080329f0029d080841048380038613078006603b5cc009608734ed00002080b4080035b06da9880300801cb5000988801c08000b31ea02080360800eef04902c804e0802ccb011e68800802baf800040803173002400803c080008b0b7a08809208059f302eba4804c,
  0x80a7ed00083480a80804bb5002afc800e05f0c0001c0811a3d0009d8804422c700002804f230001805e98000a80800a39251070805a0802c93018f9c82c408027a700b19c8264080004f101a6c80660819f6d00162080380821d790004f0800658e3a40072080164500380080065e438c003c083a35100020c8072081911100012880049dc5f000265f10f4001e08011a1060ba8805403d6a0007602bb6c00200807efb00205c8078080582d024dac801c0800e2700a434801a08013ff0d6508804263ea0400a602c8f8003e080e789000e44802a0845f9b000068804003a3f800141b43d000b8080df3d0026a0801e01f25400260802417048328812a36864c001a08004fd0d1f30800607b8a4000a0a0b900008080041b080085d004361005e147ffc0024080183b08d09c8032080546d023b78804008008831a0aa8803c080e66300138080b6034d9c005e080be15000c188162,
  0xd1093801fe08035810006c480460803fe900576080060be44c003e3f1dc800100803ae10164e8806e4d0354002208017d501b9d880d20801c45047c4c80aa41cce001de70c0740014adb3e4001c0814441000b94803c0801fb500195c803607fce0006208002bd0b4064810606fe10006cbc7e8800300800f67057c18800c080011b0210c0801208018b90347ac800e080007f175a00807e08000c504b6bc80a008006fd1e9dd4803837a07403fc74ee5c004605d630002408122ab000528804408007090152008010048a20001e87e37c00680c0a563000004822208015d7232af0806008013bb001db0802a08069d30002ec8028064b0c001e080ce93000b70801a247c5400100801fbb012aa4800608001190705308096080090727e6c4803c0812dbb0016bc80080638b4000a089c5800de01c2b4005a0800065080006d075559003027e8380048206598001e,
  0x87469f0000f4805a082b8dd000170802e0800f4700c774800e0801ad50630e880041b68d0004a080112d1e5fcc80b2026e080012120ef4002003d70c004e0802ba9000928801e0812d6100032c827c256f7c00280800641006abc80145c985400123bfdc800c408000e3012b40804a794fec017405a40401442a41840004bc2164001a1ae600007c14a8b800840800581003000805408003f528207880ba02da2c02540800dff00157c8030203b1c00102b542c0044037d3c006a03a4a0001e080013d0800281036b4d007e1517e8001808001c902d0d880182ea2f8009e0391ac00b20800f29001c68802cd8ba7000120800e350064b4805e081f741000150805023419000580801fe703a92081560802b69008f94806008001990ecb44805408011a1000f9c809242c54800a20beb757000004806022c81400c00801ab1007544819e,
  0x561f00006c08005a7003738804250fe2c016e13492800a807dec8034402545000060800db70154fc8040193a7c003e08012b90138f8801c080eb000360803ee700153c801411c83400a8171a24001822445c002e08085630012c0804e3e17a4001a0803bd1006650803611473c00221029c0007a08005ad2c02c4806a0812adf00052880fc083e237000600824005b080005a03c33c0002087a173000028801208008ad051cbc800608017770028b88054054130004606720c00020f7ee0011808011fb040bf0805008001070145f08126080e73d0001dc81c608004092166a880505ccc3800346fe3700036023004002c5c7c940048217e74000c080150b002be480160869559000048808c081c283000b00806a8a519c01da052ea80396268944010204a358006e080abd700017c80460800049034da0800e,
  0x685b0040808001611cb3c08006080026b0843fc801a08000c50800137041e01002408051a30041c8801885bef8001e08018d90022f4800a08013af07e168801a2352bc00665aad18002808007570066d8806e08093b3000274803408027190009e480144dda4c0054082d2750000d48048086d60d00008c80520809ef9000ae08048b7db90000e08c334100001c800c334b7c00485cb8ac00427bf8d800ac08000df078ff080ae08086b3000e7c820c0b46d403ae0800b9906bda0803408082bd007de8807e0801ef70c78848002080009703fa48801c080399b003f00804a59372c002a080011508003730323c90036080340f003964800a080021d09d84880547a37900084081f9a90002888176643ec400060812323001930800a0a0921500000c803c07f14c002601ce88002808000c108000ef0f19f90014080249b000a60800a47ffdc00c60800017794a008032270c7c009449bc3c007a0807ea70156808040,
  0x801b2f0017dc803840945400ac07d67c008408695990001bc805c0809221000bec804c080950900146480840801541000e6480c608092b90034808048080068308006f100495101c4080496d0198c885f4080007f050a8080180812337003e90800a08089d1001df48032aabdc8000c4553c0004008000df0138c0800608045ad0190d4801a0800e71050f00801e0a114400469df0f8004801f308000608014210dacac805a964278006e17c15c0048c4abe40066269a50001c074fb8006c0801945001320809805d610002208082c7001044800606cde0000808001e71130b0800a08d42c0038080011b08005fb01b40d005e08005570d28d080c8074bc00070081bf2f0001e0800c08003ad029f58801e08ee3c004808142b500129c80420809b8d000348800c081da0700012080b005a080003c08010870021c8800a080dfb70003b480420801c27001230804a080028d080051b006de501cc0800139029cf482fa,
  0x812a510002c08006955fdc018a49dbe0003618a32c006e373d98012a0ad64c002a3a2f90001ec47cac006c08007bb004efc815e0800fd300ef60822608032f3001a7c8008081cb490016b4801e2be8f800484a841800120801d390007b4801608000c7aa8bd8804e9e3e74004232bcf8012823c788037e1adc64003608010390090d0801008206fb0001b0801e0800b3f6a5bdc80240803e2f05b4dc800c96cffc00245bd55c000601bc00001201fb9c000c08014e3000d4480680818fd700218c802a08000a703fca0804e205e8c0010080059f8cd21c810a08005db0352f0803a03900c017c04174c0016081753d00016880123deccc0038593f84000a0803ff10024f0803c0bc8f8000e1c829c002e01bd2000065e4214002a080195b01b240805662a1fc008801ca1c0074153fc40034,
  0x975aa0004242d6fc0022657d0800c647cf3400f82b4fec009c080146b002d34814808000595745fc8278027c3402f82951f40024080e4550023dc804e080d55f006e70801e080049d032634801a08715090001a0802e08005bf014c94808c2cd83c00128c792800240c51800018793a50009a04596c00140250dc002e23f448003e080003b080004f0ee7b50094080130711019c80a40c60f400640804e9102ccac80aa1071d00016211dc400540801d9f000ad48066080004f039f308002080c81d000454803c08033d300094480c60e14d8015408009ad438b4080a408010030a35f8836a08010b100c7bc80a20807d4d0023a0800e29fc6c0040126f840086080380b011a688012160594003003c7fc006a056fa0002645c65c001c080569b00b2d4803c0801aa708a8f4801808eb009000054807e08002e7012a988050092e3cf000028806c,
  0x80353b0028a48026bea9b0026ed5549c010250ded0008c08000e362595880129f990402220447d001660813d83002154803803e8fc000608000f1a1847880360810f61005144803408142370030fc801801f104001408a510f00002c8030022784003a31ae98009e0801e2f01cedc805e08002d7022770803007d370001e0823ec3000ec480360800aed0b1078804e048f3c004208001c1196fc8811a08137c900012c803e5064f800240a4d50000c080025f025c888090284cd8005842c9d8010408008db00c4a084a80801a05001350815043d1900066082513f0000e48002080606b0005e080220803aa5001ee4805005a2fc00101e7f5c0086babf9000640803c110103088006509184000808008c341174c801c06afa400080800f6700464c802408487400100e031c002692e8b000d21193fc0024038b240012,
  0x265c94003c0419b4000a080ce7d003780803802ec3000060e6e3c0010055d3400020807f6d00022080d00810c4b001a40808c080060714c288801c2905500018080061f77c1c0801e3145a4005c088762300002c804608001a30717c0801205025c00023c5728002e080c07f00279c802c1c5e5c00104468bc005c081fa0300047c806608ea383000040830c389878001c0800dcd023d90811065a1f00004080009d182e98802a081402100012c8002080002908001331fd231001e0ea26c0010024ec4000e2ab4b80010043488007e293ab400a409a39b300001c847e0800b513bef68802c0800481859fc080ca0834e8f00027c800608037a3001fe0800e080060d0044ec80100804eaf028cbc80ae0801085003e288120023358001e062934001a0800251030c08805a02fe24002a0800cf112c7d0800a0807a65003354800e080cb05001060807808012b5001490812a,
  0x573ca00022080008b0811ec806208001998e66d88012080274d000b84803c080038f8d428c802e08b53f900006080060800119080012517819500120cadd0005a02769c002003a5ac00484238ec0010088458d000054803e0ea3d0004e02c8cc00d80800d5501ebfc87982ed57c00c0080011b98551c800c0862ba5000074804c0821fe900009c801e080018d030a68800e24dd9c0042105058000a3bb1ac0002399590000a67d16c00481829f4005a080888500ae188032771724001c0ddd24005c3c5c24000a080030104ce30801e08021c7127bfc8024080127101b90c80600846ab700014480080dcd3c001608073570060f080143761c800180c6aa8000a0806997002e5c8054350f04002407373402941b5e140036080112d33d680805a072f8400200e4c74008a08201230005f88082055d6405a2085ea9f0002b08012,
  0x2354400002080015d078d34805a080071f247a98805e07f3d4000e1fe670000408000c108001cd03a9690078080289703cbe8803c08074b90033c0804e0805b670003fc804808037f70027b4809e08199550005c880e801ac5801c843fa2802d008035a1019f08821c080010708bc208014af9058000c2490a0003c4c3538000aae719400660c0a68002a0803ad50051b4802c06b2fc000c306f4c000c080b56f0001e4802401982c00429690e0001008016a929a540801408008cb014ac8804608082c003008050ef000894807a20e018000c8cf8a0003008197cf0017c0804608047e1044dcc81f41151d401a8080871d000e0481da080312100b9b8812801dde800c408002f9457d10802606ae7c001608001eb092fb8800810f9e8001e0814cd1002174803c0f334c00420e88d0001c035358003c08059bd003300802008003130077c08090,
  0x15913801201b3d08003e08006d9060afc801008bdd4f00003c800ebac640001009132000de08011590172ec81e20800f9500ade0812008032ed010c60802e081cde7000624805c080096b001b94805467df0c001e0822b9d0000e8807e0800fa35af9ec802808002ef365c04829c0267ec0028afca3400180800223080028100eb45003e030c8800425fd9440108166864000a08a9e410000c0800e08000c70312ac800a0905ee3000030801a11ae8c000a08003fb08c8f880300808ac100037880140449c0008a080017f00934480ac08007db7e7a648012cf65700002080e96900187c800608002e70d5be080600abda00022b9ab9407b8035ac4005e0800313006cf080202d7850004e93141400160800db7004c68804e0803bf50637bc8068bb33cc002411728c002a6bfda0000c080023900c118802808228c5000828804e0800a7b010e3c800208090c500b8b8804c,
  0xa69b004aa080226301161c80321451980094076e3000441c6ef8001e08007db55a14c802e080dccf000270804e085aabd00009c80080800b6500751c800442dbcc000808000610d08dc80460801069024a808032041da400b2080a65d00034881b20801a8902482c803608552f5000068800408012fd00bb20801e099fc3900000c80080d2154007208025f9071650805e0278dc05c0121dbc00540800b8d00b18c801e34417000360800b9906277c80040802bf30191ac8042080086900748880020510a4001e080044300db88800c20000073e45c080966255f4000a12780000241ae60800368b0a64000c02c16c0030080002f05fa24c00208b930004c080201d001e7881340c235000d6080103d005cdc80020800e3513b9e0805e0800c0b0027e48038080020957d5d480580968c8900000c801e07ea0800a20b81c400863bde3800e8080036d0951788018,
  0x800ffb0019c880801cf7a800220817d970001bc8012203280009008003594dcca080500800acf6d264080d00800e570016208002d192840022258918002a08007cf002f1c805a0802719000870804e02ae4c0018096dec0012080631700096080180800257a889708012080e93b00165c80600310a400480800a6300182481da080002908004a915d879008c08941d10000d0806008016d9059ab0823e081da400602e95b4005a639fc001561c66bc008c089f1a90000d480488210ec005e05685000020801f97023ce4810c08001e7013a04807e0800455094848804a08014e7000fbc80280a3b35500000c808c1fb99400181a79ec0024b747fc00400800d0179ca1c80068a65b8005c080004f074360801c4928b80074028fc0008802d870007a08046df0149e480a2086878f00005880060800e17062e948066033ca000ac4ed93801020808a8500e9c480ba,
  0x81363f000918800e08003a900577c805a0806f1f00044880700800053080006b7007890666429eac002c0c5a84d00000480480862e090000c4815a0bbf8000120800059032394803c0800305232fd4800216a120000cd9c41800a0080abfd0001c88012080792b003cb48036023cb80054084e4c9000090803e0f3afc003a08001b7096ea0803609abcc700000c803223f4500024a2f4780024080b8cd005b008012080711500160c801005649c001481f1cc006008038c500a954803a0803e0f000ea0817c05108803a20388b402a608043c700ab688004290bb0001e08008591ac10c80060800ae5090588803008108cd0001c880486023b800260237c40082080042d006378801808001eb08002f500e659000c725700001230342c004208001b101e048801e52a91c003c0802011019224800208019510119e080400800b29568860800640fac40020080023b007174804e08083e70004888028,
  0xa335f400cc0852faf0000f4817a28bb3801cc0af020020a08188c50006e48006080004708002a5033cc101ce0800773007254806608009491624c8800608002d7033054809e08041cb00179080960811f050028ac80720800f530ba70080640800bb734f1b8802a06e31c002647dd48004e06f70c004634d9100020268070003001ddd000300750b0000c037e88003cd87a20000408011d100fb2880420c80dc0020080197901567c804208017f305ce3080220803b45022134805a0dc45800325b2224001c08003fd5135c4805c0a24e40076084a5a900016882de0800bf5002e8485324973b800320285c400067867e8000c08017a500be1080161e983400380887dbd000064801e080441700674880660800f6700320c801030000036dd744803cd85c04002a080085311fb20800c0a9d8800500bc258001c429a5000260800d8700295c80a6,
  0xd9a8003b808000c102997080480460800024049bd8004a09b9b400100800557004704800812fb44000a0801091001320803808045bb000a70802808024f50097208030080a2d70002408014080d2fd0004b880d0080294700106880d4080628d000670800a0b54ac00080261ec00400800313215f64800e0819033000770804c080015b00bb98801424aff00030080c7fd001e10814808174010010e080f208003550800409017975011e983f40000ec7ab8400b217f3400018427bf000620800fb3001fe4800c080ac93000484809004678c00a005d5640066080002b052e18817c89f7b000f4196848001a08007ed05c24c804e04aeb800220e96ac00981343d400a608057c50055c8802c080036d0c6f4080904d61a00034080028100c198800208185b10000d4801208070e500f9108016080bc230005948014080680900550c802e080005308004a90d1ee1007e341ed400b0,
  0x472ac00784576e401ce41d2e0004605c3040006080045500de18805408006795d65a080d2cd4e4400020800511201bf8805e08001750b538c800608244d3000b708042783cb400020800cbb0afce880100803ed70030a8800e082520d0001fc803a709248005c0a0480006408005e704a1d880e408011c50200d0800207690c0096080037139b240808a080063d034f1c80d60809a9d00420082b808005b35aab90801e0806c400624c6af00024081997b00078880640804a6b003d80804a080235100c3c48174909944018002b81c003cdc2cd400400800259a1970c803c083196d00033c8006080230300b898801413b1a00064050bc800560800d8100579480ae0390b0001e0518bc003609e9661000008802e0382a4003608008f98308e0801808007c972c2d0805a08072e300084c80080800b032cb1cc800a08013df0406c8803c08001bb9e6e20813e0ce18402d2,
  0x8003f54043dc8012a92810000208018a702536c80160801ec70063c08030d045200038080049308008e1003371000a05538c001e030d20007e0801a4d00627c80060d3248002a152fc400129d58a00050ae8300001c08016450016c8805c080056502aa3080fa10098c027608000bf080010d2b02f1001202b2e4002a080bdcd0006188014aaa9b0003008211f700161080d208043e7000e2c800a0800107030c4880020be67c001e080043f08007c900363900701b07f8006256557c0300080a6cf000cc4800a058080001a0704d400040881d6f0000548006037f38004e0817f350023c4804208000a3082968803202b454000617be88000a08001c90756cc800804bfec000a3b8830006c0800f53225b28800e168c8c000601de70003a156414008c080062f4824bc80e208e6b5b000060846a02b9ac005a1115a800c4080151f010b308032,
  0x80017f38a108802604735c000621c530000433f5580014021ee0000a080074f03917480b6080319101aea0807208003ad07985c80546c8f6c0070080463d003cb4800c076d34027e08000890bc3e080180379f00024b8dff80040080181d023ec88102080a11b0009fc83f285bac0000606bd5c001008024dd009714806008013eb00b3c4800803bd6400847fd53c00b808013910025ec8006a169400002080033522443480ee0800065243f60801402a0f80166080057700ce64804802c7cc006c08048550028448032080089f0100a080400809bb100afe0816e053c4c003808002d706037c8018080235300fa54800605b8c800aeb4aff4001814714c000a0bbb1800080e1d48005e120dec00060587a00044080438d014198805a0b3eb4007e0c65f8047a080059f003b9c800a38c8e000620ab8440004,
  0x8061570002e080409cf5a0000e1fac4400660a751c7000008801008076db00f258814c0f3b00001087bca0002a08029870080ac803c03b7cc00500801c73007c4c80121142f0000c0805147003098800c4109e001a208039b30132cc809e080035b3e77a080f00b864000340803347000d98800e0ae2ec004608045550303308018080a5a900018080200823c000641e7d2802a8080d68018a083610700005480ae400ae80098080033b7a820880160800649086cdc801402ca940030d02c94001c080aea7000804800685743000180226e000200dcbe0002a0350240070145d1c0158080177b16fdd48064a591d402b4080a3c7000424802a081619f001c7880640853495000090804e07d9c4000e027cc80028080412104018880080801931079c188024080092500a250807e080030122117481b40800761002f1c819eb264d00024,
  0x1025ac0012a1ee48000c08001fd0582f08062080092b002fcc804c151b6c0162081604f001cb08192086009d00003c8096080353b047220800c08005290bffe8801a08022bd08da3c80a05f7dec002c05791c00160800aab017b50806c0802329000df8801403959000de080014b00b8f4803628bf58003c0807aa1000d1080360803b23001ebc8046080094fd96698806008201e9000108801408001a508003d103bf310018080010f01172080c647138c002a080e7e900068080580801d4b000e1081e833c40001a40d0e28011831e2b8006e25b22400160802e8500078080a208041cb002d0c804208415750001f880600800829004ed880441054d0001e03b134001208023c50a5f508028080001160e640802008044bd00a880806a8a9ccc0056080005308180081e6084a1310000dc818aa676a00012080155f250a048168080109101592480f008000fb0219cc82400801f49001ca4802c07a644002a,
  0x8003a100cb70806205a3dc00fc02a47c017e08e3dad00004880ce08004252cc15c801e03ed80001008001eb00b2e0800608066b50040ec807804bb7c0032080010100e60081fc0439f8007a0712640142025bf00044626e4800349be4a00012081c4390003fc809608001e701077080080800829005240800c023b18000c0429d0001c4a48b8008008000a308001c10aed1901605f73780360080abbb0002b8802c137500003c0800fa101b6f8804201a59c00064d6db800280801499003a9880446bb42000040801b410025c8803e080f85900083c801008000a706f66c8036080f4250001b0800e02722400d60803aeb000498800220c96c02ac903bcc00180563a4001608000130efa30803636099c011c0800d3f01ae6c824421c5ac000259f6e000180811b21000170800a0800a210186e480140801079002054815601b0f800be,
  0x802359001190801e01c634000c080023908dcd480180801499052d0c81d43a7d9400be02b2d8008c0801bef00197081ec0802afb0023a8805a08009f500226482d0bf73ac00120802b550005808016081720300228c8030080663b009234802603711800460a23b4005a19a208002a080625100426c800608005e71adf1880320802e6f00883c801608000e9080046902ed89004e0803c5b0007ec807a0800dbd008098803c5d949000be409494019810749c03620800493004d00805808013450db03080140800335014e488034080006d08005a7042241000e6ec3a40022080c1cd002160808008002e73061a080d003474002b40bf6080018d19888001208017b900a6dc80700846b6b0001448006100000d9eb30880800809d31006278800408019db074fd0802a08193c003208039010551388094056cd0002697ed34005211afc000b0080a229008e60802299bb440098033184002e,
  0x12cf6c0014083047f000164801c0807e7d001134802608002bd00b9f0802aa9591400843d8a34001208549001660800fa3007d6480441502240088b09afc0012080259701555881fa044864004808006df9fadbc80b2206940002c04464801ce080187d0fc4dc81d4a8655c00fc0800829002b4c807e08005ab15a130800a08070ed0003fc800c080046309acd4808a033f90003c08005111c897880120802ba3002d248084afb414004a0dc948000a08004d500bae480120271800030080007f28776080322a2f9c01a808050710140348032bede4801a20c9474001a045890019c0800dfd00a39881e203035c001c08017cb002364806e0800823003e80801c222af80018080465d03295880606e03880054080ca7300315080080800bdd05a32080b408038cf0005c8803408020c305fa9081140801cf3023ad8806608001f34726748014080316d01534c8012,
  0x8000d337fb84801408010c911b09c80184847b4003ca269ac001c38688c00c80800e27001504809a08000431095c080a402da8800de08010a502047c80c00800d2103df0c812a07e6a80026033f5c00280800a6710eb1c801a0253b8005a08233a10000a48040080016f13578c80cc08018b90081b480303ac4c4004a0812dbb003ad88060080179b0104c8805808042070031f8806e267f740010155274004a080164f003008803408722230000f08066080010d04350c853a08007db096870812603ec6400621fe2e000c408008150111a8803e080046301ed3480520d5df8000c01c4a0002602fe8400283eb59c00560868569000068800608a9d1500004480300cfd4c002a09d868001808000c11b34a8802a4256e400783f1d6c00f408004eb04784480e4080da09000a5c808c0c715c007e0800abd0949a0800608050ed0138a4805e080a2f7001758807e,
  0x80064182c64481385c423400260800b29001a08812c0802abb00224080fa080294700081c80ea0801ef700202880de0b21ac023008025ab0d184c801c0238ec003e08025cf062608800a01fb9c002c0801ad7001154802808000650eb734807a4bf20800820800ddb007b0c80b40808861003a5c8084080a1410009548002a6760000601192c000780801fa5064a5080489ea44000480c0ef000ee0800c7354fa1484a408003731155e480480804be90188f480240641c40014025804002a028ca800360bd5cc001e08001cf0dfaf0807808007c300962080a0496f2000740801f4b001388800c097760001e02ad0c0030093db40016080085d00f4f880b613ad4c004008001c900a9a4806644c82000f8206690001808000bfcdbec080c428d988030c080025901056080d201b3fc003810c1b40022080031d1dd8888014080041943f360800a,
  0x800089080025701ad3100180800a3d41be6080089bf05000720deb7400965140c0002408023b10011f8809a17c4fc005401cf2c015e033620006a0207e4001a08002ef0abce8806c0801a11007e8081960440940014c54f1c0078089208700004c8058080332f00294c80204ba69400242ae054000a08003f50b80b0800e094b47100002c808208000f1029190806e626e4c0064106f8c00e008004bda2a8ec82a43a523400260803c1101f528802e0a4afc00180800af101debc806e0800071106810809c0802f81013d68801018a1b800420800595003bc4800c0800de705d02480120800dab0602e8801e56edac00024f52d8000a01fee4000c26e9d4004e0801039001050800c0802e3f08ddc88056080766f00ef2480160697e0016a0806e8100e734816c75ff3c002022bb540012908db0002a08002f503325c80820348780012,
  0x17e314002c52f1a400a6037578015208003b301415c8016048cd8002082dc6800160800f43017f4c801e05c730008a2bcd940062081e5bd0011a881cc080020b5b3b0080840802da1001c08801a8edc0c00b4891e5c04b468688c004808022f70650ac801a080015b032870801604809c006e07f9d800340800427513b40800605ab0400300800eef05e0bc8002080041b0617b080900800175063f70801e0802a1d09e97480063d0f1800121e7f7c009a12573000240801bef01819880860801d53004004808e08066010016e08068085eb00006a48a3c00b20817b99001260800c08004c12f0bf8809c9152d0006808024c5020cc08306b4f4f4004c915cb400ba074a1802580800a850b47f881f208002ef4e9294800e080023b065f988016044d3c00081e24bc0088080157d001d64808c080376100d474806608066c5000c08801c,
  0x36c9c00920800493151bf884c608011050086c4800814771c007811ef9c001008071c30019a48074157bc40058080031d08436c80960800ec34d96e880862c52bc02b8081c79f0009f48060082fb550001c480060800b7b00e060800c2853f8001008003770efdd880360bb7dc003c2be53400240817add0002f4803c0811d2500087c80060802b9700b3e880240827bbd0000f0805a08006d3023ab480300512940036136290001e0801e250bc9ac803208000591b09508012d2422c00040800b2307050c80060800b2d1b3bb880502d1838007c29b380000607344c00020805a9d0128f0804e08000c72a5c24827a0809d6100432081700801087189500807614aa8c02c608006cd005ca8803413f4a001c20d4cf4014608006c5ac3e70804003d53000080800067080023b050c81003c2a06e8000a08000350c588c801208039a7001290802c080b8bd000aa8801e080092300197c8058,
  0x80153d002118808c080a9bb000a708400080f10003237d0bc00580813ea10000b4804408016d900406c804c9a95240030080083f8d66cc8012080075102bbd8804a0863b9500002c80f6062c78000c0c8d8001b6080004f08000ef1461950034080067f393c848024080123100156c800e081d311000bf8804c08002e3231390802c2e71b8002e99c90c000608009e30326d0805072a810001c083cc1d000108802613e034003608002cf180820804c037cf800c2395df4001c08007f70596c482c602db80004c08003e502bc0881801102c802c4496ce000300800593007200802431e70800260840fed000304801c08021730669cc809e0f57b800185a8b2800700809ce90005b88054081b27b000240800e08016250776fc8048025d8400102b4d3c001408c803f000064800c09f3dc00421da37000240450e80028080130d0c538880080ca8880046,
  0x3db908008e87e3dc0024080050b0033cc804a08ac200024cc6118005a08053b90099d4800a08000b5024090806e0a0ce4008e0801b9d11cfe8807e0456840086029a70008a213784000a0822483000348803e03a72400281c5bf4004808003370958ec805a080279b00226880cc0801f5103654080e6026fe402620800653019770800c1d9fe8001431e890008e685aac004e14ea8801680801ab9005988805c4991900096027094010e0803a5b02a2c88174be150000d002c5e0000234c71400e20aa5c800146f1f30001c08005bf0034c8803608037a9068b2c804e0800683009e7080083cd7600022050b5c00240d0fa4003808007e11f31d4801208003350800581004f0100c4048ca8003608010933287ac801418b33c005208005650125408030b90760006615b0dc003ccf426c01da,
  0x1948740014949c54006a08000598caba080122082cc00240805171013fd4806617d3d800021c6eec004808b528f0000a4805e23a2880018080189b00d8d88030268158000c07af7000a8080d06f000d2080aaca79840028081eac00a80803307058f14803c08001eb080057700dd3503b00fe924012a08000c1089d00803002fca0003e080830b00607c801237700000360ecb54000608003f11a7b188016080018d08003f503e095010e08002cf05604080a208121d90000e4808c080d20d00304c802802e134005c02ea7400f401df7c00020809185002710803c4be858003c08003a9034d0080301ad320007008006b902814080bc0818d6d0001d881600800eef0082c881920802735009e048008080079d01acfc831e0803d91007628806608008db0d16b480300c06ec005208397ff00016880305bb1c800020ddd7400120d2340001e16900c0036,
  0x801c3d0018488030080015122c7e8806c0a920000a203bed4002603a490004003e430007e08038ff060294800e0722c801e6a3033c00723229d8000645541c003404d01c006c67cb0c003c08001b701356c828408001157ec61482880801541081f74801c088a940018080a12f00dc2c80145ce484006c0804ac500175c801201fac0002e087f9c00420812faf00186080680801475005bd08004053478003c0803865001170805408013690163f880bc092d1000400801fe7001bf0800e080618b00838c8082080089f0193b080180800dc70c79e0803c2851c8008408020ed05c8e0804442c9b8005203b4cc0150296724045e0802c2f001d088006083d7f500004480180801aab003904801008011ef0173c4800e080089b0025a08004083bc80006080115f2186f480e02282cc00120804b85001298812c080005303bfb0c1f2080010101196c8028,
  0x8027b9002f4c805c08032e9001d6c8010080011901acac8002b1f99800961bc154004c093bec500000c803c08021b50006fc803808045d90008cc803a08005ad041b0880560800ed52845948072083203b0007b8802e08002b308006f1007855005029e46c001e080063d081b20809a080314500a7dc8056209e40032a082818900065c81aa08087f700140881e60800d1f0444bc807c3da88c00240224ac005a08003e50045d88018080011501b318803808006d9095c68803a0aa754002a080021da70df0806c29f358009c08000710224a0801a96959c00ca0805fc500055880060801db7007d348042080025900b3b8800615f0540048080141b0029ac800608013eb0076e0801a295aec003a08af180012030ad400088649d400283df65c00ce0802ec100fec8805414fab001c64bad4c00260f00280028c2b39800020801039009e44803002416c000a080340f002fd0800c,
  0x80028703c198804e08001cd22466480260800dfd020c608070080025f005d0080060cc68400020802ccf00091080220ee1ac0008080232700732480520ed258007809b8dfd000018806c892cb000d208008bf001ee480240a34dc04aa08008cb002e5080306625b0003e0808911000cec801e080283d001238801608002811caae480441384fc004e080098f241eb881800803c43026a5880420808491000bcc803411c58c001e080025908002b3006061000c0810715002dd8803808062ad004498800a4ffac400322a7060001201ca8c011a026f4800460fa884004a0800f431462d88082080322900093c805008020a1001384800a080010d0146108012081416700054c804e081f85f0004b081c4080078b003988812a06ab6c00e602ca8800c67c26a403ca08009770166088024080166916056080300800be11f200080420936c6d00000c801eb8c1400050080359b00f02080180802479018ef08046,
  0x58f878001a08000e905300c806408029bf02f10c80260800c2f9c5080801008001c1014760808a0829dcd0001bc80245d8de40024080307d002964800608005573f831080181e798004dc097148007808002f900dd7880161acebc0062042ad80070080002b0800043077f89001212c1ec000208003970fb7208054080008b08000a38c89e9003003cc6800ac08000b333a080804431ece8001e08009d9008c84801008242cb000174800c6d30bc00a8080db55000354801e0805d5b0084788018557d480030080317f000f78803608025010666b4803808019ed000e9c80b2d96e78041c080c0b50032f0823a0227a4011a0800049088528802e03c14400560694c0008a069464001602910000bc09f27cf0000088016d2441c000e5776400024369928001c080109d01d640803073d8e0002a6d70dc001208000470441d8802c160510004008229f30000908024,
  0x800f0b2cfabc801c08039910032648018257ab4006c0803f3d00057c82420800a9f0a5fa0800c0847cb30002c8800c08374f500061080040800bcf0327d8800e080998500f394802e080630501e21080240f8da80056021304001808eeb1100002c800628eb0000460801ca5000c6c8012141330008408c62810000788014182fe0000a0800f53012f84807a9d559802e2764bac030c08016750040c48012080143b03b468808208003df02258480060802e0304d928805004c178006a0803ba70006cc800c06951c002a080005308001751d9d790030080616f01a23880c604752c000e460b20005804aaf0001255c56c000c02c784000c49a7fc00600811f0b0015548096b957d000081970e0001002400000740efd58001c1e53a00032080fef3001424802808034910158ac800c08541330001a4801808ef9ab000024802c2eaf9c00d203b3980010,
  0xbaa5cc00660804d0f002610806c17239800a418427000040800a8570cab8803e55f76c0054081aadf00023c803a080021d008310800638a65400180801df9002acc806e051b4800160803c85005b4480da0806dc1002398801c080018503c5a080c006222000440800e9b02055882ca111b44029e0806731002c2880080b6d5d7000008800a082f1f10001448032035740003a080017b02090481b00854cb500006c803e0801039012550809a3a41b4000e02b760004208eb07500003480a008000c1080017f03a9ed005c08008c3007bd480220809c9d00e5208032902f5c004c88d8bc008015df0c00dcb2e87c00ce0860efb00029080108dbc10008408008330034c880f8032488004e0800fe911e0ac80f00d207c01c6080149f00aa7080da08034630017d480580800fb500153c8002966bf800401535e800ec080be75002f3081ea3643a4005008001b702ed74800c,
  0x8190cf0000e880124143a4008ebd253800b408003ad00531081280800151046820806c080058105e1388004084f1570000c08014496cd8005a080cb7100028c80e20800f670083a080ea0803fcd000ccc803008024850017ac8026080018d01b220802a1a84d40028424c4400fc0709bc03726d36e0000e0803605000e54801e7bd7c800e89baca8000e0801b730014d480120801633014af8803008118cf000b688028c3fe8800620a212400180805761000fa480120be190009603488c002223c700001a02ea54003408012b900492c803842752c0036248f98042c08000ef035a7080122afa4c001608019790041a0803c08044f90304f8800c0802b3f02055080240802911003078801e08008213adafc80020816d29000e3880b4bb77e002c80800443008a30809204726c0024084ec6d0000d4800a49d0d0003808014b731a1a0805402e5f8002e,
  0x8001eb010d60802a021db4003a02f23800260838189000044805e03beb00012a96b54003208001b10218188004080044919dc40806008009e31c0980804401f76800220297b40050409c5403a0087959b00003c80ea080049d1a73008056080080f03c88480c00d80c401e64d8658017408001bb03e9e080360800a7f0064fc80120800f070013f08052167a5400180dcd4c001e082a3a9000180800608008bf002b8c8062092a079000010804c080188f0b5848808408353dd0000f0802c0800fad04a7588054458770000a0800f0b00acec803c080f21d001134801808004090110ac807a08008710061a080a00fe5e00054373a58000c0801051002760806e154064009a08000b304203080729a0b0c00920801c4f00437880402554f800b6080024b38732c81620edc28009a089932300006c801e4eb95800063356f4003c08027c5061c448206c1c65800c0,
  0x801f9902ae1c8060a7f42400480802ff503816c802a080062b027750804825686000f008000430507008068080079f17dd3084a83d4820003c0813b95000258800201f58c003408a402f000054801e04314000620bb0f400344e5cf4007808000e30980f4801a6fed7001e40816b9b0002e8804e0702b4003e0daa1000600cd910000a063024002a0e22a80012080061f420fcc800e0825c43000538800408223190002a080e60472e40132427c70001e080c07f0009648054105d340694080064d0a5dbc80140de824002e0808675000ae0800c0800257084918800801c648009a080060d5530748008080011512550c80461c8d380026b36024000a08008f500a788800e0805b87005a9480100801241052df48018081267f00020480a21224a800920800dbd0cf01c8046037c080012083b5fd000444800c2193b400784cf5cc006e,
  0x3f2ec000c080047f0bbea4801e30d0b800666c6ecc0010259674003e02dd70001e7467ec002208000c1043b3080a8080008913aca0803008000ad08002830a35c1004808000df0c735080b4080088300d6c880c6129864004a08001d324ecc88042ae1eec00126cfd000006035b64001c0801a2100132c800c2afa5c001a25201000040801a23052d5880183dd1a800fc0800f0d4d1fc08030083034d0004208098094ed0003c080007108001c9107ae90022053eec002c0801ca50009f4804807100c04f8080de3d003e74801e0802159044d2083ac080029502e3c8800215b4640006ad53b80030080136d007a388010c378180024160530000e080007f08005e7033eed001205a110001c04b168008c0800a7b04c220800c08004090101c8800a1a43e40012080006122f470803c0802225018b288032081b14b00008c803a081040b000480802008aac00016,
  0xa2edb8006008476770000588006082e2050004ac80b208038e10132788020080020b45890880600801c3d1ab418806405fdc0004808003f5444ff08078080001708001e70d98c1407a15001400100803b5f02001c804408c4a4016e0800b8903044880fa5895fc0162080023b0f6ab0800c0807db70023288062421e74000408002ab0bf7e48026905ce00030080b1b900160080b42c3708000a08001fd01ddb482540708d4013c14768400500802d6501354c81f80824583000454801c4d232c00482a366c000608005c910e00080840830cf10002b880120a73dc00bca41b24005a08019ed00cf38807e06f1c400040352a4000e0ba808000c08000a701ac5080e20805f3301d22c805017b63c00760490e000e0082f8d30003e08052053934003622293000180800fad000f6080080a82f000720d7624013e0800c6d09df90813c08013c300997882c6,
  0x800d796fa0a48036086575900015082b208005a7002f7c80260801da50e6ba08006081a08d0007b4801608007b5003e5880fc8170b000d404b628001808050ef0117f8805208002393d51448002069610003c035f18003c0800e7509d8408066557524001c03e40c013808005bf30221480ce0802173001bd080720802db3003604804ea6bbb000240342f800180800dd508f87880e85a7608001a0800bc3055dfc8018080dc4900016480b465635400a8180001144f144802a5b2998001008000ad28642880320801b6500e59c807813c784008a0814add0001d0802241433c006c045d4400302717c4002a080001d080002925e72101d608c268300008c81380800a21013ec480280bfe2c00260238e802620f3e1c003608000ef080015b023059001815ade8005a10986c009609f55800c20bfac4004c0800d0312e21480200815db700010480300c1be2500000481da,
  0x8000c103ffb88018083f685000038802a080b57300071c806c07c15401000800d8502aec4808002caf4001e0664a0000a1afc0400802f86cc002a031fe8003a08003fd016c74800207f840000c080b791000338803a1ae7c400980202b400540588dc032e08008f5004500836808002570476b0801804e80000160809409001f2c803e080092f080098f001829006a08000590533dc800624c2b8004415e090001e081427500022c80460803a510443e8806e39ad54003408001c900a314803870d8ac000402a7140024051dec0072080d4dd00054080181f371002e81de440004802e0500006c26f6400260800071a1e648802e8eb8c400140800b9b0087448060038144001209ad90011a029a0403000805dd30041bc8070080050b0036248020081304b000ac4804c080771b00089480420805245002e80800814fcf0003a,
  0x8c8fb300008880160800b0300321c808a0b2308002408022b710a610806801d780003c080059501fad883e4100015d0db04082d6080266f0b9d948004096ef4001807e594001e080125f04c0208008a840d0003c0881355000118800a3aef6c0008080933b00019c800a1d17200006080246b0dec3c8006081ce7f000168806e0801db3003aac805a080089b021098801c331c80000208d37e700001480220801d2113c398803009182bb000018807408070870016108054080c2a7000148800a08050a1008454804e0806fb50045d880300802e9300a008801a081ed21000284810008003d10a3944801e08051b9033d38800c08011811fc53080441f1b4800dc08001f30310b0810ed4088c05ae080160701a7b880040f9390002c0801d89001718805208002ef008574801a080002b080051114a141003c0278f800160806d0d001c8c802a2bcab8001807b1f800060e210400380a954c004e0802195006f808024,
  0xb320080012080be150006248002080749b004c3080ae05f6d4000c2703bc003a1523280014021440004c0565f8003c08002dd034d7080740800727012bd8801c3f7e900056087c9f300004c80040f8b44005408005bf14a84c801acc6f800048085e5f500005080580c744000201dd80000a227009400b429753c02a4046944010e0a833000b602321c0012080483d01af6080600800373c895a080300800067080085f02a7410094122b680002089643700001c806602955800d8080071f031a388022829a7c002c106e1c007208001df02d238800a04c41c000cb319e4000e0bed50004218719c007835e57c0042084475b00011880760940a400140e0864002a0800251008ed0804048fe700036080ac2700108c800208004c1c320808030bbda20002207df7c0030062d5402d2,
  0x2b4c34006c0800fe93d0f2c813439892c017808010c9081f6c801477640401860b2cd0000427ae780032081737d00059c806a08007c9011a9080080800281008ea0812c0800509078608814a08064270033bc800a0800a93059520808408165650000d880c60811563000e34802a0800599566dd880140c6130004208182cf001d9c819001bc9c009808054f7024d64812a08065530084a880180583c803560802209149354800470bd14001e679d88004409c040001c08015370031688018080078b8722c88080b591180030080f27700365880280828a8006e2ae7ec00d2272f4800361f8284005a09ebb801383c29a800040800a63372bd080020b8e5c001608038c50025e0804e08002510122dc802a08036b9002d90805a0e1024004e33b76003ec0302a8011e380000352880c82520baa08003074fc2800241f4f400024,
  0xd47d6001600e47e001fa02496400d677280000060804c2102afe4802c02854c00720f87b800bad5887c00a8080249b01a7448120602a5c01061b694800060325ec00c8082684b00014c800408000b30b505c8044080a715000a3c80123510c800040801d75000c9080620801247008584809a156e28003608017410055bc8240080b449004f4482d00809faf00066c804e099db000240366d8000e03ba14006c3006ec00400b904c00060803c1f0008e88026087c4dd00004c803603d2d0006008005038f851080cc283808003c062620004808001613d43b0822e08061cd000de48042082a3df0000d0803c913af8002a080014b09de04808e11a61800205fc7f8002401c700001c01bee801940462200010081a7f1000a8080141b35f800164b7cec00f80862f7d00002c807008018350024cc8084,
  0x8005cf0aa6188012080109301353480880804b3b021e7c82600804087002c6c839a0800869008c70804a0805f7b0024c4802a4ec2a80096258a3c002a01c9d8003c08044bf002410804c08070510037f880904e43f8000608005b3020de4807408004c10064e4805a1a9f90002e1a91cc002a081bd5d0000c080300800e87003a20808008008ef004de0802a08000f102eff4803c05170c000a080051b00690080b40226c8002a0800b8900450c803e1e5248006a0800d8d0024cc8032035570009408000fb01f758805408024d7000fc08020080009d08001b70ac481015a0cf06c02c008003fb0071ec804e2a4010003c0811fcf000c3880280800e570040f8803c08000a703d6508006081c621000084803e0816c61000758801e08085ff00274c80de080a291003cb0805211c034007408000a3080028301b27500168bc008004e486da4006e08001c108004070175c1001608007e102369480380808f2d00064c802208000972202608140,
  0x54dc0004008000470342c080380805cdd00157080460804a5700db84801255782000061512fc001816eda4003c08064c1003f24804e085c65f0000f0801808008e1002220801a07bb7400462dc4e0004808060530003f0803e085963b00004c8006036718005408000c1080038b03f5610024b639d80052020f34001e0800761170bf8802499ed30000e080c7a5000134804231e6700088080024b1801808032a98e3c0036080049d255c50817405ccd805980856be10002b88038082388b0003f880048f61600012089128b0000b4801e080009d1abbc0817aae3a1400980806859000244800c082fc090000ec801c033d74000c932904004208025e1013d10806801f8a0001c2a7218000e088bcc100007c80f61626a000460802f830006cc802c0800a39056f3c802232ad08000e08022ed0c264480102f46b400242f6d9c006e080201b00bd288060,
  0x857e9b0000d8801e08009710027b4802a3825d8001ab0343400123d0f30009a0802a89009f0c807809b744100000c81ce0802c41020af0809c0e2248015e0b4ba40082080e0f9000d9882940469b002e20801f0f000f6c800201ea28002a08088cf0034cc800c03eaa40036080096b002270800408004630458b880324b854c00300836b65000064804e8e39a8003c08020fb0100d080044736e80026081b02500008c803a080eb09001d58806605cdb4008c0803f6701c3cc807c31bf54000827343c001608006d3016950816408c1d7d000028801625590c00740802905000e1481a40809c2300043484a208003fb006b28800608012cd03366c80620a7b281000008806008006f701df98808222d61c0006084025b000528803208007eb00215c8058024984001e0800427008238807a080006b08000e3026c8d00121467a000ca02d4ec004e0800257006210801408004812c57388024,
  0x802c2300469c80120804d2f00d018807e2ed20c00285335ec0006134040001e09d9a7300000c80900830be9000084801a11dc50008a080080526693c85081294a400720800133a6c6f8805008314690000f881f00806989000e88800e080730d0020d4801c0362dc001e2035380048161c580030080ce15001ea8801e46dbbc000cd77d2c0032081814f0002b0810008004e102da5080c80802bf3003020802a2c8f7c00484eef8c00280800167013a04801a0f930800720800aab004ce4801e080010f011ab880247dc530003408020e30168a8802a3c40a40074080e431002c24801e14aeb0005208121930006b480d45528a402b208011470c6580800a233a6c001208023d500f1088008080696500b158801e5eec8c004008007bb563acc80264d6a1000285c50e0000608059210007a48014086e15300014c803c303134002405374c003a,
  0x8f19c00621757b0000a08043cf01d874800c08006550053ac8018080094d00b63480d2049ef002a8acfea001cc080ecbf000c48800e083caf900010c80160805a0d00078080ea0adf4c003008029ab0023048030080ab71000f3c80a4d83b7400040749f4005c1c23d4004e086cf4100006880240805beb01f100803635e37c007017eddc000203ab500028083010900012080320801ec100081480b411122c00420800a570698508036080a1e30062b480060810c4b0013288022082600f00015c80560743a8005a0829f5d00088c8042a9b350000a1248cc006c080013d0233f480a272c840045c085cab3000078806848fc98002e08031ff005ab4800e258740002e30a854012e086373300008880940398a0000808005cb02c9b080787395e000fab7fe64003e087bdd5000050810208034d3000cec8084081d3770001f4805208002c5006e408002,
  0x24cda00016080545f01c0d48012a3f71000360800c07405e7c800c08008f963497480140800a8529a1248024085ad37000244802a4b8f180064080002b08001af06e701013420cfd801a408029e90063b0827a02ba7c000e02fb4000160801da704077c802c03ffbc004c100004709f27c808a08053150046b0802008038a70028f0804e080172701777c80964caf3800060801b6b006c0482f82515ec00060801a89001e008012081173b00050480782acd2c0024033da40032080009701a4408076879e6400788e69ec001a01efd0018c08000658014a8822208043ed00e2f48250062844001408015110345d48030258334003a32a4c8002c5ad420000a081d965000f5480500802b8d015bd4802e080003d080035f06a351003208015bb008dbc8046080023b00fa20800660c024001e666fa800c243190c016e21fbc8005e080018d01db74804808004fd070a1c803c,
  0x19a98001e09262c00663b3b70000c3962f8012ca7470000a80800815035cf08690c1ab1000e446dc4800227055ac000808024c50709f48004085cce300017480060800107080038b02922100480805e07000630801a1727ec000a080013d26cbc880545f4ae000240881d910000a88006c6f1bc00120801ad70153788002084425100005c80220800edb0193e080b6154b7c007c080808d0018e48042080070991e58880b6169b8c0048660e840004081d9b3001224811008020ef13f754801c10446c000608191b9000090801891512000380806a3d011930805a83663c00886bd6cc002a08002b3027e88806c08000a708001f305ba4102b20804d9b0025bc815208044bd018fb88214080002b080008b05703100de08849ad00005480d20801a230842708044080011b026098800c08013d9001cf080344d0b6800324f172c00128fba20000c03d958003c7da7700018,
  0x8751490000bc803c080138100434c80060802e39004630800a2d212400207f6804004608001cd00a5f080544ae0c8002c08028c10007f0802236bc04004e080029302715080a80800fbb02b9e08068341bf000dc0667c800060801a35060b04800227c38800660803eff00acfc801002b9d4001404a48c002a082513f0000a080280800a9726b830802a0806341005db48042080035b8b2bb888160820365000114805468001c00262152280034288e1000260801f1b004a74800449f254003c02451c001e0f49f800620220b4006608162550000b8806001d2180030080011b080027703ecc9000404daf0002008005c9003b5080060800b9b0156948012083ea7f0001c08006081604b00034480300d4cfc0012080010f6950508012080007f05701480160805e13002760806e102df4002808001cf08006bb00d855003e1cacf800240352d0002401a0c80018,
  0x8004ff0e890080060216dc00be09e152f000018801eadc82c000208018fd003fe8800a080313900a53c802a0804327015ed0803008027ef00bc70801e183684005c21261400b201beb800f0465ca800d408afe1300007080640802947001ff8805c0584f0008208007b57f7c4c805608075e5002260838203d1ac00b42abe140024100004924746480260e9960028c0800827334ae88006116bec00080800bb72c4d6c803401cd7c002cadf4a40012173138000c081ce8b0017308022080703900a554801a0549f800240db65000040ffbe800ce030c14000408007e100e5bc80260525e80046080f8ab0011f4803808021d7009d2481600391d4018e080008b05ce60805e080004f15558c808c097394057608001cf0924a0800c0a91a75000008802e5713440042445de8001270733400800828ca500017c80166781980032,
  0x3b0b080098080690d00b8e880c40800c6d8b7c7080c616572c00202ae66c00900804e91000de4803a080169f03915080b608006653d224480240800cbb0060a480ac08c669b000054811a08001d3065b5080c208064f7000bec801e080548f00239080520807969002c4c803e0801c130033d081f00800f0b01b630807e143964001e0289080038405268001c08007cf067ef080140824b3300078880060fa0fc016e080010d08001850e79a1002a052144003c9773d402080802bf903b2bc80260de788008a025a54002e08043f9000b888036080062b4d2fa4801a08031a9008df880060801afb1bfd3c80520811e3d000108801e080305900bed4806208011ef005578809a4837d400a80804ac50126b48134b5b1fc03420afa4800b80ea1f8000e080020b3751ac801c8afb4c003c7d2ddc000c08003f502c79c80440803eef000e9c80cc0f0574003c080332500086c81c29eea98006c,
  0x800125080031d00e809001810000291f0ae880240801421092d60806c0800d8d00a9c88038307cd8000a080f3c100261c804408168d10002d4806c080f7630024a480340807a5900c894803c05555400200968b4005e0800c41143bc881a00800d55001c58851a10f6bc0020080010f080036d013bd50024171d34002e08001195382f0801a080cee700204480040e7fb4002608000830532a8800604d324002228519800380201c80082035c4c007e08006a316ace880a4081195f000260808e028b5400180804d2f00627c80860801a230082b880ca080285b0051548014023a14003a08aa8a3000018805c0808f450006e0803008001d3050080801007a160007e037b54008a1b9ab0007e0305dc0116080201109984880580803121002148800808007cd005828807c0800b511497f0802a097b153000024807e1af5e0006226455400ac76983c0120b5cfa400aa330f7001e4,
  0x15a17c0066080024107b048808c08003cb092fe0820a01e1dc003c080ef9b0065d4804208000c108ffb08004080098f0261a88006080d43b0084b480c02e746c001e6c53400096021534000c08082330077f4800c7cba5c0024028c440036041070007e08b47ff00003c8062080006b0924d0816ca63638002081c1780006019d84003c3a433c007852dd3400e4128434023444d25401c8080554f01448c801606e7a80014080033b05eb508046081f4ed0000b480543f1e9c005a080637d000468805408250010000c081140800a615b41d8806808052a501310880de032dd40142080092f0330a8800ca233f000120802eb1007614800808004b10e7914800a080005308003fd0c979900b60800aa900947c802e2cb260003c08258a30006a88038104ee8000a080003d08000c1a331dd00143c976c00368ec5d0007c0800a7f045f1880f008012fd02d8888030,
  0x838cfb00065480680804c21004a1480c41254e4004408013f31ad3f4825c055824001233bc10013e08003a10c4b8480a20884edd0000f080de08046e5014d6c8122080b27b0005b08052b7750c000e080056502453080060818449000a248018a3e37c0048080038f06782c81e4043554026a0447a80014022000001e2ab6bc003c0800b110311d480120800b8d007dc8803a080016f08002330c2fdd0002b1427000300800ad90cd07080e80800a31ae0d8080c0080013d41b5008050080121d004ae080420805d4100064c80060800c0b07b970807608017f30075b4800c0237cc0036083a9bb0002a0800203ce74004e43c0c000840806ff7002a0881f606e25c00d408017b3000b2480900fd45c0018030d3c003c0ceaec0024078ddc00840808cdd00a0648012043568000a2cd0fc006e080062b002948802808017bf059ce880205570a8007c5a63300036,
  0x9df86c002a080ee73000150805a0800851002dcc80bc080105107102480c408000d306489c818c1f62e4010a0c6d90019008003a90851108278080a2130012a08048081b16700031080067cbeec00340801f85003ef48038080082319ecdc80040812dcd0005f48020337bd4001003db6c000e0750c8007203e59c000a08009f501d130807a0848af700006480cc08073e500502c803c073a5400dc20d24c005a08006491305c08018c98d90001e08072f5000a74801808000e308000e51ea86d03b6c388d8039413d79000fe0826f03000844803401a31c001806879c000c080864d00ed6c8018c8f4b400361f4d180024ae6900002c028c180028099c5050000188014080089f0120b0801e08000c717579c80340800d81006d7480780857cef0000b4804a08004fd00765880900a12a800186d1db80012423754000a031380001408006a12d1dd88046,
  0x80240b029388800208007db00b5fc8088066b4c01e20800053080044f0481c1003408007c300c43880560800fd9006314802808001b722d6c48006050df000080800dfd05144080ac082b775000138804e180000d1f293c801e08018c70040508614160b38003c0801b91000b508024039d180006039e54000408026f50016148012084663d0003f0802008016a900521080b411cd28006c25efb0004c08151330020e880480522d8001804c368001e28b1ec0024080c72d0006548030080251309e7cc801808036bb01731c80200805903002a2c8024090e7cd00001480040225fc00368a92e8003c655e90010401c2e8004c05ed10003806f400003a0800cbb004adc80420eaaf800784e433800260801c73008414802a01c0d80060080566b011008801c08006530b6880805408016d90009a8806e080016f57e35480d0027e3400260816b7d0000b0809618b3240040,
  0x15cf7c001e0abd929000008814e0800be9036fb48026080468100037084a8864960002a081c7390009b481040800ffd028054801208019990a7a2080342474e800140874a650000b0801008e530003c0800b3f3abb2880c0080010f00ece880b609404c00281207ec000e08d360900002080a697b39c001e396fd8008a080003db14074806c0800f17001734802002c11c00068231e0000c08000ef0967588022046af400420a17c0012003618001a6080232f005f14800c0810dd1003b5480d2a3133800060271e40048096debb000014805e0803a3100ca2080420801c330239c48278081eeb10000d482be081767d000d908114031448000a0410dc0026068b48000a080d9d300498c8006063fa800240800c8307d640800c0800a495f8788802aa1d1a4007e097ba8004e081362500032480140cc62c004004d64c007a08155dd0000e080c4,
  0x48312000a20801c4f000c6c80f0311dfc014c0c996af000004806602a518004602fd6c003c080337f005d548050568804002e080022300985880020801115055cac802408014e700d694802a1328d80018083998003604f7ec00180801b250c4c3c8010080127d30a914802404164c0006080904f003048802011c278003c04a50000600800925013040800a27e58c01382fb8cc012208066b5009c6882025be84c027230b1500040065a30001e0805747000d8c8008081572d0000bc801e0b1b680046080006106daac80300814b85000474802a11098800020806c910004f48012078920001e01ef0400780a869400fa08034810009008024080dc6f002448801e0873e1700005480020803d33065798800a08010e70014dc80a8080238f00ecdc801e0803bb7004788800c4e87c000e0634100006a04cbe4012e03d0f0007e,
  0x803cdd001270845008049e70013d08280080001d08000a75ace71002408020b90660a880363e613c002c0865a9700009480d80601ac0010080490d00d6ec800201ccd0003c08045610086c88096080011b1ac23480280834fc00304712c400260919f00010081d49b00009080a82575e0005004d00000dc2db178002403960000420800259020034803c083528500045c80ce0e391805460803af300139c805a0802911003908807c4a901000120801d090c0eac80aa01f078000c71e5a0000401e4c80014c5dfb000462d53dc002a0800b1b012cf08012082ccc90000fc8036080090500240080120801f97043e5480c803607400160803f91005160806608e545300006c801408082810013ac804008025d905a00c801877d21c005a073818000c0b0b5000320800b510b6f0c809a04ccc800380800aab2f8778826208003558a1cec802606ed88013c,
  0x18c510000e5ef3f4000c080bd4f0070048040082c4fd0005c4807e08054410009008030032520005699ca9c002e064ab8001e080ac8b000a5c80260712d0006c080073706aa18801e93d8d400ee02e92001ec080009d08001cf03f5e9004804075800260832e9100017c80b40547cc00402081dc0060129e7c028e01cf080120032868003e01a7dc008a08044a500d19880640802bf30076b0807e08a75eb00006c802c080454900d67c800c080157d0cdae480121ee180001c083d66300025880500810e65000b18803c9e4c100048424ee0002a5d49fc00180fa10c001808009a922a824804e0800f0d2826708216a71884019e0801e2b00c66880d60800bb900e5bc804e080016702f3a0801e4448dc00140803335079dec8058080010f66a5cc8078080035f8adc2c800c59a90c0020082a83f0000a48030080d5c7000ab48058a63a1c0002,
  0x6e9f58002a080042500774c80bc01a344008e080008b4264e0803c08002d700fbb8803008015291805588056080151f000acc8006080bf5f000190800a0802b8d001554800c16b3e40066080041b011e388008080b201000608804ea312f400cac72eb80006182184020008c97ff0000148294080183500123480660801a3f0026188304080af990006f080f80800773017ae0800a0800b0300b3048012497b68001ed64f34000c09035c70000548038a2fc4400040806ffd01c5e480567597300024080004f080006536a9a900c60831d770006dc802a01f258000408007ed283800801802b5f000a20800359037b9c8032048538000a08003cb1ec2ac80720833a25000090844c08014450119c8802202a5ac000870e98c003462b9bc003008009ef060b9480c82fbb4c026a0800463064b28824608001a501f6e4801612d920000c83cb680026080092503add480841300b40022,
  0xb8dfd1000004806a18f7e0003c080011b04f21882663a7eac001208006490f8d9880300804e1d002738804e0845d1900007c80a20d5c2800900800e71005bd883e202d41400021b0e90004608001375dd4dc80148d15bc00160ab39000300800577006810802a0803bc301131c8032235dc800420872d91000044805208027770df8908018084571f0000c0800808004fd026990803408025e1009798801e081d3110001ec807442a34c00d6199968007e080063d134fac806c08008233d27ec800e02928800343a06200054187c68000c04c4a0006e085d5db000064808208000e3080024b011d0100da083bff300045480be0801777016f50800e080222b024344853404e734027008030fd000524800c02731c00224cb330004e080180701833c8008031b8c00520f2f40003e100003d0a611480040800e8f14e41c800c080629f003264801e41d7c80026082bc03000124800a,
  0x800623003ea8802aca000400240800a8106d2348006081d13d0000b080100b7570002c0806cb300ef08803c137f2000060804273003674801c023394002a2f4d38008002b0d8006009bea6b0000088060aeb5780022080756b002acc8312b06760001422b578003c080060d4ee3008052080022d02e79480a208e2a8021c8078a0034864da3000180802653000ae0802a2e683c000208c278002a0800761008fec800642ee88000c080b7a9000fd0801e0fc5a400420805dc100491080480805c51003200800a349824003008000f13bca3c800c08000e90283d4802cb7d29400541f57240042084d1a3000070802209067bd0000248020094e44000a0826e81000078800eadbebc002408002d701309c803c0827e4000c122144000c08015f701fd5c802e08001c11281308026041f24001ec8f4c8002a041e9c0090,
  0x801d3f02904c800204a56000725ae8b4005426920c01d83998c4000e080055dcb46c8809a080319f0160a4803c08009ebb571b48212641288000c506ae002b22df6040072080061f00df18801c7de7a0000805ab90001c0aa538004a06358c005220eb600008080003d1c1e108016cfc414001e0d5be8006003fc7800a8080058f042d08805a08000950561b4802a08006f7003ed0801822c920001ea545e40044020cfc000a0800293c2ddf8803008093c700ccd88068080da770001e8804208e23cd0000148090080141b0da23480228ea7f0003c02ba580066396cb4003e080883d004190802e13b87c003c03885c002c080017b20d7cc8046395958004e0229d4004e190a40026666454c00e20800e5d00165080f0081930f00105080ce080567100717480600778e4000a080014b1c56608014,
  0x140ae8000c08001af027d7080100802cad0a72b0802a0c951c001208000b508002690ac9690020080023b0b3de880100800061080025f0e9c590014080574700dd30802a9126d401068aef700206146504002a08012bf09f9b08070080029302385080121f84bc000c080b39300114c803831b62c00dc080e35f000744800208738cd000038800cb34cd00006080008922048480a008004c1084594812608032770207a88026058bbc007e3e11d000cc12d8f802040800b5d001fd080e23bc4cc003001da54003c0801d69012dbc8014c1decc00a80f9a2400a259b64800120e207c000a080013902364080200aa680005208001bb008874817a02fd180146080430f00a4cc813008063e90007a48030019e9c01a6080020918889080340800ddb22ba68802c4707b00046080312100158480fc08000b588ee4c81440833f40062081fe490014c0801252b5fc001c,
  0x1d938000a2175cc003802e21c00a2080245f000be080840800aa900159882ee081a11d001c3c801c061314003008030790013d4803601c1b80008080033d08d51880ea03989c00720801e6d0022708082c00984000c3a1f4c00181575cc0036084ac99000048825a0a218402520800e750c3ee081080802dd3007eb0803408020c3095268800e080050b00707c80105bb6fc00141bd12c00044ae80c0030ab5544009c0800b89afc7f4802a080307d00e010802608003d700b34480100804a81007734804e08a6d57000048801210e654001e0800fd90107e880da11b8dc006408925c00780801e3d002e8c8050beef0400a208003d100ae388064080092bd27170802008005d10c1870800a03683400060284d0001e62feec0032080a603001ff080a64bd02c01340812eed00014c813c080d2a70003cc845808093190002e480280805d650007bc803e,
  0x6d754000a08007eb05c14880a8080059f63f3d8804219b864001e08109630006a8800834be78001242368c00228d0120003c0800515003648805a04ae4400b0080846500ef9c8054080395b0068d4802e11e590003e08007bb0122a4801e0805e730006e8801e072244000c84d78c003601e53800100801ba701ce48808c114da000a6b3a4d4017408067df005364818c09474c03f608f762b0000188012088c7f700003c8026080cc61000868803c02a88000240807d4500036880240d43f0000485fb4800322a7fcc00060804dcf000d48805408011e7008f90808810000613762c08008080d8d7003910807c02c838000808000ef033ab880720802b6903b0e4801208013f907bd60800a04fcbc00200801db71a8cfc806c1cb494001e08049ab000bc8809c08001f7080020903dc0100ca2c54ac01b20ae0d8900000880180a14680016180d440002,
  0x800ceb00436080420823af10003448042080303701cc48807e080055d00394480220800b6f3806e8804e082cf110000e480068006d0006e0ba3033000004802208040310007b08038108fe0003c08013c30a17688046028044042e05cec0029e684e34011c0800f0b105c4c803008085d500c3dc80545df574006c0806d4f000a7c80420800e8f0febd8804cbe9e30001a0be3ac00340800685046ddc803008000b302ed4c80480acd19900000c806e081cb430008688006080325d001e34802e0800029080007f673201003808004c70a59108052107d9c00020bee6800040c8ca0000c083f6d90000788012080094f265b8480060800d2b04e91880b4078f3000720822963000894802a080e7c50026e88008080affd0019b880ac08007d30ed99080140800427022678802a554c740042038b10014a0810aff00523c87660bffd00024b20c380018d061e8007a0800b2919388c801e8c90180006,
  0x80349106afb0800c08010c1008f588012835d64001403bc14001c0801c2d0137f4803c100a04004e0804273004fe080aa0800d010015d4801008003e50095f480566bcec0000a08002a10078b480120802c9f008418802a05cc4c006e03b8a8000a3cd7dc002a08000971b1b90800609c448f00000c802c08073c1001064801687c720001e080232f0395c4801e022ba8004e0261b400320f69e8001615da0400740e6924005808021fb00a614801803a80c00260e111800480805f9501cce88052080501b01ef6c80d81bfabc01b8080624b002f6c81debe20d802e8080949f000498801a0540bc0048080000d5b9744809622d91800040800191019ad0802c4c3d3800423680d40064080008901f314801a080016100dd688022041e140018080274d00492c8084052ecc000e080067f0ce96080300800e5d01cd0080a6080048b4e837c804a,
  0xc10714006c09a0340006080195b08b118805e20f0ac005c0804c99022b8c80945a24b4000c080103d0ce07c802a0801da7009f30803e225dac004c0801915002364802a08003e50288d88024930ba0005408aada900001885e415d5100090097df000180801ec100e0e08022046fec00240800b5d3094ec8066080142f002508804e034c5c00847b951c00320800043080005305bcc10016b4e79c005c0811ae5000e54800a025a88005a080085f0072cc801e0801093015f78800e08005bf03b8cc802205062800200805b4b00f5a880044935f0005a08078d3000b64806608003550096f080b40811bfd0027d8801408005177b296080180f9e50006c08007130707f88084101270001c08005e76af128801e0336fc004e0800a7b17340080300740a000989438b00426081eb3900127c81aa08003290093b0820a08011a500896c800408000350b862c80060800293005988800c,
  0x80b26d001734816a081173b00014880b40802e0701f820800c080164501167880040806641000240800608108c10001748080a80b5c0046080076d2908c8803c080391d0349b0802002d530001201c42c004608004fd00a5c0803e0801efd00360480fa080888500bbb0803c04bd080008020338003002f878000c8d67f000160802add01ad0c800e0800ed10025b88016083cbed00038480140804adb00079480581bae84001409d7cc000a083ed0100037880c8058a180016080003d40bbf48036081b14b000120821808007db009dd081ec082d48b0007e8802a4a38040046047ef803c808028210081f8800c08000830a35b080e201980c001208000c71ea7888020080011b2c2c48800c087da5b000170802a08003f501388c8010d45044002c85e574002408001d34743ac803a08b2d4b00001880380ec2b8003c14a4a000d67d38bc003608000671daa08800c0e61f0001a,
  0x802f11001a7c801e0b58d8000e080850d00a40c804e0800dd5001030800646e14c00160801f390d6b788050081e185000208806615071c0048080222500403c8010080006d07e9b4808608005150ba9b0801e27a37c004206e230005e062184001a087500000a0800a6139d9ec801e387cf000020ff844008a0803139004d08800a080064d094c148002080100301a78080304c54a000189e72b0003c08005570f35a8802e0807c7300092480260804c15000470800408009230f4db88020087260b00018880060807fcd00b23480820fb65800184ecb880014a7a16000780805f990098f080060802b3f01c3048036085e163000248807208033eb011d7c807e076dd8001e1223bc00c6080578900cf50802e0a0284002a080d0130010e080c8080031d009bf0800a08009492d3ad4804a0800029080015105f3d9008208000bf03f2f48018026b4400720804c2d00135082600886f2d00005082da,
  0xa342c8001411b8a000760800c836f26c48072145770000e01e1840024095b92f00001c8046080001f8ec3e080600d21e00078080550702de10802a37050c0062080075103d798801208fa7400888a5c4c02a808005fb04eacc804c4d06340036080141b003f3080061a8164001e2fe428005c080089f001df080acc9bb68012208004ff0afa6c80d608002392416c880500254080016c7a664003e08066c50003408016264c0c00800800ffb00234480280800a7b19af4c807e08003592915b881325cf64c0038267f640022047070002608025f901c2f480301595b40070080026b039654801a080059f12cad08046080db40014075334002208003a144263881a406ef1005a0086c7000742e55f80018087d0cf00003880341876500014080074f080ab88060080017500d0e8801e0f3b74003c0b07d40028,
  0x800b2dbc11b4804e6efbe8000a0812f5b00225c803c037c2c0060080014b78123c8092600428006c154de0007e1efca401300801837000a4481f408062a500deac80160800b9b52ac10800c0801e3d02d228801208420d9000294802003aabc002a0615a00094080009d08000ad9f664901460803c4f01f37c81c214fdb800f408007f7005b80802a47bee4005a0eb878007e080043f593bd480020800a6f01190880420a6544001836bac4003a43f53000a8080047f08b200800c08007cd329268808613bcd4001801d7c400540c3379f00000480120800713029ae0800a022b3c0066080396b000900802408001a3024ca8807e20bbfc020c080de3b0005e4820a08000b3b8303084c8080a29b00040080100929a0000207ff3c000a70e64800200681b8004c1500900012080968f00156c8018080015101856480740802fed0017e480c008011a70302b48016,
  0x8d4ad8001e062014006c08013ed004e8c80883895d4012e0813481001478815610b7ac0076080025772f9c08152bf896400e808003cb1baddc8018082e00f0001ec801839e6dc001a02e5e800243aac50004608566e700003c81d6080062f195ed882100802add093ba8802a62d0f400d0080018d1bf414802c0806ca90002a4801e08023030af4508010080043f0036f0802a080161500d674803c08c1d4b00003c801e080028717707880b408004a960db00801208007c90308ac803c439a64001a19def00072080641500622c8006c577c00040080103d004a40804231cfec006831bd64000c53a7dc00165db868002a0800f6b00d65c80e60b49980514080add500066080440204e801f6562014013a3cc6b800060800dab505bac801c0284ac001e02d4680014080b37d004f7080060800d8b03e82480706f8ed400480ecb740008,
  0x817c570000a0801801dcb0006c080483d015238804e83b77400180438ec0012080352d077b48808808005270a48c8814a06242401640232cc009c06ac3401606349a40012036ba0005a092f10700003c803c084a8f900003c8026080201b0007d88028123be800ba06701400aa08203a100067080a8080546b02374083780802a97027fb08016080277300221480120801d5d0025808012080112d00843c800209137230000288078089cd8000a080050ba7790c802008011810034dc80760809f530002588086091350300003481d409a69c0154080051709cc3c803e0800871003eb0805a4b6334000615743000220e21f40042080002f1f10588072084032500005480500810e1d0000d4800472936c00e6090fd23000010800412f978001208028970b7084801402ff6c00a00802a9d00297c80de080136900c660830216694c0034080038f0465fc803608059db0007988038,
  0x87060000e0800397014fe48006086a127000088802408168cb000230805e029514002608007bb014b8880b20f4d1c004aa17fd0001808005bf02c4808040080134300f300803008009fd708d20801e01cb9c02ba9ab6b004a82115600030080119b001d408054081d771000228802408003c71b62d0800208251290000dc807009605400b007912400b8082aac00e40800503ca533c800eab45880012169ffc002a142cc0004e0806efb008cd4802a21229000240801669001b08803a0801979019b2480420800a9f0073b080300d4f10006e080007f29932c8012080006708001bb07d2d100a008000e508001990110d103ea08002ab02fab4800808004d501bbd4802219f51800386353f8005e03278400120806ebd0134b881dc080397d0010c0823208430eb00021c800e01fc40003008135fd000ce080a6080147504728c800e080004318174880161bfe3400362f49600020,
  0x121f44006202bb2800a80804e0b000ed8800a080003508001d305c97d00260497f8002e0800fd9013b54801408001754ef97c801c0806ca100a1ac80de080490d00207080c20806191001094807c028764000c29bfa4003c5d647400b01663f4005e080085d0031688104103ee0022602c4b400260fe4880028020d48002a08002b30183fc809e0c79580046080023318819c80620805bb1012bd8802869d54800d208000830800097a3983d007a99aaf0002a080c487001274804c0801613037cbc80200804879000a848058281e8c026c08000c5155d4c80ee078420003c01ef480042086c9e5000054806e0801e49001058806a08096d10014dc80da080015101bc8082da08127850001bc800e931f9000281b14a0006c027678002c5738900046080079f06b67c800e0887e9900005880fc0816dc5000550801c0822433000b88807408059ff000fd0801c6d75c8000c,
  0x7529ec00902622ac00160801b3100294080543559c8008a082380900015c803808010c100313480b84e828c00fc0802a97017d3c81aa033018035608016390019ac80300801a0300621481666dbf000002080169700406480300cb804002a080565d023c188028080524501d0588008a49cc8006c038830002227ef1c007e2f03700072080d4270004448080a037b400b408001fd00f244802a08002f90136308102082b9b5000334800a08080a5000438800c0800c91002a0080b608029bf04c9c4803a080274d0f64e0806608351170000848018080c25d0003cc80600800cf7284604801a1d06500022026574004e0245100170062cf00192080c8f900218c80580800d2d00b7fc8152d4a218001609ff9c00a20801a2f00238880600800a21397fc88032d61f840228080263500431c80400800bf50013d480c209e170003c43b6680028c469f80006,
  0x800653246a2c801808011ef04224c800c08298e50000fc8056031da8004036f0a800ce0344cc003c01ed340078827abc00160800b9900b8c88002083f2a100028480901a4644006a0462c0007858263000922b087c001202d0880112080018508001bb02175d01822050a0001802e9100010261570002c080034702f758808408016b5030af0804c5689980494098c58d000010808408136b100041880464564bc0054061c5c001a080092f002f008028355dd000140800ce50015c8801c080139d0039f080060800049080004f3af59d001a01bfb00064080b983000f488062080131900109c802e1931b8002c3e1530003001e91000181ba640003ccbc40800540800f4d004960802213e36c004e047040007a080abfd0098ec80940800d6900189c80de440148004408016a906d420801e57abd4003601ca180096,
  0x49b98003c08015d700ddb0800a080281b00894c800608000a3080013921e3710102081d7a300186c80300800853025bfc802c081b4d9000314807608010f1019038801e0effdc005c02c41c01cc0812be90010d4806e10ffa000120b768c0016080765501497080c2080e52100068c806404a4240014097f64000c9c6ecc0046080007f027588807208ba2270000248212ce6e7003460800fa331ef3c801a0800419279e90804204413400040ac3ec000e2e86b8006c08008db2c8df0804e0801f9101672c8034082d3d3000b7c8044082538b00010c801608000f119426880140b76b0002297fe6c00600312540036d9fce00030184a4001640800551063d4881420800a490015cc8078070ddc0084080564d007254800c0800d870acf748006080327b00232880182812380008cfda980070080008b02a2288182080011b07fbac82641f5604001c0250bc006c,
  0x170160002008001012d0ca0802a080036d06d634803c0802fe700059c809a080a6df00156080360807d77005dcc80b6ccde08000608018670066bc8018084a10b00004c800a0a7118003c0802a830aaac080084b2ef0000608013f90746b48016208b18001e0db9fc002605d9b000164277dc004e04f1e80056080caed002074827403ad6400920dd57000be0b2e3c016e0817f510005b880a4080834d013cd08186080385303ef9c81bc69be2400460800fbb1fd7c08014080356f02b2b880661203640004080040f024384807e08312470000d8801a038c840096080289f002878802808003df0433c8800c8b5900001e0805a770019d4802408068110005ac80b608010850077b080e8ab81c00030791760006e4907b40036149a08018c081b601000c80845a08005d1084b4c801a085fb75000028802809d1e8003c0ab090001e086ff6100003c8026,
  0x800eed02076c842010062c006e080387d000538801c2946600032080099b17af74804e080241702f9e08040080059905dae0810a0800aab462c4c80220806cf50105488308080bc450022888030080116f002548801e0802db301883c800c0747d4005e0802d3b005b38801e080b4c70002ac800e1627700004080044900a7e880600801ea1008cb88054080174128ee4080380800119129bb0800608302110001ac801216bd60003a144eac0032a0b9280012080341b00499c84fc12998401500e829c000807dbac0078030b440042da3c18000408002f5008280801408ece800480800419179648801e05eb64007286aa48006069c5f8000402d2a0001808001cd01d490802c080c383001eb8801c116ca00050080314b0912808124064b78003c08000c51635c0809606f3b400d2080817d00d77082dc080265900073881be01bbfc03700800f6b022e84801e,
  0x6050d400160814363000d98803c100006b063ab08030080179f00f210807408005cf04f9a8806a080003505265c82f60848e690000988178081e6e30000d880f0080074fdbd638805a08038ff019c1480ba080124101fef0800e01f364001e252368005a080177714fdbc801e0b55880058894a98004208064c901242c8002080f6530050f0800c04ad88004816a2e8003a17c91c002a08001f707faa0803211cd64005801c914023c044be400ae080247f0007b88024091210002208004bd024834805608335ab00034080461a0064001408008590071448030537434004e08591ef00005085980800fd309d6e08024080008b080035b04c57900200c62c8001e02b0fc000c08007090f9884800c029474008a09bafc9000008801c08019ed0010e0801408aef770000c8805e01f6a4004a08022090bfbe8800c0800191080039700a8710030080136d109070800411e1e80048040ea80072,
  0x17c028008c080e6810036b0800408017e1004518800844ebc80048ba2608001c0800cbb0018f080200562d00018025a00007e08008e92c1cdc80880be3d400147584c4000408018df007bcc801208004690329a08020080107905f1a0800a1b900c0054180000b68b9d4c05405b5840006085978f000030802c080082901d9788010080181d003a088036027684003008001af00ae9c803c08002a5025044806601fae80006a67e5c005605bff0015408002938d3078836608026c900e78482a208006470078988006527084001008141d30001a4803e644390000c080f5030007e880107b0e58005a08001e7008a0c801e08000711208b880506698d8003a0800e1d006f9c803e047798002a0b6b4c001608012370069488006049df4001e0804e05007710802a031dc4000832b1e400040bbaf4006214e960013203ca0401a4,
  0xa794000128bf944000c6d6cbc001808020b100b18480140818ad9000ca48024080175d02cbdc810208344930007a0807c08003f500ac6880060804fcf01d7248054cae8340006d80bb80002080827b0001cc801e08021a1002d28805a08000d31773d4817408010250030ec85440801271298bb480680802f45000a3480121755b0002a08005c9193d0c800608017d5127cd080220801c33000f9c801a0800295172618801c065ac0002c10f408000678529c003408001cf08002ef02e4dd000c08299270001ec800608002bd0094b080cc63c52800380800d0106c5788040081193f00046881e20ca604006aab31500030081aa710001b080241022b8003608031270058bc805401d25c00920e0a70000c0804291000578802208001a50092dc801a1502c0005e08052730002f4800e0813ba3000268808e0800d552284a48242080041b0b610883d80800e6b004ce88010921798001a9ff544002e,
  0x80f1b70006e0802882b630004808003cb005d008012c07e0c002a08000f1028d58801a082396b000344802a08005031f2200808a080a3d5000ff4809634fdc0002e08003f563bbec80120801763000cc0800c0196f8001408002c50293008024188a0800a87753b802029dba140282080013d03a56080560262dc00ae19ca6800120378dc000a2f0520000c1ec94800380816655001b0880a20800c5f290864805208188ef000510811c0800509402a28803c0cb500002808002f90800409006571002008001c10bf590800a080395b00164480780809a9100ad348018080031302efd480bc080681700068c801008005fb0069548072080539901494080f635595c00022bceb0000c08003730059a8804e0f355c018608022e500bf90815c048b18019c0e2c2000b6355ba400be08accd50000a880d40807fb50067d080a8062a40008a04ff240124080020904401c8012,
  0x8002231211dc8032080ea8500037080400800097194130801808092c30039c0802c08004bd004468804810001fd02376880100800f25002e68805403429000243d5b5802ba0641fc00820805a67012f90804a080170f003ab4804e0271a0008e099a44017c08457f10000ac80880800c5b58ccd48014080991f00673c80427356b000360b0b3c00de08016e5007378812c081b96500037081904865700084080078d00268880020810bf500012480420803c35001360800409fbb80078080020908005bf008e690036080063d03d9bc802008016d30055b4801626a7b0006cd86378001408c4eb300005080c667b134025208000a7054f20801c05a348003e02bc9c0006080025fc084208070080802300078080085db41000549b9af801a208001c1a58a84802608003f52a56188028080ac570056e8800c06dfb000020f0d2400a02233ec00560807e9100412082f208021c700bfdc818e,
  0x1099ec00a40804e19001804804c1e1554003e080b657002578803406af50004a8f48d400162b3d10000808aa40009c03b608000a24684c008622fe38002208024d70e0e14809608246f70000d88096080230309ae24801a08002f97b51c882026c8a2400500801cb70590b4808a080952d0008208034046ea8007e023364004a0a6df802280231e80150080585b00a61881a8082fe4b0000a880740802c87000640800a080d04b0015548030095004003e080092f046e108004080214f02da98801204e744006208028df010ea0803c080078b112c188048080d34b000788801c0800133016da0800208000b508003130be78500c40800241016b3c800206ea500040d3b930003008011690d6a7082e2080004908001a308433d00684a5a4400240806d93006d24805408045af02146481aa08002b3042428828c08011ab0048c0806e080bf87000a3480be080167507144880380229180052,
  0x8261730003a880120d6254000808018e51a1a9c802408002d70f194c804c3a80cc006c0abe94013208069b301180880b00800335135218800c0800827002ce0804e08019a90c6d7c8018080033d6e3c2c81140cc95c00580800e2101fcec803c032034000208003fd057f8080400800007bd00008014080326b0011788094020130003c081054300013882d608000610800107030e0500d40800ffd0020bc800a08005a7002df0800e080b2b70042d480062d1d380034c26ac000500344200082080016f019d04803c08004fd1d7a74800cb88bf4000e08002c5073990801616130400200800337920cb4801208008150065e0804e08020290028cc8162080236b00d000800a080042d0620c48218080011b23d34c828e086f7c10000e080e21c25c4016e080050b006600809c080043f1af1a8805a081dad1001a04802a08000d308001850363c1001e08083ed004fbc8038058ab4011404c1fc001e087e35f000110801c080290500a3c88012,
  0x2abd4042c48ae5c00060801d0904e56080280800359004410805408004eb006fd880420800dfd027444804e080007108000c712a0f90012065874002a081f0a30000908024080135d3732d8800c08023630aa9108018080128f0072c08018c5811000720800dc915c21c805a0801ddb00eef8803c080090708fb808030080317300186080123013d4000e01e4a0001e0821ab700020c802a08156fb0012b0801c080040f04e8e8804408010f3005ff0813e77ce2403f6a40348006a080bb610011ac801808016090956c480020835b250001a0804c02578800180807e610044b88018080014b04dd18802008004cd08006cd003ef9001c08005f33d40108006080009d08001910bf1b5005608000ef037d98801e05e54c0052345408001e084357d000114806686da50001818a3200060082c4fb0002a0800608000e3020094803c0801b4119788c801e08060790005a0801e0804ab10008348012080062bb6dc00807a082550b00008c8022082d6c10001088030,
  0x826f8f0000a4806c,
]

theorem S0 : RSFrame.seg 52065351000000 52065351997202 0x410400000110500114000114100410414410114510114104114100110414410014514104504004000114514010404504010514004100004510410500504410110104100014014510510104500410104500114414114414104500410114504500514514004110500004414004500504514010414114004414010510100114410514114114410014414100114510500014114414514414010515555514514555504550515555414515555544551444554515555555555155555554555455555451555555555555555555451555455555555555455555555555555554555555555555555555555455555555555455551555455551555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065350991808 0x0 D0 8136 = true := by decide +kernel

theorem F : RSFrame.finOK 52065351000000 52065352000000 52065351997202 0x410400000110500114000114100410414410114510114104114100110414410014514104504004000114514010404504010514004100004510410500504410110104100014014510510104500410104500114414114414104500410114504500514514004110500004414004500504514010414114004414010510100114410514114114410014414100114510500014114414514414010515555514514555504550515555414515555544551444554515555555555155555554555455555451555555555555555555451555455555555555455555555555555554555555555555555555555455555555555455551555455551555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065351 * 1000000 ≤ n → n < 52065352 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065351000000 52065350991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065351 <= b) (hhi : b < 52065352) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065351 52065352 RSData.cov b hb hlo hhi
