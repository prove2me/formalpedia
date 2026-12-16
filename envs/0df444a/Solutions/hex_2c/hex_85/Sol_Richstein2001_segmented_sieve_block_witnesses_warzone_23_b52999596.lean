-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999596
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:30.745046+00:00
-- url     : https://prove2.me/submissions/feca0357-da98-44cb-bb6a-64d7fe50cf00

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999596. Every even n in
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
  0x24c30006e0d852401d26f6b100006080050b0037d48006091ed8008663a1d4003a08006a10401b8811608009ef0047cc8036080672701c180802e033fcc00264937a80024601af0001e0b29c4000a080141b007a408036080004f04c4f4804808437b10005648044080085f04f9e4803432e59c00081021fc002a0811eff0014f0807008000e9072db0803208052ab00c7ac8024115dd400423222e002d449462800e0187828051c02e040001c9ea348005008030fd004868800a082a2cf0007a48002308090007664e03c005457684c001e080ed3d000180800c080064d896b08800802e7080012087b643000064800c08006d3066dc4803008ec240018052f64002e1f86f0000c08004eb006ca8801e080004318b52c801208001150136c8804a08017b3002eb4800417f2ec000608068710006f08092082abdd00042495fa,
  0x1f60ec00561f1000000602085400460f193800140dcf40010208000a702e33c80c401e2dc004208000670de390809c08065110019c8803655e93c0026080425b022cc0822608017d50023c481889d35bc013034b12c01820800095038d80800a7992fc00e4080014b32ac54805a08041b700657080020823e990005bc80540ac34c0052080042d0097e0800208079f30094548024057acc002e59b008009208003ad18fc7c8082080006b1e2df0842e060a7c002203ce7000380535c0001c08069b3000678807e0833ded0004a48006080116f027d8080080215f000ca08005d1034ddc80541b73d4002cce2b1c00068c2010001c051af8003e084a2400060800761443590801208006fd00d92480160800035080004f1188c100260858ffd00004c80181392a40006552158005a848e34002802e26c02a8080071f082664845a,
  0x85b78001e0800b930027e4801e41e350000c080115901d20880440803491000670800c08000ad05e288801c08001bb0085e08050080024102da40802a10c6cc003a0801cc900eb6882820800373007944807403ad2c00520800b4741bf98802a08026dd006cb480323b5a5000302676b0002a08088f300ebcc803c0a0d8c006002515c003a232a10006e090729900001c838419fbac000c0812fe50042f480d008003c746c95c819a0801115198b80804c081193f0024d8804208008bf01b15c8012d31040003c078768006008ed09d000018808c08008218cd410803c08012d10054c88004080092f03ecd0803c0c2388000e080232900d23480662ac550011e080443b004a4c825a060820000a36f03c000c0801ac900207c801406418c004c7e4adc000208063e90007708006035984005e080020b080033d007ed902d809e5e800a804985800360800f4f011a148028,
  0x835ac005a0c847000701000097155f70804e06455400ba08000f102040080c05b608001b00804f91014ee0800801af90003608225490000ec80180801e89054c8c805a689140001008022bd06dc208044080059303a94880100f0798006808000a304ea28813e0803c6502272c81f819854400285b46c40060269db4019a0800fd9075d28801c08050470006c0803608001af080028101bded00022fc770001c1666c8007408008f50108d08066034bac04d8085227700030c802608011a7093d58802a08012fd1a38e4801e080b983005168803a081be5d0002648048082449300021c800c33dfd4000c08001bb041094804408c28af00001c8006080014b03d4b080a2080357d02d7e480188819ec0022080044501426880de3fbc04000c081aef1001c748038082fe690009d4802e3ad7a801ee0803095072fac826e553980015c080028172a068809008049e70007388050ccb1f800a0,
  0x8002b31b9480803601a57400022026f0002a319a44001c08000674a16cc80c6080078b019e48818209404c02860806f1f00250880f80b8a78007008017410480a88014080222b001090801e0f4b6400e867ecb4003c08003370092c4801e08009c7026010802a080061f02c0dc809e0a4f2000160801169005c0480263bb918000c1f97b0003008000ef024970805a01adac00e40800d7900238c80fa0801ea1032640800e0c893c03a00800b7b0967d4812e0b732801c8814b3800840c949000102b3350000c03d8d80008081c20b0000e8800a080044f00525c80b408019db000ffc807e08015372341b08068080061f009b208064afebb8006008b5085000018813a0803ec30004848018027af400e47892cc00400e7ffc0006080008308001012db5e1002a05169c00320616880006081ba4b00041c802a080009702fdc881720808e7f0068c48020,
  0xc8725000f60825415000e54800408003fb1c8bdc800e66ebc0001008036f70065a0804a42e1d4001e7486d0001e080017b0107ec805a094f423000020800c08302030000e8808803dba800e408000d301aaf0802c10fa08001601e00c00500802a5502d044802220eb18002a080a331002ea48054287fdc00603749ac000c080009508000df01a7b5002408001912f3964800608007cfde19e0806008018d902dd20801e2824a4002c32c71c0022080038f00ec2881e2475504001602aee80140b55c38024a16737c038a5d0e10003c036d98006208cc8c0010903d2c000c0a8d2c00442d216400720800347211550801c0801feb0008e880200800e6b003028801c0800373027f60800e08003fb014f2480360825ab3000298809c0806e750196a0806a08001510800277010eb501e8080f7cf00019c802808005f3005934802c08215d10004fc80120965f000b8,
  0x8001cd080062b008261003008010bb02e7808012080326305846c805e083519b000060805433efe803440801e170aa330802e080265300182481f8080002f08001c934eb05006818e02c009a0802ce30a84e080ec0802ccb00242880040801cb5014ac08042080c5ef00023480f60807a5700033080063f5d5400c8080181d0010f480ac01fadc00de1807200026080187f02d344805a0807ea7003460800c6c74a8006c069950002a083006d0000d48058807bac004407510c025008032a7000dbc827c0516cc01a00809fc7000224803c0800a810136248012404dd0004294e8fc00100e35a4000831f28c000608058b500079080100948f00068080151709dd808096080036d004174800408006bb023634804e05ebf000a40801edd048e7880c4080005302d5a080026aad44001608001f3013d1080cc2de2380138080009501cbd8802c0acff0028e0804337046aa4814e08012b31306088164,
  0x53c60004608001390dc7c4800608002e3037d888042084cef7000114802401b95400e40d829400422e209000380800425089440809a7e66b400c69e7900009c0e1d680092cb467c006c076844010608007450bdb4081a40803dc10007c881d0081c5bf00015880dc08037f302592081c408003a9259e28802a08023ef0015948016034db8008c08300000220235d4001a127dc8001c081da7d000b10804414c28800dc0287d0002a1000043bebd5c8002070e98004e0806caf000374803c0800c9501bb3c82b80804e3500b87c80e80801fd3006aa480e6080b4e3001ec880e8080260b0b0148801a6367fc001655d2c8015c08003470800527008af100b6080014b0d67cc80960800607032848800a08005570042cc803c863e2c006637f5c0002a0819ba300009c80360806f11000300805402512800c008002ab035b98813a26a8b4000c08000711930fc8036,
  0x682cc001e08008cb00c008802803ec88008c08000c508001b101ddd100360800a3d4a6e1c80420a460000780801e71002d5080de01bca4019260643003c6082e3a90001548022022aa0006c02fdd80122029ddc01ce047528000608185e100260c801e0800a81626560800a0bbbfc000c02b2e40030080074f08c85c80ea08003c708490080140802a6b000c68806a08000110800059565b6d4036081de4b000138801a08001fd00e68c80a208008e90242e080340808b13013cf880061d79b400540800301010a34801201ede000c62b61dc002008099170013e4808e0804273034cc880061191e400300a0f60300000c80a25b61e8018e0801d1b004214855605e08000241d74c8001e0800167100fa4804e01db20001a04ad2c000608001750b6da080361650d400040802975005bbc8018c31efc0002479ff800c6997acc010208ea6830000288084,
  0x8012bf020b6c80be080083f1419908174b2edf80030059988001401e6a000a8080052f10c39080721cd24c00641491e40026081466900074880120802b3300409c800cb0dc34001e08000fb22b9a080e40801b9d008b8880be08001b70bbddc803208020b910cb388012091afc000a08013810060008032080a63d000224800a080035500d4288066080d195000294802a08004a900529880140803df3002fc0804808010af025450806461d9e800260801567000cdc816e2102c001784d385001d60800ab5001e7481da0800599014ab0829a1eb14c00ee05d420003c0802803011028801208008e9002ea4803c08002bd08002f501b4a5001401e604003408044c901a91c803c0a42d4006e0e750800100800761032328803c0864b91000030802a08011ab0227f480360802add00a830807808052a5005a60803808b2339000050800c0c8308004e083154d00026c800a080015b0502f88072080114514e20c8038,
  0x180a3c02ec08005e700a6a48036080092f240b40806c0800c77001878801a0801d390149d48024081198d00188c80b808044fb00561c816a080c2b30046288130082913d0008888036080b60900036c807e087422b000060802c0800ae7021dd88052744384000208127df0000e0801e0801583000bfc80340801229028a34806e080e9a100016080880800059048f308078080013908001a508412100900800a130ca2c080060efe5c0032080161b003890800a0841dd70001a4809e0802605000b80801e027cdc00362cff7801f2029c8401b60e3728014a08054370081a4800608001d3062d98802e08005c90031ec806608107db003e408020482c80005e08e2b4003808014a1000c34800408002c5af77fc807e033ed001aa08012b3006234802a08006f1009048802008165bf001208802427d120000c0806c77000ba8804608000fb080018d0ed9b500200c39201000004802808610c007809e244043e08000430800097467581006808019cf0d4b908012,
  0x8001396321e482d80803f5f00eb54800c0807e9b00053c804e08023b1011ae8800a4858740020081ec0b001144801608014a100634880020802659004a14804069cbc400680800b93158a14836408034c9045ccc80080817c1500036480060a2d60005a01ed4c00300802a1d000c348016080148d032ca0816408035a10228f881123b6574000e46bc28004008138c7003dc8801203fa5c016808004ff34740c81100845ebd00013c8006080058f7c3538800a080ba400d201ce00001a08034bb002144807825a614000a0802773001008801808023e3000c4880ecacfac0039c08024f5006598810e02c4dc008408000ad176aec800a080008304a9708008080029300764080243b0828003a080009d0194ac800c0800cbb006d8c806c021a7400420800ed105211080064dd2340018080082339f5ac80b00811c9b00089c803c08071e10038ec803a0806db10004f880320238940052082481d000480827e,
  0x80247f000950803402b45800200f95a8000a0800949019dc4818e0e5178004608100f100030c808ad1e2a8005c906500010816b3d000223fefc400560808ee7000200803a08016af0703ec818804707400a6044bb0014c677c980006081d869000af4803415e15400aa080023b05681080de94bfbc01d2583710007a03a96c001e0800b2d05bf40801c081391500019880140eab600046080011902520c80660800e95006c48804805c44800b447d81000840eb4280194080074507cea0802489711800cc0af48002620800293033bdc805087a96c002a08002f900a348804608003350a20e480da083e0ff0001a880460a4d3c0018080591b0026648026082eb1100028080300800a210130a0806a080164f04ad9c800e27a0f00046153c840042033f600014dc92e8007c0800529337800802c08010930012688076,
  0x2984400143ee81400280555e400300ae204000e161d1000820800dbd003f3c80440821b9f0001248006080a04f004f48802e25404c006208078530002d881361cce3c000c488ae4001212ae90002408004c116d5f8802c0800565005c508030080051b042c70809408009ef172bd8830697734c04862652f000480800ed5109d408002083448300011c80062db7700016080f02f0003cc8024080796700980480240981bcb0000248092112c9000821524e400320800a6f172f28802a054154005ab08d600048081e7790009d080229c795c00560802ac500c1a080e4d41aa8007ecc31e4013204d9d8000434749000424601340074080485500107c839a0244b0000c2d3648009cbdaec000c87b47b001a2080035f1c743c809c0499d4000e0800223008558802e0800cfb002e8c80800d16840006,
  0x8001370101ac803e391a9800c6083bb990000bc84f00800989013dac80c81f7e24001c084fe4002a0800359076dd08084080122b000df8800608003a90430bc806e2038c0000408035c3005c8880180801b230dc128800e023bdc00a008029c3000f54813e0800b2306d0b0801e04257c007a0801931056f808012080112700d4bc8076020d9000500c7430000c08005fb0042b8805808003df3ec7d8802c0800a1f095590800a6b3fac00568ecd5000c002cfb00022080849100393c803208000e50407d88004080006103d740804204d0c40050067a5401140b2fac03360253b8026a0801709037c1c81ec31e92c00460804e850021f0800808001195cddc0803c0bac98000a08132cb000ec4803c082c92100030c806c0d581c005a064890000609bf49d00000c802407dc94005008282b300080c80040aaeeed00000c804e08012d10294d8802a0842cc10000fc8030,
  0x83252b0002d48058080b5d5008cdc800204fdc8018c080019124200083c003398001ce080509300058c80160800125c1132880bc08000112191c0808e03ec1c00a80803eef00ec7c801e08006830037c880c00800df317ccb8800207735c006a1a3c4000080800101046930807e08010391ae5ec805808698e700009c802a045c3000082c13e000484298f0000a080495500240c8012080834d000738806c08187ab000780801808000a30258308044192278008806f468022808113ad00070880de9b68bc006c4755cc02e4080553d00611c80540800e6b510b54804008683f5000174807e2c065800621392ec017808041210004a480ec0800b2d0391f4801c0800191064f748012080006b05dc00808a080b1a9000b94802a0815e590005288008213cf80048075c8800340802fa5001290801208006d30f97a4808052ef740060080014b0c0934800408005fb30855c802c08023c9002554804c,
  0x8008c3068460807209d81d500000c804e0800aaba13e2080c808004813df810801e1227bc00160890880002068b0c00040ed9840006c02e50006808014e7042980800c195c0801300805209005bc8800608180cb0012fc800c080e8e10004bc800c0800ae700804c8036d90e6000d808006f71316d08078b1cfc0001e080358100063c80e60a5a90500000880600e7068000a080049301467c800c22c254018208001a301244880c432f94000ae0871ab3000024823401c4040096764310018c03fb58016e0709d40008025b2c001e08792fd00007080580805281004920802c0805a850065d880240805fb30166c080180801069000dd0804c040f38005408047e10262b0801a0800d2b003b9c80120807115001f58801e08002b3224fbc80960a1b4b5000010801e0800a13001c0480060801597009898803ca7bdf0000a080011917e3a480240800377058b9c808c24403c0048,
  0x801a6900785480385af904006c0819b910003ec82e60800de50038a0803808007eb1dafb0800a0800ac00440643c40004082f0590002dc8042080386f0060788090086238006c07ebd000c808000b30c3dc0850a4a0d4400180835eeb000094801c080286700bbec807808004eb08008f90035c5003205119000163b7e7c0074dd566c0034021384000808077ad00026c8004080019900d7ac80241b491400d20800dab05f190800208193790001b480c0040a3c002e03bd300014201b38009a08013d917f0948012080118d019110808a080037300bcac801e0353400002080043f0e0374808808068170002f4800c19611c00126771300018080bb6d0006c0803e0a69c400301bad84004c080b2630010ec80ea0c9a9801044cf37003cc0804ce7004f7882a608004690a12cc805a2ac1b8006c08009d9058480806c0805a5b0101388052945e1c0012,
  0x800c7300b48c8012080f3590042c8800608195170005e4800403ae5400384afee40030028754006a342900000c0814ac100223880262b1cb40052381fa8003e07172c00ee2bd22000a201a5d4039009df8c02cc0800ec30b4d3480540806fe900070c80601492f400dca9dc4c00c8049624000c0b1c040012080008920ac8880661c73b4004c0899f4f000024801a059620006c1d5d78000a02e614007e5175d80056022c8400280ce76c006c02a5ac00a208001cd0d1be080aebd8d84002c7565bc003a08015d7048be8808cc5d460058e042fbc000a4a4690000604d04c002a028230000c3723180030080031300e9e8809608476a50000b48012b34108002c0802fcf043310806c2012c800280eedb8000c0243900020021550005e,
  0x811881001158801e100003508000490e946d001408048310009748076028458008c0d8cd000706ab030004a4885fc008a0801afb08f21880f0080375d077198806a0803b9f02199c80f27f99f0002201f83c0008080009708001f301c9850012080413f00426882943bf65000220b6c7c00060800125080027703cf01002c1109c8001c0810d230002108012080029503bde480482cc394003018db840018dca124006208c07af00003880b22409b400bc19b13401060816a4100168080680800dbd001a50806a0806a910033cc802008001d3195a9c8034130a94009c3d3254000c04a51400021aaf200006080254f00440c80be0800db7096528823c0d8620039a5ba6f4000e5b05100046091c140066080007f08003a908a6d900f003f4f8005418621001da081450700039c8056027b30002834d400001e34debc001a915b90005a,
  0x8149270009c0807e04059c001e0803a6d0036d880a40800a3900fbc0804e080052f006494801e0893d800160800ec35422ec8024080416500ede4801808006a302676c80300802ba9001e6c801e5b6cc8007840948801b0080d5490005b88038408008002a081fa47000124808208000f10ef9d080060d935c01080801d630298d4812e1c83f80006032c440028080028700765c806208024a1008cd8808e0885cc005c3c865c039a0800e870090f080c608194e300011480e42374a400201840c4000a0805bf101ce78801a0800a9700d4848006080152500729880f605f30c00eab37cf800042c3c400020048800006c08115ff0028e880729e3b9c0082083d5df0000c080b00800cb90327a0805e080074b09e88c8050080a135001dbc8034043e2400c63f411000c6080094302ec5c80360883299000138801e03671400c8080172703601483e8080187111b6bc8042,
  0xb0bbc001e086d25b0000f08066037e3c005c1a407c001e0801b4100673080be080013700bf4c80140800dd5036e6c80761f2a80003008003e5ca81e08032044714023e0802063000e4081620c70bc043e08005cf008100812c0812bd50013f880c608004cf83bf14801a080006d02f0c880184a5e38002475b7100078048680000a080228504713c80aa5733280010cc9fd800425cdec4002c56e41400120801b25000e18800a08034f1000bac80080808b9300026c80120802e7f0040708022245f1c00020804ab1004108807e080015b1715ec80720801b7f0018f880402124a800140816513000160803468eea80002379a3c002ac387e0002208079d5000abc80ae148680005608107a100249481da021d6000ee261f2403f20308e000ea044d4c0096080080f0021a080c60800ce5009b5c8012087f9cf000050803c0807b8b001d38807c,
  0x7361000c008007d31b38f08010080f4a90000f080c208008e1b10dc480d6058ce0000c0800175011b9880080806785003428801683e6a400500800b4701b724810208002ab01ca18862408018df0b5ea08172080044300d0d4806e080001108002570e79a10072084ccc9000074801c0988dbb0000248008080015101d09c8022080023926d03080360513b400483abbdc004a01d4a0000408027a7006eb8802408017b919c650800819c180001008035510007e0800e0800d0f0022e48052a296600060080029308008db006361009008006a1054fc08030a45620003801fc90003c08031f7016018804603bacc000e4fdff001e6d07a1c007c01c16403dab3a83803902c4ea80004080a60300e2b0801e12d1c4003808016d3049da4801e080229f0045388070080a7b10009a88006080000d2095bc80061ea3b00068080352d020d8080481a5bd0001203502400ac6abb3400b4,
  0x2763400401caba4001e08002810691f880920817203001f9482582cb34c029a0804f3f006c5081b608009d91f492c802e0a33f8000c0800d690011d0805006ee10001c08000f10490c880062ab7fc001836150c0042dabff80032080107b00118c807c0814f45000aa4801416c49c023e080b25b000978805c08095570004c08046081116d0002c480f64a5b78000c081929d00063080083954e0002808001f7080026901c111005c0804d2703ffc88064036270005c08001511b4da8803008ecf35000068802e080385300095480c074976c00a80a2c7ab00000c80864c9b8000e8080006d054690831a080af3300092c80060821b0005e7bb004002a080149f19e7e0806802165000dc418ba80198080016f08001bb02de2900385715c80010080ab4d00289880420803f7900d05c80660805e450002888002080e2fd00012480300801f3912d184800c0802fab000b3c801e09edb2b0000108030,
  0x9654003264d6d2c00fa0800013152700801208016091d3994801a0bcd880022080138b029cf4800c08019c708c76c804408071c9011384802e1d0778001404d2c0003a01f32c00440802e0d0135ec803408005ad0037d48074087ea4003c08009710aa00c802e1999e0007e08891400bc29d1e400420800dd374432880f60c65840070224514006c08030550007448002080163d03b68080c4071c5800240807aa10007b08176281b8400880ec0ac032008012d10020ec82560811980002082c699000274801e08006df00d8c880580800ce3001368805023a608000c0800655016d2080100800d1f0b13008048080069d20ead08024089fdf70000d8800208000a724e7bc80a003807c003002e404000e020de800241cd4e0002a082acc70000dc80dc5909340080083a5af00004c800a080002f05a300802a13ccd400a8080427300be5c8014,
  0x80159b0122408014080399100cf3880524a0d6c00263c170800245654200006080e34d00026c802a05f90000120801159009ac48012045ae800fc23b5400046219e0400c6be87f802040811d6500036083b002d1c00054395858004e080eb6f00044c8030080a1ad00088c801808073bd00299c800c0696ec004c080c01300030c802a08112f90001c880740800eef027280800416660800a203abfc0044080130700400c815a08b3b0700001880322c179c005e1c9e78005a0800529028e6c801a0800fa3003cd080280800859401a60800e031c9c00a8080022d24773c810c0f372c017609c95b9000010805a0804f1902415480160604b001200800f6b2e3ef08030ca64d001ac0802969001a3880100800c0b004bd8800e2830c400040812323000aec8002041390008208030290101ac81b208020e3023af8817e080253d00729c800e08000c519b8308028,
  0x800257051f80801602a95400722423d0009004c290001e0211bc000e08009f70018e8802a0801a93001d8c8040068f04003611425800d404375002da08001f70740ac81ca0802c17003bf880be080006d08002dd05badd023608003d1033ee08090080040f0283408066026bdc00f608001b707956880a808024cb0043288028407bc8002c0227b00046087019f000054802a0b55f0001818cf0000020802d4d01bea48022148c08001e08014a100b19c80060804bf100cf308036b9577c000e3a5b48003c08000c508001c10f39b1000a08052ab00801c801853bcd4007808777910000fc87380800065139aac817008126ef00289c800a0f2b0800065a65640012080119b0dee88807e08a1bab0000248038080125f001454809c0808e630006f4802a1d6b10004e031d44001831173400180872d4000c0800e8f0c95cc80344a0fac007e0a73b8003c,
  0x8003df004a38801204913c0016080161b041d488020081568300143880d0080009508002a501a659006c085295700021080067def5c0042080183b001a40801408003b304607880ca08000c1080011501fa950060080154100cce480785e88c40038b88c5c000a0801c3303a7d080385e02e000b80802f41054ff081861b76bc00ce0800a493746c882b601d1fc00860a4350002408001d30137f88004080103f3b41808006914454001a44df4000460b9e74028a10a720000c9115e80064080f679001d40801a04d8e400461ee400001e0330e4007811ddbc0060714ce40054046d7c004a3fcd280024031c100040080038f02313080020819def0005ec805a0807a0f0029f881e0034628022c08043f1000b40817002a0a000280f9f3000060801459094794804e08003ad00b088804408195ef000820801e0800617004f4c800c087408900007c8006,
  0x17bb0c0158080235102a34c80100821029000204800608006413cd908805a080797301296c80023987e00052085228900009c807e3d7e800030081ebed000ba0802a08001eb3de1a48068080222b005e1c80c60801915003c708060297ad0002a08269a10001f48046081e5b1001950800c080074b00574880981282b802040800be9003e80801e080bd9d001504801c0800ed10016ec80ae08148a30002708024080ab05002a48841c16f5d000ac538038012c0d2d80000808002ef2abe30805e080010129064c801e080f535000198801e0800b650310a4801808005ab00fa5c801a05727800120807ed3001334802a080a4f30021e080040800199080021d013ed900061c044c001e0800cfb06dd7080c208f41400c408001d300c9b480140804255002e4c80640800cb380313c808a0cea0000620bcf0c026a08cee801aa0df3ac00fa06c12000620809cf1001e3480a20825880024020350003c,
  0x800083031524802c080092509b85480540800b990ad864800c2fd51400120427a0002408055fd002e488024063d30004008000c5175fb0809e0dfc3400643e94fc00ce0800a610018d0806a081980b001fbc801208005cf01a9e885280800ad92b55288002080016104c7bc800608149e10002088078085afc5000028804008af5290000a88068181fb8006a107ff401520802c690252e0801008004a90135008018080a1ed0003f0802606188c00a80800b8d00149c800608004eb1ad18880100801369024108803007bd08007e071f1c002c08013bb01f29483120805efd0064308006080bfad00076c800a0800e4b0c693080120801b3b000ffc80240801f4b0071dc8074267154000a070ff8002a08006ad7e82448050a830dc017a06be4002c442b458009a08071e10043a480240800e3b001584802a083d823000618805420a2400024080038f53cc588054080005908002830299d1005408045110021a880ba,
  0x8000c714c42481fa9719980024d99040002267a25c003208105f10025288042082fce900042480ac080047f02eefc81140808ab3001b9c803c09a97400d80a164c02ee08018df09ddd0818208033a300071c81060800851b3a480800808005a700aff0803a024b7c00384b4ebc000608048ef01a68080460814ee500012c8032080003b057cb08046dd1c24000e0803a1f0085188030097d68001c03c8700002465994010e08124690024b080769e4c9c001e1000017688e1880020800d3d0142c4800c08a704003c04d414003604e3e8002a080e43b0002bc80180cc794001c0802e9d003aec812e03a5b0021a0800e1d14a0fc81e2080366d03c0988004953e50005408064150210d880323f59cc000624d70800060816bd30002ec8082d690f800120323f4003808001a306ac3c807e0a88080088034f08011a0800dfd009504806c,
  0x803373002e7480f808049e700b96c818c08033eb00b044806607c8d000f408004d500820880900800607015168800608001bb06e2ec801e08007090616808026080094d1f0f3c800c08079ff010da4801e0358a001500801069003d4081ae0800175312414811005b3f4000c080836f000754805e52cc50001e0802d89010f8c803c0801c19000d8c801e03ba000054031ae80084080055d007fb0807e080002f0908948174080115905f10c80c6587fa0004a0275fc011408006ad6459ec80b4084a98f0000dc811a080629f000748800c02a8b00024080002b08001252dff2900300843507000098805e08001af080024b008c1d02360811a3b0003a082d00801327001100800c0800dfd5b3a38804e0e6aac0016080b7f5003de0803605736c0072056eb00060b8e870000608011a5001464806c50d90c002a0808f4b0022388002184b64002a0800301078f808004091c75b00004881b20480c40028080008b2682248024,
  0x1a4ed800660804045001124802834b30c00f803382400ac08004d503d6d480022fdd6001143a6f8802aa080051b9ca05c806e05e92800160a16afd00000c806c0800653004b2480500607f4003c0808cad0072f4812c0694dc03940800305060954802a080244303abd880200418b8001c265f20003c080031313a088800e093228f00002c8004075ccc0068c81ab4005808082f100cfe4800c080514902115c8008cea46400660807a110014b0801c1aa88800500802a6d001e2881da01c7e400f4080e801005d5482d20801433000d4880220803335005544801e08002ab00d2188086032ee400e2d58268013a3143d401ea08064f101242080420a3a3b300000c801a9523880048080025f0800281006a59000c081f067000700801067a8e0001e0803b59027c54804e0802e3900fc78802a08031610039e48062080062f042d708022080335b05937c8050080cd9f00032c8034,
  0x47434014208006fb8cd408812609681b700000c806808a974100002c802a080089b0045888034080025f01fe90819a08041f3000d9c807e0392c0022008005173a7e80817c0812f13002f38804614c78400020806b89001cb8800408572530000308072073f44005c1c7df4000601ca98003a080680300059480020800aabb9d4d0802808000532e2480801217fcac003208008234de7d880280803d91048168805617e6f400060800bcb0d68d0800a08006d906741c805a08051a70043f8806c08002cf0352b084b6a5e4cc00080804f09000c34802e094d085000018803c01b00000200800da3011440807068dba00012080280709bf64803ea64740002a0927d8d00003480d2080f8e7005e188060063448037008211d50000788062084319500013c800c1f3204005a07799800220bc31c005608002ab12b1288018133bb8004c153420002607225c001677d7380050,
  0x8006f110842c80124ad288004a1ba4fc00f608000e320c1c880700800ae7009b88800608010a50f98dc8018081fb3d000234802004b07c007608004494218908066080282104f02c8038080094300521c810e0a4038048608010f3063f8c81140545140004080062f006114803c0801e01017874800c080006b080022302a33d00de08016690134d0800c08059ed000738801e080c61300042c803c0803f9101db5c8012085db3500006080080899fad00005080220803b110048248024a381bc00081a74c400700fda34002a01ea8000140801247100118801c080007f0445208048cccb1000f608000e311982c801e0800653b39568801e080034709e69480f6316440001e08002cf6c354c80a421722c000a0801537001b78800c08459bf0000f0802ca461f800582fdd08002a07fd1c016e080004308f9588020ae7dc800788dc7b800160800d0117b85480540c9f9c005419ea1400b0,
  0x80044fdbbfa0800802363000060808e79010484801c03921c001e0800b2300c8d080660800355009e948008088322700010c800c080cfd10036ac81267509b0020208001df14a4a4816a08043c701ed8880ee08008830036fc8128281ac400060800eb907b68080401bc90000320800f950bcc2c80060800b6f032a10803608001cf01ffdc801001a5d4000808002f901e4dc80b25723d0005a0e8ecc008a0800ac10355c8801a114fdc0024c54e1400660800c5f005a80802e073b9c000e1dee2800120a8b740030044c0c006a0624f000780800617011dc0821208016752b68ec83100815e9f00107480b00625e4008a02bf580028058a280050083ffdd0004588024031cd000160800185018f9c80020549a00058057d50002c08009a9006218825208015c505ff9c800403b2d4013801b08400060803121006bd080020808cc5008d348028,
  0x261588000c053b80006608026ef03a4dc804408173d50003c480160800c9d0f4800805a02436c001a08042e30458f880703423480030080013905ff28802c2c758002ee8fdde404c20800ae500c6e0804808007cd5571b0800a08001370135848026334010000c7c3498001c4762200044032d980016080fd19002d5480240801105005e8c802408451db000084803608006df0023d080541b9af8005a061fd40042080337f067cb08020979a500096080115f000f8c801608010b1089c28805a080146b000c3c80660838afb0002e8802415789000128946840002081cc4f00156880542b9060001c08001a307f098803c406c50006e02c41c0010080520900c2ac8078080013d0774b4805a081f7ff00063080d8029b20005a0800e5753bf4480e6080319f01a2a081f00800e090030c082e80803d79015ff08006410c1c000e77d1b8016208008ad0220948052,
  0x1af1900060080ab71001d10801808001b722278081e6080008921de3c809806d3b4003008d2ffb000014800c0875f6b000124826808b4395000024825417a20c006008006fd027fc4801208006bb007690800a0800c770271a4802a0801381082fc8801408060f50141e08004080dd5f000138806c08002392d51c080b0096a0a700002080701800005843f00801e085d47900003c80ccc61314008c3d109c001208f6f000840804d33009a48802808004eb00c2e881220f376c012c04730c016e080035b0123e0837e0b092c007c08850c00060808261000c60803c02635800905e1a48009604b054015e08005db01ae60809c0801d870070288004096ae00018080065b09d4d08006081ea0d0005f480420802bf30310e08038080025102b570800c046fe8002a45583c0010080358d041eec803c080a37b000474801e0800dbd5ae79080320836d0100008c807601d46000681ec7f0001c,
  0x8038cf05bd3080548ccb2800420807a27013cac806a08009d95be090806808001f3080035500e321001e0957ec02d06b584c01d80800647064dac80180801a23007f5c8056191108017a081268f00354481a44052bc006417493c000e0a8461d00000880580801c19021b88804e08138730002f4802a0806fe30016f8800e0801ead008b0480284fcb2400120211c8000c0802717064a70805a32f904006208496ff000298803008174a90003e880a203a6cc000a0800101013f2080240754f8008c612640008289616c0236377a50010e081090300566c82860ddbf800142f2d800036daf8e4000a027c00001e0e71a4007e08001a5c9cf48803e08091450039c4802e020f70000e05bed4001c080010d08001d30f918d00180e5c5c005a0805d6d00055880241b30f00014097f88d000028803c188710008ea3673400068c4078009c,
  0x2eedc0064080067f58a28c806c080121f0024b48014083cd2d00005c81ae0803a5b01ab38816addafa400a008006c50b71ec808a08dde0002c0406b800163e4084001e080035f46b8a0805404f488003e0804357005e248034080019900abb4802a08008db004500805604b974002205ed1000b008009f5d6e0708022212fac00a4080059321959c800a0c441000420802e5b02a9e480a808033fd00fe9480380800277005cfc82220804a570049a8807843af38005408143cb000350803411de8801b2218d340456080116900443880040805b790015f080540803c8901264880247cab800072080017f013c44801208046330039a8807a03943400060802983002c18802208001c9007eb480300800df309cf54802a0801645026880809e080002908000950dd505004608047fb00ade8801e0800da300477c803ca63524003008098a7009edc802408b92f900008480425db80800080813ba3001d48812c,
  0x8000b307b3ec8376080160900d3e0821c0801387002238804e0803e7700354c804a037fe800240801e490f1c108018080002508000832b04c1002a0da6a4004c0822a87000654801408036d100067c80163f0f000020024ec00006691234001e8cc64800181e6b4800421252b4000482854c002c260f2c0082c14fa000965b305c001e0809e2700055880980820d01000ed88012408b24003c08a907b0000448072b12978012a080143304589485b4080cc2300170c80d00806a7500050480183f318c000c080e681005cc48038089f6c004e0803745012fb880184e8788004829c69800400803d19023178800e023cec008e0800f6b00516080a8080308507b21080b60800599046ad480961d4148000a23d654003009a1f4006608069650162a8801a08002690acd8c806627176800a20443b401b60801ca5004d9880be0802ee70174cc8170,
  0x8002cf03f0c080260377a4002a0a4060000a0800fa300fd5c80c608000a3108780803e0800ffd00599c801220ca2000100800445289440800e08014e70cab7c8090080314500082c81200d352c0040b4647400ec0803d7b0004c480960a2440022008009591f7280804e0800469175b0c8038046274001004460400384e988c001c08005bf7c0f2c8024080f1750012b4801a080019100d9d080900497b000540800c5f4ecd188010086612700004880420800f53032f648044080010f06d51c82a01375f400700800cf107aeec808008009770740a4808a03b8880046a48a7c0056080665b01a3908060080251309c6d080d20806d5d00044c802802cfc4001e0809b450001e0800208005ab1b03ac803a023a78003608001df21192c802c07b1cc00162992f8002018a64800ac1106a00120080c8cf000ba081a40804b31013b488174080161905e59080080c88a0002a,
  0x805b8700052880180bd798000e9d8764005e080ebc1004a40802012c080006a059b8c00a808004e10cfe3481440b6424008c088955700002c8088080121d2dc4ec802c462d9c0058081768100012c806e978ad800f0080018d040b288160081b4b70010c8800c080796700957080546d5c7800aa0c2264001602fc8800a4319be0039c0808ad70044d88042080909d00a9f4804c375fb4008008000fb06e614802a25feb800720b858c007208000d302fa10808823cbe00054080cdf700280880180217980020080023317af88800a16dcac005a1c26c0004a0bd50c00d6080000d14400082760952d4002008374030007c480420808c27000410803a951cfc00d224505800cc0ba120002a197a9c0038080597b00085c800a080229d0018d8806c0801e4f0045f0805c14cff8006c080134501a060806408000b303a6c881ec,
  0x8003d10188408036980754005c02dc1c00400a1b5c00060800059080011505ea1100680800a7500224080420cb4940004ca142400061f411800a208015b50056648050083e07700020c8030080a1c300454c80221adc6000b41000025c0538880180693780060080008b08001190203890074075da001445737d800d00d6788008a08485b900003c802c08024af0c1654802809b49ab00000c803c080325905c16c80320810661000a6080f40825667000678802a0800b5d01b68481c20800c5f001860818608044ad001b6c80d402580400100a5c75100000c80200790cc003004e2cc008208000a30800871017a1901f820e818001a02a78400a208037f3034a80804008005b3003900800e3ae0d4004c080044f031b6c80ec0476bc001620da6800b6080075701139c80600c18a4008a080202d00176881141a1ce000300800067080009705df810042115c1c036c4453b4002e,
  0x207dc4000a0800115066f0080261714ac007c10000650827dc804204f21800181a3bf8004a080ab010003bc80062d1da8001006d218000e110f8c000a0ab5280054080430f000930800e080013301157c807e08002510e38a885be67df2402dc1a2a0c000c0810003004fdc80940802615027f9c80120800a21af5cc080ec7cef2800060803e630004248016038370004805e020003002ebc0007e08008050020ac800e08000e308007eb016109004646f9a4001208085db0057a880201ad338001c0800185010680807a0bcedc0012080040f5dff98800408019970e5e6080240800a490089588084080020914d870801a081d71f00039480180800aed00b774804627ed6000606616e0004808001e7d2e1f08036080048b40ee048008075cd400d21992b00094080160f073fc880ae02a71400c608003fd0985e08380080035f12356081da8adabc0016,
  0x800be10360608054029d18007202fd84000e0800209080022d044c19000c08000e90fd060803005e300006c08003b9008f488046080015d572d6c8404d5691403a808061f10043fc800608077b90016a8806610aad400a808a088300008c80360573d0002e08058a3000564801208002870c7f50802002a67000a0080003508000830a8391005c05fea8002a08378c001c08006ad004c5c801208066cd0009d8801208000653fe00480181da7d4001e086d78300004880245f3a30004808000ad08003a903b6a1002c083383f0001888022080037300780c803e1ffb58005808037ab02aca8804202034c0014978dac002404298c000408076b700071480b00802ea5004894817e4f584005de6f289c02560801b9d0c42d880200804459011c68801c08022e1026ee0801a13472c003c1b5c2c000c0851bfb0002e4800c08016c300a2c4801603bbf8001e93852c003c08001cf086d548008,
  0xa37c8008e05d24c02000f99a4001c0a8f10b00000c80062300e800a408032d1000a1080061084e4007c0816a090000cc80060801091017a6083c6ab452400920800ed5003e30812a088b10300002480fc0800e4b039e04803e0800709002518801e080877f00ead4800a0803d7b00aff8800208000c1080021d154ebd0028d1d53400682f6a2c000c34b0ac001208010a300648880420800059080008b0b288d00960409d8002202bcd400180accbc001e647478001208039b3007224827825006405bc080042d007c74817c0803b2302afbc801c08002dd05eeb4803c02cd54000e0804f2d00d168808201b41400560267b80028080017b0a4c28807408937a9000020801808000c1424330800c080009d053188802a028abc000c080006708002810375ed40460801cb7005e20802408003fd011e68801808005a70627a8800e03736c002e053010005408018b9009b58814401b7800030,
  0x8082b1003bdc800e21887000160801393001554806c158994017408001a5092ff4806c0802b6d00ef3484b6080472901a82080080800e4b012c70805a081be690002b48082034458003c080152b0968a0804e0800b3f007a1c8002080160f001f00806c0755a8003c080079d1e479080120804f6d004c0c8004080015b347db4804258d10000d403b858001e08003fd01930c804604ffb00036080e2ff000bac802c08021490f0ac48052410b680062121b4400ba0800623371e3081a40800d1f0021b8816e081f96300044c800a5204b805fc0565c00006a76e4c0060024dcc0004080187700a074800c08010210be17c803c080043f56d3e480260d2d1000041c3db8000c08004194f3230801a08884ab000064802816ad3c003c080006d0aaba48018758bbc0096bd44b8001408012d1032330803a02e14c00060939ad7000030802a080954b00407480180800347005094c10a,
  0x9a1e0009c15ecc8005e03d56c0014080c90500023c8012080022d00faa0801e080696b0003ac84ae45f43800900800da30012188012080337f007e54804403aaec0004080243d003b94818c08034910013bc807a0801ca3045d5880180800773014788803c2d220000280800f6710ef30801204ac9400628f7d48005207c05c0104081a4c5001934811453b55c007c080417b0015e4800c080888500561c804a08003df44b63081ba08002ef0d7a3c806233ee18011e08004638630c482ae080010707f5808054080013d322b58802228f524007225ec9000060826f530002c48032024dc0000c080b11f0071488052030cfc002008008bd3cb684801c08023030012b480483b9ba400740800cfb00ed44805a0800a6701892080b8080020908002dd008491006208002694d0ec48030035584001207f3d80016080010d509664808a080064d0661f880b4082a605000a80819a089e1350000348010,
  0x84fe80072080048b00cc2c80a608008830040c880c6136cd400086df9ac000a08039e501d358802624de4400f62660f00022a11f0c00923f869800100804c3300b478800203ab5c01f20800d8b04ee8082a01b1cc003cc578fd8004208001e70724ac805208019b1044280803008238210001e08026080050923f4f48022080b1bf0034b0801a0807277001154805e0800223021d20803c0677e80002ce0584002852437c0038080080596b93c80280800bc316e5f4803008036d1025efc800c080049303026480360801ee3007290803c04840800782ae118001a08013f911551c83700806fa3000474801808631670000248050038074001c08006fb00354c80242baeec004208038e10116a08008080c3a70049108124354d3800743fa160014411090800a61dcc34001ec884d0002a04ebdc00080bf0a40040080399b0004a48026,
  0x80692f01140480ea080074f018730806a1076c4000e08000c1aed600800a08017b9002fac80261d0020007e081008d00100c809686f0f800280814bf3000738802c080009d2982b0803a18fbdc0120082324b00051c80720800e6b0f7c68802008028210dd93880940803db504e630804e7cbb04020a428760020a080060708571c82e8080881f002064802c08114f50000d480062c1ab80042046d54001808035330085cc80d6080008908002ef07624900200801c55000ba8803a080013d028a1c80b00826e370007cc800c097c7d3000014800a08446800d4047fb00066080319100b81c804c06aa04002a080143b0023b8800202729c001c0d84bc0134082228300008c800c080bbc9002bcc802e0eafc0006e39620c002e036618005608005fb089c24826e08000a7b1810083f8080ede30001f08066080c92f0036ec801c080008b08000ad076cbd00240aa5d40024080d08100030c80a20819b3d0013c88098,
  0x5b14c000e0a6c8a5000008803a022524002a0809e3b000db0800681e8bc0036bdf13800b60a795c00041a6d9c0002028a00007c080db8f0001f8800619ef24006601a1f0004808002a1028fe080c6080022d00cdbc81880805e8b00047c805e080007f113d1886ce080022d017ad4803408007e1014fc48008080026940a86c80a83b5a6c0006044948002e08029230030fc8050080106903c62c804e32c240002e055074000e49bcc800400800bcf003a388056878cec001608001390800191012751000e039944005817cbd400ce02a118000c08ce7730000508022080527301a04c80183ebe0c001a0b4ecad000008805808bfd0700001880c00800b99025fc880bc0803ebf0100a0823804eed000e60801b6b00feec80222d34200026067424002a080032b137080803608024b50971fc809c1fb664002402176400d013a34c0098,
  0x1ded6c00d00daf7c0150080039700705c816a081f697000ed8829206c204019a1ed4e000347198c8006ca144e0000e081a75b00013c80be08060d900166881380804e53001128804208075b9000a14804414f7040024368cd400220800ec3057000807e3c44dc00d8148764000208008290046d080160d94dc003211074000125f989c004e08009775e4c00807008012cd00c7208014762c88045c0800283096d4082fa0802fcf041b04805408a0dc00240800047058c3c800a14eb7800480764e8001275275400360b1f78000e02879c0088057b94002c0814d0b00022c81b019d0d40004031d04001408007b500480480280801fe1000804800e08046130003888028449598002408002a5005bb0803c0804723002e98804208001511c62cc80720800a810017d0803008000e3023f70804441ed08001ccfb1f0001e,
  0x8c495d000020801c081f6ff0006788026097054001e0ddae0000a0804c55001be4800c080009702994c808006ee9c00f44ac0c40018080015101478480243041c4009c12b75400d2080094f063a38812e03d1fc00060801a0300605080280c9c0000c00805135005280824c18691801380801fff05971880cc9fd4a0000603d7ac004e080010f18e4188036080972b0003248020050fec006c08277c1000a4c800a058e6000562dfde4001808005c9026974800a08003ad7cec9080928a20a4007e1a189001481b960000ec096548004808001f702e838807817d658012a16b9cc005c08001b7137edc81561001f0037c0930d8008c0444a0002e08005e7004ca48008cdd80c002445ee7c004624e16000720a063c900000c800e55f120000a080020b00a5cc800208103490053388010c5a648000e,
  0x802f570083b8800e080055d06643c80103484ec00720800e870c4878807e01bef400020801051000e1880dc080017f98f280801a08001f300b924802808c1e1900008480184d604c0066083e39f000300804e08064c10052d48002081136b000520816208001fd0a3c34800a2b5fd8005a02559c01ee758bd805b2080012508001c110c5d5000a08002e71fc98080a4080377f001438809c2b07000030080b5bb001e20800ab0658c000c0863f7f0000b4802c0800aed01d0848036080ad8100b710801608203db0008ac801808032a702369480e0080149f13d854807c98256c00380800dd300a9dc804808009ad08e06c807c0801cb500492c806002bb240030080174100399c81942ed7bc00fa0804f070257288084080003d1e67e081a40800443014268847c245ce0006011d9a00052080b683009ccc804e080166d20fa6080143282e800660803bff008df480124484a80024085a4a5000040801c080012501486880d4,
  0x830b210000dc803c08047e1003b24803c0804d8300484480160800e092368c880380800679016b588048080063d00aca8804e0800c5f0221cc803402a774002aa994100138085c94700018080081a3630004208db8f900001c8054080773500047c80483281d4004e054908048a1b68c40270080468d04b44480380803eef0015d4805e2c3a4800600800ae7004d88802408019c7000c30806608001cd0957e4800208041bd0011e08030c2c3c0002a08e8dbf000074804208009f7209a6880120821b17001124800c069a3c0066036020006c080080f0dbe4880c6080726701bf64802a8f14e801240803e77025f2080f20800f0d0014ec8022a331b800020800f4d01758480b808009436941ac80120800257c1d3a08026253654007832026c01d80801ec50104f4818e06a97801900802383034e1881340804ad501a0b080600805789006a308028301680002c2f1a8800c0081c4150007a88028,
  0x800455092e3880240212a000660801241143dfc808c0884211000034835e0800f591ecc00841008089f50014208010080002908005d50e13c1004e432f6c00020802e03038720827025654000362217d4002208016550aeff080380808df500cca080104a3100001408016d90272a880180802da1000a4880220d8f9c003e08015830021f8804008718b5000048801408030a30005c0802e0800d850539f4805007aaa4002e393ca800440802eb703f62080640819b97000288800c037c80045e0849a210002cc807e123c3800d008005bf004098806c1aa63000260800ad90b9c9c8388080010f080013d05aa7500800319ac00220801c090008d0805008042970004d0800405a978007806cc18001a081005d00073c80242e8d6c00300800da3036a948004057a14007408030c706ab6480240848c070000bc80060800139b9f0c88034045a50007e0805cd7019c748018dd04cc005c0800a750073048024,
  0xb0bb0004208001fd0b81c48036080fcb5000e40807a08014990014748060080047f0315748022080e2190015d8815ccdabb000500cbe90001e048cbc01140e816c00ca08011a100cfa880480801a031596a8801408002a5005e4080240804ea100177880160800047080009503440500140800ce50337ac801c0802965002b8c800682f1a0003819613000400800e5904dd3080d2080002f08000c1349d05006c080107957b544801e08002f558aad880f897d76801f808008410953c885ceb0c2140018030834002c44485400a203683000120800a310316cc801e080148d000fb0809a0823740002d09b38007e081f5af00008c8030a190a40016080033707deb0800c0869dfd000048805608036e90097b4803608010af019120802e185d3c000c080668b002274800c03c69c00320802dc5003590800a129f0c0042040f98003c080e56d000360801e040a7c002a080243d0d97108054,
  0x8158b1000778802279767c008419dc7c004208000e506e9888014080013901397080ac1f5f4800440801ad5009b50805808002ab101d608024080059f00b4d8801e080022d01992c8036372f9000020804c8d001cfc801e0800065080009d18eed1001c5ff928002a080327700774c80122cf1c0002005d2000066080033b00461c8012ccdb7004500800dff00305083ee080001d429e4c804a08000d3019400804c151a58005a0547a400f802906c00ae4e918800161f67f4002c08016552edd0480540804eb500032c801c1b2de4000c080309100132c801a08048b90058a8800408010c10adfd080b410f758001e0802aeb04094480420afe18004a025d2c0136081b6a10004f880f00cb9b8008001f6a800120a51640022778ec002960b94387000004836a080002b112d40800208578570002bc8064080399101cc8c80080802f6f03e71c800a0558900090,
  0x80327b001b70807808198e500178080840b09d8001e080060708006b90048d5037812abac03002b3acc01e0080351700094c80220805b3d009a98805408693cb000060803808007db001e708094812a780014080017f0459a0802e0800233008a5480180bf55c007a042160000a080689f001f14803608002c50b86e0802a0874f1700003c80080e210c0006081662b0014b080040800c0b00a9f8800c0803e87002a30804808000d37572c08020102680006c080016f08003e5013049000a116a54002409558c001e080364d00c45080240800745150498803c080486d000330801e3ea78c000801fc7c007e8bdb78010008c6d5700001880aa08056f30102c487a20801b5501c23080380c8600002e080387d0022ec80780801f4b00e484802a08005fb002a6080920c9514000a08004c119d11880680800d874b5e48800c08c56fb0000408010020760007849719000140801e6d00de588004084c7c9000300802c,
  0x80059902f3408012080b99300ad3480627961780034082bf4b000a5080ae08151cd000f24809e624db800100800a63391c38804205b524001a1000013113000803608003b902460480225f3490002008022910295908076a053e4000c0cd014001208130ff0001f88002059704004e13bc88000a25ac7c00143035ec000ca80c140016780f48033276f73c008208022f7000d2084c201b6b4000c03e01c00020801f39042640804c082265d00103880500801bd1003478802a080092b004d6c800a30d0e0008008129fb0000e0806008017b90fc1a0801c034068003c0809da50001b0800872baa00046081a1d300029480da0801b25002720802203c2340050864e9c0028020a2400560800293039980800408001df057978800808156f10006b8801808053b9002b8880420cfb0c001608056ff000df8802a080625f0079ec8008da11e4005a,
  0x80258d0044ac801e692d78000c073f80009e08004c130901c8028049c14002a77aae000440800bcb0c1b88802a080009d08001330ba7e501a41e6f74053402ffcc0060d1a77c000444439c00060800377007440800c0800617004338801e08000fb08002f9069edd00240b6604000208013ff000be0800a08060bb0013ec8084099834000608862030000488024080060d00df5080260801ac901738c8064068fdc0008c212e4008e1f755000120800fe900459c8168080015102a3b4800e08008c304df2080065f54ec003418132c005a080085908c418805a02d41400bc08002d71a4154802ad18b080024083ca250001308054080637100e918810e080925700908c82c808022e513233c83d805103c001808889ed0000fc8002080085102d0e8801e08036610008ec8010080036d00e7cc8020080440b03a2d4806611a370009608026c9000af4800a0808d5f001cb0804e08005150030e4805a,
  0x1d718006e3d7da40016080003d15120080d81974300056080078b40e5448006021ea80096080018d1b2d44805a2d66f8000c080043fb4c6a0807e083cfb300004c80480931cab000014855208023bf02e990801c0804fb7023b6880480800aab006768802a080501d000c3c805403cd2c0006080074f0029a0805042cb000004080004f08001670505f902d2080155f000eec80184fe53c001c20058c00260800061042d608040096ea0000e080684b0003c480480648d4000c64ca2c003a100002b0a0668801258f4ac00322988e0000a080120d01803c800e085c6c900007080fa1c515c00ec0821109000a9481f00801c4f00ea84839e0801e3d03ebe88028083ad8d000078805008002e3019ca8800408ace0d000090803808002330489e0805e080158f067e8480080800d5510a1d48046116448001a23bd6c005207fad000080800ceb005ae081c8080d6bd0002b080a804bf400076,
  0x8007e104b4fc801e58e3f800422463040022080e77f0020708002084c7c001821d0e4005208176b90016f88062080035f015de480d606b478021208004d54a40f48060080157d0022ac82be0807e2b01290881e4482b20001e08039e5007584800e08061c70041f8804c34e6f0004208009ef6fccb4805028c79c004e085f6ed0000d0809c0803b5f0006e88006081520b000dfc805201b6a8004841e3c8003808001c9359828805a081d39500015481300354240006080bbed00250880260815805002aec80d208635210000b8802a0800355006964802808042e3000ec4802613bb380004080008336eb80800613b71400908f9fc40012080009704cb30822802fca0006c0811eed0005288242080b5010009948112080002f12972080380803d21004f30800a058cec001e0813633000120802c080bb970002d8803408191b90004e082f65bd234001008079cf0029ac804ac56e40001c,
  0x8021f500599880be1aa12c0014020a5c003a0806b390003c080c20819fbb0014d480be080083f00e7c080fe29972c0156c3426800b8099fd800060609b4003608009f502d8d0802c1efcc8003c046ca00088080ac930069308414080075701e6d880b4080006b066cc08002787724000c2ad1d4000c2deb7c002e0806ebf0002d0801408024dd06e078800401ad000060025bc0002c0831ee5000128800a0a42e6f00000c806008001e700d7dc805c080adf50003dc801c0877bf100003c80320801c4f105040800402d198001a16e4dc00ae0800df3001ad8804003b05802c602f44c02860d73d000141a9b4800e208007db002b5c80b6209e1800fc0800907097fc0813c282eb800c6786264000208025e1000d48804e39049c0070088d4c0078080013d00dd0480126dba38002a62558400180801d7d0366e48008,
  0x5840c0052080067f013668831e0830d1f000054814c518324011408069a300adfc803c38f48c00720800c6102a400806aac94dc0356080062b218d80804e844f940034080adf900054c80120261a8000c08002410978c0802408004930c67c880660801505004284802a01bf48000808007130020388046080696b000e048026ae7a90004687a71c000e080786100026880180b6520f000008803c08012af00c3208088084155d000210809240cd9c000408006cd00e094806208001f7077aa08132080024100925c81602e188c0050080007f0bd22c80360800313007af0823a08025cf001904802e080001d818ee0800c4f051800140803a1300056080100966c0000e395344008205976000060803dc90061d480960800025069858c006080a0db00050483a80804c0d006c0c805c33496400e408001f7080026b031ccd001c080079d00231c800e0808ca70003b880100b9a1800cc08088610003008014,
  0x80079d00aef0806caad8e8006607bccc005664f960001661f4dc00300802363014514801e02bae8003c0810f790050a0800869e110003c080026b38ba688024039970005a0801b2501669c800a4ddb28000608b9b3d0000b4800e035ce0000601aa2c009608036f70059d88096080610f0037dc8082080044f0e5a8880180801169053988803c065af000cc080049d1028588162080098f0bde6482c4080011b10898482b2141b58002c02fc30007608014b104f3ec820a0800dc705e6b0801a2834e4002a0858bd90000e88048080474b029708803c080189b008f608064080003da91538801808001a50336788024d1bb60002c080017f012f28801e08003e510195c802a134c78002a0803143020494801e0817d8000a0844c890000cc801408001f300ef14806008021f1003acc8010188b7400140873c2700002c80180800a8100d57c80a208002094021308030025e7000ea,
  0x801693001e1c8006080045d003e0080a02c994000060811e73000264802c0802b5500351480280800fa101da6c8032082298b0014488006080110b1e3724802e080017b996240803c083f6bb000258803c080001332fcd0809603a6ec020a080016f0b3bb084ce0f54cc01b60800359005b688012080029363e36480a2080dc93002760802601afbc002a0800071807a0080300346a0002422892800821b236400140c3fa4001c4739dc00206125a4001008029750006cc805a080004308001990aabe100180800e1d02e8308026080162500c52480427499e000362c818c002a080f2090001a0801c081e90d001938807a064e7c00064c83580036074d34001808000290f173c80180819457000a1c800608001a3075230802a08076db00062c806608038dd00cc70800c0803fdd01aa0887980807f8d0045688070052f08002a0f0ef4001a080035905ca40800a0a983c005c057bfc0022,
  0x2956a800de0800b2901901c802a0a175f70000088012170ef400460800709dd5cc8802008d278000a113e8c0026044af8001033ffa8005c0b6ad000b4080057708d248810e02de7401a208078d900e68880aa0801b230025f483942ce9140024080015d132144804807e804000c080183b02856c80720800a21036288802451f5d0003c022e78001a09df71f000014802a0800eef0bebb0808a09d4cc0076630f90006008007e1bee1b0801a265dcc00360800a9705e91080720800b65101024802e090990008c0a00711000008809c0800b6f0a730080ca087b49d0000cc804eb4bc70004499a9b8002e080a1ed0058a4800e1db0900016081312900155480d4080e94b0033d4847a08014b10160d8805e0800e6b02f22c80b608045bb0106a081682652d0000a0802605000dbc804205197800080800d4f0674d8800c0801ac90833b0807c08060230006a88026,
  0x890a4f000024801408014d5000f5c805808013c302004c803201be7802b00809e8f000168801808001370121c880b002a00800300809b9f0010a8820e2fb9a402a827b2cc003004e76c01b6080025f00d700806402fd78003c4095c0001207ed8c003c08007ed003d74807e081dcf30000d8803265f0e400406758dc000c6147fc00140800be10093bc801811ebd4004e0225c8001c080020901fe00804e08000d31756d480380801e1300dd0c803c080a021000e44805e08018a7034d40802c08044a100267880160335ac00380d13bc0046080003d0ff3c080668cc3ac013e0863f9b00007880c0087318043a080008308001c90900ad0136081b6a9000468804e023ae4002408000c1021b1c803e080b9cb003ef8802208022f700daf480080885b4d00002c801608012710a84988072087fa7700002480ba080018d046fe0801a86e64c008e04d25000309f19b00014,
  0x8000fbd3c128806e080eacb0056bc800c0af85c004805e96c002ea766e800142fcfc0001e0801ec101c84c802808bbc09000024805a08045c7000480806008001b701d34080500ca72001020852c4f0003048088080064d00483c801458f7a4004608004430800577003dc9002c08005db06ce0080a008149db000240801e0910d4001e080158300166880600800251009258800e08098050070c482fa061798027017ce280070709338000c08001cf3008a0805c075c5800be0818ed50000fc801a0829b630001b8803a080059516ea8c807208000f103eca08066024d8c00302021f400080800e870c29848066085f7fb0000b881e60818c9b0011548070080360507dab4803608016bd000e40801a0ade6c000a087e88000208001cd020dc4804203ad300018080004f080016f1be84100280800d87097e9080440813b2f0001b88016080092f0152c4802a02d46800aa10217c00221363500006,
  0x135600006c13d958039e02ecdc001c08006a18c4e94802008007511a648c8024088064500008c80120800d5506c02880460802861003e7c8002080052f0f70a8800401e9f00008223ae0006a080138b002fdc804808298c30001a48098080469d0420dc801008b653d000054804a030fb8008a16817c00702628b400d46b26f400cc0a4fb402dc0c36f4001808012370b82d4802e08000a7021de0801e080b443001fa4805c78e774002801e5c400120800071080009d7b5e090014080214907c6f081da022f94019008002936701dc8222082ee2500007880543544b0004a28f5bc00100801dc5000c8480180807e67000a2c800c08001b7080025101a965004a84f64000280a28100114080042d0091c8806603b69403de16bb40002a0800d791dbb3c800831b284004e0bc840002a0800dcd001b64801e92a730010e08053ab0318f4800c08322810007dc809a,
  0x80028d0182308018083093b00098080480803af301b43080420b10bc00341c3efc01aa2936100014048a28002204e4140008093580f000014801e0800653270a88801208008dd0042ac802e0800259526f0880140aa9f000dc58d8980128080003d9a94a8814805ac1800140800d014127908018080422f0005e0806603090400421d87b0003a01d58c008c2d05d4000a1150b00066080006504b5dc806e08000610340a880f05334c801300800c5b5360b8826c08003ad012910804c080293f00232880140801391000b90802808007090a8de080021cdf5c01360800841145e9080de35b3ec002c36f0dc000a0805d4f022818803236f3740016595e48006e08000b50293248058080016104869c802c20cd4c001c020d3c011c08015910af78481d2080005906798082281a2a1000420805323001bfc80d42fce8400120802507007e208070,
  0x366494003a0802e5700160881520834d090004b484de0df0080014064b70002e40d5bc0050080049d24e44c8022080037108005d500c271000e0e7c4c003608000430cbc48804601eb1c02180704ec006608020ed134980807608024df002754800e080170f007138802e020424010844b9a400206ee5640046080045d00a4408036bb9e9c0018081b3470000e48122ab1960007e55d28401f0a16de400c2080015116a00081542bd538006008058a90013f8800808097a5000f98805208000c50c2904801867527c0006080082101dc88802624c53c00a22a55b8001e03c7cc002808cf8650000848006080001f08003cb266881003c080c2d50005288068b087f8002206ff6c00960800b2389ffe881b2a7518c01fc08008e900f7448294080014b080037103924d00140800fa10035fc803a0801915004398807e0800455139fec801a0801615000c58807c080387d0031808068,
  0x80594d0028ac8042341db800fa7b348c02480806bbf00032c818408021e50057b480d8081fc090001bc800208006cd18bac88064081bee70002d0806e08032f3005dd480720eb8500042080b46500751c801e0803275027fb0833c2fc9d800a6080161500354c803009a9a400aa02b6480010080026b007038800208000fb015a04800c0c31e4001009c9aa700000c801e08008f57f9f80800e0a5b6c0028130a64002408001b109bf0484083c7bfc005408086ef0055bc80260807d45000e088052031c5c00300920ac00600463bc000e08003fb04e20880247a41a0002a08002e70072c480e8080c1c300033c82a02bb84c006c0801f510050ac8056067d98000c032320004ea93f040018799d540006080094d7b15988048080191b001928801c14580000d4172168000c0818cb90001c0803408b978b00001880ae08007c908008330023f5001a0809b350085a8813e,
  0x149e20003c050c5800aa0804a8f0003ac83a60e42b80018188448020c080014b2148408012080050908007bb002ef50046082f26d0004b0803603372c0072080249b0006c0807808004d51bf510801e080055100395480a45572dc002a0801c8d008488806a5d9a440032080b015003d40800c0801105004ce880a00a29d800847528e0001819545000b0358df00018080595d0085a0800a08970c005c08035a100071c80b2566d90002a046c44015e08003a108005d5004f6100c008004ff0116e081c808001370eacd083d80265a0000c0805a11017828801244614400a640ccc80018080002922ffc8808a09054c002a080022d66b10080600809a550027c080381c5730008808008bf003840802a0fa47c01d608052b1001dc0808249bb3400480813bb3000324801208067cd000588801208002950714e480143e7d94004008049630040a480262d4c70002a,
  0x1be2000ac08000c74c4b68800801f8b800640800595132ab08036086c36b0000248020080521f03312480ee081479d0001f8803c0f4230011608061c900454c80282b3d4c003008260ad000624802a08000491a1a808032b277940070c008ac0042080497300bbc8800208008590178f4801c0800fe90cedfc804808012b503e094802008006653825ec80342a396c000e080038b7e1688800a086f34005c080454100f1cc8238032bd4005a60d63804942bf2500046080002f175c14802608008530082d88018571d48005208001cd6fc48c801e1fe55800260874ac001e080553d0044e0801c083104b00043880a8080013306301880063c02f400ba08ce380012080006dca4c1c80020d5c500030081fd4b000130801001b2700018023940000e07b6bc00480369440030934894015015d12c004208053ff00547080061c82fc0172,
  0x800259658164800808013ed023084802403c92c008a08000c5070c58802a025b64004e08008276e8238800a080013720ee24801e0869d6300004880240803b7b061c5080600800517003030800e69cf8c003c094ff8300001c801009bc67700000c800ea7ba8000401a970000d2ca3fec004201a50800e608935f90000f480f40800049048bc480b40803af3014e14804408005990134fc82aa336060006209183400180d020404ce080040f415b108064080b58d00157880440803f7d002000800a08221b10006e480060800fef0070208006021f9c0080088175500001c8006b63498000a0fe3ac001808112a500018c80148cdf1c000608018ad1379b080820841291000594800c027024000c896424004208005e7226038800693ec7c003c0b5cbc006c080246b10965c803025e7d4001428b61c0046072b28005008062d7004678815c1ea1b00078,
  0x7e63c0007a080ec5100152c80580812fd70006e480660800119080015110c2f1002c080080f0033588028080050b30a1288042030e94000e0800653003ad880065203b4000407c67400120610b0002a1cf20c004a2443d800e8080410b011418800808005adbe50e8830667d16403f408a171300005480f80b84f11000004801608ae88001e32eaac0024b3dc240002097a44f0000108058112ec0000e028a44002411687c003c08037c9000514800c04b544000c08008db001b74806c08027e3081b248076578190002a080073704f35c806c080042700db24802a080aa57003810801408000610eced8804c08004a3d602f0807a05d73c001c080268f0b76cc81220800f0b0b3d408088569f70001e08001a32c34b4805603e8280058080064d1b8f88807a0ef77c03460a2b58057e08ac96900007c800408000b305988c800e08019a901ca1880242144b00016,
  0x800c5f02b10c80120802d1d004358803008005c907f35881069d52c400729995e8001425bd700012084126f000074800a08007e10036188008080037100c5f88054080210d0bf140801008001370d8ae080c6080844f00269480c023ebb402de02783800120800e2f00482c800656172800241e2b60006a08004810486fc8260130d9c016e021350003c08074fb000538803a07b6cc000602bcf80018080008326320880080802fed07c588800a08005c90e5a4c80780839bbd0006cc80260850e13000188800408001a32235608026080127142064480180806f170002cc800428070400c208046cf000748804e08052ab00c5e48036080245f002b108024126218003a081095b00024c81260667f800481013880194080069d008d508412413a0c008a080ac5700028880eab5aebc00620801c270008c080344c5828006202a92c00540af7a400240825d3f00085c80b2,
  0x80030102bd4080a42a60c802a4080b37d0002d0813a0800ed1255484801e081f861000080801c08d606d0000188002081199b004e7c8012848da000d8149d5000720442e401062f0b800096086845f0001d48068a2f9ac028c080061f01550480324cb0080034816f6000060237b40084080039707ecfc800e0805e390075108036081941b0000f480220800071080010f05754100260809ab700f44c80ee02f9280182080d49300122c802208001bb0237f08054080050903b508801e0800851039084812c3be974002408001cf6540e4830c080071f693bf4803eb0984800280803f910037c880200800cf70287c8800c0a0f70006008040910250d0800c6c308800d2a4e3e401545da17c02763f6a80000803331000580800eb7032340801890f5700002b0b9e40060080013d01ed34804e29d3b00006464c9c0024c2c054001858ad8c0030,
  0x90f66d00002480242046b4002c03637c0040080f521001bfc803204d000001e1d1e1400b2080234500ee20808a087198d000024818009ac9b300000c8020080015d08003fd011d4d01000804e3701b9cc808c08003a905c6d4804e09a02801c8040b9804420559bc00420567c0001259c8bc0092187a980004080035f49ac70800e027b4400340800c950199148024080001f27ebec802602bd380016964704001e35ee90004408008414f7a9880d6085903900017480ec7070b4000c0800dfd116aac827a0802c5700172880ea100003b100344806e107ff8001e080015108001b700c6bd00420850fad000128802208003fd02ea4c801a08d06850000708046081047b00063c813408001a5241ffc822e08068570006e08078b80e70000a878e440026504fd000a008057010010b080969b6d6c00fc0efa24000c01d7e40006080032b01ba68801e08011fb0213848066,
  0x804e8b002fd0802a0806a8d0073a4805c1aa58c003a080acaf0061b080b608004bd70a0cc81e60804fbb013df880ee08c511300006c8132039768056c194c8000d00803d1b012de080200805c1d002b60803009934000187665d0002e30186c00080800ac1176324802808023bf004464800201eaf0004e1bc1f40028080093500186c80185b4d3c0020038f240058091d4c001e5d787800500803c80052080151f005e5c80060800115080043f01f7e90054793410010804440001fa03391c006c0c6e9c064c97ab5c00ea2155c8003e08001bb0992b4800a0800e9501c9f8802c09d8e0001808030fb0048508022080084172183c8024081183d001bb4802c01c294003002aecc002808003df03e79c80981f5d1c008a08000e52466e8800c1b32c0003008000ef489220800a05ec2c0002106ec800d20803599004cac8010,
  0x88f4d100005080040bbd8800740800551b3dee08034124188003c100000bbe1640803008000a703c1e0800c01fe1800b608114d30001e480280b534400187b90fc005a22ebe8004824baa800300fbd7800322140ac00700807381003a5c8008064124008864b18c0120c79a7c00b0080fb4d00092c80a0ba23dc00566b28280492080037701a0d48018394ab4008206e0100002080023900c88c807007b54c00780805fcf006eac806608007eb081db081ca0802ff500169c801218387800725a0fc40028080041b02b74c80261d04b80034080035b2a1f508042080019102a7748012080052f657a68803605b2e40030080003508001a55217b5008c19733c00160800151124848801e080015b00c26480121c4aa8006c08004cd03924080780801619021e10802069efb000180800bb9375fe08064039018000e080016108001cf0399950016,
  0x803e65000ef48002080417b0009b0800c086ea800ac8439000024080244104bac8806c01e2a0001e435fb4000ec45988002a17222c005a0800655169480801008026830036608032623f5404aa0a0dd8007c080046900a350802a0cde24006c08012df005afc808605319800dc0801d23003e4081b0080015d0976e08012080021d012e048014ca96f4000a083067100060081dc080022301638880180514a80024080195b0ef4b0808e080082901269c8032080d5df00767080040c2778002cbaf4d0002e08000f1012774801e0825541001038802408e710003e03f34c00280800ec31a037c80480bcc1c0120087e26900008480c8158ec4004e798f3800720801b6503f8e4809a2314b0008658bfd402d008383590003c4825803769c01660831a8014008077e900048880160801a050871ec800608011c31c6e90801a06446c0006,
  0x8006fdbc6440800408002b3050358803808067910014a880540e6360000a05781c00180818e2100027c8014080025900f7dc806c11ad3c001e080028302116080040257b800963000003b5b204801a17d428007236be1c035808068c500030c80b41b7fec0126080052f05a270822401d28800240bec6000220e466c00620800337009b78809001cc58001808360e300005880f69be60400420803b5302ac38801805e65800280ef3e8003808001390ed8c880dc08133810002d0804e507d74000ccf1c8c000808023f30174d480b808004c106b28c80120326b8000c080049308c700801a0803d730034c4801e08009c70026f085be08003351e54dc825004ee1c0084022c14009c0802f4d06f8f48032091394100001080280800209080075500a681007a17776c000a0827947000ac8805c4ac5c000280804b650166b08044c06b38002a917e3c0010,
  0x48de4000a0802773062e38801a439d8400ac0266c4006c080314b02160c800e054788007808000d3080045d036d1900ac080224f000f608008080044f003b90801c05f988002c59d8800076080240b008eec802a0800b03048540802408018b3029298808c0839ac70000a0800a0800b8d5a281480720743b8002c080a3d5008c30805480a92801b00804c210159388088080019900bb088534080017b11037080502ccdd0002a0805e9f01cdd480ae03cf4000280d64d0007a0800a7580cc4480045080a40042080086900ba90802a08002951ce9b4801e0800bb7053820808a08000a7080022d0199ed002010013c00a6080022300ad40801808000a309e8b080425648f40014080092f0977448054d455ec0016082babd00009080140ab90970000088060025c880012080187102daf4801e45d9e80016084deab00003c803c022f74000e0d8778004208014e3003034813e080229d07ac488024,
  0x800ab501557c806e08001eb451f28816c0801d410757e080bc1ce3980028112d88001a08034d30007cc809008005511ce7e48078080125f0031e4802e0b7618003e0806d2b0002e4807808002cf01976c8036b1e32000040800c610213a880a41c445003ca08001190543fc807a080684b00a318804eb004bc0058080061100344480cc1263b4000801d8cc00120823e55000cd0806c0803acd01a94880040812c0100021080021c8074001c0800b99018a8c80483e984400ba080026b083c70806c0802c87004b48803c0800b8924b40080240802e0d0008b8807e08018b906b2ec801408010930509ec802a0800295007cc080940808df700dea88072097cbc001a080023b01b80080967b686c00469869580134080637d01d7a0846608146b70014348012080033d007dd080aa026744008a080baa10001b8804608283df00030c801206cbb800b6080008908000e30e6105001e08005ad009f1080c0b70a10005a,
  0xa00ad0003810c180002201b5c4004808003352482a480500800e7d477a0c8004080251902accc801a0e2270002208016ed002bbc80560801d99003520806c551d98009c77bc70003a0805bfd004b9c865006650c002a0805c2f0057f8803c080d16b000550804608009e3db135c8048087763b00002480080802665069e9c803c3a2014005808025ab001b548042080592100139880360f7974004808001a302583c803208007c90100188046080f1fd00038480f008064c900738c804408004b1080051b008735007e08077210022188012070f34003446bf3c004a4a991800b408215ad000ac0808e08085d50049d480180e730c0006080008307a3288050055ac8004604c2840384080287500b784814428239c008c081656b001804805a0834e470002e080420800e95038f54807808003f10182a4804887004c00523defa800120884a7f0000cc80060800e5d0027a8803208c72c00e8,
  0x8001eb00a9e080080800bb7016f3080949c7968006e01c3fc001e08420f70001708028124d40005669809c001003fe1c006cda9934006608026150013b0818e4ec0ec03220818e590000f081260802d6500852c8018ab870c04b0080028118ee8c8086087e18d000068803c08004b10176f080120805d0502ab84803408001070350dc803808003b91cb184802a080062b09e0c080182ddcd0000a0cd254001a07e6f8000a32d084002c82f03400100802b6d00300c80aa080043f6d3148802203740400e6080263b000788800608002410800301015735001c092d54300000c801e11df18009c21b460014013fb2003a0081db150001208390b89a4000301c1d600014260588007e1148e400180805c2900e6d480060833d9f00040080de9f42dc001e08123bf000b68801c080fc970016b0805001e8b00018080404300ad00801c0800b1100e808806c,
  0xdd3ec002a080494500077080880800c5f541860801e0c29f400020b6620000408004c70065e880240fb4f00012081284d00276c806047db0402040803d7b00263480e0021acc00100666fc000e2b06b8001e08003fb006314800a05f8080036169c8c0002198ae80012080349101a08c803c4808ec004008004cf0047dc8014080032901bac4804e0802443024068801c51b7f000360ae86400120800acf676740801209115a50000248018049b84006280d7480192080031d088db4847406f35c03b408004fd004c04801c082b4b9000c2480062ba730000e39aa84000a080023b01254080245343d8001e0814e67000e34804e080028100b160803208016bd0024dc8070080042dd5bbd4803c112b0c0014083744b00034480180802e03000aac800408002e33e7c2480300802b270a125c802a11cf70001e07ca34001a019ea00040,
  0x8007d300319880c6080317f02966482ba0800fa10fa3e8802803eb9800180a5dc801400801885010c588040080044f00cc7884da0800c41130d94801e080a29100061880080806b5f000b7880843c3a70003c9a7d880012aab994009c05a7340072080835100884880048830500008080f5c9000280802a080f7310006448006a78a6000187642900012028474001803b2dc001e0805ca70004a080d008014b1055a4080e678cafc00ee0801f0f0066a880262b65ac001e049690004008255a9000b10801a0a6aec00787f987c00a0080005308001c90b9d9d0002088ff71000028801c3d7010007801db80001480be280060081309f001058800608008f5dc38f4801208004bd1430c88004080009d027660801402a958004e083765700017c803408000b50cc0e4801a0804705003d00811293648c00800807a5f0002bc80342cd0240476088bacb0000b88042,
  0x62f7c001ac7e6d0032a364f7c00ca0800f17003b88818808025cf067468803008202af0003e8805403fb90001208000ef26edec800a08008f9203688805a16266c0044080099b15476c80580802ce10006fc800608023330039608006080008305ee84801e031a88002c0800c0b00f440821c08108eb0017d88030080055d00d328808a080af9f00a76c800a0800139037c80808008003fd005f808070080017f3f11a080a80800409235fb0804208021fb002c348012082889b0002e88042080098900348c813a080a64900403080a0080018506d9b08200023470004c0800419008a48808006c99800d2bd5cb4047a08004270bb54080040801acf00b32880020806e7700706c80280810f3f00120c803008087cb000774802a080098f718d1080b60459640058100006d02ed4c802a08003a100a740803c080016f191fe880126216b40044080ea190003c480183874cc001208005291af798805e082083100027c80380807d8f00896c8022,
  0x4d2c8003c399ba0000e28e3d40004082f64700006c80a8088b18300012c800802d36400240800071078a4c80062645a800a80820095000098800603c904003c0804531025c84805e3b7fd8004a079354002808002590f6684802a02cb80005a456e940152083ca330000888348080359b00a888805a08001c100d454802e0384480002080263f013664804601e7f8004e8cceec003e080028100cb20802208000e5335a6c80323c9698000a05906400380817a1f0002bc8064080007f0a52948194036e2c0274080028104d43c807e0304e0001a02441c005e0804121000f908006080019100b154803c1063ec00ce080074f05ab90802a20bb5c007003504c001e0800161067da0801ac9269c003c080d0e70056a4804008010250020f480540813ddd00114c802c08003f50059fc802a2cfae0003608045d903ea7c80a2080a4ad00073081f6,
  0x80003d06e02c800420f5ec004e08006112c332880020d3ebc0046080585d010b18803c08057c501ce90801e0802c2f00753c800808000a308000bf0c51d50028031e0c00fe0800a3d1e16d880420a44ac003a09fd2000ae661a4c00380f96740036820eb8003c0800e5976681083540802bbd005fd884ce0cb21c025e0841f6f000050800a0800805016fbc800e6218c0000a01b984001a080a3e10020a8800a080dde70059c48020264f7c0012080024b00f50080180802807089470803a08003cb045e04802a104238003c0800b47003630804210000712eb06c80120800233080a7880360c279c00d20b0bc80012080072705a834800c11060400240a4a5bf00000c8002082294500037080161bf1440044080021d07b67480ee064a40005c048058004e080c0b300237480f426628c000cc2810400e608b71550000208178080007f08000ad7f95910438023dc00054,
  0x6b8f2c00140807af5000704801807aee400100804ccd00162c804847bf44002a0f34c80038054aa8004803bd5802aa02ad44012803799400247a63fc006009954e5000014803a08000e9042258809810aba8000a2bc9ec00a41ccdcc019e080658d0002b08142080008908000c102f6ad0086080038b130180818a080145903f81c800c8e69bc000c08002dd01fb248048080035bbd41948014080366d0023d48058080c3130017f48050080050b00a8dc80e407f864000c080214914545480a815665c0070d997f40156082458015210000355f489c80c401e36c023692c8a0003a080b79500212480809212ec00040801709000a5c805a3bcaf0013208001f373f4c483060800e5d1d0f4080129cbfac001a1f5a780036bcbc840060081814f0005d480245e15340004080025f02c10c803855d8dc00783a2cf40018,
  0xb85560001680687400120804337032eb08054080c59b00058880420813643000bf4802a4ec9f0006e8b3034001608013ff002fb880c809bd28008808000c507e0188014088180001609ab4ed00000c801a080bc45009b208004109008001208006d3128bbc8002080007103f2908012080014b16934c800408028db0c0f5480740800ae7015acc810c08049450009fc803608000e30376388042097b24009c08004b16c873c829ab0cb3800cc08de70000e080267b008abc802208000ad08000bf030871005a05c64c024208005f300fde881422086bc018801fed40024ae955c005208001df02e8a8800c0883fc500006080c801ed10001e5d5c24007c0800443049464800608134b70016b0803609b81d300000c802c088cf330000bc8012191d3800940803ba7004a4082c6392c3c00dc928df400ba080a1530001f8810a08000f101769c805e0800b9b1ac38880680800f4d41ee38800a,
  0x808c270012848012080004303ea78819408004eb0ab2508052080610f00489c804a09a9b8005208321070001a480a81c509c0320080271706f394800a08002e3080055700e9d1003e08085db00512c800c08310130003ec80586a7ebc0030080e6110015b48014080260f06d3ac80161e73c80072063bac0038080477d02b4e48030087aaf500014c80220e8320001204f70400180803a27002034805608004a308006f1003021003c0b7728000a08002ef0311dc83d20241b001aa0800c0b01c95c806875f41c00422a0b18004e08c15a100001c805208000df03dae8800e14528c001e1f7350004c08151bd000468800e047ffc002a08109c90001b880780983c8003018bee80036080650b001e04801608277e10000c0806008168d9000780800e142f84001208011f5181c40801018dfe0001a082264500052480901063ac04420809c3500b2388108119e68021808028d905a0f88174,
  0x81a0cb001af48066080296f010a10802404d38801143e6e20027e0806ff7000674808a0800da30018b08058080955d0059a0807a7e67c4004611dd20005a0cf8dc005001f8c400120c4c18002a08001990346ac805ed4c958002c0876847000080800c108e4804c80801529008c688040080044900d15880500254a80004bb6fb0002a435e94006e56b48000462c4384002c080027700fbe4802e3090c0006c0c6e28018808182c90011488198080c07f0032488120080116f003098802208000ad03a08c804e09af68003c08020c5001650802a0801d2101b414800e0814141000620800a13c3a4000213d96800280801b050026e88008138d18000a035814002a08005653b5ec08050080045517a520801e080b5bb0003ac80a07b843c007208075a700c9c081080e87d000500803983001ff082ca167dd40064096346b00000c806c,
  0x4b6cc0126072eb80120045e5801140800b2303d350803c0800757003ca8808c21dee0007e0aef1c006c08b79c0016067860000e0800347008f2c8006aa5858006c843fe00052c2945400260b9710006a0813fdb00026480c0080055d0160bc837e0289e000080800a3d0039b0800a0a7a00900000c800c07cf4400380b22dc000c0800233080023b010c65002408002590800443009d0d00221c05f00032080be79000a8480421f1d6800d208028d501f4448060c711dc0168080030112a7e480f0174d5401660809f3700733880500af71b1000008807023ab580090185e68002008008c30025a880c008220f7000d788006081642f0005e4800c2593c400160835ff50001c8802a08f5bc0060084968100003c80a2083f0a30000c082a80803f410008f0807eab958401182c5ecc01280c70640006566cd80040087a2f70000488006,
  0x883ca4003c0801c2d19eeac803001a66400140523f40006273dd0005e089fac003633ffd800d208024670008f48062399b80004008000d312d200807408004cd639278803631efdc001c080804b0093fc80aa08229c90005608150080bcd500058083360801357006acc80de080332f0005f88138140ba8003c082777b0004f0809c07302801ce0800e21001534800c080032b004a1480180805f470007fc80100f1f74004e0801c13059118803c08002e3289da0806608000df1afa8480060208c800120803d9d017664800209e02000340c8e0800560801d6301afb480049836ac0006040ba800ba08019a9000ccc80068c9cb80036080cf550006fc801e08000c101f65080060709a4001e0800239095808808c08015bb0036b0813e0800eb1005c54806411def4012859a6ec010808118fd000c1480a20800af3391d6880280800cb52143c8805c0ce98002ce,
  0x32cfb80032080009d080048103338d0004087ba0d0001148044085d2bf000064806cd3981c0040073d040350080006d080010d08cec50036080314300179080121169ec001008030fb0018e48002080232f009128801215ee84000401bf3c001a08b1851000058802a08009710069dc801c0968a1300000c8098080029348556c80ee08534310000308038498020019608050350023dc805c1342ac0006099fcf7000010800a08c2cfb00006c806e080075100ce0080540813f03002978800a0467c40026096183300002880124b902c00f408000950414b4806cc5af6c00c6524ef8003219ec14002208003a900d560800c129d6800a4d0478000360801faf11deb483ae0c47a801aa05abcc004005a024001208093950033c080066d8bf400c808009e3002a8c811a01f270005208012410af914803008015c500198c804e10e210007e0397bc007e0800445557418801e,
  0x803e2f000c4c80ee04ce00015609f944100000c818c080539902ef7480d216f18800fe07c564000c07145c0054080d715000aac829a6951f8012a08bd31100005480d2100000708001999ae7b1002a080bed90019ec8012080010d08007090111d900aa08055a9009dcc8030080b27b0036ec801e0801393003c28800414d540005678a15400220802b3f003690801a08083d500283c80300f99dc0028080b85500044480c80876d7d0001b480101ac3dc003c162954000e08af963000058805e080cd570007d48212081b697000328834e0a3a6c000a8ea6b8007e0800b93005c4c80d80800fd1004e84809ebde5d0003608015f7001a5c802a080028d6bd170809ad30ac4023408004cf0050f48014028ea40012106fa8000a08000df0189fc801408004fd041c6c802a080016718ad18805208011ab4a4c6c80600867dcb00003c82e80cc51c001a080059500aaf0801c081e7970000d8805a08009590031a4801e,
  0x800d69020ae480020823a5b000aa8807608000591aee2480f208005b30224d881a408004cf073b8082a00cb54000a8da7a7000e2284d840048034134019263aa58002a10611c001401ff6c0040571bb4000c08018350601bc8014099f34003087d47400f4038a8400200911e4007c216bc4009608038c903e6d080541e040800260800c91002b84802a085e0af00009880c401d040002c080013334d548802a080060701ad8c817a21f2e000760223440048080396b004f8c80c853b8a4028808000c769b7348220080004906eb74804e204858002403b3a0003c0806d0f000228802a080049d31374c80ae9af788004a01d014003c07929400060800f4d0fad608054028b9800e204a7fc000e12aa780036675eb400460577e0005c08007ed15af48804cba1cb0001e080623b001284805c,
  0x820f6900162480340662f40008080044900455c80160800335058788805408001c10ed510809626ebb4001e0800d0f019608807e080061100306c803025b8c4003808118c7003b8c80960800dfd00d1908034632a18001206c03c0002053d4000480c5b30019c152c58014a0801d750043a4802c171d54003c0818e830004ac801e55496800aca471800002080321702dd6c804c05220c029608029690005788028079158004a086cc3b0001848064084608b0004a481f208021e901d508809201f5140160096bf4000804c9c4002e86884800080fff58008208004a920775c8012024360008c6ab508000c080a1a500035080762d44340026080634f00572880a20843dc00de068a980024080ca5b000f10807008000e50599708084080e16100031880320814dc7000184801608001b119b198804a0cbbfc0118191fac000c,
  0x14bc74003804de34001c02d39c000c08006fb13ef54804a4a18600006080011b5dc3dc8004082097b000ccc849e6d78b0000e96fb3c004c080051735b2548008082b0f1000cc48004080305900b21480129886e00002080dbc70009a4802a05db9800120800be900155c801201d9c0003c033568005808017950076688140080161b08e898803608004430e254c80b2025ff8000208032ad00859c82a003c43c00129f6b2000520800083080025109eb5d000612723000da04ad8c00100804c570277d4806e08001e703b800804c08009712b081881220802d9d000c4480fa04551000982b8200010208009070fe61482460395f0001008009250fc150801808e11d500006080d228928400020bae38001e7fcec4000a0e2a5800122271b40042080047f0ac380807208b3e6300009c802043160c03de09e9e000040802635028f38800e,
  0x5b2c200114090ce0b000038801801df68000408001156630c0800608266a7000d2c8024421fa4005a08023f9017a78801808012311b763880180800607006df8803270c96400765c51e8003e0800851029654808e0800509007830801a1552340016080077308c7f083fe080e81900237481540be1dc0314080243d000c348012045ce00058080467b0131d0801e04ce84000c08020e3002c4c800c1e6f84002403666c001a0a46180022080083f0044c4802c2058a4001608002f901ca4080080805cf90004d0808e08000c502894480a4c1fe8c00169949e0002608b70d300005c8024a1065c004c0a2e04010e8fe96800da298f0401aa08039b3027c1080044021c8002a081db0900065480f8031cc4002808089d100045c81880cc614030a08000df181b30804804ec0000180695100030bd9870002a0807a050002dc8054,
  0x147b5c0064081522d00012c806c64500c006611b5c002d81930d0034008004091acd9080c008064f70012f0800c08012370a9f6880060b160c00c60813b3d001da0801a0c044c00242eacfc003a08007370e8fb080c056fc70008c863558005e080062b0027fc80447f2dcc00160347e800d208672ad000114800e08012290015e88006471a3c0006080fd55004970806401ee88002c081b3b30011908006080036d08006d300607d000c0da44c0010080f11b0005ac809208001dfb44568812c03cc70018c033338055001b288001e080137b12834c8068080032900e2ac801c0213fc00120800c25023af080123a1b2c000eb0f7b0001621c60c00320801ec7123ac0809a080096b00c89480422671380060b91888008a0a202400aa764920003c08005db00f69880240802afb036b6080a608045bb0057e480720803631001f508068,
  0x802735010468802e08027550049d4800c083d7ff00008480060807ced00d4e880a40801d95002ed0803008008dd022330800a01de5c004e0812eef0009c0801e08000ef01a934800e01e8f8003c08205af0000d0809c08001f30406a880a008003b95022a881a00806c650009b8801c080009d06138080ba080134300921c80aa02322805323333fc001a0481a00030080079f243340807e192acc0016472db800124fa4b40036080061f30b7a8800c08056b1000b10801408148af0001488004148bc0000650dbdc001a1902800016080064106a0d4806c08001cd01953c80364c8ed0003210000a706599c800a077e68006275a7540064081018900057c814a080875b004d28810aba667c000c8b3724004808dd3d500005c802e080046314a720805608038c900473c8078513ecc00360b0d02500000880ae141e44004e080016708001af0d85e10022083589d0002c4802473620c0014,
  0x15677800060801763005bac801c080021d048384800809856c00a80800e7500c1b4805408213790007c4800a25f8d800ba083e59700005480de1bb4a802e807ca5800360801619017874801408066f50012bc8036080f7b10007b8813c26aba002160808189006a8c81b036774c00564935b80004045360000803a63000120440d4000a080007108b5d880080203080064081ae9d0000c080140800de7002cf880360802f09001a44803c0803c0d00c3048048037b7400367e8ae8000a33c39c00660f3048002608009590020d4803c349a5c00100800185033e94802608029bf00e788804c08039950006f08060080405d019e90814a08001e7007c4486da20d3b8004228437400223720c0000209f85690000148064049b240014081627d0015a480840800e9500fcac80160218880012080079d00d65c80c80800ffb024f44803408010fd00195c8032,
  0x83cc3b000164811e08088670045c080140826dfb0000688006865fc4001601cce0001435f91800642983b00006080020b015a74803808012790082f4809408014990084548102af2dc802a80800089080015b39f5f9003c08003fb0cee00804008010a517538080380800335026930805407a0d8006a08019930c15fc80e04d75bc00a06aac64004e080119b007998803808001a3865d98800a0801e2b0c91ec8054b670fc00021159e800180805a130008d8802805068800381ec39800721a1514013630a068028a71303c0024080089b009afc80a6080017500d7a0800e0d33dc005a08005170058308040080050b005c1080d80ca320037a0815683000494804e08036cd0017f080422b90b4000c0803cdf018fc4803cc99f8c00dc08003f1003cb48036080e8bd0007c880126168fc004e08001a31711c88066a40f04003e248cb00028080008b080019101d64100a4,
  0x521d5400ae3c70e0001808002d70183908002021a0c002801ec6c00aa0815c73002968800c080808d0001f0800c03d4a802c2080477100d9bc81560800ef900343881400805d05001028802e080e7e9000a2c8014080f8a10001e4802e080059500cb8880920894a530000648046aa089800720b5c7402d89f759400780800f4f38e6fc80100803f0b000e1c8038334394000a02ae10007e0802c3900380480264dcb48014e01a01c008c08000e509a76c80b24164f0000e08020b902ab44806008000ad08003550208dd004604111800c234f6dc000a083fa6d00009080060808bf70044ac80200826d670000a4801208b7e000400800293006ba081800c82e000ba023934002608083e70032e0818c9263f80088080004f09ead88150080006708000bf3b8879411c08040bd0150a0803c080050b56b538801c080014b06f510801208000710b025c80983a516c005824660c02d8,
  0x33b47c0016080ef95003b58805a0800e9b17b2fc800808002832480ec80a80802e0d0132c4808801b6b4006e080a7650007188036ab32d4000a668328004a08045550005bc812c08c364900007c82c80802033001404802c0cbd34000a08010a30067508056080b93b00016c803adb66f001ac021fe800900813633000508804ca0b72002ca03162c0012091aadb00004880148279c0006608007ed001d0c8082080003d2d291080308fa0900008082b53b000c8080040802f45003fa8807e107d54006c080dab300170480140800b8d016f3c802a0457b8004e3d657c0268081390d002d5480e01abb14023471aa3c0084080074f07b1948006080332502eb8080d6d59654001a11c1a0021408000a30970f8812218bf24002e0a88880056097780b00002c800469942c0036090155b0000188050080f40d005ba8805212f9b40078080013908298c8024,
  0x17bc44001a0801b23000a1080420ddd7401de036c30020c3388e801980867d750000c8830c080033d068470800a05d0fc00020d2b98000c08016cf009fe0801008001a383f7c0802a89f70c00560806d2b01034080163083c4002a0802e1f094440802a080dae7002a0c80862cac2000cc12f98800940800035080047f111de1000c08013eb04da7880780a2408003c0800a9301896080205d9fe00076048f9c001a0819bdd000940807e08a34b300004c804e0802b6d00e0f8828013b0a800120e26bc007a08081df004210812a08000c109ff9c82a2081fe490003f88018106c4800041950c0000c464fe80006076674001e08027e3019e60802a305244007408003a901da3480ac04bdd40314885524006a080010d2f7390803208091f900064c800608004c1004ba0803608017b30038ec80d016134c0048022eb400560800347006ce8805a,
  0xa3f6e0002a080e5250022d4806c082390f0000e48030082278f0000b48002080f72d003e9080ee080015108004c100bcad002011ed2c002803ea2400260800101033dd880a8080010db50bb8800c080041984adf080720f9bfc0006080025f0062c0800c08fe180078039ea8013c080063d0165c0814c08007cd3c872880a007eb580054080422f04284080a808020630f48f0803e08006df0c4e7c804c08280f90000b480860804787013e50803021a310012c0722a802e2062f5c000a0801a871b0e40808a0804f7b00c7d4807208d172f00001881221f210400f60a9730700000880d2083982700004c801608015f7026c28802a091374001208096a70004b080300390f000ae08000a301a54480260800a611bd208807207bc7400040807dcb0003e4812208001510473088010080032b0253088018080ca75000d08800c08005bf256a708050080351d0007d080960800c11014ec481244e7584008a1f59780012,
  0x9e0bf803662704a400061d67f0000208058a3001edc80960800907072a60806667068400a2080095900adb080120800d2d0028c480100805d31008c34800e081a3f500025080e4080bd8f007be88070080a1ad0023e880a85a20580026084f60d00007c805a080020902edf8802e080170f001efc8018080002b080005307464d00360800337009fc083446ac918003419a550002a08000650b89ec804408133d300204480306045ec002e08006c5173ad8804a09841c00283820a4002482d1fc01bc06eebc003208122390017b08006083150d0004fc80600818f3b001784802208012310755a080e057e9200060080dca90045a080600800c0b0118a0816c106188000806cc88003c080006110a000801c08001b1014b68800c081270000808000537317208076080004f2885dc82460844e6d000078817008548590000688376090782b000054801408070870010e4800a0800fa752de2080f60800d0103eae4802a,
  0x8045af0005148184030a1402ea08038e30007d88078710b7800280802fcf01c0f8801a080548f000c9480d20800293d57a5080280800167080061701ad610030ab9e40008608057af0122a48024082451b0000ac8054080c395003cbc801c01be7c00302eb32400aa0293f80004331bf00030100000b08000c5429691001808020fb0597c0804a06cc34004608000c102df608006080138100171c806203be1000b20823b250000b48032080049300a5c880be08035e700155481c2021f4804940801dd7002720803a08001d3c47bec800e11cf30003a1d0cdc00087402fc0022c938e8005408018ad0094e0802a080008b08000a302f27500366f73200012080076d00cd74800601e390000215395c00309430b4000a080204d00c048802008005290113c880de08015251946fc800a0802b330007c881286947f80010081ab81001d28808cd15820013208000c7080018503091d00d0060d8c01da,
  0x9f8c80072038bc400940800c730968ac800c08005c96b6574801442a55c00c4106df400480696cc00980812ab7000a94803a080ed6b0000f08008080358d03328080403f420003980a7fb000c0080d1170003b080220cdcec007e08000e52fe23080063191c4001208145c9001ce0800e0801855011ee4802820c064003c08b6c9f00006c80240803f590050048020080df01000a648130081fd3b0000e481e03bc8bc011c0802bfd06524c80ca08006b9088f6880e608093730004248034080854b00122480240a554c0092080ed950002c881e408004bd835b60802a080067f711aec80080802e1f0009bc8054080119b0a9e4c802e0363180014080016701e4708072033a6c002808012b31d0b74805608007272b66d08136b6bbcc016203f18000780803cb50005108008714f8000120be874002e080003508000592e05010014045488004eb5edf4003c0800eed2219e48030,
  0x9d0c5001b626f4e40192080180700cba08078080062f00d9508002071564007e053750001608016450009fc8012080158f1a6ee0804a08000b50800709029c2d005a0805db9006038806c080026508003df00824100120800b9904d404803c2470fc001208004251f48008054052f280096080448f00037480481e24c40028081d96500075c800e17497000180287000094080007f03f5e8830c0684c00054112188008009c3e80010d18a880020cb1e48001e0800de50366dc8004080755f0138fc805014d2ec00305d0514006608018c1000d7880f00801d890045f8803604768c004202cae8000408002bd090810804a080089b151294805208004c100397880080820c95000608800690de14005e63ef40008008005ab0080c0810e080680901d6b481a80800bfb0dcf2c8134ceef54012046dd2c00360804337037f40801c0809fa3000378800c080285b001e30802c,
  0x1dd3c0308080ba7d001214813002ed34021240cba00010632640000e0859aad00019480340bb4ac001e01e480000e67addc002208028df0b08e0800613d0f400b6098c6f1000028801823c5d8001008009438b21f8801e0816fff0003fc806e08005570800685003d41007c13fea8019a080aa81000fbc80e226b0b0002608d7a8300001c802e296f88006e036fac006c080089f0288dc84260802ecd0673488006080fe5f00017c8004080204701b0b48024068484005a01d718003008000a3055c98801a39df7c004c08070390005dc803204161800540801343002ba080c602d91c00a60818d73000a68807a08016cf002a4480183538e40040080766300ca2c802a08000ef408b7080183a4e20001a080032904a63c82f208012290097c8808c0805ea500a3d0801c080048b0800517007b79008a080047f006dec802a0804e67001b90800c02a258008a0801a2d01251c805a,
  0x26f7400a6080616f00078080449b6ff800a201d3bc0324080083fcf3ed4801c0555cc0042080ff1d000990802a080d405000c6c800c08005e700f8c480260398c8005e88af1c001e0477000008088390002808006a3160020801e08059d100042c801207fbc0014a01c3a400021e939800f68464ac012608000a3367930829208044bd007a1c8008080215f0231dc80280801da5109ee4801e0800515023d9080960800a8b0a18d4802008fee40004080228500996c801e0800bb90420008006080001d0800455119a5500e60808ba3000988801e08129430001048252036778018608060ad0018f4802e08002870800527005be1010e369e1c0026084b680004080005311a8d08006082a0b500020480060801837002898801201ed44000893605c00de953d980016080007f3f73a4800803b8fc00461be6a0000c034ea8001408005d500b96081da3cbbdc025c,
  0x10ad4c002221fca8002c0be70000780a7b300048684980021655696c01eaaf518000c204f64c009a0809e330013f881c8093318010408010f102321080fa080982f0006b4802a296f5800440800abd0741a08028080059300fc9080240802c6903c978803c05c4f00014080a4cb00216880109ac6f8003609911f500000c809e080204d005fe0809625d254000c0809fc1006c64802e0800011080041b17cdc100360801c27150f0c80cc3e97cc02c001e7b400640802fed08165480203c302c002408005d100c10c8022080004f45ef5880320c21ec0088081061f003e1c80020801003001790803a0622140030d93c74002a9619c8012e04c954002a08027b90d6168803a080b3270060fc801e0801549014e688008536c6800906a46d803fc08006c5002680800a0336fc00247867d400020803e110006a08016081270d0000fc8014,
  0xa63eb8000a080120d00135c8006080bef30012488020276e9800060898e1f00005c80160800fef027ab080660929c4009c0f7adc004808001f300a17c801e9ee08001b208006550ac1ec803608001d301c0d0801808078a1017680803a0d41fc002a2d27780002080165506bb7c800a080006705a12080ae08034f103129c803608ed07d00001880080800d552521788016064ee400f2d3a768003a08271d900033c8024134274000c0800bb707f3148018d76ba4018008011a71efc5484f80800dc716ba5c803e080cfcd008f3880060800dc9005074806608007cf016fd0802a0817ee10000a480940806511002c4c81406c7c1c012a0562e0008604ea9c00485527f4002408146e9000104802a08006d30021c88006085634001e0800565104ea08070080010d232bc080660615b400440803d3300116c805e0800eb71a361080120ce13c000c080037702408480baa866000032,
  0x2377b400ea0801d7b00bcb08006100004705931480c008009ad01a7d4803a08057af001e90802ab4e754001e080006504e2a080a8080018d11e1108060156690007e39c81c004e1a8278002008009a32d3fe8800c08002dd23a0e080780812475000c108058080f5f90012c08020080003d067400802808061e10008d080a208001cd026a3c800e3000b0000c08007db012d18809a0800dfd00a6d4818e03663801900803925017da885060804efb00f3a4801807ab5400480800515034f54801201bf980070080035b00ce28805008000bf408758806408bf02d000090800e080048159eab4801803601400460800e0904786880080801ad5001568801208065a500b83c80d20802ea50360e08010058bc0009015d860000c3e33e8007a08002b339ffec800a0802d49008b8080240800fad1f3f08809808027c500c508803c4fa8300028666fc000540801ee30dbf78831a028f9404200803daf011d1c801e,
  0x1e3cd8041c0474a0001c080194900c52880200800b2900386880040647a0002401baf8002c080323504bb8080401ce600001e023afc000608425570003188050080254b000ab88076080058112bff480200462ec00423672e8001601f1c4003040329c003e080b005001de0802408006d915255880c00dd3d8001e028f3c000a1b28f8008c64db1000d608000c508002a50a84a501be0a39a80540080abc500413880580800af300676880300800b1b005118802a2cfa54004423673400dc082f44700012c813408156bf00163c80ca473268000c0f23700020a3d170001001eff000025a15bc00460801a6b02eb6080080800d8100feb08022095ebc0062031b58001e04ae94001c01d1b400780284c40012080e1c10057c080142760980414b55dd000ee0c62dc016a080001f4282c0807e,
  0x46cc24003610f6780022080a1c500306c801e08308710000d8800208024f5006be4805208895f1000030808461ba0800aa0c587a3000004802882adcc003815133c003a080869900036082be6a11fc003c0801df900576c80980bb90c008a0833e63000118802286124c0014037c3c00601acb4c0160082bb400e40431ac0366080582d0313f880da0801d890046e48004080aced000f248020cf32b400120805e39016c18804c2e2b7000501cab7000640801d5d000b28801422dba00036080027711afa4801e080c22f0001d880065b3a6c00060924f39000020804608003fb092814809208000b50a631080720801e8f01f5bc8036169ba0002a0bf7ac00125d4d18000408015910214208098080064d0058108078088927b00004080960800fd3071dec821c9f607c0010022344002a0802777000e2880a2082c0170000e48024382aac0102,
  0x8064a3005df0809208002a5080035f0112cd004e0c31d0008e02679c001e0305b800269c6f0400760804109042ae080860c934cf0000048042087e51b00005080160aa5bc001458006c00700802a6b016374804e119340001208017d5046f14800c0800cbb05c91c80c6080276b02bbd880780807eb900205880207575f8006a6ce73c007208005ad377bb0801a2e95d4005e08001eb0800233008fa100120298ec00180800ffb006abc80140805df1001a8c803c03257c000a0808ee701147880b008049550013d880ca20076c002a08375b500027081d0080d1001aa08004b11d4d848024b275640022baf390003808010fd02ada080340993780048080118d005bc8801808011c33821e8803c1fe840002a152b74005c080050310e7ac83cc48cbbc02701c493c001608000ad08003470152710012038cf4001802b0a40062b7162800162eebac0044,
  0x8012370b3d8080300800bb901366080dc0803ea1001cc8802408024bb0fb2e08014770bd800a0059958003c20e740001e0485040014358084007e080074f01a36080168809d4005a20550005c029df8000100b202000a4080a83b0094588024080042d008ed080760e594400500807f39000394804212eec0006a08007450bc4e480080800d810030a4803404c2fc005a08000a703e1c0803008009075cb620808c080534b0007e8813c094fb000082a32c000060d585c005208294850004b0800808000b5080011908d101002a08000c706f73480b44d5bac0040088553500006c80f6035958011008394bb000098801c08052c9000780802c01b39800940c0f0000e428390801b2261794008a0801231059e40818c0255c800040800b93027ea0802004432000b8bf2d10021809fa40015c01a788001609fb040036,
  0x80078b3820ec80426845e8003c080022302ffd080720801c331579a4804208006cd7289b8800c04c8f000920731bc003422257c0012053b20011c2eb098001c96be50002a0800f314b9a8c802408004077a0e5c8092039190005808004271f938081a40e1f18035c080170f00418080d208030fd005174802e09d980002408000b5037a8880e00d65c800ae2074c4008a080023900dc78821603b4a4000a08003f5016cf8806e080013902e264803c01fc24005e02ff28004208000c50761dc80120800293053eb0803c080c03b007128800601b09c0014020144000a0800aa9006e10800204306c001c08002f90343bc803c0802e9305f73c803818b37401b40800425048954814009c3ac50000148508080134900683480322590f00004297fa8016a0980d4002e080032915a42880180ae9a800440807f8d006aa0801c08004810032288014,
  0x22ac3000640a1f2800ae0a1a8fd00000c80180800c73011ebc801a080f257000f5880160821c6d0006cc80441d5d2c00040805fd5000e1c80603eda2c00362a420000c608000b3459cb48078080040f008c64805406a4f400740800c0b006d9c8016a2cd9800083f2fc80012085294001e080161301fc78837c0825ad1000d2080b6a139a400fa080017500b100806eac09e4000a08099e500057080080800025080005958de0104c808025270e34b0800a080123700a5e480180812b870001bc802408049730029dc80260ae6080012080074b788a348076347e38005a0330fc005405ee5400022e4b78000a0252cc007208000fb0207308038088fa3b000040834e0826fdb0006f4810224e56000362f527c00280d49c4005c080098f35d6c4801211c888004c2a4cb0003c0806cb3000468800608003b910ddfc80060831e530005a0803608079ff00744c80b4,
  0xee77800780831043000208801601a0c4002408001f305b1ac80ae0800d5540a02880aa02091400421197b0003408000d309b02881f2080916700651c804a080163d2616d0826208009e300512485ca0803feb003af880420804879001b6c800c0803c5300090c805c058454000a0800577005010800e08001cf116dbc80360455780070b107680032081af03000cac801861a6e4007c080529302e88480560800dab0073708048080116902bac08018080124701f5d0801c09e5c80044084cff1000050807c0801b41000918808c0801b73006bc0803a080930b00204c807e08008e90180f080069a7c6400440808fab0039d4801c0802c9f005154801e08000650efad880da80de2c008408000df3630bc80ae135e5000d811eb8000c00800bdd012a0084124c60d4006231e9e801f016d958007a0802b55033af480220300000012080413b001b848050582a7c003a0f6b58002c,
  0x8602a8006a080021d080024100e46d002c120f44002a08004b1469fb880040803ca7000d508002080025901b814802a02eca80096080035500476c803c08039eb0059d480306947cc006424e9c401580f7b4400820a8e88003c0800d3f002a00800e08e3a0500001c8054ba6a9c002a080017b015818801e08051170132bc8012c34378024c08a5e1b000050805402c2d801d40800a57001760839003ad80004c4d1318000c6f4170002a218c1c0018084bd63000054805463c594005a029bb000060aa6bf900000c804a08ba3610000b0800a08005ab24bd2481349775ac0046434388003e086265d00007c80287fbc240002080be93000328803a34491c0024080016708d90c80d808000d3025bb4800e144670002209990c300000c80320fdbb800060805093028ef480e20800295080043f01087900540801ae31278f0801e080020902648480485762dc006e,
  0x8001330800199078991002681cc5c003a1caa30000c08d703f00007880143fe8f000481c5e6000b402520800f60802ed30016fc809c080153d0d70d4808208009d90134d080180e38e0001808003710079b080aa08011ab05067480e40a88cc0108081680d00300484b6159f280108080045d1c1ae8801008005270055c880020fdd74001e08000bf08002cf02ecb9006a080adcb006e94801402c104000c080c55f000c1c800adc8fc0001404ae48003478a770001e08006fb03e8ec805c5fb00c004e03b120001608003a1061d7c805a6825c000622cabd4004c08057b501f86c802abfc07000800801147074ad080fa08026dd072e0480fc08006835c9bbc8288080af130052a484260699d8002a080016102cc4c80ded9d718003c083590f0000c080360e349c007a08000c717f660803004228000180800fd9023710800c337dc800040800d79042b10802c,
  0x5ea04000802c56c0094c8df0c002c0800853013a8c8004080214f00348c801810df040074081f7ad0012048004b41fbc003c080017b0266ac800801a84c000c55680400580800db702225480c25de090016e0800b5d019dfc819c0800a2102de7c802a080949f009138807402c7400490080092f08c160800c0800167078ca880c06ec868001407db60000ad065cc020002b24c0030a6a29c000c081cd230001b4801c0544bc00660bb9b0001e335b140042080026b117ab080080446800016080565d00120c802003973400240bf0a2700000480100805c7700b57480c223865800281be50800060bab7c00420eb8480044081a64b000ec0810e080147101bfac84f20673c0013007db200042080032b86c7e4810e08006472418c080240800269429528801e0800a7f25533c80140800d7917a2b480340808357003d5c801e,
  0x8079a3017160803e09fb5c006a088e135000030805690a264001e0428f800040a326000500804603000b008016080007161ad3c802c74e4fc003a286b1801563ac734011407d1cc0152080033501ff1080100d9890000e080568d0004dc80a20812e230002308028080006b04e840815621513c01ce080042700e86880b00803a6706b3c880940c56d00212080293f00070c808489b0fc00160800ffd1b6dc880020869c2300022c804208009f50036108018080a8a9000520802e08005c92123348098818054002a08000430800107312a01004208382090002e48096080078d04abf080340800511017298806657959400120a609800500baed800160d394400120484380344081147f000380859208001b706641480ba08169970015188012041544005c080c7570052948036081f6ff000e20804e2e180400060801e1301cbf88016143214000c080698301281c800c,
  0x53b1400120805c05004ab8808c385640002a083670f00083c80408f3994000e08023ef000fb080660803d1b02a5548036080472f000f88800a08128ff00354c80020800ceb01cc00806408000e5080035b04a08900440804bad0399b08010080006702b65080720800bcb27fd74804a904528000a0243b400322b9a200012dd659400d6080276d027450801e0802a8300a8b4803208004cf023e70819807570004a408028d900057881840953715000030804a48355c0048158cd40028bd2e4400061cf6b0003e0800d2b0da68c8024083f43300004480040802987008b5c80122fae400050048620001c0800dcd6ee008810e08004090041f480740260ec027c080430f00404c800a3df6f80018080098912cb28802408004bd0a1220817008002b300700080a63b1c9c031408064c1002aec8012199ee8004e08020ab0020b480ac08000df05b464800c087ec8b000114813808012b30a662c8006,
  0x801bd70017d080720800d131d801480200375dc008e080043f2b155080c804666000ee080007110980c80a801d6f401a6023758000c08099950046d0800a02d7a400a8080004308003a90f8c65004e05adb000500800dd305b8d08178081cb07000a80819a045cac019625a3a0000e341cec00100a1e140008080036d004cac805a89b720002a04c70c00941e9174014036a1d400b4c4948c00641ec90c001a080002f08000670d9f41019e02d8bc00520f6720003608002ef121d64800e08071630071188004835ad000060802593013fd4803c080149f025eb4803e080095f0063b0804008001c900b3d08014076658002473226000760a6344001a19204002700800c913ba5e0841e0a1ba4021e08090c100090880100801ec50ca698803c043350002a08055c9000edc802a080071f01e0a8801a0800ce30021d4800a08001a500fd208072,
  0x1146dc0076082591f00007880a433fd30003a080aa7100015c806208030df018bc8811a0803a4b001534838a08005e7002a70802808001bb009780801e44b3d40066c086b8000201ebec001612730800ba08000ef017ebc80aa0817ea9001b808078100003da2bcf081da49eb4400040801bd11937ac8036035478004808009e3025bd88012080016f4326fc802444df240014051b9c00220820cb7000900804e08020ff0ef8448062ba16a0004608001c94ad1ec808c2c7ecc00960803d1f00b870805288c7dc006c07497c002a081df1b000f0080140801c9903351880de23b4cc0232cbae28001e066084001e0801b550971408078025fb0000e08041590038fc81060807f3900958880841aece0020408000a3027e88807e08003cb2d49a4819a0800a9f003f08801e088497900004480361997c001140854ae10000388010080254300ab18803227bdd40112,
  0x800b5102c24c801608007094b5280823cb1abb80190a1f8f8009827c3680022080b8130039fc828e103bd8003c10dca0001e08002a10070d48024080363500159c802a24ff18004a07a69c00b427d2bc00041f071c024808061f1009d9c80c008068bd00b9ec8006136c5800180e22880006081d3770018c480ee0807f330088508002080009d03fdf4802808008db5849f4801e08142b50030c0802003730000064ebd64003c0801c4f001fb480c0af218403ac08018f510163480f80800fa7000efc801e79e54800bec3ba840018079b24006c080016708001f701c3a5001808833390000cc80601f74e40030061bb4004a080120d00d63083300800425049a90800a080b3ed0030548086080017f080033d0337d1000a08004fd0030248084023f940008d66694001c0817cb300021c800e080061f129bb0801c03ee38002a1e705c003c0c8c040044,
  0x8010f10013c880f602661c00aa1ff3b8059a0563b4008a290720025608062db0002f480142f404c00407268c4000cccd08c0056028f2800040e8d40001408001610637a8804008137c3003378800c080026518a3808002080245f00227c8046075c90001e0724bc0012080ab010004b080bc0b276800040f6e700014080384101df98806a08c84cd000024807408003df006974835a08001010d2a4883a2080595d002644803405c334001e080079d06ef7080240806b2d000528804408145210007c081682388d000902ae57000345c0268003c08003970068d0800802f1a000a60801e4d005b44803693e118000c08013df002f7080120c3a44003808008ad006c04801e01ce40006005ff800018080582d016a908022080b215000a44800685ad0000180207f00012080071306de0c80180800a7500330c80241b20c40044,
  0xcb28cc04ce08003ad0172e0810a0808ab30095a480480801d41035e6c80120687f80010b25eb80096081816d00087c80182bb444002ccd98740034080045d00af748042cad2f8002a01eef4002a080156b001bf080087b256000b48da5380012150464004608021c710d35880e0b608e800461bb5740036677250001a030bb4010832d9ac00660800647021e808022080217300153c82e40827b75000074816e228aa803f408d33000a8080008304b960802a08046030069cc80120805cbd02866880e47387200006301b0c002c03854c002a0af6b8000406ff60001808002e7016290805608992110000c4802e053c2800080b0c7800061733a400400803325003bac8048080a6c100c33c800c0800511515a2480026184a0009c08000490795b88054039e00004e0bb0bf7000004807e22a2480040,
  0x80dc780056d56ac40078080041b05a33481980b1d0c05d604387000a208006a301b4dc80120ad85800100800527007098802408003b9229f80802408002cf009a3880143de37000b2224544002404f5cc00081ff42c003a0800a81001860800c0801f01003648800c0513900060dca370001227c3fc012c0993fc003c03cd8c00200969ec004e080144502a1a080e808016550cdd7080a40800f3104ae28818c02b1b005e80802fdd0108e0800c08020b1002528800a080db6b00492c806e1d40c8007c031e60001e0293f4002408003f10404f4804a0806e3b0028188010084f211000048801a0800025080009510230500a02180f400360807b5f006af8807e08143d70001a4800c08005a72650bc805a02e8c0005008000c1091f60812a01b1d4003087633c003e01b8f000582c37c0007e08012530f0d44807408013670114f48250,
  0x8003e57679c0803a1e981c000e03635001180801933016b0080060801c4f0056048066b5bc78007a0800eef00492480040801c09017ae4802c080021d080050b00aed5007805294c002e7f0158002002c8a800520805cf9000d8c81320800c2f335940800e080f5f900352c86d60802c3900aae8802003ce08004e0800f6706696480120891ad5000028804e7cdd5c002410000117350c48030080fbe30001fc800c02440c00120800097073598802e450c840002080002f157138802208035d500854480083441ec001205ea60006c080260f001738803601a51c0034052df400625e9c700028080c9bf007e60802a1e19d4000e0812319002dd08066080014b06a39c801c38ee8400020a9cb80036134b640010080082900902480a208007c900472880080800f0b003638801808002ab112478808a01eac4002a08061390005b0803c081947d00051880ea080191510f87c802e,
  0x7fd7c000780800b57011cd0800c08000ef237e5880740b1cb0000a08046a900038480b4083b9350000b484a00812f790003c4806c1979b4001c08004eb086d6c8002080048b362f0080340816add000138805603f55c00180802a2f003c9480240801ecb013114807602d318009c7717b0000809201cf00004084422dc57c00060800059080010702bd71000281cacc00040800265102594801a08051b90050f0800429dc780072097911f00000c802a080bc6f000c3080200263b002500806f610011108362080146f00463c801c0ec97c00145d9bcc00362ec640007e90ac9400361753a800280800c830014e8803c080002b08003a106a2f1006208013eb214634800a622758006602241c014608001eb1647a0817401b008000a80fa84009601c0980108b266f800141588000058dcb5d00020126c10001c01d568006208002f9570f44802a,
  0x80115f25cfc8800808002f928e548807e18961c00460809e8f000f9084e6080fd7b004e548134082cce7000064805208039bb053aa880d21902fc013e08040870009d88066042a8c005008041e7003f1c80060805f330002e08036080097700322c801c9afca40014884e2400040800dbd184f8c80e6046180006c8395d800580804c55020418808a0840f3f0000cc801a785bf00072080008908000b313df3d0042270ae8005e0703440020b8d65c00120801297037aa883e408006d35b4ba0803c0807a9b00b9f88010080368f00a57880449589c000240801d2300270880602d8e580012bda9cc000c25fe04009614c5d0003c0951c45000028800a0bed3400488ef9ec0060080004f08001152af27d002a79c3e0005008308b700050081020c428fb00000482be0800593012e808094060dc8002c115600008209b61c00060800eef1639508006080969d0002048012,
  0x857d49000054803808009f5010d9c8004022f8c00ea080002b05c0a0813808385c10000f0800e0805aa90003bc800a0806ac9001500801408001c102fdf880360d8f34000a082857f0000a88110110dc803e80800133010158801208c6c4001a081ce010005b0800a14421c002c09e1a4002402b0b40030080982900037c802a08137c500324880403573a8003254b45c00c40802f5100d2fc80060828aa1000870804a90d30c00124cf4d80118037e7802ba080e90b000e7480728a9ef0005a0804b3b0004e4805e5d0a8001620a7b46100000c807808032ad0019ec8042c79e480038080a057004fe8813c44a2a0006e08004a9005a64801603ebc80002080061f29dba4809a080585b0021608024182ef800624bfde4002a08001fd018a40802210000352962bcc0e60802d4d014930800a0802e07018e0480020805b4b0003e8809489edd000065aea54001e,
  0x8029a70017b880420826d11000ad480f2080014b0ceae08346094a5b1000024801a089e6f90000e08004bda188002a08000471507d480360802c59015be8804a06b02c008208002a1006fc08018080025f052fb0804e08023d500d3a4800e0800c9d17d9f880180a9836f00000880781d11e80072052d24003001cfac004008001250800337017e2d001a3f05c0004e08022a304239480ca0801181002c1080bc081a6d7000178805e1aab7c0062080057719089881a808002ab00bc28846808039cd0006a8800c02aea000320828aa7000eb48046023e500038080e8bd0050008360080016f1f3ac080a003180000803800002b5923ec03008001a5253fa0800a05715c000e0800f6727ee10804002b710002a080116f0038f4803280883800540643f00010080220f0384f0802a06bfac0006161eb00032147e740096080024b274b80800a2b092c0104424f040138041a640004,
  0x2597c0027a08f8b91000054800608000bf016440800c4b5f8800022c2b7c001c68579400267297a00028080015d0296d08096066954000e072ea80054082a7c30001a080540800be90b8f1880c638e6cc02dc41c9b403c61333d800340800239618f00801e080005907cfec8012080121f15eb2080184d2a700060080188f0063308014080345701aca8800608053f3007c3c80100800af300bc34807208035330005e880360800f67115d4c8024245dcc0050154bbc0010817be4005036fd1c000405976c011408000290887ac8030083d123000144800608305c3000768807828c728001207a2440048080002b07ebf480080801f0d0167e48034cfb0dc00080817e8b0002d4801001ab2c0036080348b000450803c15e8f80096026f04002008002770d565c82200405b4002a080002f92c4a880da0299440016080009508004a90331090138,
  0x260f70007205eaf4003805e18c00b2091b40f000048801808e18802120804d2f0007b48028081c4950001d4802608156470001b8802860aab8004e08003adc6c71480143191140064296b14003601cbc0006251421c009a08008590039d880cc0800989019650801408001f70092a88004080002f08000610ea481002608004193c26d4807808001191d10dc803a0801d350459308020b0ce30011223061c002c0805aa10015148106d0bc18002a081241b0000e48048081215d000174803208077c50011c080c69b95ac01d4ab51940096bf62600036068d7c00880800f0b684bc4802c0c07107000004802e08001df05703080fc08001370646c884c40825417000bf0808804afa00072d84bfc0026080020b0ff730803a08027b3001c8c800c10d4840084097721b000024801a240278000c8971f0002a085494700016c80a668ecb0002408027c503c6488074,
  0x80006b08000bf023c710042080443f0003e48014080047f005c0c821c67fe2c02acaad04c003423beb40030087544900006c800608003050988e0803203bb2400580800a850cb90480961fede000600827427000060800605447400a819c77c004408090530010f48142073c98006c08107b7004920802c080357b001498819e08004cd00359c80160800509045ba0803e080051501825c808208000df0ca7a080140809161001d78803408047a50018908006080856f00111c803208007570aa960801c0800a3d0c17b880680807b37001708826209e1ab100000c805608001e705aa88801009beaaf00001880320c852400d608005035e85e8807e08004198b11e480aa13df18008a080048b00522482400805bc901abb4807204d6f0001c08006b91470a8800c024f60009c080080500e598807a08002d7010fcc81fe081b8cb000c5880c0080da09002168802808001eb00ac98809c03a9b000360306b4007e0803e87000dc8800c,
  0xa1f09b00000c8042080589701a748802608fc59f00004480181e226c001613d8b00092082c00f000a3c826403241c006001e4dc002e08be5fb00001880ae0806c8f003a448024080035b0d6cec80420800007080003d4536c1008c01bd2800f0471e18027001f348025c085bcf1000030800c08001512a1278805a080036d00b07c8020083ca5100019c80581ac03400083d1a64004207d9e0000473cc98000e080195b17b3b48094080052709e3f4801e58e3780084080138b001dd083c60801afb0008c4803608c6c71000018807e52f77c001a29109800120a64bc0024173f6c001804dbc40034cfdb2400a42094f4028208014bd00c5f881c23eb0fc002a080008b35ea0080283659d0006008008ef0030f0803808000df124880807808133790004f080300c2690007008013bb001f508006094674006208003cb115d80802208024b504593c8006,
  0xce8e000660801c1902748c801a0800dff010360802a63370c00be08017f5017eb0801e02e0ec01b8050894013608001cf029d188426080033b0644f48024645b7c000c08019db0042e48006080028108aa808074656b28009a15198c00960802dc5021b58803603e28c001e0800b6f09e4f08024091e1d7000048802008004cf0e81488034080061f0521a080380871f2d0001108070021ed0002c080137b002bd88078083f283000328810808039290004b880420979eab00001c8012036610002a0803dab007154801808010250014e48072045e68003a2424e4006e080028308002bd00b10900720809a6100263c816e02dcf800e44812d00534020378001c0804bbb001ad0807e0800cb5213744801a259f40006408024af016b48800c4823a0000208381d900019480040800d2d009cb480182e5e4c001e08007556f2508802a0804aef01c1dc80180800335b1362480020800b2901bb208022,
  0x80017b016ab881ca080ae4f0008d480b2080064d8592f0832a026d240060080df010054b4802c080d8d700091480061a7aa800240806c730043d080280c7380006e7b2bf400161aa8b800320801139001c9c801608338810001988006082b9b10000b48020105fc4008208000c102daf8803892bc18005e080005908000df1446fd000208040f9000478805e08005d5559e6c80ba27cd680026080111501a95c80960bf240005808000c708001bb0220b103ae024abc0038082c3db00056c808446b25c0066bca3b0013813130002f43f612800760807a6500ea3c80560846ee5000080802e3c0f3c0012080033727d500805a74139c002a2a136800129ebd7c000e09ff87d00000880120d96fc009402a2f40014080bd1d002ad4802208005c9b66a00800c01ae08003004c4b80038080029315bab8802a08d9dc000408018d71c6a7c80324482b8001c,
  0xeef2000d45fc258019c080018501d1c0842808004cf74297080a0082303500009080480803b39022ce0805408030790042d8804e06e30400120804d8d0063d880e608004271336fc801e401e10001632b8fc003e03d8e8016209153fd000044801e0802a6d0013b8800a1e714c0036083214d00028880020c9ae400a8087afc000a08001df0274e0806653e764010a08077050008c080040805245003af88044080092f13b3b0802e1a85cc01800800373047cf482548b5bec00d608000430b628080e47f8bb801da08015bb002c3480d838f3c40008090c4400b808003c7008acc806c08001b100b784805c9e5f240016026b68003613665c00024952c80004080002f08000590abf61002c0914c800725653f4006c14143c000c09abe8f00001c80668b45a8001e04d8ac00120800e9b00701880840460c0001e05cec403be,
  0x8000df0247fc82e81b8bdc004018a02c00380801777010d14800a08000f19db378804208002e7008994809024978c033e40b5980024101b7000720803b5901132c803608121a5002e6080600802fcf000a6080460800fd1001314817a0833ebf000060800208008830435ac801003eae40066080008b01af70800608010210456fc800c075fe4007873b504001403ebfc000a90fba000180800a132fe0b0810a08094a5003c6481982c93fc007e383a50001014c6700030080fe090006f080481667a0000ca2a038003833d3b80054080112d0604308016080cc8b00095480060801b91007e18803c080156501518080f0,
]

theorem S0 : RSFrame.seg 52999596000000 52999596997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504510500155140114515050515551115510555555451555551415555455554551554515451455555455514555554555515555551415551545555455411551555114555555455555515511555541541454455554551454551511545511555511455555554455455051155511515555555115554455555551515555554515455554555455054451155555451555515155551455155454514515455515555555515555554555554554554515545555515555514555555551555554515515555554555555554555554515555555555555515555555515555555555554555545515555555555555554455555555555555555554555555555455554555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999595991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52999596000000 52999597000000 52999596997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504510500155140114515050515551115510555555451555551415555455554551554515451455555455514555554555515555551415551545555455411551555114555555455555515511555541541454455554551454551511545511555511455555554455455051155511515555555115554455555551515555554515455554555455054451155555451555515155551455155454514515455515555555515555554555554554554515545555515555514555555551555554515515555554555555554555554515555555555555515555555515555555555554555545515555555555555554455555555555555555554555555555455554555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999596 * 1000000 ≤ n → n < 52999597 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999596000000 52999595991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999596 <= b) (hhi : b < 52999597) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999596 52999597 RSData.cov b hb hlo hhi
