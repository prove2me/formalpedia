-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065118
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:05.151897+00:00
-- url     : https://prove2.me/submissions/a546f000-3940-4be6-b67d-d10ded535050

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065118. Every even n in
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
  0xae77a0002408005ad00df98800c0811221000300805a66ec64006e28ab3000c408063eb01cd58801a091d54001c080d84001e0338400050021e6000240801271076828800c11a440000a03267c003219bbf8017406016000c6022a9c02e608008ad004488816a6cc22c009a080023301c3808084bee67800120802417000e9480060805c0b005ec8806e080035b03251c801c134fdc003c081f6c0084080016108001c904aa6d004208000fb080014b3129f1013a0e19bc00820804627006048804a08246dd000b14800a08001cf06b250801a074654000a2e8c78006c851910002420e3080014082ae53000080805a08029a100082c80220a8fd8006c0800823035bb080300800ed11de5f080680802b9700ef8080660844e1f0000bc800a080008918f720803008038c50008408014080b48b00bdf8803c080624b001b208012080021d080033700dbc5013e08ea001584,
  0x42600004a08006fd002284800a08254290001c8800c12ffc00014057148000a076df40008080039700d9c4800608003f12946288004080098900ac2080fe080f535004a148382080002f078960828408082850053c88076080042d0168cc803082b39c009008025cf00482480740812f0500314c800408021af005db48006080b4e300b6d080180801091005ac080c207693c006608001cf00dcf080049ee7280006080017f1e3ffc801e080004308005db0556e100140800985206a98805a02051c001208022e10068208160c24a20008a3e3d6c00060800fad0036c0800608022250106448002bccbf00028242220016a094a44002e911e5000369261e4000e7a81480048080ce65000118801e13b58c0004080d933000cfc80ec080032b0051a4807c02f75400ba50f550006e0971e400187b3e6c01080bc38b100000482680f398400b004782402f2,
  0x3e4bc000360800649013b4c803caa4aac00de046d2001a8080d1bd0001b0802433b508005a083e96b0000b4801417695c001e080119b47e730800c14f24800d8331f48001603daf4006840d54c00120802bf3058118813c08006fb0081f0805408009ad0845b8805a102b1c005c080004f080011904918d01a2062a18031208001cf33b43c80140800097080011501b46d00ea08658eb0001588010c25ff8006e080bf7b00028c8088080383300a4348080091c23700001c815c0803a1f02ae2c80220803611000b7080fe0802f750141ec80b40bebec001008014bd1252ec80540800dd50128c480361e6198008001a88800520a4c4c01100804a57006efc80240810f1b0001048034080019900a65c80308d0dec006c080af13003294833e0806fcd0005308090025910003447818800920803d7b0252ec80460805ffb0092b8800c69018000620800d0100114480040800e1d00b034805a,
  0x80114500224480c8bc5fc4007008004c743035c80140801d99004c348022080308506f000802a0bb83c00360327c0000809fedf1000010806c08000e5080043f01aba9005e0f947400ba08001d30209b880fc080028700723080de080fcb50050c4829a01d4c0004a7bec2c002e3372f000140859a7d0001b880040801fd31531208042086e75b0000b4805a080c01100070880ae0800851003c8480265ab840000c01b2c8006008060d9004d08802a0802f29001ea4815a04e4e002de080403100050c800604a1880024080eb09000b50800626794c001803bcec003c080ed070005fc80400800137080017b038cdd054c0b6ab40012080036d03cde0801416e8a8001c080025152cb00802a0319ec001a3e76580048080115f04d6488034080353b009180802a1927a400862fae6000241b1718001c0802e97006f608044226a780040023418003c080134905a6608230,
  0x816c99000608800a08010af0010bc80020803d85049ac080361a830c00040806209010944802c0818a9d0026bc8094080042700b61c80660aba8000aa08023510409dc806c5d2474005208003733aa850801acb818c00fa08d7c8034432f200000a08001c900ffcc80e004f864010608000e55989e0802c08b717300003880a00838ed50002e880240800061080042d02f94100a862181000743874e800460800c11024bf4804e08029750a65608008417a3000843aa58800e208003355a887480ec6243a400ba854ff800ea080eac5001c9c804e4f9fa8000a08589eb0001d4803c0801b2f00081c800c1ad714005608000b33b3dc885640a0190011a0800ceb6aefc4800c0800dc7501de4802e1061e800542cc8e00024a5c738000c081dd5b0001808014080069d00ba58801631fe240012080050902caa8802608002830190b4804e0837f75000220801808005930049f0800a,
  0x808eaf003fc4801e98519000be07cd0401fa08003a901382082e00810bb3000120801a082149f0009c4801608024b5001980801e081a37100039c806608074b9008478801e0969840008080075102b58c8084099404000602195800281a272800962146d400440801e2b0d2c14807008199bb002454802c081c53b0008bc8186106e500102080368b000ecc811a081012f0001e8807208a80c002a0f0e60000a644b140014994684010c080109140847480180818a3f001a94802a0874e8d0000a8809c0800e75020850805c08073df00189884ba0805243015da480429058e0003c0800905722328800cd34190000c9ca1e80024080300d018d50802abd5754001202c8680050184928007c331fe002c60344d400480800df300727c8028bc772c002608100a3000e08802e72a7c4009808c6b530000148090a18d84004608a0769000090802c,
  0x32613000480d9aa0003c0801607097578800602b29c002416df7c003c0800fb30029ac803008013ff079b84801a0800b230118888160d25988006e0533cc00b2080068500f2288114088119f0000608006081c373000fb4801231f2f0002a340fbc001408021b500f5148048081c579000134802e0824d610010c880480800335057378808c080199704e5208030040400001e080099b94937c8022019f8000b4080016127cdc8803e10b874004e080606b00dd00808e08032c90056ac808c114d3402ac08001b702151481ec1dd09400760803c89064ef08078081cfdb0000c0800cd20438006e23c4a4000a0800f071d80f880362af8f4003257c1e804a2080419300083480180801093017b448018080947b00552c804201f5c00008080dd57000130802e0241d4006001eb940014083d54300065c800608505810000a08018080184d059d50816c08008f513b6d88086,
  0x80057756a3648010192f24000e0805a5b0028d0803c08041cb00d9b8800a3c1c8c000c080023906497480b4080004309a77c803e026248012408003cb003f6081760995bc0070bc2adc04e605014801da7d92d4000c099d2c00de080001d0a6080800604c434000c2daf8c00180800101068a6c802c08031f7000df48018bc8d8c00587f8bf40018091ae1700002480320803bd105a3e0804208d543700001480180802291023aec800608000672cdda080842e1fc8004e080bd670040c48018080a22f00040c80180800959001c248066080003d08001a5711bf1009a08005d1004e6c80f81b539c02a0129cd40012232b88003a080138700bbbc806608010a5003cd8800842245800a80800647174d1884080802a4f02618881d409a2b000105b8bd000d2392a3c00380800a8b00f85c800a08000a7080033b027fd9001e0803e0f001eb4800e7394b00004436fc8000c,
  0x59de400781724c4004e08090230003f0805a019c2c023609ce12b0000108022080397d00051c80d208001eb08003a90232c900245edc40000e08074e101132480160801ee3062868800e0807c4006c08000b30524bc80dc6c435c00aa0ee50800060ec6cc003c0808fad00230c808e08339a900016880f062cf2800f02fe068002693757c002203565800ce0823b4001e1e2950001e080673100e2c480364df348002e099ec8900002480840800c6d02529c803002a294003203bf20010e0802ba50089d4839c130ad4002e08001f3096990800c0804bcb001f68808c08399bf00050080301043e00022095f74900000c80240805cbf009a2c809603052800bab577cc00aa080157f13652080b406336801d408002e311a7708016080138b0a650c8026080ab89000338800a08002b300c9e480120809a25002b20804ecc56ac001808003c70201cc8074,
  0x80015d956bec805638000020800095b3efcb401269db7c004819b73400e81295c4003e08038ff00040082d00801b47032da080c408026d50070088110085b2f10000988024306e90014e080032b006714803875a37c002a057cb000040800443043428806208008ef1d0c6c809432fb2c007208018b300286880260708bc01a2080092f14002881a60c0944008208007d31660f88060635a48003e8f68940012b39848006406c3f00002080010d59590c809a019cc800f8b5bb7802081ed12800d4080b03f000cb08076162abc000608009a9adca18802008021970110f8808e081774f0007a48044027ac4001e080b0e10002f8805299b2d4000208042f10010d0801c0802e6f0019f880481eea48006041a4380072080094f005afc801a080f6350001908126080c857001dd480c6080769f001268801c080325d0376e0819461e9f80204080015b074630800a,
  0xc6a3000242acbf800280796380122080af8b00046c80b408003df01c12c8096425a2001b6080944f00133480064018280064080130701a8e08006096f42100000c804e080474b000828811a081235b00168c835a081a02300027080500816ef10010f08012080624100d12480ee086fd87000090803208053f50078f480160800a39201a20801250c82c0048d6518c002c13435c007808034a5002bdc82080800e5900eeec81c808008a5008f3480b6080074fab5188804e12c6f400226c93d800140fed70001c2cb5180074a7899000961569d4009cb4ff1c02ac192d040034080028703492c800ea9f8b0009abb251c00060984f0005408109e70003188024080055100af80800808009ad6fb1d08102080143300cf94819008313010000b480960e5ce001bc0800095041b08805608002e30090ec8046949ad00066081080500171c803208016ed01114080ca,
  0x81a5a0001209a4575000014804808004a900c5248058080154119eeac804a03d438004c1952d00090034230000803b26000340984a8001eaae7640042024c4800cc0ab120008a080d951000ef487920800977023b68800804f0e8008e080022303f4bc8036080b76d004a7080081c2800002420fd88003c0513400090080538700062080b4055478006408000fb05acf0800ccd3338001a0801a7b0009c4802a1adbb0004608008594efd14800614c4d8001e42882c000e080244d0008e080100801a3515ce4080500800955001ba0800c0800e950b745880340800f0d02286080a2088f58700002480080bdcec00d208021410056f88078050378007808c7e8b00003881a2084721500003c805c0802da1024d94800622c240003c045e1800280800283010878801a08001610515d4802208016930a2900801e0801a8706e91c80f61caec800a4,
  0x8000c10aca80800408000c722a8c88008080052901db188030b4b248002a293194005a202d00001249a2dc001c02eaac0020035ffc003c01999c000a08015cd0017e880cc08027c105544080f0080163d00c4208326083530300008c814e08005a7010ae8818e08a94bd000094825608015b50190508018080153d002b80800e01f8f400422b7f60003c846f88004e0802b99000c7c801c08ff0d900003c80320808f690095b080760810747004a94800c0809caf000564802a020dd8005c08001910c14e0800608070c70080fc801c080044f0e23bc800e7960c0000c0b3a2800580820a9500112884ac080de4d000160827c1a97e8001e255d8400ee7e9930001a2bcbdc006a0803899002298806c01aaf0000602cdcc00025fc9e0003608023350c1b6480580801139015e34806c080422f0021fc800c22116c004e08013490026e880840803659000b1080c8,
  0x80138b055b7c805408055e7023c2c8036b2a1800022b5e27c0008104384003a03b7d8010408015430b779080a208002ef1e600482167996c00042031f2405946eb6c4002a0800b65058340801e0805419005c6c80040800373ae58d480180f43a40018080112701c11c816e0957c0001aa2bc840024b8f394001e8e38e80040bc6b08003c080059508005fb0039f100421a5554000c080391d00669c800208009a300bf3080820800281006594802408c9f7300003c8002084a4170000e0803008040210355c0804e3eecdc001009df5c005608003710768b8801c0870127000120805417d8b8005a08046d3004c8c85fa08027530018f08240a4025001220811f7500038c80060820377000100809a0800a394d505c800e0801b410212308042168ee400180800737624824807008050d50008f4800803034c0016082b7c5000060800608002d776ccbc805c080496d02986c804e,
  0x38d3c00a8264e040134080120d00bbcc804202ca20002e080089b1d8314803e02153800ee08002770cf0e480180818d8b000e7c80560800af3030c508016080003d3ec364801a04e5b000540800d0f017708802408439d500008085340800493278b48810808019a300242880a60804ccd00783c80365919f000d8080042500b9a0800e0803707006124807c04452c000208005b3bdb1b8804e0813d2d00151c802e3600f000506776b0000a0a637bf00000c804a087821d000038805e0819cc00bc0800b2d0b1bfc8046080080f64d2c8801e080068300bbbc8048a09794019271566800560807735003494813060cbac0312080201b05818880a40800ddb02c4e0803a02244c000c0800dab3ef934801accf2e001028bc2bc0034a7934c001ecee938006c2ebea0002a3f89dc00e0138af4002424020c000a080006b08000c7024811003e080003b05aa1c8030,
  0x811a4f000c4c80242772440048b178940012020ed80004080038f0f54f0810e08067c10014048042058350003c08230d1000738803c080015b013f2080a40299a8010e080fb4700453480e2080059902ae28808c0ec26000d20815911000ecc814208e008003c08000df503e80806601bf3c003c080041b0449dc849413ed240022080155f2b9d10803c0800ffb04186880d206f6fc0032080491f02af1080340818e590016f8802c08003df0194308024641ab8008208034af08a5348012080f2ef000660805c08006c500d228800c0f28d0006c4636880018080ae8f0001e880a80805efd00258880b2cb55fc00aa0800529003d40801e080116340a86c803c08023090bb544800c6830d401900800de5003aa480300880a400c2801e500060080052fc7fe70818406cb2800200801025013358803408004c108006a3003601002608064f9008c14804608091ed00043880ea53a3fc015c,
  0x8061f100c150802a08000bf5c277c800c057234003e02117800061e72740052bb696800d408001d3044dd0803c080006b104c688042292a0c00900801d5d005e0c802e08049b5010f6880300801085002598807808015910e6508811c08091bd002890821a08000b5080011565e6a503c23eeef80318118448003625d47c000a083a0730001f8803e0902a4001608000352bb9008020080035f00afc0802499153800580800a490316f88002080da0b00015480460ff9d800180801e4f0392288006081c6310012fc8018189bf40038041924000c7a7db40030072c7c0034080008b02520c803c0800443a3c41c813408000892eab6c80580805aef0198cc824008009f563c8648320080013302a1dc827442177c015c08004cd2b9ddc80305f5fec000c08002870c70748048080010702bcbc80020801aad057c80805a0264ac0006092cc00012654484001608000b5080017b026f71003e,
  0x80320903adb8802c2650600010080060d6cc3c080360802d1d0529bc806c08005d104f56c80020215f8014804303803980804aef0104a8806408137530001b0800609f4bc00480300fc00da08004450063a08016080040f492e4c8068080085303b4a48046080563900409880260813df90003ec8058136b54004e02a000002a080116f02673c80b408002f9095e5c803627ec58009629cf940092b8b93800280802ec3097608803e136444006604af9000fa48f894015e08021950682c080ae08000ef01404483ea080021d0aef1081720820cd100021c805a07825800020807a5900cba480160803a13002868802c0816fc700085080340803341000ac880303c33d800180805179006e5880240383d00086080114500186481cc084589f000324800208000e90168b88072083ac430002248016080044501d628800808127a3003a7880520808245000294802a0800bb7004170813e0eb35c0012,
  0x34e654020a332c100216b51afc02ca08006cd0821708042080b0510054848002080003d0c465880040802f8102c6408026080016701f934805a08005ab9b914080121dc2ac0066d766f0001c08001af08002230699d900200d4b280006d701dc0016080024137a820806e0800cc70acfe480c0a9efa40094080055d003d2c80bc02981c005208007cd0c210080fc080a0ab0008288200027ec8006408000a7080018d2fa541006808006d3008950804c0803cd1004188804202fe2c005a824e20003c03cbb800202a62a8003c08046790092308030080061f1eeab080ca482b7403f8028364006608000e508002e7090ec1007c08018430145f88012062a3c003208003f105fbc0800619cdd4003608a7507000038821006245801fe030afc0004447d4400445d7774000c0f1bf4002e01a47800200815f67001e38803401f200000608001cd012804801e,
  0x836635000158800408002d7149850801808013df001080805a9aa51400de087c463000150801a09322402ec2f16e40032037760002e55ab74008c07096400600800097080058f018a4d003408008dd1145ac8138080100f0f5364804208000b304b69080960810d35001eb4800ca6c98c0026080048b019280803408012d102a61880840819df300045083b6080166d0017bc80120800125072280800636f0ac00722257d000a0061290002461df88002008da2d9000028803608b827d00001c803c0807beb00a68480be28d83800080800065bc2f5882821ddfac001e0802b3f0007e8818408004cfd3e8d08026950eac0052080264b0016208024080173300a72880480801319040218805c0840cc90003108030080501b0005508018179b000028080328d0028b080120ba60c001422d87c00ba080811d004bb0805e01ecfc000808001bb02ed9c80be08006b92df52880de03396c01a4,
  0x27708000140b03a800040800a75001710804a0817b6700101c80240802581011af4809630f8d80070080033d0046c883d40800a1f0017c0802208015f71a8f5c809016e63c001404d7040064083b7a700024c8092080223113d63880c40911400206080817f003de4804c13146c001408023ef00a5f480300801c090068548058022f74013e08000e50257e8807e041fac0014080153d0a432480122ceea00006080026b080050900d9f5000607a908000a85701c00129a0710006c0d0f98000c080006108001510269a10246080480700048c820c1c895c002a080e48f0040d880ee0a9b54000e0809cf1000250812a080444502c7548002032878024a08367c001805ab34001210000610b66708008020a20002a0800313010ff4810203e7f800c00805f3b0015b8803a60b55c0002035930007296d8d400240818e29000d0c80220931e00014,
  0x80800f0006b48060080385f0319d480480802fdb00165c80060800985002da8808408001673f3ae080a2080132701e33c801a08049e10010a8800c0802c69001810802808011630f6cc0802a08024df05bb9c809e46055000120804483007f54801808004eb6286f4802a6384f8003a0801591000da48026249398001c08ea70000c07a508008a08033830266f480962f5e7800f608002f902a054839208035d5024028812407f9e0005457667800560263a400161e98a0000808001610d2cd0802807ad0000de0825e850008c48062080163904ee8081ea07f6d4019808bfbc000e0815ed1000fe080840b6fead00000880220805035004a64801a084b5750000e080180801655000f70801607bb4c000e1afdc8001808042430041d88130793698021c0800a49015ba0813408e699f00002880f408001af080062b00b1f101140800e7d090ee8800808048f7027f6880060c66f40028cf24b4001e,
  0x3c4e80036045974001e01d960001801d2f0003c08011153ebe288048080008b10383882f208001cd8474c4c2fa93c330003202c0ec00120800c91006188800c1928f0001e09950c008e0810b83001cc880262c5934003c177604004e08004fd099938806011d448007e080f709001f5480ac080ee810018e480c6080011b3d1c8880c001bc48007a0800355005f5c80220cdfe00042080032b02ad448134080273700202480a05c028c00443ed97400120cef08002408005fb1fd080808204b86400ce223b2001a8080038f142b30809227b744000a6412980026080a0330001648066085f8a30001408126080007f52c30c8096b6b3a8002e08001370285b4803002d8f4000208059bd000578803a0800035219c3c806e3eb8e8009a30756c017c08005270b099c858219439800f0080556f0311188028153438002a,
  0x80013db9fa808028a1097000440800283007a08801e422a34025c0800b990703d482de81a6d8007806d01800d80a68b80076c12714024e0804ec1000a10807e0829719000214800602501800280378780054d7d510001a39ef14001c063fb4005c658504001006fa2c001208006d301c308801e058a1c002c03ae4c00b2080042d01b21080020800f43002b7c800a080483d0033d8802a08108a700270c8036082f3ab000138800c080022301608080c6080867d0001bc8078080015b0b943c83e002ffe4000a7dfeb0004842a1a0014c8a53c800d079c0c802600805aef00c148804608072190151bc801e0a91a0009601da240030097fcb1000024800608d7521000018804a08007f700e93c805408029870078bc806a0800d2d2060b8803208011c30164b480520800ab51f6ad08072080169701da84806e40d8d00072090c1cb00002c8042,
  0x80a9070011e880382250b800ba422c1401845980ec02cc0255f4000a08003055e8ff0803201cd14000a0ad5f8001208004cf004ee4801e08000df08001f70117a9006e0b0e5400060802fed01741080fc79a158003402fd9000780800d0f003c60801208003b308005f3004525000c0809fc100465c8078747e7c00300821745000b04807a08002a50800529005621006008002f9845f60800619525c001c080402504692c80020235b800067820e400720810957003a28809410218001200800fb51a8ec0836e080145901003c816c080a9a30091bc81d408623a500012c8048040a1c008a0804aed0029408012080130d0154a48032080392500401880540804ecd001030801c2a2178006208001a30ab3f480c00f544c003c0800fad006f04803a08000ef079d58802c08091c90001f0807e0418c40006080080f6907d8800404fbc0001a0814f15000394800408002590a74fc807a0801d87011f308048,
  0x80775f000cd4801008005d100285c800c0805cd1000b04803e080035b08005cb00ccd1004806d9a0000408053ab000588802072f12800460806ee3000ec4808412d764007898ae9402065eaa3800d608000e90b7144805004b374007602e47002720801253002464802808008830c5b74801a867998001e080bb5b00946c801c0c6f240014085649500002c804208974dd00005880363ac3c4003408186430002ac8032021e9000b808003b349c7a08096080564b00842482e405987c00100801e890b1114801ec69ab000360802fdd04e204801a08002871893b0801c124ba80012828534022e0801b230023b8800c080015108001eb0c0c6100aa615db4009a08011270329e880ea1e13d4003204c460002eb3b5e4001e081e83b000a088014080020b00f2e081140b673800c0020668004c080026b05e4a0800e080091dc0fcf4801c080103d005dfc81340426a401ae,
  0x80181d06820880aed83c84049401d2040012080958f004b70808e0883ec003c6979a4002634c690016e63b4f4003c080013d3914a4801c086dd8100002480020800a3101910080580800067080049d0276910006080059f41eeb480ea08137cf00057080844b7f68004e080134f0df374800c080097706933c802408000df08002ab014245006c02688c00360a9f080008080028708b718800a08077c50003fc8002080041bd5dd00800a02799c008a0800c31104118803e7bed4401c0991164003e080215f0027e0802a5f9354009419ee640008080bf0b00044c80ca08001d32963408080976940039a427cbc000c46391400360a9ae8000c081ca7d0000f0805c51c2d80076080cfb300029480e6080022d0e060080281ecf30000ea82e54002e08001b7131d48801808346c9000288807408018130037a080901da50000a008712490000c082902f2f6000de,
  0x80152b0012148294080a93100216481263ff0e00060082041100056080160f2f1c00180801e2f0477b48038083ace50004c48022025830001209327c0044b4391c0022526c20001a0975e55000014803aa54fc80014030fd001080827d390001008058080009704b0f080120800427ab8d54805c080014b06683c808e0813b8f0005e88048080429d00175880ec0903d0016008b1dd9000030806280dbe4010c3365dc00544fa694011408092e70016a481aa0800161023b50828e080d4a500153c80c0081ba010005dc807208015370ba4b080300801d531613d0802031081000043115380014089984b00002080180800fd906a970801e31c6dc001e0800bcb85e278806c0835b750000a080ea08028bd000a3482d6080092b00ad20801874f5f00018080567500098080280801433002610802a080025104536c804808007c30021e48074080a723000484800a38edd0006608004c1028cbc8036,
  0x1f4d9400420804e37000328808808005c9004698805a046ac40006821388002a0370440062086c86f000050801808079d9000ee08010080008901c9808048080003b080009715b31100480801df506f1e0802404ada8001e3d6bfc0008080d17d001ffc802206dc08008a30000037616b4803e088d1bb0000588016067fec008a080061f236b988008025fa8001202e4a400060801b25000f0880246d06f000340800ceb0123a8802a0801b9d024d4485ae0803c7102a33880e208010870154d4804a143e4001304a016001380830bf50005108090280950002c15d148015a08001f301367480542a03cc0014080006d08001df03bfcd000a08000470e1ea080021b42ec003c08007c343a57c800608276e30002a8802257da340014080387100097c803a080008b080064702fc290006184c5c002a04486800aa08013ff00161c805408021c100264480780800d8d00139480960800e9b60140083f6,
  0x6d00802fc08004d594f5b08114080021d1678e8802e08570d700003c800e08026690290f08010080020900fa508012080015d00e28c800e15c290001208002770afb7c801e0800265012070808eb1998400240354b4006608007db26ac008026080006d080011503caad0010081a65f0006e4801e080152904b558801277ef440038058aa4005a08297001540800e5d005fb8805624d85c001c080f1b700045c8494080bc23001d6c80d60839ae500051081e203981400b8080051b00737480ec2ae6bc00e80803e870003cc800c080118341b854801201b4f8001a08039bb00115c80341848540014080025f0982c4800a0801a870030c0800208040a3000454804608000fb011a90800608002f500ebd480a426f9ec000a080c5470004f8801a022dec002808057a90018b480140803653054cac805e1223a00044085b8800a231382c05da4aeb60028437c898000608000710c466c8048,
  0x80452b0059a8807608013f3001cd480f008002231132bc802610c0d0028668f0f40038a3e6ac001205fb30000c02ff080064088e9cd0000f0803e3051ac001c0808911002ea480a80800065080008b08bee500060800dd50483c080266501ac00520803ee10014d0802408002398917c8806e08003d7389e24807608004450066c080200801597329600801e5ad7b4010e0266d8028808046390062d8833a0395dc003005343c004408011e7075ae48004081b72d0001748014081c5910004dc802e080092f005550813408002f5592b3880a008000df08003cb05bf09007a080102b002f44802a080fc61000d4080120800ac10337ac80940804e8b00078c800c18953400fc10f68c009e29f9c8013e080b61b009fbc80040800abd00536480ba0806ebd0008d0805c114608003408000b50a4610818808003c717470080d80800083021f708040410a30004208004190251ac805c080014b080015d0e6ecd01000800f290d8e1c8006,
  0x800e6b00112480282dd98c00420805f99007d8880b001d8480060080227500084880400802a2503e838801808026830045a88038081790f00047880cc12578001000801741000a808140080006d53bd00810c080011b416c2880920800649004f348016080024b28840880123ed15c00680802d1d00253c803a08004b102a21080f00800aed13b69082ba021f74000c1339f4001808fb17f00005c80040aa8f2f00000c80d86e5e0c009002552400ec08005db01aa1480300803d6f006bb4806408009eb008c7c8008080479901e4c4805e47b83000a404982800060811bfd0037248054875a94002a0c7ba00232080007f08000f105bca50026080006729077080180801c2711aac08046332a24002c0801a870072bc803408000b5080013302f97d00204ce374000a08036af00fa208006368dcc0416067aa801180805323000f4880ba08000d3032dfc80c628ad180018080b6e300ab4880380884480018,
  0x80f5db0001d4807a028348001c83d270005a05649c011a0803a15002e6881940802e3704070080c425b7c8057204999c009405bdf4001408010f100128c806a08087b30026d0800c08004eb3c07f8808a2a48fc006e08005156836f880180800125137ac880425448ac004008003970208bc800601b7c8004208008f501b1448026020f780012b005cc004e0800925001dc8804608029030334748126080018500fcc0803241ef1c006a0807b19012ac880c807e9b8001e03ec0c004008138430003b481100807621001544816608230e90010b0803208066470157dc8174056f5c003c12a5dc00b2081716d0000a882900bb8080046080089f9664ec8014080219701409c804c080341900069c801e0c798000080537d0001608001750800287031dad001e08bde8001808029e3068ce880d408004a902d4108202c560c4003c0800b1101149c803c0baad40008,
  0x80ad05000ee0800608000ad080040701f835000a64764000ea08003c73223bc800207fa78001080dc48008c0801319031790802801e5a0002c0c6e68002e03e6ac020c12914c002808573e500008480540a1699b00000c80d40559c400a2029470002808001c9080044902d661067ece3274000e47175800460cacd40018080300108ba7c807e4f43d0000246c5bc00220a11d8001e08216230002c48024b41a7c00202724a4001608003fd2195b8800608009550a5a8c8026caa1800048071c500064080004307b31880720da16c00860816843001a7880fca0d0c0003c8070280016a2b79c00020896577000038811408141f5003890800a0805a770006cc804e08009c7002f40801a029b64002e08008296126f0802c7b0ab800220f9d74002c11183c001041192400ba0800a6301c7e8803008008150c08588006,
  0x8007cd2ca1a4803c03302400080802ea500097480a036252c003002a74400740800e9502f87c806c087f1630000748024080144d053e4c8018ae89fc00423317f8002e08002e30f834c801a0800dc97d4f88803a1b7d4c009605a91800a20800607669324803608a9a5f00001880361c683c001408020e3006c4c80280821193000aec8024080040701e96c803c08032d1003e4c804e031d28004808008bf008898807e080006133b6ac805a0540d8017408057d3000630803c19765800085a7d78003c28aa50001c100003508000df04b0490050080026b00ebb8835e0800de501091481d0080eb810004fc83700854fc1000084801808003b90182dc804a0e65d8004e080018d009b8c809403d0bc003c0800dd5001b24802c0801cb7010e1c801008d43fb000054800218ed400052080076d0725f480023071a800180a78d8000408efe0009c09f1a8b000018802a08895c900003c807a,
  0x804273045714805049f7740094066a44003c10244400a40807b9b002ac480043443ac002a08058b5014e388002a5cbec002e0fe1480014996eb0002e08028c1047e748176081e21b00062880d214b6840004080193304098c8030057fe4001e0801625004ec0801417fe580078303fb8000c080091d06049080161e81cc00620800a39005f20811e0800b470195fc81e2312c20056832bc500008091f6f3000040804602514c0020080ac930006ac802e08006ad0080e8805a085c14004a3c84500004446f280002080204d001b1c803608009590041f8803a4ea644008c080263500235c806cbdb62c004034292400420800397b18730802635f504001008000ef080013707a8bd001e08465f70003788044080b4b50025c08016080771b00d0ec81e008079cf000aa4809e080aa3900056880dc080032b08004eb00e5e101f40800a570079e884620801e170058b4801c,
  0x80305b00e4308008080089f00262080280816add0000f0802008007cf081950800a4f6c14002a08001510623e88068080326f03ffc88048037168000c24773000108b7970002c0aaf1800160800593cccad4800604614000d20800295169e3c8084d555a4004408026dd08384c808208001df01c81881ca0802221000e44822c1542b4014608004eb05a7d0817e080051b268a6480960293280056083f17500007c81ba01fd8800a208004259b4c9c80020800e75019e8080469be0a4002c8e7aa40006082b1230000d080122730dc004805e1bc00120805fa1003c6880520801a511c2774803008007d3003a44807e0800a21001c08803c0803d6f000fc0803621da4c005a080017f02da208042080092b0173c480ce080009d08001f3033801001c04a89801ac080b60900a2d0805acfc0c405f8080348b01911c801e01dc70002a0803bad00bcac80200828297000484807e0800ce30272008022,
  0x9cd24007c09224490000248342080023b01fc68800603ae3c00260223f0000a08050ef003d8c804e080082368bc808462082156f00018c80d408096a700040c805803a374005c0810519004a84801c2c29a4013408002a500e9fc801e083d6d9000230801e0800e5d13dc74804eb264d800100468a8004e61f7040044085b0cd000064802208015972edfd0800841c6e0003410000590800061124cf90014092ec1100001080420800641098d8c8012256268002e140f4c00560fb3600022ba537c0050042cec004208086210006b8800a0800cf1006fcc800e031598004606a2cc00740c961c009444955c003e08001fd02909082b03d2270011c082e0ed000388844e0800067149eec81020800053080011b03fbe900620800a81ced2548016080006d08004550835c9003e0813e3700027480362628a0001e080a0db00818c8042080010f0f092080060e232400188c0d94003a,
  0x8001bb7b9b3880100800125b73618808aa4fb5c000203d990001805554000160803d7500ad34802c09f05c007c6a41b40002073b40004e744c4c000a0804a870005d080420804a41005ff4802c0801087004d8c804675e0580042080357100051c802608003cb00bc78801608173870009848012330318008428a8800018080009532517080061ee004010a0829d23000d708054085048f000178809a0802bbd0005f486500a6084000620c6c800ac081e79700015082b40ae3e800f60802629067f0c80280800cf718c324803c08001fd0800409010a7d003242dab0001208023c9102a6c802e08000c10d63b0801e080247d01fd34800e080976f000cc880160800061028e9c8012080013d36d8d8806008006fba62a08802c080018d08001f3057f5100be08002951317cc802481e4b400140808a2300120480461110780008036878002e080010f01248c805c080285d0024f4800a08003e500c4e0806e,
  0x35e1401980800d0f229e9c80bc08037070091dc80480800eef02e45c804608207fd000150807a25af14000408006c514a084803e0800b65980648800c438e8000600266c000100801085157920806808117d1001870801008111a300255080569b52bc001c080059f0eeefc80ea1294f80006080017501af9480c80800fd100370c80c00802d4d02641c83b4080d2f100046c8028581e2c03660864e43000048803c08000fb080019903d9e1006e08003ad0098cc80340801241004254800e080142f040480802e0802531053c648048d5606c00440816255001acc800a0c5d7800182faac80030081169f000798803e08070330020d4803009b504002408063eb00074c80060448d8001c0801169338a008062080a3a9002a44802202af4800c2b19484002a08004e1684ca081381d875008321bd6a400360800305005160801a17a584001208017a5000a5880880ec5c8006008005e700d0988008,
  0x8018d1068c908004178998001e0800b47008424808a08003710049f880f808037c9024568807208005650068e4801c08166db002afc801208033a1000d98802a08004eb01905c80020a1b90000a08000a314633480541041fc00ba08020ff0ddac081ac0e72d800dc18fe1003da019b1c002404963c000a080e93b00012080a87ab9b0000c0adcb8008076a648004c0845fbb000060800608002ef31cac48006026688002a0866af70001748014080ce8f00016480823c0498010a0beb44700000480c43778d4005006e62400a608001f709d8008014080359b0011f880041bf0f0001e0479ac001208002f9012870806208c2f3f000064806c0757840016080345500598880300d7b9800541024200030080001708004bd2e9141008608015c10038ec826808693400e00800b7b6d814c804e71c9f800761daccc00b40818901000b0481f41d7f04007c,
  0x2d836800180279b800640c6180003c8aee980014080015d8a55a0801010eb40002008010fd001e80801c092658001e0419c4006e080159b01c9d0803427dc080030020aa80066056394008404b57c003c08000ef28caf480748714b400be080028181805883fc2556c0036e1617bc0010024084004a027f50000a1054a40014719674007c32fc64006c08013190735b4800c08048a101fd04803208021e900b3c8802e2ab40c0050080843b0004ac805a08045310011d880069445dc000617e4e0001e08f7d03000014800410adcc0032080007f08001610e0f090040080383300b8f880f6be0d4c02de04f430007208020ed02857c80660805d5b02b1e0802208024cd006384801e080033b1fb36080380a9b10025802854000ba1abe2c00ea38f3c80042059f24009405403c003e,
  0x8018a713fadc801a5423f000282c34600060184b60003201ae3c005804f32c00480800e9b069b048224080020b47bd0c82287f8cbc0112036cc000960803b7b029604802408001010133bc8018080d6c70002f4807244ae280032080065b00dcc4801608016bd02f6e8804408004ff0060a0838e080d39300027c80020805411003200800a9839c4000e080671901d8f080220800c410243848038476414000608012b3045f1080580801a110172e0800c082feaf0009d880500800fad0011f88034080398300c0c08024b44ff800420800a936816e4801e13e73800540f8eb00006d3f23c006e08556800100800737011b98836e3946b405d60800b9b07de008016c8c16c006c090840f000054806208000a708000fb18c249000aa8d6bc0008080079d03c044807c080092500c66c80800800d0f001874802a0800de5017ac8801016d1a8003801a7c80004038cd0005c,
  0x1d2c4000460806b27000324800c0801d09008ebc800298ec78000a1d37cc005c0862bed00004c801c296b74003008004d500c864802a080074b0ad22080c6080037303a58480660802597009af8802a093a83700000c80b0097b3b1000014805a0801fe701fd608078080385f00311080a806b860000408a505b000018808002c3f800b8080018d04f608800808006ad02a658817208024cb01266c80300318e4004408013c306f58c820e0802bcd007bf0820405368801d0399b980126088593d00007c806a08002dd00a008802c3dcf1000041539d80014238d20003008054350242c0801208001a300cf748016080003d5cc5b0813e080138700653480148e4ccc00180800c2501c0048012020698003417ac30000808000b508000f1273581006c01f498007801be98009a38073c005695bcd803a808058f102a838806c122770007e1e1c7c00040803775000c9c8024,
  0x8006cd00d3788184089d42d0000f082000801085008f3080a204c94c000a080009503f348807e08000b308004a902da15003008010e728c4dc800e08001c90174a081d80c735000384000002957d42c154080022d0245b880360803be300a59c8056d8dc40001208001e75f32048042033c88001224574c0024033e840016080089bc9f900803c173bf8009608001a5013ac4803e1b6d60019c0802b8d0016388032080100f00650c801c0dcfec005a42502800da3d48ac0076a721b80320082e8410005388232080064706d68c802c08f554001c080064105c064800808003550ab89c800a0800e1d024ae08084363138000c04c8c0002cb4c178005a0a2674000c082db4b000154801e0800277009ce08048125b70002810cb000006080000d1c83b48024080232704d43c8008491a44002e287dc0007e0800f29008f04802c49e7ac06d208009c70091e88144,
  0x87836d00003c804408040eb0035bc807008021950021fc802a1109e800240800683002ac080060952adf00000c800811371400243b76c4002408002e300c61c804e081b2f30003b88084080276d0d4410801808000b301cb4085a002f780024a08068e10077dc800608283a30001e0801408512e10000c880340262b0006e962b6c0024083bfd7000224801004aab40030084c50d0001ec80060804819001020800e0218240030b7730c0034c2535c0038080044f02593c800408021d70d9e0c809608030a900ece880b408006230066908066080266f009714802408010a300288c800206318800b409750c1000010801c080f193000438802a08003fb00fa44801202aa800122036ac4037c08a677100006c82b4d56b84003a0804ab1000498803c796a10003001b03000207a1f50000659800c006a08001d302ddb08044081219f0004a880240800a7b0a8e60803c01e9980018,
  0x814435000fb0840808000d30ccb0083600478c00024bc8f18007008002c5aeaf98806049a058000e0812479001d2c80163ef4f0004e1e663c00783349440014080042d038944802e080040977ac00804208002a506bfc4801a042428000a05f76c00027259500066021334004608199930002288006775d940054080943f000e948032041d40002e0805f2700cc24806cd1f43c002a2f7768003c1aff40001e08000d3080035b056875004a08042e300a930801c0838be10003d880129734ac000e0803491005cc8806a1d103c003e51011800ca386b74001a080022d013a6084a8080e61b0072f0807e0863239000084824005f22c0150547c5c000e080134f083cf8803c0809a57000e2080180290b0002e080486d00162c80080801e71003eb4800608019ed000d28801608023d5098db480b6052e2000d008013070043808014810c68000a,
  0x820c8f0000e480080870ff90000dc802808002a50071ac808c32029400c60805b0f001370823a0800821001f64805208013df022d58800e04bcd4004e098480000a33bc7c003c080724000c08000d348a02c8014080102101fa0c803c48ceb40028080085d0fb0dc8006080c83f0010e080360800059084a7480561b87f8002208005d179fecc8024080169308828480c20ff0680078080565f016868821a08a609300002482107482cc0302025fd0012a082d91700015c80c2080d34b000188801c02ec200054083eb3f0000a8801a080066500292c805a080139d07ee50805403ad78000a080136d02fb8c806e3252e800d008e19730000488012032c1c0002080bf8d001e10800c051e18000a080229f003ef4801edafd48003068d7c80026081dce100008c80120800b6f0428c8808e085aac0044080b1b300073c804c373a1c005a0801ce105fb988080028568009c,
  0x8000673b49c0803803c050009a219c6c00d20800407080044500dfc9033e0538fc01cc08039230338ac80380803cb504af74800c0805d47006f7480105539d400322cac58000a08202c30004d4801a0800cf1001fd08018080bd4f0010a0806429728800544331100020094b7e90000108004082f893000588801e215154000208000350c0d78805808003d10edc78801408020c300cd1080047395a8003c0802c570012f08002084d33f00027480240385cc00f008011831dafc4806c9a2a6402446cc95401fed769b800740810200090239c00004c0801807044d788008377798000608009ad00173c80100809d1500077483da08016d309ada8806401ee1000440800709114f288006076aec005402299c004208012730764b080fa080170f00591c803208008dd4144b880100801051452658802c02d1a0003ab2c76400601904f4003806f8d40094,
  0x801459058a34803208000a368f74080ac01b228004406d060008a049a14002a098198006408038d50004b0805c08001b71089f88084065890001c080478300d5a8802406c15000140ad28c70000088096080637f00028c80a208000c108002810133a9001c081cce70004e0807ab8874c023e043c500026163754004e08b4593000028804e5962ac005a0801c990039c8800a08021b30142ec80020801ec100ef608106080022d08002810097ed0038301334013208026ef09328083484ab9700090081df81000a908040080134f003b70809c04939800fc08002d701ed208002080059300509c801c080029360cda480120800d0f0057c0800605b404000e080089f007c18800608000ef015cc48046080002b08001c106e7010042080254b05be3c800c02241c0092087836500004080e814631002fc1978d8001e2a8b24000408000d3067b3c80060808ecf0007c8801e080033708003b30066cd009208018710fce188004,
  0x800ae519d5f0803c080031301572881d2080021d054e34800801ea0c005e028e48004408172030000a08016455f7c002408356f900063c80200bfc0c0030080d67b000a1c83b8086083b00003c82840620e4013c02630400f801e194001008001af0affd48036b65860000608002b30703a4802609c0973000008800c3c96b001c60800e591d433c80ea08119890014d0800808224810001408012c2adb400281dde94002008008bf00e36c801e025d500016080412100150c8030022ac4006208000f1047b008018080010102219080c60800025080004f187f7d007c0851689000054809e048cd00556cf7cd400020ec86000220800c95001e5480ba151b48000e083679d00005c803a08088fd0017888074bd8fb000162449ec000808001191e4174809a080ccd1000e40804e1034ac004a08006c50458b0803c04ed48004201cb74008208001190473108276,
  0xce9d001220805bf30061f4810008011451408d4804408069b5001c1c80c424feac05d00800bc3024d4480306c3dec003e080540d00fa60800a0686ac001a08046d3007d98801008041bf00382880ae1f5ccc002caf9f3c0006301a78002a046a3c0072081c6310001c0802208003b9011ab480b6035cf0002208a2f4018e022250002a0f7dec0072030718000c37f1e00072080069d0bb714805e22f2c0012e146a0400c01e8c4400dc23a02400262ac560001c0800f25004608803608013bb001584805c08000e5080023b01757d03d0234e34000cd56d7400741bdd14001003396c00542daa940006185af00056081ff0d0015a48076095ce8007a080050b013b8c81240a9b93300000c815e080025f01c88080100802e19020fa080140800029134ed880060a3a4400a0050f3400420f57a8002c,
  0x18767c00060808ac70025d0803c2b176800cc2a8cc0001c53ce98023c84db1000b808001e72647e0812201adbc010608070ff000c308156080026b01de748080080356500a06481360800035055b1880a409d809d000010807c08154430001f8800208003596a02d480340800b7b05bd1c803208017d50009f880ee082aaaf0000b480960800cf1001860800201c784001007b4740014236c1400a21a1c1000a2080060719988c800c080047f06ef6c803a081a903000540802608022f70fb19480c6acffb8007c0806037019ef0833004ed5002b20801003000f9c81b008002578d129c804a081241b000a5880180800a2101fcb881000800599005fb8801a08299270000dc803412d08c00261661600004081f8590000a8801a1649b4001c08644d10000cc800e08201ad00013080a207a72c0018058e7c001e0357e0001028fbc000d83d3fb0004a41480c0046,
  0x39a2f8002801a3e800920801b9100770c823e080e4230004c880200449f80558080775f0002988018836e880012092b45900001480406d30d4000e032288002a08010fd01ec94804e08000c5080015103fb49004c0356a0003227b9440030a309fc001006953400240805029005c4c800ed5bea8011208007db002cf4803e18b12800302e5f08005a71120c003a0a9a10000808015651fae6080223c5f3400ce3d3b80000418ed4800300802f4b000bb8806e080011508001df0105a501d808008e1021c24804416e0a4028c4717440350080013d011044801606c1e0016a0814cd10004dc802205479800c012cd98002069ddc8003408005cf09b5e08036086191f0000cc802a0d34a000080f48500088080003b080006d03e70100500615200054072368005a03d664002820fd6c00de0815d85001068800e,
  0x784f24006c08021730009f480f00815db100146c807c0801f911782cc802608887990000288012080f7b1000134806615b878001808007eb72510880301ae298006c669c2000400801877009ea08006080089b02e914801ebb7718000e0ab6f4000a0800a9300ece8800e60512c001808058ff000cc48066080084102687080880800e7d119040811c024848011e0313440018081851b0005ac801a08005bf00494880040801d530073208078080cc430015f080382ae18000ae6200ec0076119c5803c2364fc4012029224c012408286af0003cc8036080098fcce6408006080166d028ddc80a81e7f2c00320801a7b00ec008010138ea00014080017f040bb880b408dcc0100001080108771d0007e0800943024b9480780800239363e04806e08009fd002eb8804e08002410f14cc8016181320000e080108700f1fc805808016ed00e54480260800071024a1880760801253001bfc8032,
  0x1b034c00461534b000ba077d8400380803e0500ef3c80ea1fd578000c48f800001e080799100bdec807208161a50000e0802e5e44e40084080e84b000f9c8012080007f080079f0309a90054a00ef000ae080402b00075c84aa0800d69170a00808008006b907b700800cacd45800640800337137b20835a080033b027ccc80180658a4000e080076d58b820802a080006b02b55c801e0802cff00181080048386f8002c0822b830003d080ba18c0bc0072080061f0149488046c3c84c001a024db8001202df1c004c0820047000354806001abec00148dba5c007608016e101e4c8826a0be53c001499a96c05fe080317307e0308018080002b080065b0860a1000c33f3d800900800eef4bcd08801a68fd44001863c844001208009ad1104a0803c0801c810102b880460802a9d0006b4805a3a0de80030030f48000c18345000660a8b640038,
  0x81b3dd001bd0804e08400f700004c8010080062b00adc4800e080860f0013b8806008033a1007b6881fc08005d5305e20858408003c7007408801008001ebbf9b68800e08106eb001a5c800608004ff036650800a08001d30c5a6c800e5d55600010022ec0002608344110003648048080260f00e09c808a080045504c190804c173b6800140807ba9013d5080120801ec100b404801c70308c007a1429c000d0080749b003a20806c0800223025c088006837dbc001a033838005408002930f51a080be0b358c00c2080281f0255e080349acd88006603f3fc06681ed7fc0006080085d001c10802e0e9eec001e08049df0012a880362091fc0018080bb2700027c801e080035f09a860800c03b658000e0f31ac007803a6cc007208867070000f8808a0b6ef400be08000650800083029929000854302800280c76980024542a60003808b03db0000508022034ca40008,
  0x800097018d808002080abaf002e0c81b408016af000e7c801a6461e000460847fe70000548152120710000c101128003a08009f500806480780ff20400ba08125ad000fc080a42ef6d801ea421e24028803d6bc0002080033d2928b080121dbb7c00180801b4f00f93480b24608a8004e0800b2d00aadc800c4ca31c006002325c000c2908ec0068080bbdb00943c803c59843c004608003733c25c881340807e35011c5080d82af4600048720f10003408162a90000a881b60585fc005c0816a590003bc801e02cb880048080524b0094d8806c5044a000ca03a9d403600b804400500800097080020b241f0d403402c1b40026346a18005e03732c00802ed86c00900d71bc001c5ccf7c00020801ecb004c60805a08001a3080021d08a49d008a080092b002d68803a08004090c4b6c80fe032b58000408019510057608098,
  0x80018d27faa88064080013301fda0833608138950001ec814a92796001321e003c02be080103f04314080080803bff01045080304d3ed0003619507400760800b2900250880c808004cd052eb880228cba64002608209a50004a880280800935143bc880ce080068302b8948046021c60003e027b3c0004085220d00018c8026082dff70009d0809c080074b002a88800c87fdc000ea08008690103b480760805c7d0120008116270ed4003c056af400820800223090678803078b3b80048022128001e2847cc008a08004a300d84880985eb57803a608002770249e4818e08031d5049d808048080526d019ed08078024500002e080008924cf0c803040b9cc00323325a0000a155cdc00848c76840068222b24007e08113e30004d8812402c4300012080006b08001a3055d35002a0cfe8800ce08002e700d4a4801e0543e0002896dbf00048,
  0x800101080033701c355000c080080f1900f480100800b15049bfc80020800133180880801e08001e7013664800a08006df0e14b080861d4404001e38039800a8152428002e0519e400500856b150000ac802e023ac0009e080afb700074c801605338800381d10c8007201dc0c001869fbb40040083ca9900017480380806e77000584800c02a31400640800683053e44800e67bdb8005a68218c00043f5904000c083a3250001a481d012ea04002e9692b80012047b5c00b632cfa801fe08003d11957e4837e080062b0100d0809605d71c024c080a6ff00a13c800a080addb0019f880307eb238004e08075eb0167648036ad9790000c080004705a6d8804a081546d00133c8016080ff2b00034880120805045027ad4800e0521f8004631395c00241ce9b4002434cc5c000e08004931b5180805a24e984001e08004490058d08054,
  0x8019ab122f5880f608001c12213f480140801cb7001b14804060aa94003c0803cd103108c805a080074b3a5198801a080008b08000b5041a75001e0800aab75fd18800c0415000018080228500a5d080c613a6cc006a08075070014d080320801f67015b24800c08cb8b1000014803c2ffa9400160802a2f01d490806e0800bc302ffd48196079ae8017469a6e00384080064d008ef8805c08056d502e1e082e00800f43002a6080020800b51018fc4808e08031a904adc0805c58faf800180520d80018029e48005208007cd005304804a080398300b8d0800c0e8d78000c025f40000a0a2656100000c8042920b98006008004b12d6a38811408012b5022740810e08019ed01dc0480080800805bb87fc800408040bd010e9c8008066364000408002a107548c800e7075e800b4080c2bd0013f083580800709483fc083b4080078d006e58805c08077f9001ee080d8080312d02a5308018080c88d0037c0800608156bb000adc803c,
  0xcbd45000140800bf50936e880460801183046f8c803e065320008e0801e3d00125480501966dc027408015370908f48026478d30005e106734003c29dad4008008024170057ac83300803383000e4480ea02f18800be42fc5400260800db7081c4080940800eb702eae8801e0800251024744808608021f101d270805808133910001e0803e0db10c003c0803b3900717480160e1c00001e08029e300081c802408002c508007eb007a9500300803ed7002d2480200871393000064809a09025800380501b801a8084c71500004880f8b2ce5800a20806d9901330480360800ab5045c3880280801aad0156488066080191516d58c808a08001b709598880325b3aa4003443254c017c0cd94c000c0809e8700462483dc089df0f00003c8144081b9d70000e4809c083f2390001a4802627ce68000408000610b4390803010df1000680803b71015d408036664bec013c0848493000114808a,
  0x91f4480052080087100d49480a802be240230080ac8b0096448162080003b080007f047f81000a080195100b0648014080518f002d5c801c044c640020064fc4001c08000b344a78c8054080085301812c8024080026903537c82dc080c8e7001254823c1af50c001e099c980072063a64000c08149b70000dc808e0800d85002e20800c1e03d8002c2a7a300052080074b005e74806840858400300847b2d0000d480fa08001bb8f0cb880488e378800627abed4000a08004b1049f80800c0e9dd8000808003fb0a8698800c023840008823e0b000e008396670000b080b40800b5d00489880ae82276c00100800a7500159c8096082b31b0002a08026a9951c0100080138b00207c803608057a1021468808078af2800120823bd500070480161cecd8012c0806ceb002d00805c080032b06816881b6080cce9007fe480780802c41018efc80dc080018534f314803008031d5008e7480a2,
  0x99682f000020801008004cd0c1ec0809c080148d00af98804208087a90041dc8044080944b00dccc809c3b1ea4028807a7dc001e01fc78004e02955400fc01efec0058080047f00e664801e11b548006208015bb182dac801086acfc004e1e52c8002008019790030288130cf0b5803bc08097eb0004a080100800223083040803208006b9069fdc803c08012c100f514800c03566c003a0800cb90019c88030a22658005c080026509614080702668200014043ee8002e08bbfeb00005483b60804ed7004f7080280416a0001e244704005c081370f003d04804608002e701de2080840804df90005b8804408013df007210801e03979c004608010870412f8809e207f44005e08a4129000030804408001af00b518803408003ad01926080301c7a00002c080562f023038800608001c102c95c800408245c500006c80920809d2d002cb0803c0f5fc8002a08046f900122c8006,
  0x8215f500021c80544e70a4004e514da0002008876fb000020804c08008ad006978806c080156b0209708086080034707882c82880a45c404062f9fb800bc3b6890005e0801bd1000d748060083e36f00009c8108080100f00195c8002080348b003b00801c08003d71c1e0880120801445051b1c803c080058100d764800c0800139c7ad0c804204e2d0003827d2a0004608001b110e7a4801e9c697800380a3138002a08149a700140c808208003d12bd0d080420b121c0098080310900701c808e08027ef0053408122080559700d934816e654560005208b60c90000b4817c08012b3019dfc807208285ad000860804e828e9c00be080060705dd3880140800611645fe081e0080079f1732a08256080275f00bb4480b60802da101c078804c0806e450097b0801eab4a3400140801a89000a6c802e08000a70279f0803c121f980036080139d0339cc801e08001017aa09080387a5e2000fa08021b50021e48026,
  0x8004d50072d0801208006d9081cec81ea1fd898003c0800737003d2080420572dc001a082785900047880b8917c28009c0802681001ec082a20802a8905489c8174509c2c002a01bdc0004c08018b90095588024074ca00036080a4570099b480240361d4002408000652badcc803208000c7016580805208cc3400480805da90005ac80320800be90a5da8805a09028f50000448180cffb74000410d30400020809f23004958801075c67800660250d4003e0806f110005c0818459383800b4079cb0028a35df6401c00822ad700029480440a24ac00640800d870104ac80907a74a4020403bcdc007e0800d7902cdd8801e08000b30b538c8008175eec00068b3b50000c0800685224188801c0838aa7000360809c08001f33c4398800e08003ad0109c480ae0808909006fd08012081012f0021ac80c6d8d340001016836000085cd3b00076,
  0x811e4b0001608076a9af1c01dc0800acf02faf4819c05a7bc019208078590004208006080241900095480020e6c3000a20800b93001ebc802e08013af000c908018080011502cf40800c6db858005608003f107ee8c803c0d465c005a0804bcb0005f0807808014212c5f60801617058c00de1c25b80008080015d052d988016082fec001408178c3000814801e5b5b9800a82ac57800de293e9c0406096540003010000491b65a0802608028ed0ac4cc80720800a7501e1f0812605423c020a0800a210668508028080064740bf008018080004310000c108f79100e401dce800140800065080024102ae610010d5e3400054080172700a338802408000592286f08054a8223800f208005771413bc809a080307900105080500259300018084e3250002c081e00801af3089180800c1a45f8001c0801a89000ed0804208431ff00005480200805fbd0002e4801e0800f6708183080463898d4004a,
  0x6d94cc00180934dc00340582b401e008003b30397ec803e08002a54a7788806408000bf0251408092080046902ae0c8052022038000eb611ac00a651171000180804f49000720810849e8d001a4081564f001e48802a26e47c003e216dd8002a0810f7b0000f480723e27800054026a58012c0826677000080841a1505fc004e11e090000a2d4d94000e0801f85093380802202b134004a103bf8003a08000c50283d4807808062e900cc9c807a0274300012080092301bb5c80360818c9d001840805e08007bb03c7a481be031ac80030080071f00af88807608000c7045eac80080ccba4000617f9e000100800815b00400803c080038b080038f0174a900127161fc00420800f0d046fe0808a0a4694007e0801d7b148dd0800c080015d080035f0296590068085409d0000888112085d82f000144800c08000ef0fb4b4800808d7dcb00007c807042b274000e,
  0x8065b90020988372150e8c004801b8d40028080326b01a304803808017f3001474802a082436b0004608004083597d000048804e2ba6ac00240a0554001a089b0390000808028080089bb036d080b00bd0b000ea2d4e14024c080179b02b25c80a80d6204000401a2a400720800ad903ffd880241598a0004e082377300024c80201f079c003a0802af10005d0802a080052700876c80f62c4570002c08016130f3448845c08028df070e4081363a6074002a0801e13000a8080200802f4d02d440803608707f30000ec80100459b40036082761700091880321b210400423582a00018081e30d000130800408001df010128801408001e7657400802801acd0001201ea8c00260801c8103e5408046229224002a0800107080016f045421001e0801307000dd4818e080103900173882a006cdb802ec08085eb0008d0803c08001c90a5408802008771d9000028805e080039723d75c8050,
  0x8163f100013c8040083b2ed00006c8002094d18008e0821c2b0013448024045fcc009008009ef0533dc801203a5c0005c9eaf58006a0c9354000c08003372bce9c80a20800a970080b880020801fff026af480360800493033218801e65b6cc00c00c02240064081a6ab001a7c81e0086ed4017005d2fc04967d206800500803e770181a880100a5048003201a00c00f6080030505a128805e1ca694000208001f70800251011f090054274c60003a10000c736bcdc801423014401420727800056c6d6e400040673ec0038084b0a1000104803a0800097034d58802a0801ad500344480960800011080007140b709000ec1c954001208030c7004078800c0828da1000d108042080d0e70081c48082080d661000e88805c0803611003b9080580800fa3005be0820c0800a3936057880880805e8b006978800808016452b341880160802593015dec803e080059fb021c080dc08f17800b0,
  0x8336b0001c0853b13000168803008012af0eec98805c082714f000c80804e4169fc00067565f8002e08013df0b9244804a0803d370007888024cad6e0001819ced0006c031e8800780e5208004c080665b001d70803e080015d0bdfc4805a7b2320000c058ee800be080007f08001a5167f0501382bc47c00e008afec001e080044f019160807c0800f95087e288080080098f62d8d8828c080078b2f90d08260023d7000940817b85002868801808002230800397021df900201ca1f800060801e4f009b8c8072337fb8003a0fb6ac0050080283101da44800a01f7a00030503700001408001015d3fb880ae8dc5b4002e252420003001d940000e09d064006608023c5004dd880b86f2c88011015fba8006403228000e64f219401ce078f58010204f5c403b8080017b00e58c80127c128000020801247000c648048,
  0xda1bc0024028f24000a0809c350001b08024080016701d838808007f02802f808121d500289880f6080281f0b256c804a2856f80184087be6f0000f080a201a67c004808020b100282c809e08017b3004ee0802e05db3400061101a8000608df3bb00003c808623c4200012919f54009c080010f0210bc800c080436902182c804001fe5400b098f8b4007808036e3002a9480181ff9cc0036080040902f24080ae0805107000ac482c20801c9901a460818808008c300433080ee0807e6100152480e00800a39003b84815607a49800c444fe80000c048c7800020a1a14001e0270b80046cb022c015c08033d30168cc8048080238f001674806201b1100024080016700be18809a08003b30701dc801ad90fa00052cd47cc00320803e1d001c48804608009710f675c8156633d20010e080110b250d1c853408218e300015c801a080028303a2c8800c,
  0x54d9dc0018080b0cf00587c800c08023f300c124805a0d4458001e040f3c0058174c0c001e5350b00002080353b02dc7c80040800551b5d15480320834577000340800c7f014800640800ab5001c20837247792401341275dc01cc080159710ec6c80ae03396000265332f4004c01d1fc00380808f5300286c80240800685049bec8016c4207800140802eb7001930803008010732050308018081c41d0000e080460800b5101cdac806808032cb02aca4801827facc001008007f700fe1c802a1c4ee000026b244400529b3118004e01f71c027e08009f5c9cb60816c08010e7036a68800e081d30b000274802e03d530009e08044c901bcd48370085605d00006c81ac08039ef00058c80589e7804003c0f627c001a2cb840009a080037101088480060822981000180801409cda800541a89300016080076d597aa4804408012c10047ec8018,
  0x770cc000a0807159001d2880c6b4477c0048080144500735c802408000f10755dc8014284a1c001803e5b4002a09e8b8700000880ba169d74002217da5000868ba0cc002a08001f703d310803608010a304e47c81e46cf4140318084481500003c800e185bd000180a85e0000c05426800a0102d6800c0657948001e0412d40092080023300f0888006175d440024036c7c002a080085177f780800608413b30001e4807801b704002a0aefb0004e08048190004948072080013903ded080600813ef1001e70807c0801b3b012b28826aa2de24001808000fb0206c4801a0800cf703fac0803a0ba6fc00660801459302280802c0801087013ec8805808008e9120858803801f828049c09ced0000c0812c25000168806e3323cc0130080769f001ecc80420612d8007a080116900836c80303dfaa400a2bcb2a00006,
  0x968700002044024008a07979800040800be900b970805462bc3800242e9ce0001e020ff400120800c5b0c48008014042e18003408047510032d0810a319a8400cc02dfc40076a62ca802600886ea3000028801c987ae0006608052a50188948012382cb00024298698002c08132cb0009d080520872fdf0001a480300800841749a0c802a9cad880032080011b04789c80360329480028080696b000a98800e2ff2940006029290000a18f0cc0032378128005808387c7000198803c0d16d0032c0818380030232ce800c00806857001dc8813c08000110800043229021046808ba893000030802a080047f161a0c804e08014990e6a60802c08002570e91e8808a18eb24002a080037313832080060ca977f00000480280800047080015b3463ed0056a0508800367bccf4000c08001a5329d1c805a20bca0000a15651c0020,
  0x800373ce618480200802969005a2c8046080667d002748804e2c973c0066080003d1fb9c0801e080793f002c1c80d41e131c003609c9f1f00001080780810505000d00810608019970de2c4800e080025102c1988022bfbd04000c0807bb3006b1c80662e137000800810283000910814a083851b000064804008000fb080014b021f5503ec08002e30164e480b8396d8c00f2080ea89000b5080241752c8009a080092f00cf0c8026021d7800ee24039c0012080060702c418801408417790000808034080014b693d68808c0800089021700803a084522f00008480060801871000d80804208c2f2700003c802a080048b23fce8801a0c00a1d00000480340b7714006e080061f01fbd081a80800053344160812208009ad05c5cc808229bae8001803553801b8158108009a091d0400622512000492080246b00134c801c0217740068027bbc0042adf5900048080013d02cec0801c0802e2d038898800c,
  0x8007d30084088046db8bd400440803daf00124480de05435800668bccf400d0080006d08004250c3bf5002a08012470773b8802008007cf32592880f608003b9a263f484bc08012b906192482fa08ac83d0000d0809c079bf80034082f5e10002708026b26de4000a0800e5d0011d0804e0803db5011f7c8048080e14f006c0c804e0803d79000558805c08016f9125cf08070af8030007408205c3000e0880704a1618001ea1e26c0036080438b0265e08018a1ca9000206f03b000160800d21016ca4803c01de2c00d208036bb0035b8802003eea8001c054a5000320801619027ab48102080103f007be8800a0802803000bf4802c07281400241ba06c001608000490800209139ab900fc0800509674c70818237661c003625da40009018ad6002e608005cf536b8c838c0805ed9001a24804c020eec0024082bf670004ec801208009590b1a98803e404e6c001e08001a5052d008046,
  0x8361450003bc80a20804285000c8080400363000068796370036a1be04c0192097bb77000018809e081fedf00011c8012080ecbf0007a880964f874c001e183fd0004002cfd000b00800f590c50308168082503700064080940969f57000018801a08002dd0800301009af5006c0802861010c048010080201104c3a4800cb74a94008c083807b0001f4801e09b500003008063170084e0805e080242901fd3480b41405a4000c0803899000edc8162080107b013f20801a06ef0c0004105c3c002a0e52900008082a68b000100805a0800e8f06c2bc809614b76000d8085c6c900029086e8080299b01362080d4082fb7300012880040847df7000210807852950000142bb2c8003401a8b0000e03623c0006d9dca8000a0800c1107919480a8c34f5c00500805a8502690c8010084de190003e48006080353b005c5880aa080015d0933dc805208e6435000060802a1ba104001a,
  0x110d54003208026cb002408800c06ad200046080194914f22c800e08007791bd65880180864b9b0000e88012080020b04cacc80520800565426cc0815201b79c00be01d2e000680800151323450801c0c55c800560800805009c74804808e579b000014801208011f5010d68807e05824400b2080285d04e858807e0803fd30114e480180800be100f96c807e4f97d0000e03da84004e080042d080045500d6d90016085b8230000848102080028300df9880480800185505a5880b40f21f000300801d6300375080b60747c400a632f6e8005608cb4c00d201be38043e0acc9c0004a8120c0026080067f12c608806a0800d3f0021e4804803d644005a08000b54e7c80827008021e9015f608014080763f003cb880289439f8002c4d7a900070080ee810031b08084040518003e080059f0191b48006080121d0942a08012081270d00117480040889e3900006c802411afb40014,
  0x801cf3001d74806c0800257015b3c8052080007f093a808108053310003030dcb0000808049ab003700803a05280c0084080636700182480c02e8444075e0a8488002acec1c4001eb0c818001e08b05a5000014800a1a1eb8002c080e417000d90800405dc48003605097c001a84a768007207df0c003c08051f50002fc82280800d6900189480240810be5001b1c801208046f9001af0801008001a50800239017af10012080045d0091ec80420592380066080037702ac9c8002080098f4d08e8803a0800595483e4c80180b16e4006e785ff8000a0802e01001bb4801e0826e810002b880242e87e000302b11c0006808010f3161f50801c05f4d8004e2826b400a208000e976216880a80809b9f00fd0883540800611aa352083ce0b77bc900000480e211a300002607234c00f4080931900f09c8024080023902055c802012ad5400280803c0d02cde4800c,
  0xbc54bc0058080028113ee64802a08005a761aaa88014290ea0000c04725800241a8c00001622806c000c080083f2b0d4c801e04728000200400c000400801c451734c0800e14d67c0066990f2800c608002f901d194800a7f8be8002a8fe2b4007e0800dab0430088044081056b0003e080be08004cd01392c8014080a9b100031c802a08001c9034af8802a3d83a400580c948c015e081ccc70007a8848c0800859843a70810e0524d4007c0ac2e400020bc4f8002a08009d900901c80061e540800100800b4726b36880540800377085a10803c080011b046c6880cc080d2c7000e40800c5752f800300804dfb0091f8804e2734a400ea0800f59001f0880060800d4f002724804e080016f02f6d08090443b5000740800a851249e8801e07147c00460800043070020800c035ef8008a02d6b4000e24ca180024151f90002a,
  0x8013d90b2b00800652fc2c001e0800c07004788804208015650d92248020d0dac400123868f0009a521d84001e136fe0002603503c003408000df3bf43c80363e76c0005c09c8d800401a63b8017c080033d00da50835a01e94403d660ae90009e01e01c000614b118000a06d8cc0014212b4c0046166e60007206b13c00b0080e1ad00016c8064080676f0010ec803c029574001431e3740004027b3400123e35c800080800b15ae185880421cc1d400300800a310768d4800a080281f01674080200800067027c80805e0809deb0008c48072080137b159ae08012080039701046481ac0c14b406b20ec100002a08000ef01527c80bc0801181031e7c802a060e20000408000490387a8801a0846dab0000f4801c080026b0dbedc803e6b1b30006c12e308005a080a0ab00b9fc803c0800a6305fe848030,
  0x3305a000240955561000018805c61e860001e0812dd30003ac804808006ad003c4c811a0800c5b15b0e081aa2ab714003c08374030006f4801219acb0003408000df11d34880264709bc00040800cb5004be4800c3a9adc003802a7c4002805922c001e0800683007620801808002f5007d10802c08022e10009e88010080059367bdc881ca1d49ac00a808061c700404c80fcbc4e2402f406337c000a057f60001408007e1009b9880545fdfd000460800cc709f084804808000470fed9c80800333640046212f88001e03eab400427dab5800607c3b1800748ba740009a083448300015c8078085f30300006c8006080359b023eb0800c0f6768005a1cf4c4002a085165500003080240816a9f000348804a08006a10040548028087ae5d0000848036a208e800363422c400480801a03000f6c800658a07000a2080a3790032348006,
  0x81c52900191080480800097135c4080126a3e440010568404008c03df4c003a0869e71000090802413f0f8002ac9b01c0050080013307b55c803a479f400038141d7000ae0809e51009c5c8052025e90005011099000b802a540003c173aa805540802225012b20800408009f7004638801408021c1003eb081f008716e9000090801a0803a03002654827608008e901249080420851f7100035c800aa4cdd8001e0801369014ab4800c25971c005008611bf000034801e080035907bc58801e48ca6c000c08066f5000bec802808000b308000e909f06d0086dbe468000408015d703ec7080140800e270034d8809402dd20003c08007096d030880181599480030080708d002688801218e19c003e51c32800ac15cae00170080a83b0003408070056a600602848264000a08078fb000498806c08055fd000c308012057c0c002a17cd48000c,
  0x57fd4003c157e0400821677c000300800f6b2288a0801205f2740038080d7b1000e84800a0800871006cd8817604fc6c02d00801525177a2480540ea9f4004c01c1ac00060832d4f000120803201d594005808bddc7000054806e0802d1d00dcd08276081427f0013f4819806daec00580c68ac003829dbfc0046d3363800420812af90004ec802a08000891e0f30802008079910001f0801c087c78007801d4a8003208219e300020c800aae1830001e10fddc000c53249400540800a391bee7480b00819ab100030480b208044a1000390807408048cd0003c880046b7b40000c089e05f000018805a1a2e240032ce0e1000120806ff500682c80827f03f802540801e170962c084f008087cb001560800c308598007801e558000603249c004e0800fa307d8b08056080044f00551c801208ad7f100002081b408484010000488014,
  0x80368b00b790800e080a07900947c807e03cec8000c04876000460801835001554802c0809e170002748082533058001a080336b00292c803aa9a73000320b012c00220805b1f000c4880bc080025102bd90816608020690018548084311ba4005c08d31401780e51c400de08006850264a8803608000a308005d502600500387546e40066040bd0002465cc1800040804e8b000c0081fa08902c000c081e5b70001f48028080121d014334806208000e908002591254a1004808ad90006487c7380018080c4c90015a88044c7d0500006080039700412c802202718000140800c9d003158802a20404401e603f77802c80800bfb3bcd48803c1ecc30035a08002577e3c54802619199000a60832d5500009c8150080002b18b334801e01b4680044080006b080033d079e81000602ebc40042080036d08dc7080701d9670001a3e54fc002a0e0a380066,
  0x8065a100062482543830b401bc026f24007c08008cb020e74801a054160007c0801337005b388030080028d3ab67880208685b8000a0348240014080349d06c0f48150104ffc02ee54e270011801a52000060800c31002bbc8012080625f0044108002082a5b30002d48010072d44006e08025ab00073080283c10e0005408017412193d8807804261800060c47ac000e0978e0000a0800c9d002ebc80120800b99027a68800c08065570003f0801804bc600078080f50b0064b0800c045678001e0801475051fcc800e6df90001c202acac03005ce82c0016528030003014dd50005a02cc64004e06bee0001e1e2f1c00080804bbb00032c803408002e312f174801e13ecf000020969a0f00001c801c08021c10487ec805a080564b0003c0805c08006fb30e7b8812c6f9e50012008005271d371080d60d0c4401da,
  0x13df1c009e140ef0002a08046c90033f480360801c33013f90800608110e100035c80780821a67000104809a08054df0334808008c3cb3000e43da8d80016080d3970023048002b40b3800124e7cfc003a080055d0131a0800c0f7f980012080001708001af0b3f4d00663916f80048080017f08003f100b7790012a1c61c007a0c5870006a237c2400623479a804b40800f4f1150508282386cac001205af18006ed85c44001c0811d4d0004ec802002707c00489882f40006080013714d368800405aed0001a1e8bc4004808012af04daa4805808002e752fb0c800c0a3acbf00000c813202b320002a0802c2f0017ac802a4f4c580056080051708e414805a12e578009c08129e50007a0809c0805713005ac8801e096884002a01dff80012084e91d000064803608382af0001a880a675fc9c004a081c8a70000b8803016f9e8002e,
  0x8059ed000df880620f1354003c1255640006080025700d490802e182d5400380337fc0030c04ed400c008027e301b5e480160805d7900505880600710b8008402c3d0003e06268c00780800aab2e93e4800a0ee650003208018d7000c5c813808139870000f4801e080f3d10002e08006089dd8f0000dc80a208038c501def0802420d508001e082fbd50005ec8018572e54000c5a4f6c00240800f5b088784807809b56401a20801ad5000fa8805608186cb00280c81b40828cc3000834801404e9bc00166773a00092080e2bb000a0c800c083345b000064805412a3e4004610209000600a6b3001048225080034224b80012204ca1400460800751009cf08230080010108001cd014bf102f45608b800647a2b60004208001cd0800251036bc5005a06bb08001a0a8764000a08014b1236d6080aa23729c000a080014b0275888186,
  0x80c541000144807408000c504a11480a8083bdd90001dc80720802f57005d08800caaf1d0004c03040800da09c434009a056b5002d0080018d06b91082f00800c8300349080609168b00066080028304907c800c0800fef0a2cf4801806ee34000ca846340030080132d01691c8016080a715002e68805a4442c4011c76854401d2343848003c0800c610013b0808c08009800180800eb9001d088010080002b080003b4756f900480808ef7000dc8804419b8b000220554dc004208040f9002418802c08019ab01a830802408d2437000028800408003b91e2d608018080366b0136b0807258ccec01520809715004948801e0d6eac00040815f2b0005ac80140c46cc008a08f008006c09763000a05a4bf000aa09068c00c014045c004c08000a301d7248066080059900ead8805a081819900173480440721ac02fe08005db0179a081c808000290c2d3081bc,
  0x81b2c500129880220571bc0044080016f1ac6fc80b20814c630016f880480809a910004f88020b6b7980040080013d10381880200801025001108800a0800511002f94800208225b900010080486db6b000060767b400480800d130016b4800675042800360f35e4000c0800a8b05a87480060817a010000c880d6080de0b00230480e6080461300f2c0816c5ce6c8063808040910079188028157548000e1ab18c000a0ae0180026927a940012080ed110002088052028524002a08006bb00aa7080c2080658d000274800408039a7002bbc8012080035501c7a080200b38a0004608277690004448038080012502d65c802e5178d800300800425080074f0043c9005a08043eb000bac807e48b83800240805a010027f08056080023301cbc4802a080796900481080702cd9f0003608041f300150c80b60649d80004087d4850001508038080077900dac08030052460002808003a10086d08006,
  0x80060d002a90800808503bd0000a08094b14db80032080519700397480220802ed30404d0800208489490001dc80420800af300d5e8802a850a8c00241aa7c4002814adbc00188eab7400060800c910029a0800cb0515800d40800dd50e21e080100802cef00b580805c1875b8003a02e25400244d1a2c057c0800bf50126fc82909b9174002808018c1003a74804aa358b000900800755023650801c08009ef0177788008080862f006b18803c093cac3000010809ca93b680042080179b0d9f6c802a080070904d0e0804808b37000040800b5d00b35880361b615c0006080681700f5d0808408057a9014c58802a2f5eb4001a080244301e680800cda2e3800ae0800233080048b00a39d00720338c800160371040098080003b08004eb06037d00240800f7f022d24807001e6cc0138b391e405c408003b30322d480b403ed0c005409099c005a864f780008,
  0x8ec4c028e0a7f78d000008801c08dc300006082204500035480020802a6506e5a0800a0835ea90001a4800c05b65c000c08009fd3910ec80120803cc7000b288006080059f1a1d74803e080357702b7f0802a08022a300eddc802e02b14000c00801a1709024080d408008590141c884f6a770fc001405569c005831c20c003008001f30129b480b0080bbf7000f7c80183e22dc002e080067900b7d8804e08003fb0051b48038080363500a8c4801008d9f5b00006c80ce080ef450001408082083819500047480fe08000c72af6408148b1903000200809a1b00077080460803e8100063c80960800dbd1ca47880bc08004b1069740802e01a5740014379a8c000c042dc4001208000590e2300814208761b70001a4822e0800d0105976081b20800aa9003524849020d6cc002a08001a30fb59880140248e000120811f590002bc801e080017f03bec0809a080220900086480122eb3d800260800e8f00b7ac8016,
  0x1a4fc000e07a950000608024bb00bbfc804602bba800c83cbed8022808084950020a88072083953900004c805e080690b006078806803ddf800a60800925002f6481bc08003710ba26480120804bf700d7a0803603b30401e808002c505830c806408007450049748020266384002e191b80002c0d1a98006a08022b700297c802a080014b01aa00810a27d504004073e2c4002608662210000a08022069f0c006215780801140808a0b000430808e4b2e2c000208019490072d0808e0805cd700237c82300800295005944838a0803e870215c0801c037548005a08373330004bc801ada2ae00010080020b01770080660801669001e6c81f402c6bc004c08051f5002c34802408a054001208001af0800251051bb9004e08000b55bfd4c800c08015f704236c8032086e1010000b080881b0660003c080063d3f36d8801e080326b00f84c8002080315d005cf8805408000df039dc0807e,
  0xbd858001849f99800309033a80074080038b385de0800a08333ad00027c806004c14c002615b2c0004208a5b6500007480541c6a3c0142080cb8700105080b0084dd5900005080ea218974002e080000b080004f4b0001401e0801e4f016e54801208023091185608018162270004e0803ec900c3b48234081c445000c84803208026d5013fb8809c0d27d0001c062988002408052e50003f0800e0800c312b3a74809a08000a7040500801e09f8c401f265586002e802907000c60801e4d01968c80380800dc70076e4801e081eebd000e68804608457690000cc804a0254a8004c3914a000543c0b88005611aac4005401ed64000c0333bc00100800f0700506480200b0d140048090f8c00060800fa30a2170802a080299b06505c801e1aa580008880faf000660800713617ed4801203eb8001d0691120000c22a4b8005e,
  0x38c4c00720800c250259c880141130c00042157e74001e08016ed085d008040230e80000808060730041508030472690001608000bf0956dc8078072f24001e080008b02d708811c227d80006c08001f782472880d0080cf9d000348859438976000020c7de400180800d552ad7148010080040700bff48048249dec009c08013670a49f4803e08014711d3878802a086550f00004c8042b8b310014217334c0036083ba850004808008041f3000480800a21002ae0801008000b32790c0807a8a5bf400be0407d00042084593d00009c801a08019a9001f4880126a5c8c002805988c006e08891800480804c570005188042020c24000c080a70f00a174800a08d34800149ec3e000f608003c7006e2c8024080010110bfd4805e16ffb000384df98002941ad39803e8d07b98007e0800a810e5524803e5f2070001c,
  0x802875000b2c805e080031345cf00802c781c5800100206b80006086346700021c80081f84e4000a08137c30001f880ec0db5800006080056500501480220820429001530807808011450a1dc0802408033fd0017e880484211880066080470f00cdec83200809aff00136c872a0800449193038801408826c300002080ae02c01400702393dc00181d34fc0002080229100a370803442c1f80002318fd4003008001af01b3bc80120800a751c2c8080041bc288003844f40800280807b01000258804808002ab00fb58801a0cc3559000004804008003d11358c4801208007e13cc030801e0c7f74001e08132f1001d88814c01fdc000ba1474fc04f693f2a001dc08059d1024d7880720800f5b0026ec800608913f100008880100a91280014080c911000410804e1fbfa4005ad505e00006080ece9000c7480100936fc001806303c0186029b680036,
  0x822ffd0008dc805a0d91280050077558003408018431ca340800e1a2a9c031e08000b3028678803c08017f5003c7080b208038dd03069c801401ab940072080052f00ec80803608020ef00335c8442091890000e0bfd7990000048024113c740040942864002403eacc004a081351d0000d080167ad174002408003590058d48054080014b62e44c8006080392f0153d88032083ff8b0000648028111c3c003c080018d06f1bc80a805c4fc005008002a5010e5c8078a9c97c00160b7cf0011008018f500bab08082080eea300024c817a120f48014c08005b31f97c0806627d2f40028243aa4001e0388f800c201dcb405147b3eac000201cb3800163df1dc001a0f35a800061ca59c00940817fcb001a4c802616d848007208000c706c0648010082f8c00300805efd007be4801e0452e8001401d210002a,
  0x8001a30176108066080f78100027c8048080c45700195c8008095cd9700001c801e5a099800c0051a58002818244800180312a80014080095500fd00801edbf06400660800b8d04a3a88016080535d0008c4801a080c15b002218802a08003c744848c80a208019a300e20080340805689002e9880a432f350013008133c7001410803e1b44240006069de8003002ad88001608001990800493028bcd003e0738a0007e02723c0064196614000c18f72c00863b51f804502681c8023a07d5e4005a08005a70934f08046a1c484002a062250000c080022d23d6188032080114501bb6c804e080078b00534880b806d42801c808003551671788014080032900ebf080180802cff048520801c12ded80008a9ee0800220801051391b848026080795d018e188064080003508003ad04734100b40800833001d5880140801fa5033d90805203f09c00443a2c6400c4,
  0x81034f000948801e71a75c0008080017b080065301750d001808005fb011d1c8046083a57700021080180824fe3000060802a9b337c003608484f700012080f80b0410000a1473cc004408016e50c272c80d00801e2b0ac76480de080004f0ac5a8804e04959c030c0800d4f00839481dc080033700541c800408001150296ac802c2e4a7c004e08013bb003250801c080016100c97882340802737038b508002080029516796c80060814905000aa080fa01e384002c084ec59000034801208002231135d080e808000d36bda20804e3b50d40050080b5df000674801208003e5003e8080480803ab701b31080120408bc001e6a6f3000540739280054d54540004602eb0c000c0808e63001734802622e41000060873dbd00002c80100800a610d00d4803c44a624005c0801a7d001eec8100080cb290040d4814437f8b4004464f7bc01cc14a7bc00a45fbe7400f60806fd30045888424,
  0x8003738f7bf4805412a9d4001808d17d900002482529c4a100098272480000a47621400b008d05230000148022084024d000378807893ac680014080059525e350803c347af800d8080083317856880400406f8001857340800200802f8101b8c8803a070614018c08045a3000c9c80380800ad9003a34808464984c006611b4c8004608001613d800c807830f4d4009004170c002008004eb9eb9fc805a0809fc7002a58805408000e91c1d70802e08000e310cf5c825a080062b5fd38080421e44ec001e0800abd00374080b80802d4d0026108080080de97002cb0807802de6004ae08001b701070480680310640006080b1310014a8806a08009a3023ea4806808039ef02f7148036165188000acf4b84001e08e0a9b000018805607e7c4006408001df02a5ac806e080037704c9a8800608008bf003cd48090081fb6d0003f480405c6d24001e08066e30082b0803c,
  0x800ddb00166c804608001af0468c0806e080229d000b54801c0805c51002a8480780800577164634800c080452b0044ac808608006112e06b8803608039e500e3ec800408001df3b64fc803c35d54c0048b864ac00360800a61037bf080323a69c400240476cc002e289c68012e08041210003948736080041b0290a0806608004a3399234801408001eb08005b300eaed0012082afbf0000e8802808467270000a88002080004f1224ec805e40c4b8002c785b60004cd2df080024080001f080017f137b81000e021e9c00040800acf045e7c80540fc9fc00961c8ca8002019c928006001ba580028083d0bb00034880a808003011014a880fe0802e390009048012081228d0002a8806c08051d30202708016332dcc0062080015d419f00836c081cafb0001a880280829db90002288060515388003610c20c003808044ad0051f48028d1838c01200800a1f3dbffc80140809b45000cec801e080134f030308808e,
  0x800b650078f08032080044f03091c805e080036d012e10802c08032d100b58880101b559800143f99b000040ccaf8001e08001c1a3119c80029b57a800640800bfb0021c0804a033b2c0006083da8f0000a0803086fbc000100802bf9000c6080ba09066c900003c837402314c005443543c0090097190d00002c80100800bb70405cc839e04da200012081cfd30002d4807008011d7002b14808624c0b000280805381000e40800c08002ef0c92e88018080027715d8d88024691ef0000c085a553000048801e08000fb034d34800c067c740012080d16b006c6080b0080bbdb0047c0807e080b65900190c801203ad20001609ee68f00000c803009b664001e080546d00040880420803fbf023fc48042146250004a0612dc002e080adf30004e0827208007f79d64bc803a08103390004f88050a0433801180800815003a68803808004494f7b78801c0816165000e7080440800337009448801e,
  0x800cb92be5f8803c080c34f000c8080460802ba5003da48026064238004005db58003008059f3005988802c03a8b000a0080004f18e1308206080210d05193480f60210b80048081360700039880120807f190008b4800a5ec41000240811d1100082880720801c330007ec80d40800cbb03839c8198d6c99c04f8080062f01214c800c0800e1d024db4801066d134007408fe50700002c801c0936a1b00002480260801541000c088028069f7800120812f710001bc805008012b5035bdc8004023d540012d69728000c080cd9f000180803e18193c01004b5f6400187f845c00423f4e9000a8054900005c08248f5000118806408001df71e080800c0801f67007c0880124ccaac0050080411500e98480660804b0b01337882ee0800dd300aad480063614f0076c0800b2d003fa8801e08578d5000114800c080c365003624800e031e3800120b993c00342932440006,
  0x81098b00034c8006080285d00d2e88096023054000608007bb07a6c0807c08003a904ced8806c080004308002bd0e44b1002a086f28d0000fc80b40b14d401b67fd4a800628ccc240522157c40002e080269f0147e4800e080622700d1488022615654003e020008000c87b11000640802fdd0146588044105220000401a4d8002c05c3c00016107d54000e0804e5300153880420806ffd0019648012080003b2a2d1080c008dc081000050801207d75c0004022224004208000b5015d20802a0806bdb0025bc80200800c41022f948028112ecc006e1a34a0005201b444001aadd8d8001633225c006e08003d70044808334067a28006c282e4004940800f255269188024058a5000340800fe900f168800c04bbd0000c080011b5fdac8803c019d400032cae2cc00460e49f0004a080008908000a3037ef500a00800595003b348002,
  0x80021d065908803c08009eb062f50803c0800c9112438880460d55dc00a20800af3002088810208005cb026c4c80083d723c0016b7e4a8004e0bbf4400c2757e68001e080457d004424800608006f7123d608018031d500042019fb4010814ed3c013c0e202c003e08286af000068809c0800101d89290802e813a14007408009892f7b3c80e498be2c028e4db348018408000c7018d808018080016f072b70803c265d58001e08375890004a480301d8be4001201d538003c0800db705082080c6084807f00006c81680800e9b007b54812208003cb640400801604b83400a208000350ebad08026080c575000e74807807cf24002a080357d003d00802a095b7c000a734ec800120834efd00062480de0ae798003c080ef270002408006080024b02682c802c0800329301c64807e2ae0e0007c0800f071bbc8880d808003d76a63c8807208009850f4f148068,
  0x18cdb00008090ecc500004080100317a00096081cbdf00018c8050080b82700025c803608557570000b8809a08005c9018f84805a0822069001200804408062e90142a8801e2690e4000a33af68006608003df0155ac80021c8b980018089ed2f00003880101d2ae8001808008db079398801e0800097a9cefc809608ad051000030805a08b06e700008482d202d11801a8080028d5be49881348c79a0010008138430004e08002082f87900017c800a080295d069e88807a4a0a64002a0821ca100010081fe080101f0341ec808a081bab1000b30801202aea4008a04ab18004008008e1005d78810a0c927bb00000480780859c530000348016c424f8006c08016f9008af0801e1c512c0048080004322725c801202a840002acc539400ae0800b0302d9f0801408002d757506881660448d4012c0d8714002406c8640024039024029a080e789002580822808002c525a8b08014,
  0x8000bf93d74080ceb3e0b4004c0802cb3001eb484500800c5b0276fc809c01e654000c0800a9305ce14806208002dd130d08802a025ba40006084601f000098805a68a88c0004069354001e080bd1d00108080022195540024080325d01d27c8072080fc6500529080122d3814002e08001990338d08002be549c00122a4d0800b40805f990119c0802a0b480c0046080035f0090608026277b340064080025fa83d2c80aa09f90800181a5508005a08030fb00220c8064090d74001a0c0488001e08000953635fc807e0d5620001e2e172c00423e1520003a243774003e08c8f710000508058081ff99000a80803e68fc54003cccc0a4002a01991800be080067f00f15c81e608000470521d0854201b31c00f60ee480006403a278001434ce700018080055703686080460c49bc001208000979c6a508030,
  0xbf17c9000004819e0b4bc0002a0804465003afc802208006c5118608802408007eb006ea0802c080809500a59880300a803d300000880dc08006a38f3cd0834833b8e00038c09430004609538a700000c804a487f90000c080253d00d0288018080cfcd0002d88096278bcc002471251c005e0803f0d03c9488398056d0800061514bc007c0b6fdc002a052710004a080258d002fa48010080005308000bf997cbd004e080b9dd00540080024fc4b400a8656cd40018080026b03cd4c810c04bfb4003c35783403b0080137b0e4b0c803a0449b8008008003fb2cc108803405e53000780bafc0004e080015b62424c800208005cb047420802a080cdd300648480760819c1b000a2080745d9ab8002a0800fd30ed814801e0802dc5028618801c08017bf001290801e25b86400ce380f98001e087f75f0000a480120800257054f288042049424004c0801b6b006b64828e,
  0x25e14002e08002f5006828803c151920003837d0f0000a35d45c001a0d98c8000c09ac70001008eb967000030801a086519d00004c807802dcc40022024648004808008dd8c6b08802604ea24005e2034900078080002f04ed80801a045514002a5535e8006c080389902ef6081cc3cb3e8014608000712009ec81da7b5038004808000c508004a9045629001c08003555fda80800c08003cb3d18c88048080916700c438802008053db0013a880060420a40064523a64008a0417f0008608012970502cc806a080036d075330827808001df010ae0803cb09b18000a08227f50001a480140221b40004a08d5c009208002658e490080ac080438b02e3c8831e0800cb90164f481380800bdd002f64816e10cfe0000c104f2800120801a3f00246c8002080039708caa08018611710001e283f04001c08101bd0021248012088fa65000078800e,
  0x1025ac04ce080947b0004b0803208002ab008c3c80700801a05001794803835642c005a0800161973e28801e1675040060082d65b0002248012080039708006530074c9002a04c0dc00180cb026900000480822cd18000240803517000f1880f00801cf30875b8801226cbbc001a080135d09820080180b0d500052080115f00bc9480685a08bc022c08001af2d3a8c81161f3f4800a6aa64cc00860802f6f005680804e080564d00a94c8028167484008008035bf01d32c81080801aff018224802e1f555800200801697056f68814e0d980c029a0800a9f012048800808e4b6b00005880780b0e8ab0000088016c927b4005c0a9ef4000608002ab022408800c4159100048217180001c0805b2b002e68801219b714001401ff9400463cea3000aa04880c02e00801709062b8c82d6080130d10ae50800202237c0010233e7400020800a7b0201e8802a,
  0x80ddab001bb080242ad3e8005e0846f3300024c803c08000a308001072b7395000e08226450000e8803408014710048308012080121d04b9fc801a08ca57300005880824955f400e4088753f00002481a00803b21041f54800404d394002004a1f40012467020000a04647c00d208007570059e8800c01d130002c08038b7005d6880420534640030080013700cd9480485e5f5c001e0801f4b0175a8802803ed4800cca1106000540b3a7801b8420ed8002a0be98f9000004805e08000fb00f768837208005cb0060cc815608003b34e7ae88032080004f04d39c80061396e8007802b928000a0800ceb0aea5c803208fef77000010800c0c4798010c08000596f98a0802c050f6800161c4424000e080003513e800802a0802b3f0062fc80de0b93f0001209c9b6d000014805203b2f8008a8932bc00a80800cf100687c802c07bd1c024a0495a80156,
  0x801669001e408016071ebc004402b42c000c0823b3f0006f4803c92523400360804f8500dff08028081d1fd000cc080900ef0a0001a0800481062edc80100804aed0004ec803c0801d090f4e0c801408078bf0034e48078110f6c005e02e980008a080024b00ce94867208002c502968882b2028ca4006e039448002408000b308005f301c40100a0d74e4000020a3afc00180805c6f000db480400896d4900002480140800b0321e414804c0763ec001a0800b6f002f08801e080add100044c80720e5618004098a798000cda796000080804d81006670805a0814d79001d148004085310d00005480443c3c640040080252707634480080804ce1033d64800608000df08000fb03e9f1003c0832a800160800e9b03ddc480a20803481004b488002080349d026f5480d80801ca501b904800c08222910000ec821c06c664047208003e5003a2080a208054530002dc8008028d5c001e0985d00090,
  0x21e37000721cfa7c00200c907c000467662c000e6ce078007c08013df0a85d0801a01e64400420937180022049734000c058c8c0078564a8c00500b51e40438080020b007ef4811a08003d7080074f0056f9001608024d708982c8102082b0190000d8809202b9c400ea1070e000169f4e54003c08001250474fc8026577f90007e08117df0001dc800a0807603001b60803c06bfe8002aadb524001e1895e8003608e8c03000054801808032cb01083c803c085751500024c80142a7dfc00040804eb3003e64803002aa4401b6096af8005c7bf61000460211ec01ec63f00c00fc8c23d400a808008db01bc6c800c08000a7080035f099415002619724000240800c0b05ae9880b408002b3012c70814e080a141003f5481dc025afc000608002d7016cd0806c080058f230c3880ac080017f18300080c80a1c7cf0000108018,
  0x2c5b400760802ae300dcb08042080357100b0dc80681b963400c40fe34c005008000bf0243dc800408030df0899ac802001f9c400460801a9300dce080128117c4002052496c00100801f1b087924803e1c7fe0007613ff7400300c0834002a080016799e580803208178510001cc803003077c002e08006f70da0a08068099e9a900001080dc08b6bb700004880c0072948001e0800035080022d04fe0d000c06e78400b08af34c00240575b400360800de5485cf084f2080058f010574809c0e0fec0058088a96d00008480320800be10038c080100800ab53bd4208012099bef900000c801208000a7017958807a08000b516921c807e3af47800220808e8d00084c80da087781500019081f80800db700d28081f20844da30000d4801607d1f0001e39a614006225c0d00010080470f003c30806608d0b7300003c80120804be3000de0815008133730000c0802403d7e80054,
  0x59175c0066080316d0964f880360801fa50195fc807a0802fc30007a880340866c230000608012031efc00e0239dd4007c08003cb003b348006080033d3d0ea880060902dfd00003c803c08000e91c20b4801e080e08002c0946be7000020808a0602bc008e08000bf28545080b40805437002358809c020c100050080047fc5db908004d14288041a080259d003bac830808013270a639c817a0dec70004008031090428d080300810e170000f0800e08346c30000d480244dceac000a1c0818002abe38b4003e0802f0908f1c8806a035a0c000e0206a8001e4a792c002e081815100078080140da36800040826b9d00051080600800f6700a410804a08087f7000254802408006530184fc801e080016f01407880361d0ee4002408021a101d68c800a0801b230e9d908012080599f00540c806e080ae0500079080f413870800489045a800ec038ae002c4080071f002948843e,
  0x993ec4001a08048070004d08006080002f7a38c4803603d178007c08016d309b7c080080e4070006c08913210000b8809a08006a3004014801208053ef000780802006e24000100800b030029a0800c2c3508010e0d659c00ea07d77802ac0800bb70f6b40809c080017f05b578804aa6843c00287520dc00b40af52400020805897002738800c086bb270000e08106080260b00a22480380802ce300544c800a68c31000a8080006d362640800c0800bb911e608802c3a80d0008208174d300009c80240800d69001a7c801419d9e400840a070c0028081b82f0006e4824e080165500d25880a808006a300ea38826a081ad77000e2c82d038bfc400060c0f28006a0827a570002948018039ce4005a03b22000249b05c8002004c14800348c5a10008a01bb04001e08019ed03c660803c9bb908003e0800cbb0408348004080010f2d02ac8018,
  0xa1e9d0004231e9c4000609125050000208040080a355006420802408002b3067d58802402b11000960819e7700012c83980800b47004eac81f2080059f013b708018083c80500016080760e570401e0144dbc006e080619d0003e88064b80a100030080013d08001c1010c510074b8a8480012a4539c00c402cd8400860800e2700cef08070080e68d0003f0800e0a801c000c01f5f4003c08028df0d262c804001a8a4005408000fb6fb9dc803808024430057a4803c0818467000d3c805e080079d00f018801e08007db0037bc805a0800eb10a1778805c222e50001208019a3005c24808217b338003c278d900006080026b00785482e4080617900200c825e0326e00156c9118c0012073870007004d5b0001a082841d00007c803c08093f700a13c822208003d1080050900b84100046327780032081b7cd00032c802208011fb001ad0800888838000760341dc0018,
  0x80289f001ea4812c45c14c000a081c6a3000648800c080b21f000a50800e08040b102c2dc801c080d67b001aac80800806421001dec805e05388000cc01d1a800241b49e000c208007cd01ad94803408000470b589c803e2b78a8001c0800b110e1000801808000b5080020b0bbef100ba0800ffd00461480140a972c005412cca4001c080215f035c348030026afc0090709a34001401c5a403300800ce300242c803aaf82b8012c080049d218e8081dc0801993001348813e1d246c02f4080b4e5008ecc800c0459d4000a080175d169f68802602e78c0022360f180008080988300449880340b0d90003c07b10800420e5eb40018080002b080020905daed003c01f92c004401c82c002808573a300012c8066bee01800845902200270180c000168cb4b10001e1b903c00320800d552b2e908048b6a800001e01c3f4002a,
  0x80091d5344cc801c068ea4004a123a58003c08000c7080016f27c5f1004808011270077c0803a080279b00117c8156107b2001fa019fdc015464c8b4007a08011c3048f10801e1affbc001c0800f25159dd4806615fc30000608001a301ffec80060906e9d0000488008290cc800a002a70802ccbaaed0003408000ef01cea88012080047f2f79cc805a855ab0002c0800125011bd880660801ddb00c91c80ba08003b33175b880cc0999e001e01b48e0019826a4f0015c08001bb032078803a087318f00009c80181a3cac008a080050300d2008026029d14000666c848007e082265d000a3c80be35223001e2c86a74000a081f1270003a8801230cc6c0002080486b0017f0801008002650e48d0804a0479a400100a6a640006080429100cdb080ae08005150070a480240805a7702112c80143c2aa401721bd7a0035008001cf08004c700e90100f6,
  0x800175080026900eac1004206a3a400320286d800100805047007a58806c0a01a000200800b656699a0801c92aaf800900bb63801b608c9de100003c8158184fcc01980803b8101d30c80be100000b08000e5a54081004408017d5090998804e0478340070080026b0289ec805c2dc1f4003c83f4a4003a080006d2c82d8803003d368001e086f493000054802c080643901808c8046078fa800660423cc0062084e0170000e8806c08004a96a3330806c0801021003a7880100332580026086960100005c80347c3ca400680805cdd0008748024039e9c026208004c100cd688056083f66b000104815435f21400786dc64400aa0f4d300034035118002a65310c005a080084100fa20805008000973eaa4080820801e4900479480080803a63001594809c0802db5039ebc81420800dcd023af0802c06497800124d395c00b2080232f04af10800e0806d5d000ff48330,
  0x8c244009ea3541000400813045000450804e8d9d5c00440789f40126080291100c68080c606d5ec001c3099fc002a08000d30800425028489001403c140000a08009553d3f7480660245a0028216ad9c00fe376ba000e22f8d64018e08012c103328080c6a95efc01b6234338000a08001cf080036d018d5d002a0800b1b00df20802a44984400ba089f40300001880b605f56400a21790d800a811f918002808208cf000438801208000890676bc801809560400300effc40008037c0400220829d89000300802008011d100ac4080be080046309975c805609205dd000028802a080144d045d24829e08001cd02e63880301ad1c800208d15e8004e092745300001480640801915001eb480328321600156083bb570002a4809408242690001a4840a0e4c08001e039e840006110b70000c45ebe8003453a2d00018,
  0x80043f004140805c08640df000028808e0816add0003cc815e092930000608000471335dc8010080609d0199d4800e649318001043ca28001e0800f0769117c80360800cbb04a0a0808c080055d016a38801809ed879000008803c080059fb7d0608060080026501102080460801307010434804a022b80001c08007db072fd8809601e3fc00e0080800f008cfc82bc083660b0002f482ae153f3800040822081000180804e0c2f040006080098f0462788002080028d01c4bc801208f3f00004024228006e08001a303a27c805204fed80050080e7c50007288022092ad8d00000c805a0800a85006750802a1edc14004404160c003c0807381004d24810e08045ad0016a082f4032bd8033c13b74000a80800595011d508004080011505dee880aa08001bb010a6c80101914b4000c0802d710644048006aa7e70009681d914003e3edc0800041025a00078080017b00a7708042,
  0x80ba53001110802a0801c8d169734800e0477a000ae080263f0b4b3c802e080025143d418800808090e900060880fc080056502f7a0810c080036d004ab880da0801d7d000a64802a0808a190001c080600800fef001f0084c6080f69700146480120655b00024080975d009b8880425b665c0138083693b0000fc800c080b747000954801a08182510001b880b8080022308005d1014269001ec3630c004a084b185000158800608c77b1000034807e0800fb5010b80803c1deb88032e10bbdc00080ce92c0016080f4a9000390800e080b63300784c803603ef7800280840ba30000a8802613a63c0034027bf40014bcf4640046080370300303080080d5ca000180803a310018d0803c0a2cc8004c0cf1200140080224f0114e0830c0800a5700ce1882ca08007610053a480ba2c27c0001c06eda8004a08024a1005f4480588c42f4007853f7b4000c08ef1a900002480240822e5b000144805a,
  0x80098902d864802c0fc524001c0800095080027705ea4d000c08003df01c104811608001370526c0808e0800977c079448120092d35700003c83000802a010248948254069c0400a805d964001e080543b000a10800a0802b3f0031bc80060d8ab0002a07cbb400020ba7d80024080e7cd000110813254a67c003008796c70000d4801e0805bd501acb0805a028444001c080006b13db5c800e0faa48001e081e55900058480c60800a7b559de0800a22524c003c08001c90465cc80020822021000110803c0277d801a4338cb0009a58cb0c025a0801f5100098880ac080002f080014b2b5511004e180000d69d764801e0807ebb014208805c08001a38df80082560809e2700369c80c6089b8a90000188138081eb5f000078806206cde4002e080067f003198803c0858fd300024080300801c8b07c9e080440860d8000c0808e15000a4080123df8c400c008003fb0045f4809c0551d4011e08055fd0002e880cc,
  0xdc530003603bab4001e08007735584688078080682d000498804828d088008a029484002a08002a10800611006121006008000b5080049304182101b88d563000b408122110023c8817a0801b73000bbc80286099cc003808001b709ad3c801225d450000a0a94040012446268003008008bf076ba8801e5277b4005c08047dd000e74804008065b9006564803c0804d1b035fc480380801ae30043e48016b40ed0008a08008db0e2c5c80207ff93403fc01f30c020a0800be10f191080400e52300078080031d08006d9008b810002080030100cb84807602c7f0004808007b53def00803c08005db491628808c0a915000461019f4000c03ea9c004808d56110000848050080535d00274480900800a394a4e14808e0916e0005008032e90463c08052081900900039c8014080013310e7ac80702df0e4002408023e30aa1cc800e0800bc3003bf0802e080052700b5a4808402aedc009c,
  0x80002b06d964800a0800d85004110803008001e7012390807805e380003c8c1b58012c080019112e2b0802a0803127061f2c801208015170b94d8805408cf10002c080042d016b38800c362720005e080f5f9000aec80120800277042240806208060e901895c800405d15c001e080031d00b6288024080120d002c10803c1008d8000c0bce2000620800683265084802a0a6a48001e08ab32b00001c80840801bd70015bc830a14e1d0022416316801c00800a6101c5a88066d908b400080805a1100533c80100801d090075b48050050ecc00e2080003504ce7882a2289ad4001c2f37b40008081ebe70003ac8034291114002a0803dab0046808008080b867004bb08046026f1c00300801b4101cfd480080800b992c71f4801808004eb00de14803c08003e505042c808808000df0e4954815e0816c0f001700809608068390108bc834e0800dd300d73881b62f98dc001e3cd0100010,
  0x8000c1b19d8882c8084ca710001f8822208036f702cc4c800e080024b021358805a08072a300037c80340421ec011413329c002c1060ac0058081421900017480080a6cfc002a0827299000068804832f3d8003c0802da90111508190081c0ab00009081460337ac001c23655c001e080121f0051308018030900003008001610800167010c2100086020f0010808bfb7500008083ae082466d0000ac803c080e9d700322c808202b578005a08013f922884c810a5f8660008a080033518d25c8034080201b05b98c800203f0a0007e089393d0000448046501b88000c08001b700a140803c08116f3000348808c080035b05a190800a4e735c004808028510127748006080df5b000180802a080009702001c811a0852f81000108805c0825b290001c08006137a04001c0801e95027e7c8182073ad800600800ae70d3e288672038554004e0df4c8005408001d3009950801e08002d7007f548078,
  0x46894001608087bb0001e0806608006f747be9c81020801645000ff0806601b57c05000800a6704dffc814817136c00025de0f0001608006fb81ab6c80e605b9a8009492f190006208000e503163c8172080546100a2a880a40800d810029608036080159b1f744c804208007ed019010805854dc80002a08001bb080022d07197d006c080032b109494802a206a0000060802c770aebdc80320304d0005a0800acf07f10c804639bbb000720800ac1017e2c81020f1728002a0802b9904ca64804e080ade70058c88026080072701b72480d60807969001380801808035c300501082de0801517189bd4813208006494c27d081ae080261500063c802c080045d83d83c801e0bc8c00076080025900daac80140803b590097f4806408001cd04248c801475434c000a080033b01d8088030549018000c16a850011c814ad80004044b50002c080069d3c939881424de944003803f41c0096,
  0x8007c92a8910800808098cf00022080820801087009e7c809020fcac000c08005271eda94802c044dd4004006bb4400780800821027cfc800c0802abb02249480184debb4002a507e40002a0dd8bc000c08015b50602c4804a8cca40000a3ffaa4004808017d50c6354803c0800dab032a3c8036080da5f000408815e0e6f2401840800199020e8c800c120054003c080184d00aee480600e6c1c0012080009709a68080500a20e000048004d80038b0a3b800a232eb8c003a081378d000cf0802c08011d1007348842c59600000b8080f1d500183081b80809c2300e1e080543b0ab800481c9aa80046145c44003c01a16c0002080013d01396080660805f5d000d9c801e0457480022080026901c014800608036110014888012080300d001e84800c0806fb500087c800808cf34900002c804208020ff00b5d8807842eeb800040800871005940801a,
  0x8079c90062508058080047f0bd3c0805c080a2950027e880240839403000140801e080028701cc3c8046088f833000078805408066d100603080260802e5703c6ec806c22e05c003008075b500325c804208005bf0028e88060080794b0006688058082874b000df8832a08004d50e0d3c813208007d32be1e081b608000df019d0483d208008dd194010806628ac4c004408e85eb000014802a0800ce50099f8800c080179b174b90801001a4f0000808788d10000208018086a6390001f08024083bee100018880067390340060080241707c754806c08005c94ca35c80060800c410323f880220805491004104802c0804d810009f4803008004092e82a4801808011d7000d648042081a82b0006b88022080031d018d2c804e49c9c8003e08028490230d480400801a23004c8c810a080438b00c188801005ef38013a0830deb0005548150a24f7c00ae08082f9004d98812002e3b8044a08012311636cc801c080ac150037a4802a080035b0136c880140f7e400028,
  0x48bd90003672faa40012c8f760003c08197cf00013880620458bc0106080a52900cc1880b408006470085b083f802f4800004057858004e08011f53fda7c80620803b7b00c9f8804003a4b800306eabb80050080027727864881184cdda8000209104c00340be02c005608001911883f0805808277cd00006081be0849f3700004480c408b099900003c805008043a50006f480b4087dc110000648034095d0c003021602400020e9cd800300aba18000408007f7001da0803008092e70036008012080e219002ae480080801d2100a96c80820455e8009608002e70108cc800ebe7d800384080294700cb0880a0080033b027828858808009f5134bf8800c2535f00002080c1cd0002ec80760800943014460802608034af00acb480520800259054ab080800825bdd0000708004c51df8000603c324001807f494001208019fd013038801e451cbc000e,
  0x801bd7002798805a080036d042cf4806014fcb400f4080033d0075848014093934000a24a38000b00810799001060805a084acbf000314811eb22390025208217270009fc813a5191580016116d3c00500800b5718b4f48030057d4c0046080220f00846080440af438012aa076f4019a038e9001ba0800043075c9c803c083fa9900012c80e0084dc4003cd1b37c002e0800c73003570805c080003d1fb548800ac396e4007a083f11b0001708006038a7c002818522c000e088074f00003883be01cd6400060800bc316023080209fa1f0000c08013c3001d18802802ac48002008089c30001a8807c06dad0010e0805125034734801a024be0008a08001612057cc81480803fbf012da4802008001eb022e2c810672df50008c6f6b18008a08004630391dc8070080012502c18481d6080705701ad28803608098e30062448006061dc00088,
  0x38c48001274f14c00b4080005308001eb06538500045fcba4006e08ac271000058802401fa60003c0800d69004b0880362f24ec003a08000c108001510bba59004a08065f300124c803a077e80006209e6bd1000014802a185548002a16378c01023db79000840a62f8024c08473002b80801367118700802e0692dc0036080094f013fc8807a0800cbb05918c80160810e7f004ba8801255bc0c001808001df00a2cc804ec6eef80002080020b00d4a4803a080041929ff10801e0566dc0026bafa18020a08fddc02e2306fb0001202bb64004c0800b992c922c800640cba800c60d41540006080fe57003f30804a08458f50001b4801e08006110053e080f43bd8880024023e50001e08000c708001cd127bfd00960800f0700fd68801e08018e50451a4821219a5d8005210b1d4001e0800d8500b388802a080079d004224806208d168d000050800c,
  0x8436db00017c800a080096b006a68805404c5c0001e08520e5000054804263a38000120803d2d000c248186044850000c080541302e608800808115a90002188022080115f0bba34801408004cd00cb9c803a085093f000078800e11933c0036080629b003dc0806405eea8035408024df08a57080a40963f8001e8954840012085615f000178817a0811d830000dc8186d590f801b608000ad0d750c8018080236b00089c80102b4064006e06ebf0006a087da400240803161003e94803001ef5400681403ec000a0802f1100099080140800ac101f7a8808808002f900e508801e02ae9400500242a40022034cc80002081985900178c8004080011b016dc480180800371013a648168080175d02436c8354adb28400d80807a1b007bfc81380801b73019d4c80b0080314502284c8034080a5d9006aa4802a080da050001f880060800257019f2c8096080057700d230812205f7c4002a,
  0x147108012607175400380800a9729d6448018040c1c002e843bd0005008004e10300b0802803f9c000600804cf3038400802c028bf8002204f74c020c0800ae514749480163b38e0009208296b9000334803a7b3dc8004819f488012c0807eb9000960813a0800af32b2ebc845a5039b80014080815300193080060801d53013afc80300800dd301b04c80340802159058134803c080123100123c8006080010d17f2c8805c0b1040002a147d34003a08016ed08d25880920801aff0e003c800c0800115080026b017b25000408042d3000e64803008003370085bc80440bdc7c01ec08008ef05e5dc801c08187c3000294803c08002a594922480660829e79000408800c01b2a000620801cf3000a848010080602301350c826c07c8d4017e08006a106376880680800209011fd8802274676c01fa08024c5000620801808002f5028c7080400801ac9006b708044080099b1e615880b8080d48d00028881be,
  0x685d40066080189d0f4a10801e5f2bfc001208004cf0037b0801808001910ee5008014080003d33855881c203266c02be01cdf801da15f6a4011408007db1c757c811408001a508007e100ab0500364a0578004c080017f070350800865ac4000161df754000c080194500153c805c0800fa101f664805e1e0948000c9ceaf0003023f4f00042033a8c006c3a8a140030451f8c000c0781d400480540b4003c0804a6b036c848012080026900b7f0802a09c662500000c8008080e01d000454801c08003d708b614808a0cc66000360808a6d008acc80e624f99804860801d41000cbc823e08366c1000120803202a11c004c08004c7067d7c800242d0a000301d34400022799a1c003608001cf039ab080480803b71000780802608004bd0099f48048080f13d000dac802808007370e883c802a080091d2ece00800808011e716733080520299ac002a,
  0x1552e002e8083f6c500051080ec0800fa70061e8804c5164e000360efacc000608002570f1068804421a7e0000c0800617010dd880960d762c008a051038007e0800a854567ac802e08002cf145410806203b234018606d22001c608000d32cf91c8002080040f07a830804209335430000148070020f34006219e03800ee080429d00294c802a080049d7dd7c8808c0cd1e0002a081caa5000124800a08976a50000188012090654f00003c802608007bb020c18804c080060d012630801ed6d4fc014004787c011e7ede480248080b9dd009a7880e408011a7000ce0806a0800a930287ac807a08006d30c5c3880280800161080022d0c433901fe59705400de080c27b000f30814c0800b3f003248803a02a9840014080521501018c803c083b9a100004c8010400000360c0dc803666fca80032b1b344008a023320004e0805f35005e8480f408007f70568a480440afc94001c,
  0x1e90c800c0059b78010e08058ff0018ec80120806c67002948800a16346400661f204800080843849000038811808011e71ab428801405bf00002e0800ddb289fa480260e6b2803ea0826a3d000a9c80100a57bc000806ee7c000a0802b99005f408032330ea40046081e257000150800c0d8d38001e0801675001f2c808a0806e9f005b98802a582ec4005a08017230e8da08026080292300055c809a02d7200332027cf4017408014e70ecb5480c6080042d003e08800a081c5c70000b4802a0804859003d208024458478002413a190003887bea0008208005d1007cec800201bd48005813e8b800620d414c001e08008e901f808802206f3cc00060802e07087318801808002c500dd8880380803161042998801613455c003604f7a002a639d73400da14d7a0002a0809fc700e8fc805a0aaa33f000008800a08057d30019ec8192,
  0x361f84000a08054f700751880504e08a8000a08023ad000954801e080cf0b000e28803285bc14001008024dd0835a480020800c5f02be40803a0800a49002a6c800c02894400620800337381350800a0803f41000a8c808608fd2970000108018239da00046080008b033aec802433e21400b003a87c00160801df900b94080a20811f89000234809608001150800241091cb10024080016f011aa88066a5c8ac006c0800e09003ad480a45dacac000a080011901a02881f408029ab0008e0802e08001c973466480fe0810b890025e8819026f17800aa08002cf014b84801012c0b4004ea01088003e094932300001482da15c3180008036ef8002a08000e5080264802204df4000c60801d750070d4800608051cb002d18800620586c00187fe0b4002c0800aab045c5c813c5c564400480330cc0098080275500214c8012021b38010808005170cab088054147280003c,
  0x804c0100160080eac2592400120f32c80012080035f00bda4800a35b4d00074080006508001a50d30a900120acff4006008029c3001514801008001192e44fc801401a704004208006f10039088048080246700f3588136cd707c04ec0b5e84013208001a3101a00806e0b4e6c000c080013700bb94801c080023b6ff95480660802e1f000708801409e2a0002acd01e4002e080003508000c50632d1001808002a121c300805c0caca800100800481007e18800867b188015013b8f800583300480092da63540096080fdc9002a988004246c9000da021fac003410c4dc0020081fc4f0000d4808a0e7b00002808001b11d99108006098eb5d000024800e08015110040e8804e34bb9c002205533800320805afb0177ec80721e566000360bf0ec00300800223276014805a0800623004ba0894e080007104918c80d84f1abc002208012310034508002,
  0x80d26500218880f4080215f088830803c01e3d8007a080047f004394817a7a3b70006408020b100328880423b097c006c08009c7003f3c804408005b3a21534802806039c00b47ef66c00480d248c00420800d0f015378811001eb6800fa080f9110026ac80c00800e5d26f9ac80a208008691cda00808608011a700d3dc80060805563000bd88028080010d080012504192900a40800517002c30800608009717d86f48036156478014a025b2c03ac0813027000594806608000c508000e336696100440805d650049d8800c080049d007a80800c59295800d8081e52100054880721f7a0400468e7928001201e21c002cbb06040010100001348006c802c080247f004ec4804208002e70f361080825d5994027e0802665004b10800420e458001a0803f0b0018948006080102b0097d8804e080a72d000cac800608019db0039a080100813b0b0000c0800816de3000460907b21000054801408211b700014c807e,
  0x802ab900096c80b60800223080055d00eee9002808147310018d88012022a640036083252b000468817a080ca75007a1c826a080cd3d0008a080208a2960003a08079670013bc802023debc004008030cb01bf54801e08000c7080018d0221d10068080021d0800419006fa10064083d62d0000d8800604bb6400f608004b1005fa08026139a24001e0800ce501aa9880180801d53042ad8801e0800df3004bc480121727a800220854ccd00009c804a04573000ea0fc04c001e08000b3073e2081240a26a8019e080a3a90011c4801a028b580022185b7400140aa94400480803191000d348174042c04040e0805c3300057880300800f0b0017a8800405b5c0001e04740c001204f1a0001e0cc9fc003208007c90dbc408004145428003608001c906a74c80500800ac1018b0c8090020f840132080243d00e27880362e0c7c000a0801a87002e08801a080075714f4d4802a0804a3900b8608144,
  0xa99b8000c042da00010080065531308080121ea374004a0803e29000508806408000a7024000800c629fe8013a01e004029a0801bd9006ac080360c478ff000004800c2262440046080047f45ef70805057dff0000a0800cbb00855c80200805491012a9c800a1d63b80012068fc400ae289f08003808a0f63000028801e0802a5f03d5a48022159a6800b00800af34091d884fe0569ec00100800eef003fb480420b9c58005c080058100c100802e6f240c000c0800191853a7c800c32ef8c0026080028d00629880820800ad900a53c821e1ae948020a270914001c0931440006080042504851080960808e91000e94801a0f4f70001008002d729a9f0802c08000490308c8805e08005db1778948006618750001e86106c00063ea73800203da93800d8080107b066ed88052280f14006e22df0802c808173e300049880ba,
  0x80046308ca0080f82aee3000460802cef06c47480020806fe300028080460f2904002608007134ef2f88004c764a0006e0800be104814c8010080fe6900330c80421d36a00018daac900002080df5b0035848090080245f003dac8226085f80008c01d13805920920040032504ce0003c08001ebb700e8806c08096a70013d080ba0b43bc004e080044f008680803a73fe24004808000352e59fc802a0802309000dc880380800241159b1880523ba2c40084080214f10d01c8006080003508000bf13380100120805ad3001944807408058d5000314805a092dac5000040801c08003fb0bbc688042080baf1000774800606679800740800e5931ef708082082242d000bf4819e01e450006c08015c50550f882b2269b7400060809535005958802008001f70528c88018324028001808004c15576088010080040708ff28800e7b269c000c08000bf029a04805808002511e93b48326d023c80030,
  0x80033d03c46880c22275940016080062b050f2880a8097ce7b00001880d24095b40444039d8c005c200000d714d9c803c0862a0d00007482e2031cb8001c099300004a08000b506dfdc800c080009d08000a3130d250054030e2400a6d76b200014205c78002208001d3053964802015307400220804409000ab0806208067ab00ceb4806a0584e80050023c3800161372d4003608688db00012080cc05c658003208016db002834804009eaa8900000c806227ae20003609364402ee10de2800a67f36a4009802665c0010080049d072264800e0809257000da0802e0b22fc005a080065b0862b0803c3ccca80162a6610403689f91e401a8080015b01413c800e08000e508001c10102c9001c0800e5d1512608054080037104d8f8801e08237d1000204800e08013d90bd9e0809c15ff08001e0816705000164804019b294007a08002f548b36880dc,
  0x2f634000208003f50662c0803008000c704f7e0809a66d85400240b9334003252d500008a08005150194a4807008080ab005ba4801408000c101cc6480ac21a37400440800a7b00332c803a08183d90001b0801803ff60004ed7dad4000208011ab0025c0801c028c080002035a7c0012457ae0003403b1a8004203dc7400140806b410012c480420801df50017c8800408277f70002408348082503300045080020425a4025c01ffd400b00802f27000c9481b003ed94000c17ce8400300986e40010080094300591c801808001b7279384801e08036310327908078080013700e7c08074db4148020a0805b4b00c97c8018729f74001c08000591ebebc806608003fb033ff080145b6808003a0802b3d00051c803c04f794000c0800617047634800e0801e490160d880040800e95001ec080086a2f7000d007fa100072080044f006d14802a,
  0x8005290c5a60805a0805d4102beb480540804aed00035482943a3d9400ce425ec000220801b05102b348032147278012670bfbc00300f01040040080071f0c689480269616600042085e1090000a480ac080139d004d948032150fe00016022bcc009216e890000a0c1dc400980803f6700995c802203691800560801a6b00a064800a0802dd309e0e8800c242e50001291b8c400f00af884016a0800d2b07ed1885700e1428002e18908400440d5044000c083777500006480223ca81800560804ffd0003348076080006b02f5e080020801949012d7c801608043e700123080600809f6d0093f0801e09e2b6300000c80a20803a5b00a410809006d1100104029348003a0800fa31c0dac80740804549012a5480100839f9b0003b4803809388c01ce08017e1000b808394616ed8011a0e17bc001e0801a351083a880c201c7fc0010,
  0x801e01011a3c8008080079f04a54c803008a1a5b00004481e41b431403320614e0003a0800d81480d4480984f1a8c00e45ae0d400dc080007108000c51b8c350128080184d02db3c807c022044002c40b65c001c08edae100003c8014607c3c001616fe30001201e6cc00480801511006d2c80da08000ef08001b10a14c90030358b380040080040f4d116880a202db1c0014080010d02044c802e90498001ce09e6dc001a0838a0b00007080346a1328005408007e101bd20800804cd5002926a85c40104080023b011d8c814a0800641039a3081180709e0002a0802b6902dda48146080092b003bc0806608001b70b7c8c8030080af4300079c80280804325004d04801408037f7000e6c802e0801565097ec0806c0e3e980146081485d0001348204019a74001e08062530005088004080033b00a710802a080030501bf6c80300800a3d02a90c80140801c33001f1c8054400da40016,
  0x6123c0078080460100117c80543dc0a4000608000671377a8802c080479903b320806c080045d00a078813021f73800720805dc70002f4801e08cac67000018801a0808ba90008a4801e0807e9d000ba8809608e86c900002c8012100e58001e0811da700397c800c6346e40082080955f00471080c23730dc00280804fa900b82c81ee08711ef0000408024325658000a08123fb00348c8066080002f08000bf0e71f9000c0800b3f03ac808146023d7c039008004450051f4800c1174e400120803d85001e28800a080007103807c834a0a3fc9f000010801e08000a308000fb01e9d5000c44b9240010080010d04aed48012080006d03ddb88006a69a1c00420810015000168804a02b684001c0289bc001e076bc00006091ddc006602adc8005408010c1045e40808a59d9fc015e41b25000162f211c003c27eb8c0014a57e64000a080e8790003908012020b2c0078,
  0x692b802c6080a6c10014848268080030505514c807a028ca8002808003c73153a8801e080023300765c8036081bf230000c080a80d88d000480701a00008080033500d670802408003d1032df8801e0803eef00118c8042052c5800ee039b4c005604a4400088c9e4300018080321703b400809227d6b400c60800115078490820a50eec40150080094f003d7c813e14422002a40800745030a088072080682d00384c800c080217d002094800c20bbb4001a0885c09000070800655bdac002850f88c005605e8f80058080035f055a58800208000c1048d3c808e082090b0000a88096080364d00cffc80ba08001252cb5a8803c0d2f600036125184006015c68400180808ecf0061d4808c080074b0e0ecc80160803607003900802c13ade80066080835300cfbc823e08001a503c060821808004b104cf908046080398b00189c800c08005158aac4480ba346878001e,
  0x803f3705cb80803e9d1a34003c0831e0d0002bc8012085f4df0002488048d5d478008208001751bf86480e608001070c14f8807c080092f0336f0809e02f3ec0150081147f00089c8040677acc004808005ab00303c801a080046303d130802202b08c0024080043f0175d4814a082e043000a5080860800cb30048f4803c080234500157480360803d7302bc60800a08eb9c00ec080d7db00028c803c067fb4001c2ede8c003e0807a11000418852c084e1550003f080d2082694d00039c8048080003505337c802c4025fc00407f58c4004836b6040012056d90003e080315d02e874809601cb3800a20c4a9c002a2e8df000d8647e400054024238013ea4dbb40024240cec00160801b3b0add18800208005d500dacc801c08008f90115bc80a201e648007408020e3000ec080160800c95016c74802a080ab1900bac0801a0828c690001e4819c4c30ec0066,
  0x13ec24009c0803f0d04905c803e58d8d0005abbab64000ab7ba7800300804c0100acf88068080486b005a0882d4231e7000420be6d400441230dc00d806a37c00960720c80048081da7d0001b880ea0805623005a04809c0e978c02260972c001d620353c000c0805c1d0199e4800c1f1fb4000a080454900105080b4080006715d7888006080387106f3248066117cf0003c06ae18003250dcac00a613033800240dc0e00018860df0009c0801d41000c48822a0c205c013c01de2c000605406000080844f0000a08024b50fc0fc8156631b9000363cc2f4003608003979949f8802a08016c31d8d64806e0805ffb0214a8804808d26fb000068809c0800869002a40805208080e70143ac80985db474002e01ad90002a10cd04002c01a9fc00220801777017ee0818808122d10001908148,
  0x81396f0002a0813808000470800371031e31001e0817fb3000714800808003b901150c801c15a46400122d6768000e080021d095284800608033670176e08082a39a340002081a9c9000488800c020600003008068e1000320802208028310005ac800e08011e700b6c0802e,
]

theorem S0 : RSFrame.seg 52065118000000 52065118997812 0x410400000110500114000114100000414410014410104104000000110004010004104000504004410404510514500514454554545514555555555555554555555555555554515554555555545555555555555515555555555555545555555555555555554555155555555554555155555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065117991808 0x0 D0 7512 = true := by decide +kernel

theorem F : RSFrame.finOK 52065118000000 52065119000000 52065118997812 0x410400000110500114000114100000414410014410104104000000110004010004104000504004410404510514500514454554545514555555555555554555555555555554515554555555545555555555555515555555555555545555555555555555554555155555555554555155555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065118 * 1000000 ≤ n → n < 52065119 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065118000000 52065117991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065118 <= b) (hhi : b < 52065119) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065118 52065119 RSData.cov b hb hlo hhi
