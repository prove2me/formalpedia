-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065203
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:41.154144+00:00
-- url     : https://prove2.me/submissions/dd0fca9d-7965-41ee-8a40-f9e8a4bb8852

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065203. Every even n in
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
  0x8006f109696c80f80800f250ee9c480ee0800a1328fcf8800808002bd080040700c939000a080f17b0036cc8002080041b035e30800cd39478008808083b10002888020028ac8001819509800d2080017502bc7c802e08014d51898b8803006520800d8080a52b0004c8801ecac5b40026080011b17c600804209502c00060800bf52d2630803c586e0800040800e8f09f2d080964a0b5c002a080079f22e7508086053074006c12f29c01785ddc8c04c422b64400ba08003ad005660813028b6c0000c0800577026ef8800e087b913000034804c0362f4005a033540000c080239507a598800c080e275005c10801408006a1002528800a0208bc0044080fb7d001b6480124b24b800341242c0001a080152500202c80420800359008d98802408002e70e5240805a04987c00760cb2e00074217b080028080801d0001f88036053c94002a9f01c81618,
  0x825d39000140804e080035f00ff04802a08000c105a370801e0800a49023744808208000f124c7508036b4ed240030080fe930002ac803e083956f0000b880e208076210004ec80020800aa90c0e0082640599a8015c04cd8005b609abc4900000c803608020e3005358804808039af000e888044112ff00018941260004c0800b514e9c4880420809bb10001ec800e211b98002e080035b2dbf648012080079d04951880081f2ae800520800d55005124802008002930074bc803c0805c7d013b348018080191b0f7dbc806a080ffef0001088014080010702e490802e080007f2f862c8012080015b00dd1080661262f400540800bfb00decc8042080032b017a48806602f64c0080080033542629c800a082b073000078802c08406a30000e0802e3fb40c000e1043f8000acb2ac4002c04fabc0070080030508a0fc8144a7e58401f85a1a6400de0815901002c88849a08d908100004c801e03ca18006a,
  0x366c3c006808e55bb00002c8010421be4003816b4940148685374011a08006c5245b08802008016d3002a68800c08120d70009a0805808014450126f080602ea1f002e40802bbd0c48f8818c022550000acb30ac0030080903b001a6480383495ac000a664b78001801a14800309d02d80032233d2c008a143d10003c08004b10032f880460800dff07baec80360806b570059a080200802dc7012260814e379134000e08005a7673628802e08101a5001b0c810a3ac1f802e02f5e18000c0800a850787e0807818b7f0003862a94000340800191023e3880660803f3d00114c80140806193002edc804201d6e00024080011b0174888018082c0a70009b880880803e1100097884aa49ab5c00cc4f15d400260800b2958b6a08018080023b08003710196f100040801cb70338e8800c08000df04f8308054158e38001209ea54005c080204700af248006,
  0x23428002208118a300015c803208022850bb1608030080097702fa80801c082dc1f000198804a082398f00113c805808012290125ac80120891b55000060801e12729c003c080027761c14c80d20800f430014888086081a61d000ddc803a08020290019c8801208030ef000a74805608005d100bed881500800c4100f5c8817207b62403860d7e28001e0845d01000044806a0802a2f0017b880ea08003976480b480f80809c11001d24801e216808003a12aa94004808005270cef04803e08003df421d38801082f218001408023bf002690805e57633c0006050bc8001401ec2000160801bbf002d3c804a082a9eb0008e0801c08002e305c17880488ef3f8030801cb8801c0080188f019a58800e085176f0000d4806a3f9a980090080d21100394880480805e75000cd880261c112c004849bea400a6080007f427200809e2092cc00540801b83005ccc810c08000bf080013901d845019a0800a1f024a90809a,
  0xd8ae000088e5e50000a248dfc002a08018e5005b688086036764003605165000f64262a4003c207bbc0190790c140036117cc0001a0802b6d00514480e20800049083fb880d4bca1a0023a080006d05cda4827c217574028e09fe0850000088028080116f002958804402bac000160800337005cf48024080235312273c80140d6b74002a034d50000c4b6e6800280807e3500f5e88012091373700003c80d208f16000360800067080007104f01500380cc0c4003402fed400480240b400904a5c8c000608001910766e0804a6d3acc00780834e550005fc817e08006fd683b20809e1775bc008e080289f000ca88066321c9c024c085ccf300003c85540800cc70bc30c80240a6784003a9c85800032081b6d100056c8006030a1000400659100006080152b08dce4808c080043f0c8f9c80280831f870003e4804a,
  0x8008bd0046bc80860800d130281388016581964000e0806e950062608006080293f01284480300816087000ca4805208003d70081f0801a067dcc00fc165ac400ee080029303784880721f266c054c08006412fced48008044134000601b010001008002571774b0807208034190005f4804409008bb00001c803404afac00ae33ae60007247934c00ec05354c00188be664004e0a6b080030082d1490000e88078080ecad005468800c0801f4b155db0805422dd980036080080f182ccc802a02a4b80004080001f07e24080140d4b580094052650031409608a7000028800408004c7009840806c080024b02fce880420808f69000c3c801a037210067602e6740042080015b080085100f0c1001214b524003208027b302c2588034035370002408020b901ba08803008cf3d3000018801e080335f0032c480020801bf7001298802a080028701d8648012041b900028,
  0x80591b004dbc80be08002a1005c58800c05568000120807a6900d05c80440803215000afc801628e3a8009e080969d0003c485ec0f04a4024c49eaa4000208a6067000088805402def000181aba60003c02ffc8002a081930f0000f48042244910001c10000f1564c78804a0800239006e6c80240800f4d00a8448024060514009a080015110b24080540804b49002b3880141f9cf000940805449000d98800ec664cc0078080406d000d6c802e08062dd001860803c080028d8d3678804412e6e0006008003fb08c9e08004090b001000018808416e9f0006634d63400ec081108100147480d6081bfa1001740840e08001bb29ab1c8032080909d0008c080a008000f108001e700ff01021c25ed38000ec237940028082ad8b00027c80d2d54ba8003033d8780014736ff0009601fa0c0012080050b066760800418d668001444b91000067b587c0058,
  0x810133001d34800c19eeac007808003f5004e0c805008003ad0aaf8c804e08001a503f800800a1165140068438574001e11eba0009c08199e50014a8802408fe11f000020804c080035f0053e8800e0802f7d0012bc81fc08020c50257dc80b408028510006fc80260800223018100810805acb0011808000e95cc0408006080031302e91480800d372400340800191079a04814a0542b8009e02845400220832d590003d8801a56ea7400060804c57000308800608b394004e073c1000648a23b80362080057700517480ae0810f3f000ec880dc1773f000c80c65e002169e7a0400160803f8b0494e880c80827abd00044880280822b11001308803c08070ff00bfd0801e0811a130000cc80180800a5701c6a4802a082888f0000f080480803bff0038a0807a0861fe5000214804c0804b1f0004748032080030100f7308018051200001c0f21a8005608009595dedac80640800cf7011b2c8020,
  0x10efdc00280801169001a04800208005cbdb25c080160803401017f648044080726700169c80841e118c001808022310c30bc801816b454001208009076ed700800a080011b230334800e082bc0d0000b0826208014991c4a8480180824fbb0000e4805c08026ad09fca4803608182c5001d68807e2fa904001c080125f00ba848014081acfb0000a4805e5d08a000480a12500032080069d069cac8360084eec900003480cc29fc9c001c08000c1080016102e3ed009e0a1960005abe978401c837f01c0030036b2c004c01aafc003217c2c0002a1669940004084dbf900039c80540800cb9012d8c800c080409101566c805a0800dbd0e56508054080cdbb0003788018080031300703880f20801dc5037c9480b208007e14110f0806e08005ad00ff1c811836d6bc00068d9b580008184348004c0801bd711d6f0801a051a240664939c84001808039410022a48042b8f560004e,
  0x91ca5500001c801006432c004a5b4a880018657c0800280810349000f18802036c5d8005e080011b010434804a77aaa8002808053810004088012081fac900012c8018080013334a6c480186f2c3400ba08009f53946e080e408014710f43c882f0b9c9d804003a85e80174084f66f0000f0803c080009508000b55b0f69004a61ce2c003608002810078e8800c08000a320350080180800acf00a67080060800ed100d2dc8022081bf2f00018080300800abd26cca0801a081af690005248060092e04100002c802805415c000806eeb4003008002590eef84800a080030196313880443a90f000720f50bc001c01c94400260802063009b68806a0cb2ec0078080070900531c8056080a855000b188148080274d007e48800c08012370b4c30801408136fd00084880e4082044900016080406e676000f00800b0305e50085b27d913c00140800455025a6c8054200f74000401e00c0098,
  0x1324c8006608123370000cc802aac5888001a08110c300094c80460800d2d0065b880184486c800540800565030150808c08003b910c0a8808246a2a401f405419c006a080013713aaa8806c08048e50017a0803008006cd0de6c0830e157e04004e1c1fd8001c0805b670025b081384246e00036080993b00024c8042080116342315080aa01b6d400160802e03000b70800c081f11d0004088056080af3300035c800c483664001c0802ccf000744800c14519400085a637400305af994002401e5a4007608000c11669e080129cc3cc003e6314000154080cb8005c081d405000560835a0817d19000a9c804c204aec00900800761003aa4821836c4e4002208042c502c34080420808be1003bf48042080ab890031c880141b9a7001aa78f1cc016804494400220804eb501675880067053b4001e08052450014a08062057f5c0078,
  0x80047f0031d8806c1f02400010a8bd60000808009ad00ba50804c08a348002c081af9b000c20804e08001bb0b0554802808cb76100003c80a80802c23003ccc803808037df01316c807ca91c4c002401aeec005402dd2c0024080363b014f348008080574d0031b4822e08059170033b8817a050c24008436340401fe032320003a1ce21c00600801b23028284803640000038c8dc08014080560b020ed8805e0801cf3009c0c807e0803307001aa080180cc990004e0800043080024b041b2d400c065d54002a0805c750224b880b4080222b001d40801a08005c945c9dc805a047248000402f3d00086081081700136c801006932400248823cc0036114ff0000e080090502801c804009a7940044080326b001f0480c609bfc0005e080011900f2ac804808000a301e63c802c080036d03a04c8016080021d20fdf0803c080009d080010d020d790030088878002a08004490035ac801e,
  0xbeae78001c08000d308004070655b10006081f23d000084805a7786b00018080035f0fb580803e148d9c002e08003f5bf1288805a16d334004404fa540018080181d0050a481560800b9300e0f080ee26f97c007e08000b308000ef0307f9000c08000c503f2a080120341dc00360808a4100def08050080b39b00b890811e080051505a69c80780d8e040038080044900f8e4805a08001512392a0806a080689f00099c807208004a30248b880ce081117100017c80a0080017f00d2b480660543c000080808f9f0032508058080468b020400811408000b5080040f02d139005401bf90008c0803dcf00114881a82c76d800020814a4f0000d48006223508000408b32f100003080500daf3003006edbf000b20800b570080348108081e8650002ac800e27c98000720800355080040f00568d004608003f10bd7508006080bf0b000a7480aa08006fb014350826e3a5804008c244ba4004008b18e30000548014080251901a54c807e,
  0x80232f00915080800308300018498bc00010080094f0112e0800e113d440030082303b00017c802238652000320bf12c038e1d1ea000f60800f311bd35c800e0810217002ee88018022c48002e01fa3400140dbf44006c081249700098c807808055f300f97c8046084cc27000150802608002419ada1c803c0832dbf00008c80d60815aed002fa083d408003470107a8806c08002810079a08048aa2d3000580c43e000127fa5bc000808008f5001d44800a0800061080010d0340c9001404ad10000608046d30007648004c4d6ac000c0854bb10001a4800eae560800d808024850034a880040805f99002550800e08cc1400160801f97030a988008080002508001c90dc299050a13654c020a08010f31134b0800a855f0c000e0822c370007008004593928000211068400040806c350091a4801808001990a2d2c80ba081aee70000d8800608052c700477c801e080b269002d00802c,
  0x7b8e8004208069bb004ddc80300800355439c2c8080080035f3ae92c80280ad4e401d682f11800220800ceb00966c8008080229d0248b4801201d290003c08001b1707d58803a7e375c003c5f89a4000e2c2af000420251540010080affd0020f480c2081d9510004e880640c6f000036a42bfc001a394660017e08008bd00a35c817608454a50003b880581e6b8801ac080629b000910827a94e7a401046d1c0c004e08004d50223d880280885a8002008007cd05e31880900806475000e68802201abd4001e138ac8003e0803fd30114ec801e063430002e0319d4002a080397d00b940804e080008b2d8c648002080118102b4e080943700c800840800be19d3c5080b00801b590024108190080078b813c30804a0836757000044801c1dbb54003e0823dfd0009c8806a3561e4007e0268080042080074f3ac62c81fe081405900052880b4,
  0x8007db0bb6e8803a1c09a4001a0802c09001a20804c43ce48004a2e7bfc004e0ee348003c0810efb0002e08148b5cc500030080010d0800125026731016a615f1c05ac08025ab002be4804808096a90033dc809c0ad53400120805da300f0388016029b440054090084000602aa08001e616674002008001f300f13480ba03ad48004668733c007408024cd000ddc803a080017508001b707ffe1007eb0388c00920800d8b001700802e080ac5b00102c802a08023e3006570800209b024000a01c2d8008a080025704ee048012080191b031b008012080035f02fe1480960800fa1012630804804a2e00054080012504ab3880a408000c7c0f31080d80800ffd221a80810208003ad02564c877e35c280002c0800823a19338800608001af02f7c480280335040026092c80003408004071d4228802a06bbec00020838e010000408060080014b02a8008004080047f0598988018,
  0x80972b002db480440801337004244802a08006df0f05f0801e080023308003ad009fed004e19bc380022080f88d0003cc8014080470500c87480160e9880003202144c01320756e800649e70f00270080429d000f90819a6d9874011208b25cb000018816a0801b41050474817e078ee80042080d6310003e4801a08051df002ed080184b7400002a0800d2d00c5e4805e080926b000b1080060802e0708a4bc803e03c368006a0802b3304fc5c80ae78988800f808000290a25a8800c01db7000240802add0153c88034080006b08000bf064c810122080026500777480be080083f56b440800808003d10800581003e9100040e218800a808021dd05f2f880cc2d09c002122507cc02b0398274001208001f70611e880200803e0f00de28800a72ddc4001222e2a0005008045e3024400800c0803fbf000ff8805a04d62c00a608009430024a8805a08161f90020f4802ca6abfc00280a472a100000c8062,
  0x80060700f6dc802e1b33c00008071c30003c03ff58007e01a24c003c508b64004208007c9004c40809a5afda400381a525c0054082537900064c8024b3decc004e0d8010000a0802d7107086c8050080800b00400c803c389ac40006135ec80018258bf8000408022e50c67208008d69f70000a5681dc004e0424e000b0250c0001d4080007f08000c1024129047e0800061038ab4800c0688a400063599b8003028ebe8001e320e2c00d202bb48000c0805093025da081d00821cbb0005c0804208011c301e514800c208b14003a08006b9004830c01204974c003208325c90000e880541ae3000016028a4c003003903c00242e9eb4005c0be474000a046320000823c51000341eb9280068080576d0005a8801c344460004e03cce400120802b3f000ae0802a,
  0x80017503f3a880600ae8b8006808006fd19a9f8813c03d0b00158d8d04000940801541269f5880080e588800ba0730240226080024b07909882880805c77002ce8800202f64400120801bf702423080760805441000a8c806e04ddc80018168dd8004605bf4401020447a800ce08027af017bb4804608010f301b5a080aa487b5c00360822f9d000b20809c39f83800ac080040f022290805a0509c4002601aed000360808617014e84809c3a92ac005e080050300795080aa12e08c015c090801900001480e8080025f0a244480f2094ab00006310c54002836e5d400303db00c008404f1dc001e0801e4f000870843237f644004238e0c8003222b17c000a0808717000690800208058ff00cd0c8012080064d007238800c080364f039d1080100a95f000380893a1b00004080220801733004be483f60800c950635d0807a,
  0x808c6f00e1f0801e08009490cb7b48068313bbc0010080004f08000e547769d0018080044301941c801402485c000a08000614bcbb8803c05a0c0004203c12c002a0ec8f800440832bb7000320806408021c7007c3881b6080070908784c843809e5a40024867ccc000e08052c7007768800603853400420808bd9000e38800a04f9d4003c51b79c007208254cf0000d8807e0813c690026ac8026081620700125081540800419955cc881320801a1701b80480bc1af2f4003c0d89940066c15158013e02c56c00340800fad002e8c800801b13c002a08043af029200807e03eecc04f808003d108003fb009645001e084bbdd000268803a08011d70039e480e45bf5e4007408282970009a4801e08004a92410b880100d7f2800120800611154eb4801a08015370dd300803a088a817000084801a0e96c80016969aec001233112800a4080116911d4c0801008017b30332a08054,
  0x80006729363480360816f37001890813808006f70893a0819e0840447000324805008009ef01ca4480061586c801080c948800102a2088002a40eb1c000826b484006609228800100801ead0519a881381b95b8019408010690dce2080463e657400a478566c002a08fb51f00002881840a46d0005c0dd018000c12fb20004808005b3017990802846a340003818f010007801cde0003408013690229f8805c089c41b000040802e08004a300fe4c807267dd0005b404d1280036103dfc001e0f96b000ae08026dd01de94805208000952baeb0803c0800ffb02c2c88006060f54002a081d70b0002b8805a11190c000801ee740016075ac800440600e000280800061054ab08030080333500213080b60800bdd026e6c81b00b01640034092dfc005401afc400325cced0002a04397c0046,
  0x8017770a9cf0803008048470007d08004081b5bd0000a8809608010850010d4802c04c594003c03324400422f81a800040802c9f000840804a080d17d000394804c0803bff005f94819a080357b000560805208019a31865dc800c1119fc00480801c3d0550bc801408006851323148036109d00001e0803d2d00098c80d208d589b000020802a09367ef000014810826bfdc011e080f65300168080500597e002a03523600082026a9c00660800d3f003db0805a08557b9000084811c832f04007098619c005c45f42400280803c17000dec80320363e8003c031ee0005abf678c003c04d36c00ac0800ae703204c805023a43c0076202a7000121114bc00845b9df400b604ab1800c40801ca5000c3080c8080115f001360819808003b3179a1080220801b4100543c8066838c20002602309c002e0808641000498802a15ae3c0054,
  0x80d939000e3c803a09de9000140870edd000028800408001a501f44080540815bab0001c8802c0800557124840801644403c0008080025719a5e4800a0800ab500f270802a0327b4003c084ca6900024c805a08f01c3000030800608009f7002f1c805c75b2540246080119b018fe08136061aac00b4679b54057c33e904000c02d474006e08000e510bb208028081933f0000f080800829927000070801008015971bcb7080240991380078080094d00c468802cd253600040080026b0800337015d2100200802335001ae08076080b52d00015c80200c44b4008a0804c0d000da0804c080017f08004bd01f9390014080455500dfa08024492e380030080235103ef7880d801e008015a080244d0c4a04800e080090734f4f8801008001df6f3df88014084a5f7000050801208008e9340ebc809c080356f002174803a08056f301a1608026032e24015401a25c016a08b52802b00802c8018021ee080044,
  0x273cc003636f7200014081d2ff000dd88142055f8c007804491c0102d6adc001a0080049300d100849648227400c078ce04000e01de18004e08009ad006c2c800c0852afb0002cc805801d55c00080801db700337c80400a2a2c00060800955001c98801811b968003c0800d030687f080624b2e34002405e324005a080326b002ef0802e07851c000e0819b3d00225880f4080d1810073b08020c8b85000420800737d60c7c80ea0801f970cada8802e0808981003da480c201b7480042080a58b002b348022080118d1d31f0815025053000a4090c3800460800a4900fbc480240ed4a4005c0df934001c11169c0036080332b062b6880440806b9500077083000db010029e0273e400c008008bd03105c8074027e740054080018513cf24802a01f0100042047a2c006c3d2b4400168d82680002,
  0x871320007408007e1002578838210ef24018205a0b00028080ff07000a20800e083df15000044804608000b5034a888030080004f03400880a408001eb085bd0809a1df34c000222a038000c08017cb114640802e0802287012e64805608005db04b598804c08001e7ab7020800c039498003008000970b8b78807a0936a400de80e6b8001e081d9cb0000f482700740ec006a0800047079728803cb838300018056ca0011c3d4e2800f0027598000a707eec04ee082857f00017880220802923000fcc80200800557b82cd48022087a49b000090801a08012b3005cbc807208066f500a558801c080100f0027c0806608144950001d4801208001f301b510806c02203800300806a2b0003d88002022ccc0052080095f194eb0801e4a1f840006080078d1fe558800e3f538c001008000c5080024106b2a500060802e5709b6a080180800ceb0608d0808408059b1000f78806c0827bbd000cf08042,
  0x1b7f80048080045d08006f10071290006141a2c004816134c000609b8b00006080566b0004d4801a08b8d00064080d44b0002588266080676f002da4814a024188001c080f0a30008d0812c080001d08d9a8802a52b2940038080085f0096dc804608012b500ebc88008082e8eb0003c8803423c2b0004408003d1065708805401cd0000940800059075a08c03011a6a800025624bc00640805c6f000384835602a2000130594960003e080100307c394801802463400284e9aa4003c080cd5b00087c82cc08087a90020e4805208092bf005970800c08003c70a6908802602bb8c001c08000c1080079d01fa05006c0bd51c003ec68e00001e0a760c002a060d30000604060c001808bcc5700004480520800295c236d0809209937c000404488c0038082f749000104800a1e1fe0006e11c4d400280750e4005c26723c002e,
  0x4c704009c0800c9532def4806c080366100b88c802a85d508004e088ed1500011480d278e59800061a2464003e08000e52a1ed08118038220014a3ec0c4002608056750008808084080006d08000a326bb290052080b111004374804808178bb00015c80140801af3058234802808ee8d3000024800e08002690199d0801610b0e4026a0801a3f0256b0800208007bb00652c80366c134000240307280094a36e90001a01c964017a0d8c6804b6080035f0800373007605000a08001b700ab788014080197907240080101328a000360806ae7000edc8036080051501573880e608101bd00263c8012080092504067880040800e270235b080a471016800180800a21001a98802e01fdf4002008005db00373c800a08013df3d3b7881100800623086f088288078f28004608009d90605f4808409e4e3100000c80480800f0b212f7c804408bb5950000448136084c3250002a0800c08000f17a5218801a79ff040016,
  0x9c77bb00001c80043ee68c0002080a0f30003a0800408009717f92d880247d03d000064bab54008c096c1c0018080da0b000194804035598c000608013f30032d080120366fc00420637f800a2084aee10001a4801821ae0c0092081d9e9000910804e0f725c00060805e07002518802403f200003a08001a307c554803c03540c003c081612100048c8066080038b3a20f0800808594b3000040802803f21000aa138f34014a0abed7f00000883ea35578c00a2928a50002e276aec00780877b010001148014080103f0ad0cc8022098a480048080136703dfc880680ee38800220823a0d000144800610d5c8000c08000a393bbb0800e03565400d8085c3c00a808002ef00577481b00e6bcc000c0805c47002efc80ee08003c72fe68080960804adb0071ac802c09a594018c01a1bc0028080e93b004164801803bb740054,
  0x28944001a080591b016898802e080e5210068c480c009b8e7500000c806c08196970003fc8066080003d08000971377a9004408008e9151030802208013ff03ccfc80180637d4009073f434008a08008ad0136c8801808d3780018080448f0028688006c9db54004e082d5bd000060800815a810004e050cfc01fe080f93b00047880f6080092f00232c85bc0f71dc003c0805707001c8c802605bdb00034c9700800260803a6d066b84800c08000e32e27e4800a080009d08003cb0313510008756520001c0801247056a788002080132d00ce5480585d59c400720814c6f0005d0800c080b7910003d880800fe88800a608031210011ac80680800da300766c800a32adc80008bec23800224cfa94009c080079f013fec800c0800e3501ab74804402bfac000408004bd080082700338500300803c1100f4148006080c34700505880e61cd41c0096080092b0cd6f0825c08001b702dfd8805612e53404b0,
  0x8031390109c8800e0800a1f001cc4803a0801fbb0564a880020839c130004fc803a065460001a039694000c080045d2746c4802a2e40c0001e08031c700b8dc804e080037766a918800c082bfa900011082e608019490d97ac800e0800ef90018e880420821ab50000ac803c02a82c00b21ae338005c0801bc50026f082d0a64b70040202caec0022080005902afd8802408135b3001860801208c3d6f0000548006081ff9d000330800812cd60003a1d400c002a01be2800080801aff1860c8c0460802965000a8c804e6d9da0003208000b5209ddc80460d6c50000e08056390004348016080217d00a908801808008bf0fca98800c0800cf73f3720801e080ba25006f54800c080094d0021cc80140800c31002b54800c40c4d400780dc61c044208002c50053b8804a04c9c4014401f6b402d692d590001808022030011e0802a0baac4000a080006508002ef02dee900120800455040b248024,
  0x8a68fd00002880840800ae7031a5080c60ad32c00e8085b87d00009c80f208055e70004f08096080015b5e3b2c810030a14c0116080038f014af880521721f4050c0801f01054c6480de0807af50016c0800a4060a4002410000c50b0ff4800c080009508001cf02201500d2080193110bee8801205274c006e1a4cf8000a02880c004a0800f4f029480808808001f7019d7080183e4fc000da081702d0010dc808e0b64f000863782fc005a083540500035080e8080000d0800185467ee10014630da80016080008b3673bc8030080183700387c806c01ef84006e08015b5001a7880100814ce70018a8800e080a039000c648048080089f0301c4807605b44001e0080ebfd002a0082dc031b78017a08064db000e64801a08003130199a0804e080189d013ab480060883a8003603ecd400064800002859bd0c0361c93e400c008011150189a480c403152400a808001e700a1c4802009ab07f000014800a,
  0x8014bd1c9aa88022080073700498c8008c32c5c002a0802e010100d0804c046ed8001242405c007e243f48006819d5d8003c833a70001801e020001e2595dc009c080acbd003734804208134ff003388809c9d0fd000360361fc03762bf818013a0800d55048c9480220aab20000608008233ddebc802c2611c4006408001910092ac80020801ab102963080489c7f60002a04e85c000a0802ae30050b8800e0801f49115654804837498400340803379002a2483e008234c700007c811e080d8290008e8800c0824313000150803c5d5f5800240800ac1077670803e08008db019e74801e0816b170003988022082008d00090c803803b5c40012047d40000433cdc8002a084ae79000324805a0918823000030801a08002e3005014803c08387a300008c80045beb9400182ccc4c0002080090762a0e8803c0800b11c4b8f080305f4110000c,
  0x80125f04cc248010080219500252c801e28dad8001a34e94c01080c082c0330086627700007480f419050c003608001c1450810814a08024d9019314804e0fa8c0000c0801d39049b78802a06e37c000601f8d8001e0801d7d01f6448014128f5400724d3b0000249dff58003649b41c000a3dae08001e08002ef00ae6c80780800c418c307c809e0800b512dd0f0809c080074f00dd08804008015c5010668802a26e914003201f820004059eda000680800f5300277082e228765c000409796dd00000c8030d29bac000806d844002ad89980001c0800043080009d046759006e093b187000014800a08003f501aec8842c08003cb054c008138084b70001808f26e9000060803c0806f9d004bd880320806c2b001a248006080035b05b9788066373c24003a51ac9801d045513800ee080296f000f6c801a08001cd0566d8802a080010f04d65c801e,
  0x67c2a00028985f500024dbf64800b6028c1c0028429fb400120800c9d3a1dd8807e5aca140006080009d080091d01da610008080006b026090801e0801c8d001b34800cb22014004601ec30014404a29804400306f800104c90380020844018000c1c4a70001c07bc7800660800a49011ba4801a0ea728001e82150c0018080206514564c801c081565b0000b480540804f25001b54801a191338005e044b2c0050048e8c002e03a20000c00803d9d002880803209427c0066022af0007808007cd0f5c6080d00255c00230196e2000ca08016750018e4804ad9a2b8009a02cdfc001a080574d004eb081262bae3c029e08fe7430000188170096cf80046080017503e01c8026080187f0102b0807c0800013552fd880200800fa3000e98800a0803f3d0005948044babccc001c080cac900198c8020,
  0x800f5312c9d88032080003d202fc4820a75d3f0004202fdf4007201ecc800160809f89004cbc8030080097100f624808a0800029080011b347cb9005014d778001c1000017214830801e08031610049a480660800527078348804a080ed5900011c8168080024b00a324814e68560800183480480002b4cb6c0024090b5870000148016080629f00222080e408c6b800020800c0b001d84807003ce9400ae08040bd0014e88230081ec4700009880162d954c006602c64000f00800acf03c7e0801a0b7f9c3000004802208000bf039018803ccd8f3000081f64e000960800fa701322c8016090f5f7000018800609a763b00000c80180801e13001584806208856800280801337057be8802c08072cb003d6080be0d653c024e0805383016b2882c4266540001c08044a5006d38800e01c384001e08001cf080033701fc9100220607740018080042700f90c801a115a78031608a57c00fe,
  0x5f78fc000a08006071c01e8813408000b37619c081b003aae00010399840003c7051680096132d8c000c080004908002f9195565003002e9bc000e676468002a07a834004008005cf19632c802c08046d504985c821008b913700001484ce08003f50163a0801608003c7080065b007f8d005a5e0d40003e08009a901b6a480100800f1700a2e4802a0800a6f1bad70801e28782c0008080014b0800167011abd001c0871a85000054801801e18c00500ad84c001c086823700003c80e46ce60400500815fa100061c800a080083347e51880180875e2f0001988030080115f0a21988018080052f002bf8803c08008050039f0805408005e70edb2880360be32c00f010be64005008007cd01865c806601d770001e11afd4002208016af10d6d080b00bda9002c40b6f18034e0ffbbc00460806785000420801a051c8c009a053478000c5bcb60000e08029d701ec8c802e,
  0x1952b8021808007c9003f9880460800ce50086c48014080011508006230103250046080160f00c558805c85f100003a03512400b4083c22f0003fc814c08071fb00020c800a463998027606348c00aa0700e8000a0ccda4007408002a1022e048006080095f39fb30800a081330f00366c8032080064d004c588010c32c88008008034f10010e880284c6ae8000e06f51400b2137a1800fc080055d53d0f0809208020ff1255dc81f60369c0002c080b1f5000d8880601be4280034081bce30000c0801e080006dbb55c480142ff23c004e08015411ce1c080b4cb7b18009a136ee401406324ec001208006fd021b00802a1bae4c0022100003d98aac8802408012bf0046e0805408171df000498803624b0dc004e08001df2762d0801408001f31655a880482abbe800060c08e40028083c9710004d480f008000bf024ad4806e0894069000020801e088976b00010c8054,
  0x80004911dfa88080357c08000c080002b496700800a080148d0013bc80060994e0006e07f13c00a608030fb00e658801a0801c4f1854d485a071983c032e0800551005718800e08393bf0000748060082869700083c8076080064d12852080121aa144000808017d5080cbc80288eac1c00060a347000623a6dec000c0811b210014bc804027da340032080094902677080b80800a3900ff6080061d4114000e070d3800100715380096080ba7d0001ec802c4efe240058068a9c00b40459fc001808002a139dd4c8062a63a78000a024fe40006046ba800c2580c240292044ac00170b55aa002b208073c900626c806408008db02012480060739080008071e180024081c83d0004d08042024f14001011edc400308bc35c003608433c700012080240a04b80236199b5c00240858bad000064805e,
  0x8010930016e080020dd374011806d614000c0800cf100d1dc803250ae50000c080040fdc11c880dc080074b465420814008004491241e08006032f3c002243da300050072eb001e02475d002b008004bd043950801a08009350e19d480c00800d8b01fe8c800ccd47d4001c05060400781ec594006808112b70001ac80460800025080002f077a0101620800449028aac8054080015b03c84c801a08003b9078c20813607ce9c000e03c63800341c263000320805f77016b1480221076b800060876a59000024801e0800115010f8083205ea0c0038e091b9c0008080183500c0d480060800fa701c6188066760e1c00b208008bd017e38802a7f362c006601bf7800620823657000eec8018220d0c000a080016101cb308024080058f08006f7003b8900180373c80132088a28300003c804405794c00100802c930057fc802410836c005a0804d8d005910800c,
  0x80244d0311f480240198840020b649bc000c08047b100049480ea8221d800c40809ff500027081040804b6500cec8835a0805dad004cfc802e0805077002958801877e84800124483ec00840800e8709fedc803808016130233e4802208016d31c2eb8800208335e300016c802e0800a8b0038b8819e080232f00144c80140801e3d0e1fa4801e01ffe80004080132700a620800206eb04004e02b58001120801877232c1480f80814ad9000ab480760800b5d017b80802008000710763408028591a500026080222506932c80700800bcb00155480b402afe4006608001af0ae870814602b8ac004c08015c1001c1482d608d54001e217f3ec001c086a79f00003c80020803e05005d40801e080997d00160c803002289400120802f83076600800c4010c8005808019db011fe8803e082e0c1000064810e0800bcf016b20809a01a9940030080c2bd00057c80f6081c30f0002a0819a0877fed0001948046,
  0x8003716a056080420808a5f002544801808001bb08004a3008d3d000e0808f2d00859080241cef2800100800223080035f007a59000c08000616b2cb0802408016ed0da8f8800e76097c000a080031d8be978800c0801e2f000e40805a08117a900015c80e606d640004604da0c00062f6a48004e086ca2b00002480660954c000120807ce5007adc805a08416990001c8800603bd840050080106900198480fa08059170140b8800eabaf3c02a40411240042080063db4aaa080cc11e2d800ec08005d100703081b61d3474009a65f1f001e809b78000280800295006810801204431c00505854c401f80809b2f002af4800c02979400280800119143e8c80780268ec0032080177b038fc0805e429b34007262aae0000208001cd02ea0c80ba9db0e8021c08039eb0007d0800408001a30800355015409004e08008cb0049bc801e08156c7000510802a062f1c0060080120d10bb348018,
  0x80438b0071c480020a6760005a083db9100050c802212e1d8002011fcd8001c086422500003080500800f0b00c9708034080025f1e5e38800e08971a100002c805804eaa40008080013308001cd03738500c68fdd00004c756f180050080017f01415880120808ed301171480420800d8b00ae20825065b08000c00801645018f008390048960030008001dfbf8da080e4052698003e080e61100034c801e0804d33011a20800c080a2d7001c28801c08018e50123f0802401bd38001e080cf370019a4800e01ee9000300802a65015c70802a01cf640006080095900ad308024158ba8000408001f30125a0801a0801a510287d4800602d6e00018080194501bcd0800a095184003208008ef00f3c88022080899b00075c806e080205100302880d808000f108001750149c9004008006112334188056080c037000c4c811e0801ecb013ec0804404d10805a00c7ec801ec203d20001eb6515c0022,
  0x1e582c0006111d08001a080021d06638c80120800edb0047608018080b82700b150806ca0755800ca2b665c0032365aa0003a080010f02a24c80201c55bc004609f2a000840800f4f587718800605a99c000e081950100025084d4115af803c0080094f00bd3880348590200056081186d00050c806a080a987002fa080180802b6f0026d080b4080631d00979880020800ac100f6048040080af57002acc8014d552cc000a0800665052578802c0801aff001730805a021e5c00060811bfd0015b0803a192624000c08001d300933c801e0fbb68003608001eb00ed9c803608040b10005d080325a06ac001008008f5065d0c8006080a80b00030080300800053132d2080d408375530001a8807c08005d101e60080320c195400040255cc002a12bdc0003c08001df0f0dc880cc0800097080029301959100de08ba5d500003c87023f2b50001808001611a54408002080189d004de480ac,
  0x8021b508b5f08006068b4400420800c251f42808086080332b00aae4812c61e5840046080fdb7000390808a0800d3f0862448014054e4401380b770b9000004801808006850091c4800c01bbfc001808bc9c001006cf0c01da0c46c80474080013311f250800607911c002cad79a4002ea5a410003e0801a7d1b417480c672765800d208052450271dc802808027a70233ac8030084f1e900026481282e274c003008016c301a354803a082d0bf0004b0807254b574003c118464002402619c009e02c690000cc0fb98001c659340003e083797b00017c800c08008ef0eeae48010282c540042080179f00dc98802403714000c80826b7f000af086ba025894000a080163d007f68803c08092ab0077708006080f8590000e4804208021e50008a080540800119043de8808c1b7220002e3a457400bc130094004c096ac5d0000248078,
  0x206a1400102aa95c001a080877100beb880280800fb3012e88803c043140001a1308bc000a708708004834594801b00d4ad8001e0250ec01dc089db5b00008c815656a3f801f208019790033f4803408087a100c21c80ba028ba800900800aa910bd6880b47f7b20001e0650640104037b8c004e08000d311fbc0800a080091d83b4f480a244a7980030081352f0002588002080ee19000ea4801e0801b47048e78803008019cf003bd880160702fc003e08010f10014c0802e1faacc00a46a55b400e20801c2b003138804a080082302e3848024972d04017a244e6803ba0800d550296ec82447e7af40062080107b40c9788004a539c000ea92efa4003e01b2b0004e110744000a080028117d6c0806010290000e4080025f0eeb7880800823bb70001b8805e080015101308c80183a5b94001461612c000a,
  0x8009555037f0802a080b38100017480a8080ecd7006e6481700801f6700097c8052080033d022038807202631c00446ea2d4007e08120d3002780804210accc0004080018503fc8480680804417016654821408022090009cc80720800b99046068812c080040f5a8c4083ecaf902800120902cc0036080067f0027e8802e080ceed005dfc807812008400201206d400300fd6240004080062f38835c802643ea28003a07272c00305bfa64005c08d7ac007c260f7c003808085a3004c7c805e0801633001968815c0805c0500081080380801ead006340809603641c007e08ab57b00003881300800e59002208815ec8f7a4007e05200001aa0800a133d205c82bc0800bc30438b4800202fb30007684f4a40002031040002e39507c000e0d7c68007e473f5c002e080138102d8d0803c0808335001a28807ebc4abc000e086979f0001608102,
  0x39f10005e0800b150b6d84800208015830013d0813250f10400480802bfd01300c82e608c11db0000908632d934ec0012080e159003a58801608085d3001be4801801d604000608004a90ae060801e02637c00087864340046095ec8002c08e0f41000070802e08004eb8d6fb4800e0215c800a808379800645c832000509e4f80001604a0f4005c1ef3c4003a08010930166c88030080afbb005118800806ab3800600801279005f088358148ea8003e050134009c080049d93055c8004089a9db0000248002080269f01c01880e46d3dc0017a080b215000f1482dc055e140028080134f1597a480327d88a00024080115f06bdb880a0082ff80014b0a2f0008e155f7c0026084da800642f4d800024080b91b00082880120624540030cace84001808044ab003984807e080754d00ead8802a0801d09003ccc8012,
  0x802263145b1c80220806d9900517880140355d0008e08008f9002694804e12b748007e554bbc000c0b0d9c000e08002950086788036080244106c92c801856835400781459dc008e080594b001200801209107400440d9bd4008e080457f0246d8813408edc5f000050800a0808663003f848032081ec4f000208800a080037703b40c807808004273be6ec8068080051708005c90040cd002e740ce8006608038ff005e2c825a03fc0800880801aad00133883ba8c6c4c010844481c002c036964003008001af06a6e4800a4ce438002a08006d341b5fc80424e333000563a281400240814503000244800a0800f59009c18800e02648c00126586b8005225bf2400240636b4013808010b1002964804208006070263e8800c08000fb02ab7080180802ec3000c008050095ea000720800977010a6c800c0809bdd004d6c80700800eed0097bc8012080027726bce08008,
  0x436a40001e0800ad98f6f9480240883237000024801a0818f9b0004188004080079d06cf00801808000f1080017f05349100e641d0940096722528039408159950025b0803608006cd76d154801a3914f000180cb4e0019c08f1d7d00001880243c41a0007208001a5030984837a5e3888005802e0c8003808013f9001fa8801008bf0a500001880064a3a6c00087281bc003604fb40000a0a3404001a08085ff000418802a063ca40064080172308a8f4804402054c0016080017500c0a8801e04329c000e1573f000a6045dbc000c93956400120502f8003e01dfcc0024080478300b53c809602a358002223591401200800b7b1873ec833e0813b2900011883e20811e93001d34806e4634780010080002f0eb3988014025670003432e248000208001d300e584806c089cbdb0000c4801c08000e9012c3c806813e5a40054,
  0x485a8037c18db0000380805cf9010df0800608024c5002a7c800408002a508005ab00867d0092083336b000358801c0803a000421684a4005a08004cfa3dcb880025dd48c003632168800300802275003e38802e60aadc005608001e7063fd080041c8558000c110fd0000ebeb79c00280813d15000c8481620844bcd0000c080141462d8000408031c70248708078b1d62000f05ab1c001c8088317300003080902f829000060805617006f24800e05c668001c08003e586ae708122b72fb4004805b604000c02c3a4002808006f72d720c80620460100048042760014806c450018e080114514b9b4834c080448300e7fc800e0d67c00034069f7801263391d4014608000b308000c1707381005416fad8003c1f0de0001c09f04e9000018805608065fb00178c80166a4eb000020c9e84003c387f44000a,
  0x82c70d00035c80fa08009352325308054081df89000f18801a0b7a0c0064080006703744c80980b092c00d808212db00025c80340735b40014081a75b0000dc801241b238002e29175c006c0801ba7007ee480c60801bd1010e78832c510160001c023208002c0802b3d00ff1080300800e570032b0806a90ecc4001e19e12000240e0e08023408006ad2b7df081380805f630003c0800808004cd867d308024cf7e580030082980300005880f67440c4001820fe24004608008cb0043e0801e08000fb011c04800234fba0010e06946c00121dd0a0003a0800a9796b4b4804a0800f951f6f88803c01a2600148080653900c090804e080035507397480d40db7ac00821570c80032020164002a036a3000180e716000040c31f8000608003f500f45c802c99890c000a08008f9008b208060411420002c0816705000ab88288,
  0x309e9803a650808c0092081a0ad000d78844a08070a50019c48010025c14000c0823e67000ce4800208013690969f8800c10c8d000240e4778002208013f3004314800608039cd00142880bc080009d146da0802e2d7cd4001e0898be50000d880180be4e8009008024190066d8807808014450026888002055fe400541652d4001e0800685002920800c048148049c0249f000542900280054080043f3660c08042080496901776c8086080ebd5001210801813b680001008ef05d0000608054080549d00031880265760d4002204d0b8005408011e7041b80805a0d842c02160b8e60002a74e944001208041ab0028988050c2354800124a50c4003608061e10005a88012072fa400160c9828013408007eb03f1c0802a1c8b3c0046080031d0ec6a0802c01bb180034080d1170005a080680d7ed001c608032f9000bac8110,
  0x80008908002830b04b500120807aed0099a8840806c8b80072080047f1e38dc800e3f7b98007008001b108001eb01add9001201ea2c0024081e39b0007a4800e0801a031126708028080007f080022d05a1810048080013d0ba450802a1b099c00020806cfd000268803c0800593009520806c0800905017648800c98e9d000c60c4fdc00280813d2f00018c805c080433900226c800651cf70003c08096a1000208835a08000c101801c859a08099af000fb08006bfb29400220809575006de0800604712400aad7858000106596a0001a02ce34001c0800bb94ea2e4804208014e71ffcb0805a095392b00000c80a80800a57005ea480080820dc0090080028302be74802808129430007ec801811eddc001e08000ad080028d03a68100387b6f50000a0e23bc003803cd34000a1f510800840c8d30011608102130001cc80dc080092f01863c80200801d210357f4800a08000bf08000e33d2e29001a19a6d4007e,
  0x8d9bd300003c800e035270001c087530d0000d8806008091f9001938800c0800ab5006540804e080051baef1bc80920800935006280809aa3cfa4011a08003d10f63d8800e0820a2900102480180803cc701b794809608045410020e0805a08043c70022fc803493b3f400ae084b0c500019880f611e734003008000fb1805ac80380802fc3000814800608752c30000a080c625e55c00c408001e7014f4c8380080720700283c825002217c0140080079d002c14803a080013707cb78801e0800b23001644808004978400040800a9f0383048024080c1c300018c80020947523000028802202a4d4001a08078d3004b5080162dd194004208013570015008020080321d00b540807808008bd04f51082204c8f30002c0a05f8002274aa8c0060080f67f0007a4801804b114002019270c003608088f30003b880fc0801877011c60800a0809e51006b1c800e08005ab0035f08046080033d00a77c800e3e24d8008e,
  0x8026530072dc80c40805435001d1c80c00803dbb0030fc800ec63958002294e6e40006080026900a068800e44a36400060821c31001250801c0932280008080169f006fb88096b7dacc008e9d8480002a080031d03fc0c806e0808fef000310809c0802ec30113c8804e100444023a0800c0712966885640f7f4000d20801f1b003fc4802e02a9c0006007b480000e080163304cdd4801c15da1c0048080035f007464801e073c200060080089f001fe0801ea7664c0032100006d25990080040800b650102a8803605b884001e0f40500024080001d08001614974a900540b20e00038ca48900078c0d6000096082b8d90003bc80044257b4007e2ba85000bc100b8800a00803cdf00f67880420809635000ad4807e0801e07080178802617198c004ccea5c4004a05572002b883657000dc080546100058881940806ae100257080b2,
  0x26eee4006e080002b080004f0b07e100100456000068080217d0033508024367c480064080022308002830389a1003c586218005a084f6c000e0aec38002e1c7fdc001e08006071a4b4080360806191000444808c1b6f14000608004250a7170805e08003df0227c4801e08000b302cec88060083ebf900007880fe0e5384007e0800067080010f1a9001034865fdb004142178b8012608d6d4006407365c003cd8456c00540d3ac40048a3220400240801a7b00954c806261097800040800577004d10801e080055d13c47c807e068b0800180800709159c788026724bc4000c1606c4001c0801ff3002bd480a40a37e400220845c23000420804a7fe4ac011819569c0008082d19700006480ca08003774853b883181b5f2800cc32b29003540800a630527888002542764000a0801de1044a90801a085b8d100005c8048080025906802480c0,
  0x805243002cd4801008020ab0008348062258518002e01fadc00440beb94004603430800380737d8000c08000290652c080ac08039af0270488032c46de4002aa9ae3001d408005a700513882da07d57400a2080055d2d3c308014080658f0017f8802208c0f6b000024800e080023b91c9e88076090d01b00003c802c09320c00240816d8d0003d480540800b9b03d294802e0800fd9012318804e0496d4002a029fb800440802065005900803c08003710468f8802a227a040058080427300057c80600a3545300000c8044040acc00dc0800b93332274811008018d700e1ec813218e2000082080e657002184802c08043a9000d94804c0347c4001e063ab0000c13f9c8003202d9bc006a080490d000a80819aa2e834026203076802409df03800ea0b4da4004808021f50061bc80081d846c000a2a1080000e08027a70018448034,
  0x8007eb54d7f4800612f4c8001a0a553c0012080082300fd40800c0947c8003c03ead0000c080080f0169488060080c64f001408801e080075700eddc800c03dc0c006c15fe5402f289f448003c0805a85016b90819201d454013a0a5f8ef0000088202b9bc140044c51764002a08003a93069888006029864002a0801bd7000a7880182dc0e80036129b2400164ff290018884bd20000a4c69d4006e034bb0002a0800c07013324803c094b5c00c403a94400129e1708002a5e1e7400260800c25002678802a025c2400122128a0006a0612fc004243636800a4059f80022008002d70054c08050146de0000a0807de90074ac846a08020c308648882bc0255c0000603acd4000e0816169000e1880100823a5b00130880308b5f18001208000350d2ce4802001a224000c,
  0x3c1af0007645b3ac00182bffec0012092d9000d41335e800420814def0002bc800a08263b9000870800e3a57c400182d18bc005a861110008208026c30013a4806003d2cc023a781db8023408006d303c75084820801639002da4800608000df545aa080100800b577e7e00801a031ed4001e227ef0003c08008f50052a8806465103000260800dff01972c80600800d3f6849ac80d0080655300069c801e08016b5013f98804808001c10201188050187aa8001208045bb0011fc80100de36c0042217e90001e1970dc001a0801231002300809a0811d83003774807e0800883022dd080300809a7500201080c207654c0286148c2000149ecf08040608046d500ecac80fc080010d0bde348168080016f179454800803f74c00100801a0516dd2480780801ec1037a94803c080285b00e97c800e22ad70002a08038a700058c801831984c0004,
  0x9682400540802f4d05f5fc801e2f91e0011e061a64002c0900e7900001c8042080112d001628803c080944b001d5080040800fb31d6448805a0803059008f4c809c0945b7100000c8008238fcc000a080006d0f6ee880600a0d28000c4d6ca00224133318007e080033505ef1c81c00445a400120809e3b000168805c3038c0001608007e1003a4480141a9804004608d31b3000060801a23242c004e02d2f0001608007ed00425480a8640cec01640807d39001aec800603e6c00084611dc8002808003f1101b38802008020ab0006e880cc33c0500004080fc7900013880240e3040002a08032c907f65c802008057a9005224803009f31c06100807a7d00117c80a20800b9355d7488006080030502fdb4806e098f800078080748d000cd080900800481005b70809c0817bcf00075880de081374d0029e4803008009250035d4800a030408001202e854004a,
  0x80193300135c8042080007f0800199339589000e2e904c001208001cd021b38807058eca800060811923002acc8006080013d03360080a813e9f0000c0800e2f0014e8807409a150000c0814053000608803c041ea000be058f7400240804549001cbc801e08001156b676080540802eb70319f88006c785dc000c618a14002a5f700000324cdb9c0078080089b01afe482e00804ed70103a4807eda607000183b8740023a080385705400c834a0800853002648800a080055d0168b480780803325003da48008212d9400480800a8b033b6c8018788e0c00b8080045d0088ec8054080049d095f0480120802fab0005288008172b28007e100d440004080094d4e50c4801a097da870000208060630a600004080051500979880681c3f2800de01c80401720613c800680800ac10014a88040090e02b000048805a0802c57002304843e219018002c080e9330003508006,
  0x8002dd0158e8829008361ed000058802e080bc03007cec801208002813c14e8805608227a70003dc83a208007bb0038d881085e359801320800fa102e8bc800a639e1000120d4cf400260800089067fc0801803c110001c0806409000b88805a13e59400240838bc000635b4d0003c080658d008ec88024455d30001808001b701e7208050080d2a30037408024082f1eb0000c8805858b43800b608019db00094c802a08016932ec4688058080044f02aeb880c0a2bb6800300ac878003203d8ec01a83fcf9c054208001750fadc080dc933f78000c08112e5001b908014126ec8000609620c0028033ffc0090080052f08007bb002eed002a0802719016848801208006550224948056080413b00195880160b4924003c0a8354001e0800dd300d72880360800c5f048534805008001d300d0cc80900a63f400de0da3e000040b06e8003208001fd1b16b4801c,
  0x1f7d0c014021c2840090080041b1346cc817827a53c001408006bbc6df6c8004b64894014604dfc0000613a50403c407d4e40002080083f01f0b8800408047fb000720804216cca4006e0802c93018c408018080013308002bd015d91003a124d1c008a08044ab00796881406b9f68003c082370004005c5b0001208000a3053db48062080009708000e30274e9001e080074b00233c8040088f52d0000cc80380808acb00ef7480642481b400020705b0004608004cf0409ec803808006a30089b4802e08003f5a6ea98822e08019930052d4800c08000ad037644808c06148400ba080df010030e88030081f79b000d18801608043f904a2a480140804859021d7c8066080451301edb8800ac3333c002442923400143a1654001608012711f3f38807a0801597003f8c801c021534005408000a7065bd48042200670011003565000d008016eb08f250809e08002cf080042d0054650046,
  0xe918400060815db1002fb880140800101797b008028542af000600d1eb0005608009e301b904804610e258000c0801381001ce0806608002bd797694806008000c5018024803236fb5000047e65b8001a046a3c003c0b79940018080149f15b7bc8054c395a400463cb7d800060800fe95dcc5480140828f1f00007c805802ec74009e7121180028065a18005461f6800038080002b080006523843100161e49740026080128f0043a880780804cf1006a18804853438803f0080368b00197882700227a8005e08073df008b14802a02677800980752980132031e44016803f484001601df8800185df888001e05636400146aa05c000608f7ecd000028803a0805c0900105c800c0804bd90174e4801e0800455064b9080180249600014080017f02d748801c080006b080008907a7c10030ad5f2001ec08001cf36e6e8807e,
  0x8c933b000060805a106674003e80e8d00078080ed6500020083ac0eb338001808012af0156d8804808000a7028de8806c07e3f0001801a52000200803c7102d8e0801802bf9000663ed53c003008004e1037754805408084c00280802e790046d48048262fbc00ae08072a300066082041a2608000843d4e8003a10a0f4023a0800b3f0538e080d4040748009c0800853007e8080ae04383400600808423000cec816c08009a303ffe482c4080aced006edc801840c08c0030080013d37baec802024418c0006196298007c08190f7000150800e0a29ec009608497b10000f880400800d0f00f46880028d28ac0006232a080022083272f0000cc8044083f1630002ec80600477f401140800a9900658480180949d7f00002c800a0801d4b0a6aa080d20a841400a45f33d40354088ad5d0000448006318440049c3939d8002a,
  0x66ad64006ebba378000a04815c0284079cf4033a0800d3f0bba5882c00888e8001e08002a5007414801c662f6400120800577092e50803008007790041d0804a0c78f4000a08967550000188042239f34004a08002a1023710801e01b5cc001005ee54010e0800b15028c38803e043ef400b808012b90037ec800602b980008c17ec88009008001f300711880a8072f080010511248003808115190003f8801c080074567a73080500809e51004c308028019d40002618a90c0106b411b800380802629059db8850a0801d7d003484801e0a0c03500000880180802ce90068f880b408d2407000070807e08015c500970c800a25b78000ba06fb4c00061d01000066a7e53c000608004070135a8802c0a50ddb000010801c08001c100fbb8820c080028dca2580816603939c00600800b0398b4f480600286140018ba1c2c0072,
  0x803367002a0081b8081e4750006d080d008003c7478e3080140804f1900045880100801051090258801a069b9c001c080201102436c805a365568000c080b4f7002b50801210823400061470c0000e1ef00400a2083a8d70003a080421d66a400180968bc005408003d108003f1005eb50016dba4e8002c24c800009a10001250278ac80660800cb926160080200858a270001c0822871fe1000d023dab0055a04274c001608c4f000060800925002094802a08d0a41000030808a0260ac005a080122b0034f8805449bea000080199f00010081d93f000450807838000037c6d00800e08013d9086cd480300804ccd0009c4803604df18001e05518c001026703c005007cb8c00ac08013370e5044804e0809793003b8880320800eed0055b4800a086670f0000f080360800737005c34806006edfc002c01ae9c00060800095059ce0801608053db000ad48030,
  0x801949027b5080181e04000046a4643c0014080128f0a586c800a0800a85007188801e0800fd904bedc80084896c400062a136000640806fb501a3b88002080d549007f9480ae08001cdb775888030080058f076168800c0825763000740803a0703bc00240baf240006080010d01f2a8800eb73c1c0054086ddab0001c4800a080011b036a20803097af40010807665000e608000c70acccc81980807a650008cc85bc0fc3b40158080597b01112c804008024bb00084c802c1f6064001c01d394001208001eb0149e88048302898002a1bba3c001208045050004b0800808027190c61c0800c03c938005e3705cc004a030d8800240804243017e70801005b5900044080017f00a56880720666dc00e80800761001ee480ec0800a67003764804864f62400120824445000668823a1c3e14036a0640e000140802e85068cd880400382c8009c,
  0x4c08740048080022300af54801e0f860000420d171c00824ebbf8030608031f701f0bc80620800133080016f01880900fa0800ddb0b7ffc80780d6e840002037e4000303e9fe0004e080753b01612c80a00800ae526ccdc801444f1340006b79110008a0802b4b001094803c083134006c09b8d850000148036080010d2b0d80803ca85e280006a2a5bc019815952c02e04f784400080801c27008f9c80122258f800700800a81a016e88014b81e70000ad7340c001201b3780062080f4af0003bc80720800d2100367080120634340004080204d001b0c80060800377031a88803039de78003e0802807002ddc8046080060d03db30801e37cb84017c0254a4001e41852000b408055070005788066081caa50000bc8034080017506bba480d8cd9e0c04e208b1ccd00005081060800985602d9c813eb616d80062084a4eb00037c802a,
  0x800a9300881880c019b908000c0800de7013f00803a039b04008a244578000c0800d8d5b67a0804208009c70683c4809808000890a454c801c041724000e08151e5000d88806c080006b66328080a0080004f0800599038f4100b40a79b800a404153000d808020e30033e0837808001bb04a9b0807e76a8ac0078080657d00238480228772c000060a4d9c0026080146b0037588118080035f025488801e589e84006e4cb220002808000610b2b30801e1afea4007a0265a0004c0800e5d003048802a08d3ff100002480500802203000704812c1310e4015a0803653001c38807a0801a89053b9c803408012df07224c800c080a7d10002dc8042100002995a15080e00805f11004670808208383a500006c817c07b2e4006a080010f231180839012576000c008000e90124e0802401a2980026076364002e351d500024478f380026080050905f3148046100004f0800065050d310002,
  0x80cf8900204c800802cf24002205ad68003608000c108002870db265001808008e1188f34802a080046303181880548ac810003e0800409003a3480580a97c8900000c8048080030144febc80a81a187c003e773a5801fe1d34f403b8080030502fc6480f808915c00309e6354007c0bd75c002408053ff016a0480060819115000480808c0801e8900d8088076080283100753c80020477c80010080134301ebb8803219193c003c0252ec010208013df001aa8800a20a3240018a33d94000c08da5c001a4e711800904e5e480004566340003e0867b890000dc80f4080bf6b00014480aa05b178004c630c9000c60800bf54d0c9481ee08067450012f883dc08000e301f77080fe08049e50035448018026b7c006a0815ae100081080140908233000058800408022b70518a080060808c53005004803814a44c001c049ac400de116f70008c,
  0xa03bf0011a56ee0c01500802e010008ac848808023c50317cc800c0d7d14003a0800f47183c6080080827b0002208012fd03a3bc806e01e61000ee0800bcf00819c80142b341401c608022db0058e0800608c4ab700003c8050026ffc001208006ad0c0f5080540ca588004808521170001488028036fa8003002fe98001408022870811c0802808002e701a010803e041a9400360813171000788802227645c0024171c8400320800b29077be8807808ee1db000068801613383c002a53d558005a33a8cc003e05c908046e0828ca900007483943e7e1c000e0819e67001e588048080009d01c77880460803ab70354e4800e080012501fee080580803c43001530805c08010a300ff68802408001610800191131f51001c7b0528000208016b502fbfc801ccb6a6c0002080055d00d1d8804008041b700cbb8801808000fb06b8f880681ab528005a1459840064,
  0x815f7f00066c802008023ef00b28480220b6928000805d5a800060832d5900014c801016977c000e08053db021c208016d05e940012080219500edf0800c080e1770037c8801e080026b0245f480360808a79006cf080380801bd1001ea0802a08003d70c512c80846ecc14007e0877039000028801c0807525006990803202eea4000c3643f400300849ab3000044804208000a308000df054d9100d6080096b00cda480a2080028109f6008134080246b0054f8817408001eb02431081da02fcfc03d0116994002006e75c000a5ca97800020fd814003a08002ef170a9080301b7fb000200802b990060b080700800ad90507908068088f6c3000040807c08106c9000198801a0804d8300248c8010080146f20f0dc80185c9f4c00b6080125f012cc8802802e428003608021f5001e9c80ae21594000661ebcac009040ab5c00060800eed3810a8800208004cd004a84806c0800049048044808e,
  0x6e716800121bfb34004e1a8818007a08030df0141048054080314b00d9c4800607b7f0002808013ed2d9600804e3cbb14000208024410222e0801c0691f8001a0804c73001934801c0800a6700444c80080800265039ea4806c07e23c00460ee218007e05628c00260800295529a008484076de803de0800ce500a6748054080111500c30c800803f2b40022663fc0001e080143300330c8008057acc0094080ab9d00666c8084085c0090001d4808408000b3018d74803032d6fc0008080011908001fd1043d5000c01c3c4001c0800cfb03690c80080aef2c000633b920001c080108500ff1880200a627f90000088012814ec400304d623c004e7ade180066080084100ae7483d80c4b7ab00000483e808066470060fc80920807e55000a2880ac597a8000600a68c0009205c8cc00760c831000262ffcec008e080675b0013088006,
  0x96dc8000608166a5002604800c080112d01136480121493a0001425ca4800640203d000720428dc00ba243f180038270cc8017808003b3ac1a4884280f89c801a20809d2d00f8c480240801613006d8c80660800301657cf0803e0bb1a4000604ae5800400800bcf00592880080803761014fc88142571284007a080fa51000200802205118c0074bbf5340058126d5c0048080398b00183c8036451128000e0803e63000afc801e6f3070004c08065ad01267880360800a7500273c804408000350565f4800a99db30000205f9840076080177720a6c080265107f40082095eb000c2081646b0025dc81ba0800277015948842c080036d09036081b80c32f0004e36662c001201aa70016e15757400280803833003144801a1ed750001c0d02a8000c080001708001072f10c1002c0831a35000148802408000e50b3ba08034,
  0x80116900b3f4818054cc9c001e0390d800560809073009154801808f51c00601eb80c019c0800b1b020454811a08009a303c6c0801407cfa800fc080048b01d3e0803c096c2800360801c0900121c80a6d25f7000501b0dd0011e03fbc400480803bb7052aac804203d98000740805beb00026880c603bddc00e45ce34c02f21f3b6000060800fd93ad07c80080805dc70104fc804012f66c0002080d7b30001c0803c0803a4b000e1882d40800059027de0801e07d8a4001e074d1800500ebef800461a217c00fe08000a7029f0080fa080aac90064bc80200801813003cbc8024bb0a6c0030080904301024c801608019b1062c2880de08150910002dc800801d77c00520e056800500551f800a805f52800120447940108080280300bbcc8082080891b0055e080140a39d8018c1800007832a60c07202069c000a,
  0x1c8ce400420808da7000438800e0270d400220801ad70185b88072080001f2f112cc15e191938000c08054fd0079c0804c08001b118df0880a86cf64800500b3f78004621fc54000e080319f0164508024100001d0eceb8803c0800209007190804c02f4780030080550d00ae188008031678004008024df024af881f20804445012c6c800c2584a400140dfe8c003a0299d002041b6d9802f41da840007208018d104d61c802a08000e30682688096104f64000e03c440005a0ff4dc001208008591b819880420ad594001608007791fccc880500800151114928804e5dc52402fe08004cd069a8080440409d8000c4b796000e4080043f00486880ba0800d2b1a3a6480700807ebb00021c800e0802f45031e6880220801357005b5c804801b7ec000c1100ac01a017f4d400ac0800eb903a7dc803cd4f10c012c0800269006b9480a8,
  0x8003c70972e88052429edc02e208004491a7750805c0801777000d588012080582d0037dc8048088b16f00005c8012086ec7d0000a080e4573f0800ca0822b4f0009248012080a06100036080b008294000d8713270004008999110000308026233d94000c0c994c002808000c5ce43548054088536f00002482fa080e1890003c0802608008f50093f480360808425000218800a07b05400788b191c0152080023900dca080de0c873401fc986a8400360841e37000240800eb9b51c004208005030264a0810e24dbbc0058080f4bd000aec80500800e5d00188c800c08004a303a744802e08001510800557026ac10014c0d2f8009008007eb3ec13880880800f29196c98800e02802400780526dc005e080618700ca208060038a60002c08010e702a118803608023b10ab6c4809c04a29c029e08001010b8ba8841c08013f90036b081180800295022740801409c658002a1f96c40034,
  0x2dee8c004408005b30068a48096254e90001608002510800281012e35005a77c670003608926a700002480861018a8024008000a308000c50317a905b047f6e80006080215900585c803208210050001188034080071f09b3a080381483700118080c2b30009008002089d309000064800c20d484000a10e450008a081c40f0000b4800e5c37a000220885fc005c6672f4001609079800020808af5002e0c803026498c002808004450052d480b415669c003205c038004808002330389f88046284bbc00320bc2b8006003ba8800e8080ad45000648803c08000ef05a1b0807422e78800460801223000c5481be1ff480007c236088031204d30400146bad7c00f48275ec005404c9440056080043f035e008028080263f00dbf0803c0800959003df8803208023dd0532fc802e9136080044046e50003a080009d08001df02cb8d0032,
  0x8004270e5c348028080017508002a500d7f5005aa6897800480800a6f0040c880740abb30002a0813d8300320c8010080227301bcfc808c079024027036b9d400fc08cef6f00007480ee08000ad4343d08008080bf5d0094c0800cbedd280010021588000601d55c00060804b850004b0802008019c70a4d70808808013430127e0800247b094001e14852000400807a9f00ab608030080a49b000480809c0828efd0002b88084080017501194082a2118b1401d209355800500ebd980048051c58000a080166d00a95c80d208006d9006c9081884e382000ea26bf64006608277ed000140803c8ea2d8000a025134002a0abba0002a26301c0042019de8005c08012fd2c3690808e8cd18c0018083fb990004a4802a08000b503ac50800c0801079076cf880140835503000650802828002000660d973400425ced10000e3aeff40028,
  0x80675b0138f4802e08000c51fa838803008044a1000c48800208398e300008c802a081dc9b00196080c0096c75300002080c676fbac0066606548001201db1c000a03ff30004808007f7006300805a0b759400961385a0003630132c0006080130d00454880060811f6f0031ec808c08004070746bc802a0b2e5000b40815faf00114880b20800305080037701728d048c08001eb08001f700f2f500a8083a03f0004a4808c0bc1a0b000004800c0814cff00229480ae70c490016808005170067a0809c080254f04577880040806899013e60804203aeb4007e080ca00102082f4a700006c80a40802f4b00752c800a08005c907908080380598900040083418f0007b0803c08007e17f9cf88032080114002437d434001e021710000a027f54002008050fb012e6c802a05fbe8008a03127c005a080085d0026c0808e07ac3403f808018d700112c802a080000d77bfa0801c080030501a898800e,
  0x75ce4007812594c005c080f779005464803c08000ad0e7494803cd1f6ec00069559e8000c3c7310004e01f48c00b4081248b000b2c8096080024b00ab4084442303680028054e88004e02a06c000209269800340803dc10055e08068089e3000de08000c7231be481ce080076d0083088028081fedf00019880e6620eac00100e6e2c00180824811000234803c080033508b74c80c00801ad5007104805008096c100ddd480d6080014b080045501d9590048081895b0001688008034168005408002dd0770c0800c046048000a0b6484004208006b93934b0807201f83c01589ca3ac02046c28c4000a08012c1384660801a08063670114a48016080057718d500802408007bbc441788024066750007454cab8000a0800029080006106f4150090096f3ab00000c82102b9f1403d408012af00108480a80819d0500008c80dc0d85f4002a08008052680b0803e,
  0x76d55c00780dded4001a0800841005758800a0800685910e9c8152080010704de0080840b1b9800280cf9180002099e3c003408178250004bc80ea08000c70ff0d880aa30a1d40178723d5c004480a45400ee08000e3025440815634947c003c0800eed029cdc80740802597000af48016080078bcda89880840801c330cc4808008080049d0aa5f0801c8d7f68001ac2a55c001208200e1000220803c0800a9fd532388024924b20004808003f11f207080ae09abac006004bf8c00220eb17000500d451003b2080cdfd00021c802a08007eb350a1880ba36a23c00d20800ac10023408002080199900292c80ae1adb6000100800e09007bc081940b3b13100000880b808064490049c88138870f78001408008c306ae50801c193a88006e032404000c080059f002abc80584c2f5400360809fb30047888014080d99f0011e080300808eeb001f4080ca,
  0x1d5900018080026bac4f20802e0803ed7024fe480560866e5d0000c8802a08005270f218c84660801a6905c02880200800f47306da880661559d400343e49e40074118564000a08001e70dba3880a4080384b00548080064040d4007208006d9003cb0807c0811ff9000198800c8e8780008a080d535000e7c80aa019a98016c0802b6f0039c080442f2b2800401a176800740becd000160804a8100365480bc2685f40012404e780018a093e80034089c6af000030800e0818283000b74802e37c848001208002599216b48012129b70000e080785900160480600800371ac6ffc80ee080008b019d28807a534db400580800f0b223e3c80560814b0f00132880be0802e2d02de3481fa8686e800821e86c4020c080ad0500027480240800107011684800c0813dc500031480600800ef90013cc80f4080817f000fe4802608114f5000fc880820801079000e4c800e3c13b80226,
  0x81874900016c8010080bb5b00411c802618e49800122aa2c40016080028723a108809603138c004e0d8900006603414c0030187e3c006608000710bd5e880b43b03a0007408034450045b880340800a7f02f85080140800c9107109880280804789000528802c026d80000a31890c00140810a4b000be481a8d2c54c03900800e3b02522482e4183bfc003408025b1005cac802408006790343bc801a0826b99000bf8801008001d30923888030affd280032080100f0011d48066471968005a2251b400040800a750068ac800e0fd960001e08006a1004b74802801d0f4000c080993b00783c803e0800ed1001e80800a04eef4002008012230019fc804605b92000862dc994001612c348007a080022308002e7012ca5004e08040800400806571003be8804406bc50003c080d1170015f8804608099c70058bc81920595680044c4cbe00048,
  0x3bc2800560d0bec001e080980008e08068c5007f8c80ec0801073289a548310081b87500009c807e0800e7d443f70801a080468b00259c8042091a7800400915a0b00001880429b7e04000c08008bd02600480a808008c3190d348026b79b00002a080018d0125fc8034195aec0044291cec00ae608320006c556a3800280236280014080071300713080300800d2b00145082f82cc7c000b40850501000168808608039ef01cba480040806409013c5c8032080478701aaa0802e08002f501770c801e15d5a8012008237d1000c48809c63d470002a0800aed10cb24802c080187f004cac8042632860001c0800b47003f18809208100330003bc823e0cfdf801a00406a8003608028d90111a480222a16c8002008020e700090881da1a56f400dc03a77c00020396e8003c0802e25037690809401b0780266080279b01a23c803a0800377b20bd88062,
  0x8069830042d881dc0806bbd000400809606a9ac001206ad30001008a00ab000030800605ca840080107a740052080008b17bf2080540869ed5000048801403649001000931500014080334704f70880580800a750881e8809c08000110800025141c01001a058e7c01001bbafc01b0b0100c000c080046306021c8240cd599c0030080364d000f0c802c3b14f4004276df3800de08006530024a4807c0801b83002ab481aaa241d000800a60700024080055d0e7ff8809a080139f28287c801a0800a9700496080120800bb7012d848042080016701e6588084080058f0cc97080ae08010af186e84803a12402000120800bdd0808a4817409bc43f00000c8002269bf000300800c6d00a850800c910ef8015a081949500030c814a23979000bc08018370041f88060b60218002e03d37401a608005ad109f30806408030a302b398807801c6f80008080013703b2b88040,
  0x801eef082050800e0802d650370948012081e691000110807e0d4e84000c0802ea30215fc80d0061104004a0800c95011a38803a08011c300ddf480f80fc6f4002e10729800240800007080000d958081401e08000c701424480082b876c007001ebf4005408045af0022bc80542c454c0014080015d00d8bc80ac3400bc01400808dd900571c82a00825aa500018480ee08012790054d882ba04d9d401240800281006aa480c00802303000c0c80f20a87a8006008016451a7868801c0801159001f50800c0e2f68006858d548002408003cb016c60800a53253c000c0803857003a44803008008db4e4d64803c3a35cc002a08003fb08ac18800c1135b00060b66610003208003f10d65c4801606fa20001e080263f09ae54806e09a1a8005212435c00bc029f5c016e0802063000f1084082bda40003a16445400a20800059080006d4398d900180801723001d588090,
  0x86127f00004c8016080009d01f3b0803209c513f0000148016b82120001211ea040048080b1e5002dcc8024087634b000054801a098f755000010804607eda400600822e3100030c81b82066ec0360186284035a034280000c0803551000508805a0ae79c000a080820006e080689900e134801c080833300024c801e2aa110006e0800a6300de5c801e080297500d25880520af7c400182b728c000e199f48003a0209f4000c01ecb400e4080e43b002274804432623c00520803fe900052880300800133080016702713900980d8e78005208000ef00fe1c80b431bf6c038a51b6b8002408003c7005fd0866808000f1919000801030eb20000c3ba8b8000202ccfc001808d0b8900001c800c895544006408001190a7724801e10df8800022448dc000a08254930007e08002345164001808001c901abcc802a080159b019b688064,
  0xc0c7c00100846a8f00003c800807a19400040805c870010bc803cb0d21c006c32571c002a0817b91000738806e08008ad03d174826e6ae2a00024080002f0d4e68801256d5ac004271fa90000e037a0c001008001cd0800233040d35002c0800d8b00410c807c080033d0cd4dc83329ae980000a3f41ac0126080059f02d660800807f5b0006a081ee930007d480cc08006a3097d04801408123df000374802a080170906fa78800608001010a94fc800a082634b000078806c058f500002beb5a4001e050f5000342b50d8004e061cec008669926000e208006d30051cc80bc088143f00009481603a2f3c007a53ddd00172080314b05b1f4821803860c01e4080179501cc5c809e0800067080016f02609900180860e570000388010031e4800d402b82000a80808891000b90800a2a3d5c002a0b0bc8001e06b6dc0044080074500b0a480e4,
  0x80458f000698805808002cf0ec83880c00835107000198800808007bb001fb8805e02dc5400080801a2f002af480060800f47008360802e230bec00122522a0001e10d2d4003002a3b4009e035a58010002053801020801f510b0de4802008002400e208007510a71c0800201fdbc001c027a74003208001cd1bdfa081fc07aef804be6a7b34002a333e38007e0801bd700204480340800065057e1c8006094af9d000018802492d4e000260805903013544800c080d9b5001c4c80a80800e210431cc801c06b01c003208004d5008b1081c208001f700d804801c0803d1f00231c803e63f6c80058080029563d6688084080045d0302a0801808002232be27080140802e790009088036be206400160801d53007ad0800e08016f900136c805808002c52422d4804223b92002d23b133400de5075c00060080078d0f5380813008005031a862081224e01040174,
  0x1c75c000608e805b00004080c039cc400064080032b080033d0128b9000e37ef2c01de4a8f20008004dda001daa4264c00100895e5100003c802608039e500238080640800679789a08800c037320003208000e908ce24802a03df58000602584c002808005930027b4800e0805123000a10800a0801aad005874801e080041908006530055e100bcb76038007008e068031e0850d0500030c818e08004a3003b30818a08003a117c4548066080d2b3003bd08074082a34d000488800a01e6cc001e08000830e62f880442416f000040839c9d0000488014028e2000a609f335700000c817c02c05c01360881a4f000150802a067aac001e08007e1041fa0804a06766400586bee8400142e492c000c080349d0244048012080c325002ae8805a57157c00163b326800b00814a4f0004d880840800d8d002650811e080326f000a7480865c1a780372044b8400c6,
  0x8002ab0bd7e0804406ef38002e4fd04c000e080ca370001a0801e080037100be7c804c0559d40050032cd4003c080139d02abe480782ef094004e02e6d800a00802c77063be8803016f968010e080005908000d3066d8d026a081f3eb000918817c2e6660002a081293b0000dc83f6080012500f520802ed06434003e0803d0d05a838802e054084003eac89b0005808089b3004680809808010f10065908022b1b7cc004e2ce7d0001a02a20c0004080088300224480381b8b0c00040837b7f00018c8002080033b08003cb01d9d900b412b770001e0800d691b115c80a8846af40070080024b17be6c81c808021c1010c5c823a18bbe0001204ad840020084663d00042480220840a230000d8805408004bd1dd45085040d0a2800020800419008b0480181531ac00700800dd501764c801e16ed380008533528000a081a5c3000f848098045c2c000c,
  0x809917000b6480660802c81012f48804809c5839000018811608008db1a435c80fa0be1b800540588300038080033b006040805e05e674002c411cc4004c0800fad002d8480a8233364028a9c5e70006406dc08021c080002f080011b073e3101640800ddb005b28802a1c97240004080082108008bd00222d001a086578b000118808a08017d5048af4801008003fb003a14807e01a748000208000ad0c667c800c06102400ba080d09f0041c8802a080289700802c80160281e8005408001010164d081040ee0780090025ef801969eb31400068af5d0001a97624c0028082884900030c80d408eba4019c08017e1007e24807808005cf02c46c802602971002ec2c46d8021e08062dd004eec8012080017b08001af0519c9004608008dd00a2e480021291d800168a0dec009208010e711f9188016080317f0029c4801a033f3800880806343000288801808033a1000588800c,
  0x800b29001e148310080040900f66c806e11d368003608027730252bc809c7cc77400d080040c007a0800071080010102bdb1001847c90000700c486000360802c5902b7f4804a53512000240851d910000b8802204041c00362b6908001a0800a6104a84c804c1ba4c40050142804001808002590381f48004080290500159c8020a91b6c00463155b8006c120d20001e083ddb10001d481343ed79404e6083d3cd000290833c0808465000ab880061aaa9c004c1181ac0006512e0800020800be1008c6c802e08001cd01120880d8804d08006008046cf000348804a29a08c001043e414000c0478140008080fad90012d48016be52100024080028d0e9aa8803e0800df30304e480180800515005344810c0801ebb00a05c808c06db7c00a643f2000048082dd030000f08018090b40000e354df4000c0800241026e6c801c,
  0x6dfe0c00140d48b4000c126fac00480802c350253e481f297de00007016c0e000060a4d6c005c080f08f00055c803008015c5018d1c808a089f0f50000b880780221f803240801f91005ab08028204ba000200800923001f60802e29be540018080bd400609dc86c002a283680008c1471b8008e19be1c00120800ed102e998805005c158009408001f723bc2080481e0db0008002e4500030768710009616eb2c004635830800180802239000b88803ccba4b000204135100130080016f08001b702f25101ce0802fd1009c54800e0801273001f8880760813171001ecc812c080b1dd0006fc802a0676e00042080092f010194849e0803f79002d60803e03204400064b7418007689adec002a31b52800020b924c001e053e7800300e36980054022e50009008276b50002908066,
  0x54c300020080024b0548908040149af0000c0800101398208808a08012731cccec801ed43478007e0a0adfd00000c807e0800fd10e9bb080c214f05401440823d3d0001b48186080b7d30002c880423c52240006199c1800a0047bf8004e0801bd11ca1cc800c1fd22c001e0802ba3036a38801201dc640018b6370c003c080330703dc2c803208002a100cbd8801e080187f01c12c8010080015b021dbc8006084193f000060804e08008ad00f71481860821e0b000588835a08170ef000e4c80e43800003d1cbacc01a080199305ca68804e0807a9b000d9c801022fb8400960801169091c20807208006790039b481561fb810006e0806f0d0064348042020030001201b99400720807a59005648801608017c90adcc4801e08002a10098408068031f70003c080725500a22880468ee1ec00540826f4b00057c800808020b90160e48030489b9c0006033a8801a81079e800a2,
  0x615f8800b295db34019e26acd8001a080033b0667c4801e080008326fc7880460800805115c74800e082c13d00007080468c595c004a01ba10005275fbac010e08000c708000ef07c65100440824f65000068802a132be40016080048b4de54880e608e572f00004c839a08c86b9000018808c500210002e023d0c001809615f100000c80b008001c1361d8480480800ffb09352c80060800c73002bb8800c18fd300004088f98009008025190045a88018634128002408002d7005d3080140a7218003c08038410131b0801806db20007e1d7fec000c5bbecc005e44b770002606bbc403be080ca7f000528800e0c58b09000004809c01faa4003a08181ab0000c080420800de70558248062080fe4d00078880dc08001b700fcc08032a4da7c024c026444013e5fa36800ac08021dd001d10803e082593700007c801c08001850a9ca4802c080284900985c803a,
  0x800edb5064a08070080011b26328081040800161080024100cef9009608006110031548042082a791000058804030b388005608055a900074c81540309b40054080532300042c841c042fac02400803cdd0003d4802208000a308000c509ec11000603062400140263a4000ca36304001c08102f50003fc80261c6b80002a043cc4001608000111cb000806608004a902f43c80f01b153c001e031ea800d20800c25a05c0c80063a9788005c55363000427868bc008808001e7080064d011065002608064f101a65080242a8ff8001008039dd001008801a0800a7b4a5ed480165fa19800a808000f10252d8802a138da40084080877100050480264557700012080a4b900355c802287baa8009c080299b024450819405f008020e080c10100021c80b60d9040028008027c50d9140800820693000580800053041d0080380801bd901a53080b8080103f01fce08036180a5c00e6,
  0x6b202c00fe0968ed100002084920b8c983000004802401d7dc00300802ff500833c80d2092b92d00001081ec08058150032f8800401fd70005408d9ab3000048804e0a12d4001e12129000481ed7400056082c03900005c800a0800fa702808080de357f3c002ca79d04003c08002ef10375c809c0801de10009c48016080016700fab080260800371261074801c72438c0090da5dac003e660890000a5ba8440018163fd4007e0c96f0005608a0d4000c0c78d4001c080186700387c80840800c83002214804e8313f0006601f05c007408079d5003d3c80060213d001c008027950027908074081070f0007e8838808006a101186881a60809d2d0008b4803a0801a7b004a28800c081027900018080aa09d192b00001c800a4a30b80026080033500e21c8060126964001605f460001e08004b105d00c802a038d90002a08007eb01f85480ce,
  0x81013b000bd4811e0800905008838817412c69000a4080189b003f3880104b4b7800aa029374003410000490e9eec806208000c7080037303f189013e21a054002e749250006215dc9c006077f26c001603e940004e080153d00d44c80682a90c400460253f80024080009714ac00800208005cf0d9cc480344bd64400320800359015890808469a6d8002e024234004a4cd068005e080016f5cf5d4804208001c9201e888170080103f00981880c4080300d00a71083bc080061108008db002639004e0800dc73262b4806c0b43d4009642d8f800225d0954022e080279b0161588006080052f088df48056080243d0015a080223ff8ac0002080d1d70002f880840810271000a3080160800d3f4000bc807e080102101b73880142e7480007008ec20007823b8f000060d7fc40086147248002a0804e350111f4804608009a90acde880740800577b8e250809a,
  0x80008908001b70713bd0058080177700db24801e080085f79c45880080800f5b5971b8800408013eb0031508012027894000c3ed41400427ed890004a0802c59003f74803073a6cc0090b2b88c00ba1182f800780804dcf0098a88022022cec003002bbb4000608b788003c080637f00063080140800d87134cd88022080d957000fe4802408010c904aa5480ae0801d390046208048311970009008003fd004a7080860bb43c001e09536800660802b3d043b4480120806443006fc880760822ad70000b480140800463281af485e0097dac000602eab800305d4f9800740800167012650801803b6e0006484a428002c080048b5d6400807e0806a91000e2c809a08001cf029cd080fc15157800e672a19c001006ed84003c080cb6500486c802a080293f000720800220a4340006080121d0f40108048088480007e081395d0007fc802208351190000c083b6,
  0x92477b0000248050049274005a8448c800b408033f1026960821608034af012d6c83f00800355081fec815608000d35a1da8805808000c508003a101588900a80800137a737d880840803e29026160800c45a698004282d16c009608002dd004ed8800211d8fc0004cbc0ac00c808018b90289dc8004067f740006080597b0007c880120971f1100000c801a0b7eb00006464e4c0010080452b000d5c804e08010910017b880540801ae3004fe0800c08079d900193880180f400800060387240030131acc003c39a0ec000293bd50001c0801eef096a088042080011b02706c802a08010791388a0800c54e298005c08012b90042d080880800185a54ec0808a0803b9b001e8480182e81ec000641dff000200800841003070805408001f30209c880ae1026f4004c080c491008334806e0802051000f58813c0800b150d5840807a086421f00002c82221df318057408005950082e08026,
  0x11c324020825977c000601a64001c201a394008c170bb4008444fd7c001251ffc8001e98cbf400cca6018400a808092d70008d4805a044f20012c417e6802c4080122b031f40801604b0b4000c0f009c00320800509006148800a08000e508003df029335007a080640100835080040806b80018029aa800125fbd4c002a0fe76000420800acf001f7480240804627008cf48116495ec8000a080607900213c800c601104001212412800de0801feb0266dc83500803eef0040548016080016100a17080429c8574003c080061f6d4cdc8012085e9000a408c15590000388076081548b00012c80440293e4005a03568000041d9c58001a0864bdf0000748052036420000e08497330001e4801e0a8178001c080380b041a90803808006d9002a208004080067f94ccc8804808015f700d0f880187e33d8001e,
  0x811a4f0003e48014914dd400ba0800527019cb880dc0247e000369916ec0002433690004e0c28b2b00000480780859ccf0000ec809a08022db022e30802a080160f0992f4800e18094000061121bc005e2d1938007a08015c1014fb480820802195001e008324080b8f900229880b0080040901119883fc08000bf014960803606544c0004080c179002e1480547e9e6400060800d03006948802a4ce56400800801f0f004034802a080067f95ebb08034ac7dd80038022e88001e080443b04c744809c08023c9005aac801008000f131b3fc80260eb3a80016083aa4b0000b480120212b800020801df517b3e4803c0279340036411da0001c0a3488001a08001af26f89c800c081df4d00026c80760808851008eb08036a1580c001a08262610000d0800608035090007348072291aa000060f4c4c007608062d7002c58806e0262540034080de770020048044,
  0x808e910014b8830208d5ded00007480c6031478001c023a00003c080c38500043883960801a7b02fb2c80ce080059300eb40802408842a5000118802a080042d0074b4804208000d3080015d0a38a1004208103e500464c80420803e57011828809a08016550025a480720800b8d107580801806c090002a08030d704758c80740801b2f002ecc809408d0a0500006c810832f37c00740800139012f1480a00842ceb000144805008077f3008074802a08000ef1d1dc0802889bc50003e3f4acc00280388bc00b608e8c9f00005880305bcd9800ee080191b003b4c80140800acf009a24802808002e76d7e14808c08005d528a56480d20806b8700057880ac46c7d0010408004c708a7d882941aa740010c0801d210034088072bcc25c0068082a7c30002d4804003dd1c006c08002ef07254c80d4080099b04780c808e021ee8001e093edc001a02fa08003608027b90007cc815430f99c0036082249b000198805a,
  0x800e2f0873ec817eae568800300724c8000c13224003c8038050001c0e9688002608036af00073480060803daf055a6080280800e5934509080084762c0006c0c5648002208051b9032274800e0f4ca8005a080c0ef001b2c80280f10bc00720800c7700282080266c2e4c001807a8e4003008392d10002fc800ac4887000120661d4000808010a30010dc80340800283198da4806e08932c500002880a00438780368080cbd1001a088472080040700d14c81e20800db718c580800a02f8bc000c080bd19007614802c080312104704480060801327138dd08010080006d1012b0801e075f6c000806118c003c08000f1080059f0236e5002826abf4001416f1ec0010082ecb5000204807808e6def000054800e1f75b8007c08001a503dfb0803e0800161385ffc81665ca258008a080644900459c80080da24c0016080142f346548803e08000b51869a480ca,
  0x8012c10ebf6881b201fcb4002a6e1d7000a0180db000122c6b5c030c060ce4009866589c00dc08009ef0051b483080800c77015f2c800c1e596c00600b7670b000004806408006650107c480b4080109d00351c800e082f8630001588070080038f0041588018214098002c08000ad02101080420803aeb002aac801630f840005a1ee484000208001250800191112ef901660801b9102b9bc804a08013bb1f2ad8820297fc8c005c1000251012a0c80220800fa74adc188090080e01d0003a880680804a45014638808e0802ba3009b048080081a96b0007dc806608006854dc8f0804010161000840800abd251fe88120080759700046881da0814cf5000204800c111a2c006e51c0e00072064f2400c408009593294cc807201b630000201d18c005a3369b800660bafbc0006080038f026b00803618a1a4000a08205ab000a80803e022814003c19b094006c,
  0x224dcc000203bdb0001c08096fd000348803e081dca5000274806c74764c000a3b7bd0006e08020e302c5c4805849c49400b60857b81000118803a0206dc002408003b9b631e480320801387003308802204317c002a5f334000140807e730023788048080241904b0e8805a17e16c00945d9594006e168050004e084844b00004c8024110f2400a608059890018608144713da8002406603000800806a2b00df90806401ac280020139688000c029e30001008001c901341080a47dc94801ec165430017a26f93c00d808c77b900003481aa0b5100d00000880f61726540034022b6c00420a7fa000b02eb8c00010080634f003a20803c08002b3a6dad8803208012df00607c801c6b742c0096b210a0000c080006508000a71b2bc9406c0800119454530803e08048470018c4807c02e1c400a4083315100040c8046,
  0x40f2ec002404927c007c0805381018ec48038080067912a23480d20310c00036082e6cf00007c8052080d98100093080680803055026060809a08004eb01c38c80201c8cbc0004080003d08000a70cbb4500f0095454004a3b6030000a25527c002a761b08003c2848b00018088651900012080d208ccf1d00008482900800f0b1141c480220584b800ae080a1ed00746480e4089023f00003c825808001fd016404813a080919d0002b0800608033b9000d0c8052082a499000120803807991000dc4154580032081e0cb0016dc80543da10400280804f6d0071c48074283cc4000408083b900f4a48026281ea000700801c3d001d4080322bc1ec00060ec030001e08069470005d4804ca151340030080fff1001434803c0801421025a4c802a08001a5014df0805008024a1023750808801f86000de08028670327fc8708d5408c000808121eb0001f480c608001cd03e0788052,
  0x8003733254688024145ff000220a62d0b00000c80140bb114003a080358d00183080081a144000040800985060dc88018080092f0040f880020804429000cbc80040800b11069f54806e048c2000b2080065b0030e481700800e753b851c812c08201770001f4800a0800191008f70824618335403fe08008690057b8803c052130000a08009d9001a9480120224280032329c84006a0800aa96a440080324d9a1c002a07ece80064027d8000080802d1f0019308018057c40007607542c00440c397c000a0802cb70483188014143470002e0800b1500696c80121a3e50003e0838147000044800623c7880810050d880012096376f00001c802e038b3800420edf3c000606f1f8006e068a7400b2080003509f6d8800c080074f003c0080541907b80012089d24001a08025cf00850080100820f6b0004e080080801f9908a590801e,
  0x9871e400280805beb007dc48044273f14001c61b9e400140800bfb07777c801208c278002e08179b900101480e40805b2b0023f4816a09127cf000010808a08010790011d480a0047ba4006007db740092c537c8014a0800b9b139a248006a6b328000a17cab4003c0802a4f005c1c8012080475103196880360808cf3003dbc80120800ffb27670880026cbf0c04b0080043f004b5c80a824df9c0022b284e000243b8ff8000c080006d04158080da080006d06c9bc80e4080451300101c80240ae4dc001c01c89c007e0878635000048800206bc7400220803ad500a440803808001256cead08070035a30009c065058008408000950c9db080620800b2902318c815408027b9002964803e080062b2535c8800a08000df04491c804e08f97870000488006457ecc0090d8b28c026c081125d0004948226080b25b0004f880f20916f400120811d310002c08024,
  0x806cfd00ac44812c080cff100012c805c0861e1f0000c480640209c4005c0817311000404801e066608007622b0cc001408c954002a2a47b0002208004810ab60c804808025cf000a8c83b6080162505c7b080360800067197b3c801803cfc4002a081dcb1000820809408007d3005088800e03632c0048080004f080005906037d008208004bd00346880120800ec3132c6c809e08021e5022498812607e7dc02d4080047f14898c801ac6ad8000589b97f000c0080067f616290800839a640001c05ea88007808007eb06c13880488363b8004e08000b308001d303e5bd001e1945b000da0aef44000c18c824006410935c009808087cb0110fc806064e7b4034c080009d08000c71d1c55403e021f38001c0800f7f02aea0806008000470889e080660813e7d000b7c800c07b39c01040812bad003394804e08000671320b880360801a35086cec839606530000dc10bc780002,
  0x2d5a0009e081278b000784821408ba6dd00003c80b6080062b00265081920800859055a84813208fc78001e019bf4002209e9e8003208006fd3a94d480240807b1d007c24804633c1b000aa1b5f6c0004080010d010fbc80420e8ad0003c3372780068641e18008208002a500a0a480b030ad2c00660800623b89858802808000f101daa8803008000c51c75c88030080041ba25e08803808004c10516988460051708013e396dd4000608004250111f0802c0800b1b0fda088064080a70f001170804e15e51400200800af100190c80580420cc001e0230280012ca0bcc02780813af300076c800c0279a40006046510000a4d7d2c00020291580058080308500b6e8800e080d279000164801e0800e090a9190815c080092504d3c8814208b628500006c8006020568008c6b22d00018665a20001c080085d19cff8819e0be89c02f4,
  0x80528100e8e080380802231012fd0808808001330800259012661007808005f39ffc90807204d424012801a84c005e058440006e01f58c00d2080023300e0c0802208047e100450c808617fc30001c08001c1036ee882b40a8a3000c41d4a380072a4e86c01143be11c00de42a680000233e86c00700a4214000e029780007c28b9d80014080be79001be0804e0a43bc00ae050878009a772014003e058138007295a36401d20ab9f0000808050ef005b6080101ad30000180801f7b0079b0805c0391e8005e081c4a100024c8068080013301495c805404c63402260804bcb000b5881461ffc24000a0811f2d00157880200239d8009a080024b04d8a48102a1e98001560802a2f07fb6c801e023658003c08067bd001320800808001fd0318708024082243f000e988190080283f006af880380801d210013e8804c,
  0xa6fe18016e12ca7400f2279548000a0802db3005d0c869c084846900005480300800c2500909c8020080051b018d64802408e114003601d668002e08016bd215f948006100380000e080cee3001de480063f0c58001808c441100003880ae069d1c001c52f38c003c080017523d9e480b608030670028d0801e3b68540060213494004008019a90134dc8024080170f000aec803e09623000a80366e000ae534c5c001c08028db04b83480180801615018cfc800801bc64004c946584003608000b56b719880380800dbd0022a880de0197bc00be12fa2000f2080e56700016c81540379bc018e07d7f800dc0826d610003c0812207a92c001c080033b93b634809808001990119a4819808a1f400fa6b10f000ce25883c0012080080f004210803408069df005b988014080f2f9000a60800427bef8002408001150b72d08018,
  0x8001c1040d94802088c814000a080025f833760803c080015b02bc3880e408000fb08003d102e0e1001808018670009308006080080501a61c803008005ab1997c4802c05582c000c0802947000f7c801008021d701c674800e03e9a8007c063a2000140429e80040787458003050c5f800141887b0028808002ab008260804c08036050330a884a00843ab900003881625997c4000a02abd000026874e400c6080471700242080160dd04c005a08006471241408018229a1000140530f8000a0de6cc006008001750800397027b95008a080321d0024008012ba7d7c003c0c1b9c0084d903ec00201c336400fa0398b80044057e600006080dcd3006bcc80220800fef02c7f0802408018352831b8807a70efa400960b86280012a3dd5c007203fce0002e033c3c00840801613000a14804e0c28e000060f83c400c6,
  0x2b7fc00060097d80004008023e302160080ae0800115021ef4800216f9a00018080060d0060b0804602fd840038024394000a08000e30b6e208080080010f016d60806a95fe14003208003b3052358801808001b100c0c8801c080b15b0003c0802001bc80003008040eb02ba20803681e72c0040024cb4008c69037c00f616ef5000060802a9d0163dc82f8a96bcc00960c0be800d40800c951259e080060802a550950cc805a080008301e7a08334145ba801e61c45ec00da098818002e0b82e400021625d80004080035b08003f1007a710012146d0c00240cf2340036083f271000378807a1a5e040006056018001c16f8c000a40801c2d017f0880600be64800040857ef5000090802408011ab0ecf8881586c24280468080ddcf0001b8803a080011904c59c801e08001d3009378801a1099fc003c08fb23700004c804c,
  0x801fa5009558806e08002cf00a57c81e60800fd9258a0080e4541f48000a0a7d18300000c803201d3c0002a08004d50fe6b4804008009a327efdc800601cf2000780b865000301000029080002b062371000608006df00498c802c9803d400064ea5a0006a08004eb0fe8448072051168018e60f724035a08032b700df4880ca08029c30028a480ce0800aa90d010881f608008f500198c80da5347b80040080824f003a388060080028d165fd8807208018b300291c80a8080b92f00021c801e08009a9005f2880120800989058614809801ea640004a7a78c000808000f106614c801c080015d0a14b4801408012230290a480402637b4000e08001d30800265037431004208005150d51648072047d58000c0803af30374b0805a027b3c002861b3540080080138b08e36c80e80805ad300030c8410100000d080001d2afddd02320805999001698813e2aa044001e080002f080024b05ffa1002abd2afc013e08000a38843708008,
  0x82a6af0002fc8040d3d814001424c1ac00a6080019180f4188018080160f00a6388086080422304069c81140806d4f01367c803608005110afc78802e08006119845c4803e03458000a0080015d0800527017ac1001ec188c400960800f592521c88030080071307ef4880200800e17033f6880d20801763000d8481180807fc9001eb4801408001190751fc80184238a40036080263b003220836008092150020e08196080303701d3f48186081673f0000d880240816d71000120803004b90000a2081262b000a7480600843abf0000b481d07de4bc001c33b9c400784b04bc000601af880002280000727ac04806c08005bf0038b4808440abb40034145ac4007e0829717000060801a0800bb70165ac8006080254b000be0802a0808bd900088c804e08001b7080035b031511003a080146b001aac80860800685205730815012731001381468600388034fb000420800a31019f14801e0356100018383460003c,
  0x17c53c0028080109305175c8008033b540004080018d08002570213b50020080283100128c8058025884000608000f14c530080f6c1e114000e0812d51001da88046080075500264c80b00821a4b00025c80880800d2d0c9144802a08000fb057bb880440800d1f00c620816008013f90070e080440d8dd80418aa9c8802c00f11380012080b69b005c4480220805e9f0054c0800e08001bb1daf1c8006ce4ab8000a0cc0540008055e04002e818c2800183efe3800200801795003ed8806c080025f0800281007ab100660801a21079f9c8042081e6490002808018080122b0099b0802808000dfc3e4008036083c7270001d4801a080003d080007f0486a1006408008156b4588802405ae1000860825a2d0000c481d40800cbb621df480120800c41006ab880643d56300072080089b30795c80380820dd100008c8034177d74005c080094d00690480540961ac00b808019ed0056ac808a080020b027e70805403d45804a6,
  0xa5c8800540808663000e50800a05c8ec001e08004fd0e2bc0800c9591d8008c080181d181370801e08003ad098d148028021e1c002aa4c5b0001a0704fc001008002930c8de4801a0800841008e58802a3d48cc020a080229d001dc0824a0800251045eac8048045174004407457c001e05ddb80022080036d2fe9d4801a080665b0109a080460808c0b00263480260807c31000658809a08579710000548080080079d3dae648304077d84002608000492d758080122498cc00dc0816069001b3c802c2dd2ec00100259bc000608213a300072080380cbed0006c080e767000328804202360c004208047cb001450803c0818901000398806408007bb73929080300e1ed000240ec3e800cc0808dcb002550807e1f830c01ee08b4a80088080121d000f48801a0801aad00fa3c8018080bf3300061480780800f4f2a18d480360c31d80054843b00004e,
  0x81d13b0001d4807408018fd052e2c81600b1714008a0800ac100348082480802335003ad081843205f800120800d0f00209480024549c0001604f29c0026080ab5b0012388078a025480058b6f7d8006e080003508c38480e80800a1f003e64803ed97f80001264e38c00100271ec008c2e419400340e69c4018e6de9e000fc5d2cf8000a080161901e4ec80a89e9424000e5653e80012787594015c01d144019e073610002e0848caf00036c81ee080a2af005ff880e4080089f00f1908022026a6c003602d720003603957c0044080026b12df54800a0841ba5000078803608008ef210dbc8024080018501caac808c217744001c0800ab50a44b4802408018eb10e6e4804e0804255005fd08066080353b020244802408009fd9fc84c80c2111148000a4fcdac00360804625001b78805c1bfda001122b52040122,
  0x2d80c000ee08000970a00a4801a1c7e700090070390001003a47000420ca47c002a0c715800129dfb84004e08006bb002bf8800c044ac0000e082f7b30000f480289904d4002407eedc005c09b144001c01971c000c08002e3019f2c801e080535d001968806e02ba9c00702c4894004208000471bf828803608013ff02a84c803208323230000688024080160f0197308094088a9890000a8801e2e9a34027683dde00024080267b001ea8803219103c007208020fb00529084f20807105001514801c0803623002b2c80061cf398002a08018431a48ac8036074fe8000809b498003cd81d6000120803e8104c07c80520801aff00220881ac08100e1001400802a0801613004bd480123aaea800120800d2d03fbbc800a080008b080009506f511002c08096a900644880e8028068012208030c700d4a48028054a8c0102cff9f0002a,
  0x800e5d02e10c805e4dd480000e874364002a0f04d0003a08016f70369248096080028304a0d08062080179b001b94803408001990800277065de5012008001c900d6ec822e585b28001a0804a45008d5c803a0768000396181974015c080c4870047c4801a264f88006a0801eef003084800e0587a8000608003f1022a74801609684000740619a800340814c650000f0802008007db126230800608045bb018964802e08b9e2100001880560d906c00700809283000aa4809e080064702f800802a080169f0147a4800a7d044800322e77a4004266ce30009614122c011280436000200803a2700d8a08190080001d080011b0d80010018ad3190002c13c7c8022e080f2ef000c94844a0820cbd000cc8800a0803b2100987c80900803c350018fc8096080352d001218801e01bd2c003e4a32300010027510003297c444000408006470e12048038081c9c7000e9c805a,
  0x800977002f18801608062a50007bc80d40a9e14001008023350b28e480600849c3f0000fc80180801145001044803208007133863b080640807f610013c88020430cd800040470a000541990c8000608006650040bc8042100002b3fc34880660800481021bdc804210831800540252f0000c457f9800125b52c4011a080018500bdc080300573600024081d3dd0004f8814a42894c0014080991f00fb8480060804a89009d70804c0801459003d68804e023cdc002068293c000a080024107852880080446a800e808045d90323e8810e080051100b9dc824c036a8c0048080006508001d3079dc5000e084251500012880be08bca710000548062d3efe8000c0323f0007e0817d49000154805a060b80004e080081500721c816008007130387fc808c30729401300810519002f64805608038a7037a00803a08012b30b1bdc8056166e2000120861b950000ec80ba1c90d80006,
  0x8000258582c4804408011810d0444804003884400140800dfd05dbe4809a0e104800145fcaa000160801fe105715c80361af95801580d03d8014208034e103f6248078080033d080042d00daad033c293a54023408003b358eb7c801e08002c508003fd0059b9003e8c8bd400461d43000068080033d635d70806412571800b0080f4af0017188090bbb068004805a758005a6f38bc000a080025900b130803e08c65c0012086c0a9000050801e08014e30014b4805a0801f0f00aa00803001dda0001e08018eb0032248052026ac000200808dc500038080460801607004734800c09321c009c072bdc0134080028101c98484c80801d23000a0c80520801e1700343881f4080aa6b001420809c2e3768006601ac3c00060802203003e5080400f4ad00030033f90000e08439a50003148004082eb4000c0815ea70004ec80540800fa70eb68c8030080155f000edc801a,
  0x80118d0025748018532434002a03d9c8022e02318401b28f061800061a03fc00520811bc30009d88048080008908004930475990132080040f01578c803e0d2d48039c0783d0010008000c70186f0800201e4e4002a0e68d8005408003f10174b08072080006708000710fec85000a09bdd8003008072670061f880183f4608000e0f127c00240855c6d0000ec804c0800167080019111e37500b60800ce53c386080120807bfd0047cc8034036d5c000840c414003408010a52aea6c801245dff800bc08069b3003c40800c0803e05017548801608047cb0057cc821c074f64000c080006d024204800e0800c73002150801883146000060800eb900136c805408b15c00e8080e851000f84815c0802d89003f9c80060800fa10e5698800e0336ac008858fd940188020c9c0156048e50005a0ecd2c0046084450f0005108078080095902790080622f964400e8,
  0x184e1800600800ceb8db058800208005990133fc8052056190000806cc80002e08030d704512c802a9305d00044c808b8004c08148af000450803008034c90012908024080035b00db18801808121730001388050080d6c30002c8801c0800257103b00806802c950007c21010800c2080109d00124480ca08018490a332082582d741002ae08056e70004248246080539f0010a8800c654290001040d2b000ae058d4c00500861d4000470848c003808023530009a4801e082132b0006a0801c0248280014080036d05aec0802a0e78fc004c0800ef9025b84801e0800757017ef880cc0dfc800044080a17d0001788028082cfa7000228808008004551d2568801e080a6b5000dac802808032a700e9ac80140804855015874803a080007f29a48080967da2dc004208005cf006ed08078470fa000620504dc00dc020ba4002aa92ab000c81e7880000a,
  0x8a81bd00002480240803b2d00197480060271500078080017b023280814a080040f0048e480f207f3d8006a01d3ac0032a18a50002806ac8004760813f190018ec803008016cf052a8c800a08017b901ff208020080006b15aae0806408005f301d26880620816b7d0020cc804008017e9001314800813225c002201fc800078080bf8d000150802c620158005e1369bc000c0803c8500c4bc801208008c304bcc0805a080033b00612c804e080063d035bb0800e080ad5d001f9c80363db728004c08041bd0054308032080e65700285480720b3018000c080ca9d00055080300803d8500179080220c41f402d209ca66900000884b00806d3900153881aa300b24001c0801f0f00fb34803e080059f0076c0801c093678005c08a4dc70000508052080021d06783c802a077478000608000f10f33cc8018037be40006082ce150000f08014048508007c0801ecb02aab080360800d870862448006,
  0x3cc6000660804eb300039c80a81d05bc007a4cb1f0000a08015290540cc801a679af800220800c1102c97c801208250f70002a0806c080006727c2e8801408002e3016c60801ed352d4005e668aa800360862b8500011480060800a131dbd1081b8080005909730082525e402c011a5df868004008036350050e8801a0800a7f0986d4800a080059303d4a0803608013930056dc8030113b8c00060c62e8007e08020b1006f0c803637caa0015e03c9d40144381c2c014a02862800641edf80011008005990277a084740f4eb800cc080427d0168e08042c18eec00100804d8d02781c803c0804a030016bc800c0887be7000024801a0800bc3001b6880100800edb020fb8804e684cfc0006080707500cf90803e0800805052e04800a08006fb004920803018bac000660205bc00180d290c00362836680002038324013608009f70fa6688012,
  0x8010f10024fc80060b5428000e0842c1900050c80581739c4003008004090655a480360802cb700dce0800e082d60d000b6c80be0801607042eb88018b5b8e800480803ebf0096a88090046cc8006619e72c0014080fa3f000104807808001cd07655c8096080096b004a38827a7fbabc017a23f850020a088406b00005480ae159600000e7b24ac000a082cbf900027080260800b0305d7dc80160a1cb8001a061064004804cd2400360873680054086e36f00008080965772c400f008063050004648018080741b00444480520871dc100006080060206ac001208001a5013ad080142ba1f800ae3dbca4001c077d6c003202bf70003608172b70011fc81440847b13000184833008013bb05c11c827001ae1c002208027d10c6e8880d21b3a740008083c6cd000154806608009252d7b68802a0739dc00547230c40006230b700058,
  0x80061707955080a04d93d0001a9c037c003c080180702ab2c80365a8a3802680bbde800208000980034d87e0000569d1fcc001e2ac4780004081181b00045080420803fbf011ff4800c08153430000b48068080634301094c80c6082f0650001d886064e9cac009c080007f1bc574804e0296d800060f928c001c0a8774001268b2300036114a5c0054080f8e700033c801e075180009608096cb00069c808c12f4ac00ac4fcaf40084bb4d6c001a080009506ecc880220803bad0015848002020b60001e08002f55b30f48040080156505e5b4802a08079ff00f2d0802c0802ecd004f48801c02a840005c043a38005e08273e30001d48158080c979000134831208025070008a882b6080050305a8c48078080013d03ff9c80e6060bf0001c080065526a40880a40297d0005a080268305537c814408077b900047c8084080074b08c99c8004,
  0x800de7029a188020081bfd1000f3880ca03377400f608007130025f8805a055e9c00140c0094004001f9ec01f4080064d00352482ee0b5708001002fe68002c080017b12a900806408003d102b938801208002d700aecc81382d33fc00680802d1d0016fc8022080283f082770804e0800fa704f704806c080090503ddac8104024b84001e22bba8001608068ff005b2c806e02ae90004e06955400d63b9f2800240800f3144eec0807e032d3c004a080990002a5184340058789c24000e08010b10010f080342371f8006c3f36900074060358005a39ee9c00220800241066150802a081230b00042c854c080010d0688bc80500805071015dc480360aa4691000008804c08006ad0e89e080089604f0002a0808dcb000514804e0802047003260802458a8e80006080402b0017fc805a3327c8001c020be000420bf1240026,
  0x97a34003602e170000e04468c00100800bc302d15c803c08daac1000024807224e8f8000c0801fe100f9c08038080603700037080580803029046620807e13ce840014186cc4001c080475d010104801408078ad005cb48048080241900df0480040b8c5c007a080d4a5003f708028546b40000c0800445005e988078080412100595881d6cac424013608002e33a6fe081ec08001f708b188836e0b9db5500000481420460f8001a339eec0030713ccc000a08007b5366cc0801a080245f00454480244d3b040030080094d0027148088080005904961480140800d7900b61480105175fc006e328cf0001e84ca4c000a080023900b5e080c008023090341a08012080006502349c803c08003cb2f1264805a08083ed00b310808a080099b2e767c80500e2a8c00b81fc9a4000808029690014b4800a08002b329a6a8802008084f1002348803a08006a314e59c8014080d117007954800a,
  0x8010f3003a2c800808011ab2441cc80580b4abc0048a21c1400e6080025f0f093880840800853006fd0800a0820c1b0000e480744264940024080025764c754828808038e100f6dc81fe0a1740041a4df86c000a04ac2800120806f9b001e3c802a080052907a28080c00800013080010d158401010408024df01f46880ba0805bd5005924800c41fa2c001c08000e508001b1019b55001408074e1000244803a01cb78000c08039a7001680800c080353b00bbc880125e7784002642efa8000a084e55d000114800632f9e8004e0804bd903ceac805c0425e40166080047faaa888800c5e1a6000300800dd5079740800c0800f2901b048802408003c717eda0807808000c734959080680800e8f3f47e08790726f00005a08000fb080020907dfdd0050b0638c000c08007b510a3d4800c8011ac003608017231da530804008003fb0800745004cb1006e080298300bd7c80580800ddb0240cc800c127b0c0008080621d000b548040,
  0x8004ff5b422c802cb01bcc00248167fc00b2080220300234081b008b4cc5000060806c080556f026ec88006080062f02d68480b60800709002f3080123f44ec009c31b07c003c08001bb486cbc80d00800b3f014c648098030d1c002408075f50008fc805208010510057008006080563300642c8002023e10010c443238014c12fac00058080006508000c715db3103120809751000bdc8132175db801d00817f210014f8800a05871c002c08205bd00036480364281100102afd354011233dab80032080f79d0015148058099b9400a8d44d7400680767d4003608005298421f880220850dd100009c80a25b08c0000e09392df00001c8178036b340128162c04003a629eb000380806f17019300806008003fb0215c081840800aa9024f788168080076d0040688140086c5e1000178802209aa2dd00000c802a08000710584708014080cc4d0008088018080056573f2888022,
  0x8035bd003570810e17b77c00861f979801660bdc6c01ce15f1200044877858001e082cc570000f4806a082d65b00064880320815893000d1c8052083a1230003c0802c157828002e0b75ac00bc0809a5700037480180800af3308b7c806a64e6300038080017f08001b70ebe2101e40294d8009c0800293391920805609e583d0000148046080b3110002588072085c3c900006c804401eee402643f7f6c007e01eb1800de0800d690139c4802a080055d00b90880240803d91000e60827011bb80004202c95c0102080092b18aef880100f1b7800064fb4ec0048080273700bc7c8030080057747061c802adc072800440800581012200803608006cd074fbc801c080014b017ba4807e080071300afe080024264cc00466bfa30003c080010f03acc8806c08011d102cb80808c7a4a880232080018500bbbc82b40800851002ffc80580800a390029048036080061f009780801e,
  0x3d0a88010408081df001bb0801c11b8d800082baae800348a8ca0001a040e4c000408064f10005c480500dc88c000a0800a9310ba50805c080393d004e58804e08002bd080074b00745d001e261ee0005a08001af02b1cc80d001ef3c003608000833d9f2080260805411006e6c803a080002919fe60801e100008bb9a30c800208c9b3b00002080ca0802c090081cc80ce0c3af00652080042516e69c80fe2f771000340865f80006086f5b700003c800865939c0024bf891c000a08097930036f0801e080109106876c804e08021b301e2288024080011b02673080660800293056e8c803e0c8ab800160816165000534803c080364d0017f4800608020b1010248803c0800133110760805c0801675002308804c22a310001e0802e0d0036fc800e0806bbd000568803c084cbf70002c0801207402c017ab40a58007c08c47d700009080260800f530182a4806c929d1c00720287d8001c,
  0x5e950c010489f0e400460801c730010e08020080477d00062080c635bd6c00b48ebebc03f02c3efc003c04a2b4001e08046cf00068880040633f0006608038b70019ec80600800c9101728c80840800c0b044bbc809c08008a505a5c480c00800655004ac4801807878c003002bfbc0042024d50002c0814a950018e8808208017f303885c804e080014b023e388002082d7cd000434807808028bb00e8fc80be0800ad939e4d8800805c7880028176e9800a20880be5000114804e080016701e9d8803e0824fd300052c82760801597002f2080100829dd90006c0807e08002a580337c801851f6540042080001d08c61080241d21580008445ca8002e0800d1f0024fc80060e03d0003c080dd170037c8802cb18f800028080007f080059905c73100ae086dc15000024805c2eed3400ae441940021c0804a230047f881f00804b1300052880300800d010023b8807e080f36700072c805a,
  0x80c7a50044d480580654240014855c5c016240a98001fc080003d0552a881bc08001a508002cf04cd710008080010d27a90080100802a8b009360802006aae0003a080042700563480560808425000f8080a808034130006d0802e08144130008f4801e33dc3801ec080c989001a40800e08006fb2b5a9c809c080888500062c801e080033b0046f080e81ff2600038076c30000c0ebb68004608001f77b80f48012029cb8007a080376100134c80e808051df000dec82ae11199800228a7bb400560761a80016253f1400080800407022d0c800a21a4b8001408823c7000020803408007bb5fbab8808c0800ddb007b20834008009eb004da0811039428002a41864380018080008308001d3036289000808018e50181e8800c0800a570780e0803a0805f5d0028d4802604cd60005404e928000a0804307002a8480067505580008080c997006c8880220800577028d9480a2568d400006,
  0xd55030005408646750000f880160801d35002a548006080004f08003050a857100f208004bd2a3cac843608004270f5a008072131b1400a84c78140014019e14003408009fd03caec8060cb85cc000e0812733001fa080e2080015d08001a310703500020832db50001d880341ed7d000720800aab0058ec807447c1ac00300800eb9001754803a17e350007808018d117142081ce08010fd007fd4809e0800dab001a18806608028670015c4800c11b394002e080109301b91880020800071080033d03d06d001e61641800604b3298001619c134006e266d80003408006fd103788853a64d0ac00f00d346400021193c000a208007c31faf8480040803835004c5c806e034bb8000a08000ef05e6d4803c312354000c0935c8300003c8012080110505f010800e08003470071b4803406ca2c005608000b51037e0801e03be0c00181105cc009002c14c0028080025101766480d4,
  0x8ffd19000010812a0801aad00396c815603477000920800b9354391c8036063e00006402134800385f6408001608004eb01bb348036080101f094d70803808189cb000140801601f44c000201b970000a08044c90049a480380800e570042a4804e0802c770240708258788cc002bca551a800561c8bb40076081d86f000b10805a2ebaec0012080045d048fa880140207100028082187b0001e0801e02001c00120231000212080c9cb00075482bc08316670000548014918de4002a08305ef0002a8801808294310000b8802808001eb7dd55880423f2d84001e080341b000f78800e2dd814020408007b55c939c820808002390245f4817c080004f08001b1072ac500ea0a4409d00000880108fcd480012080a3db000204800202d320000c0800da3126dd880280801fe7000888801e0806ca900e994801e080018d01b18080840804db101429880423161f400500801a2d000b2c8012,
  0x76ba80066080010113ab14802c02446c00420800053080006706a221001282fc3400340800161042aa4803c04707c0018085e61b000084832608000959660e0814e27b00400061c4d78002c173e60001e0805bf101badc801e0ea208001e080187f000b9c80360271c000723c46fc00ee01c98000540345480006067b9c006c0817a590001ec807a02710003d22b658c00060801ec10015d080120800fb30014bc803405846400422556c0000c0806b9f018bb8805002be2800940803b45065d60803008006831bd20080840806ca1011c88801830682800360800641002d24804a08001cf06384880600334e801ec081e7ed00023080fc1dc6c802681fa95800561f0d3c00040454440006d86498001e08000494921d480300801c3d012dbc803208001e7178c8880ac08001cf0fc0908102080150b0b8a04802a08001910cd2d88134,
  0x8011a1017140801e08002c500b9ec8036027398005a033a3c00be137ad8007e08003f102a83481381e59c401c20800b3f007008802a081684000808008f901070c806c08008150020d4801e0dac800250024ae0033e0800a214bb734809a0800eb10742508060479cd0000e080305500280c803a0804459021960803008001c100d980802a0a375b100000c80060801297000c608014080619d002ac88004080c6b300111080140809d970085b880520267cc00260800101080035f020639000608191e10000a480cc08002950080bc802a4516600018080004f08001372287310084075328009608014c0160082662100024c829c024c5c004608dd3800020803cbf0096c4806a08022a3024d20800c0800b8d08077880440f8380003408001f3045b28823c06a8a002626473c4002608004c708dc70800a08040eb0005dc803e08007b535320080480883bf70001308022247a64004a91e4b80088,
  0x80007f025a3081080802479000760805808001c908001fd0980110152080017f080057700bd7502320844f3b000378806c08004692294d0803616d0ac001a08008ad2c1910801608083510001d480600800e090065dc80b41985f4008c08000c161787c801008001850c8cdc853c2cb9ac016c420a74006008019ed002ed480621fed90001208003b9063d6c800c13a3fc00302ea414003016115c001834111c0058086537100003c804e10d7d8000e080653f0056ec802808017950031148008a477ac003a08001e7026bf8807208001eb075f0c8012080019900d02080bc1e6d280070284cb804ec08024af00c3f0802a08007370b83a48020080285d002eb48010080191501683c800c08005f34bfd8c807416b064005a080033b05dd2880460806bbf001ca4803e0346c000d00d5c60000608000b56b06f4804408000c70dbdac804e080123103d4f080ac0800287277a58805c08096e50036a08006080443f00170c808a,
  0x8618f4034e230c2800200808923000e388070080018501684880623810bc0046080010d00dbd8807a080f7910009ac806c080103900a47480583d34dc0014b9bf0c001843d20c004e4c6aa8004e08041bf027bcc801008000e5035de4801808e284000647c0a0001a098b84000a0a0de800440802947003850807e0800281015f74809608058ab006d78802213e12c002a0b919000bc181e6801da3f0adc03364d8c4803d231051400e4080698900f6a48028080673f0070bc811c1bba4c00040800515014c7c8020080099b0059ec801c01e4bc0018081c30f00086480300350ac000c08008f90c207c802a08070ed00112880380758780022027d7400600800eb903da048072039e100018081cba70004808024080060d044808803608005b306a56c80381e73c400303173a4002e037f2000360852fc0062,
  0x80273500c4d8800c0801a2d008f5080421bea040012080944f009d28806a88a45401aa041460046e0c87b4001e08002c5183c78803206d6540036080db5500710883060801f99000a4c8114081c49500014c807c97da0c006208026ad001a688016081818100060c80080b6e7c001608004070bfa608008080a7ed0059b0801c08077ad000c788084083fac70002d0806c33a5d800246458d00026080ec5d00400c80120800cb51529808030089020001608000b3016a1c80140800191013d44804e34a890000a08004c13a9b6c821e0802c0f08ec60805e029cc400325ab440003c0801835211f48802e08003130204cc802a08003d701a9e880c803ffc800a608172d50000e483ea05b60801c22449ec000208029870006208006080360503c56c8066c20c68004e04b1340072074fc80006046b8c006404f8cc0018130c5c005a0802485000db0801e,
  0x83433d000078806c0ed36000c807d390013008013c300549081c80800e3b03e52080ea03b814005610000530f5060801801a8d000100802a6506bf10800e479cfc005247b89000560a675c00480842efb00004c807e3b8178024a0800b9b2554148042080001f08001370aa281004808005110052b08026080433900490c8030475894002e9443b80038080657100d868806608443f500004c80120804253000e38802a319c4c003a21d2c001740804d8d0094088074080b4e30034f082fe030a4401aa08005ab0286e080de147a7400020813bc10007a0800aa6fd0400808dc7fc00469dee400044050848004872d83800280801c9914443880b6a8cd0400120802a550137088048a631a800544b0c70000c4ab708001e02fe54004059988c000608035e701db50805a30fda4000e08000c103b360803a18b9ac0032,
  0x800655688848806608001910092f4810208b9ad90000188036080bff3001704842c60d0ec00720819d8f00009080803e53d0001c0800185091578812e080f58d0011a4801606e1f00014082d0c50002c8803a081ba190012b480020399700024080266503f458800a080417b00056480780800049bad86c80025bebc0002e52a844000e022558002a08acbf500007480240800b1197f3c4800c4b3574006a081dfa50009c0801a0803ae1041e04812042bd7c00fa080006b030e2880da098efbf00001483548f4a9c003404e65400360801aff190ab880660804e0500189c805a080004913819880140800f4d002a8080a24a419400e4087ddfb00006480220e7330004a080ed5b00280c829808080150001bc80de0801cc9018b7080501099f0002e080011b0577ec804a080676f000b6080a0538b60000e027124003c0801367001894805408003a90509cc800a080295d031170805a0da49c0012,
  0x145488001808001393ff378802608009852dc1cc80940547a4019808023b100f984820a080006d2da41081d4080503f00dab881260802141000eac8020059f2c00060228d0000c0b4fe80046053ba400562f716000480800b1b7879908054080051702e718805a08002e30078c4800a08000b30a12e080ea08055b700bd8481aa08c7fe50000488078080dc99000138800808000a335a848808408004250290f0800681a04c001e2e3cb8008a086063d000194806a1000011c4c500814a19fa7c024c0800833007eb48096080043f08008c30039790002040ba400962641a8000602f9a4005a112ad8003a080143307b6fc8066080149f005028805c1bb2c000120903940036036550013208068d70080fc80660bb100009c45f0c80022080be5d000174803e0800d7901c088812008054d1000628802e11a00c00b66ee100002a036e2c003a087aae500016880a8,
  0x801f85008010800608013811ab8b48096080004708003fb0a9d59004401bd30001608005e70066e480aa080035b020f30802808001e7124800800c0801a35016f38803c2a6f90000608000671f2954803208000ef7f7300800a092e06300000c80480467940120080071f002994810806c99c019804d1fc00080b9abc000a0803701024828800644d6540090080082304458c803e080c6cb000550800c54a318001ca13c4000081794d0000a08004198bc50c80360c0570009c080ea7d0022c8802c0a0760001c080ebb10007f881920802fed007d4c81b64150c8002c080384100a1808042081d3510003d4819809d66c00fcd5fb74001cb36814007e0804d6b01fe60803c0800755006d6880243000003c616a08030517380001a03f314004e08033fd00c73080a808000c7162e20804008098cf00066080ce091e4390000148004085044900006c808608562b5000070807e633304002e,
  0x801529000ef08070264690002c051d480004080166f0058b0802608d698b00001480d208254170008208040080038b0bc2e0807e0802c350056f480186ff92400540aee6400180800e0901c07482c608087dd000b50839008009710099d0800608030d10072c4803408008531270d480120801a2d03f228801e081657900021c803c0800e3b0129e4800e0806c2900243880420371cc001c1fab1400140802405003e0c806a08032ad000d5081942ce3d802d03aefe80010019ab8001a432b8c00400802cb3003564809c0883a2300003c8066107c7000260d8d2400580802bf90053648018080549d00b1b48060bad98c001e0801bef000d68807808004b100d968800c0800493005280800e0439e400220329a00090080b91d002a0080261b8a6400040217d4002c26ce540004080112700132c808a9832f80030068c28001e1be21400020800be911d2088004,
  0x80029300da7480782c71b4017205694002127aaca402b00e50ec000817419400180576ec002a08004cf0fdec8807c0800b2d045cf08020080468d001bd0800c080358d03f448808a16d9ec0064082fda30000b4804a0802b3d014b7880e402dda0008802a9f0001848e0a000200338e000582a3ed0008402aac80170176dc8002407ccc0002a0fd3cc00820804bd9007c388068055798009a0808ab5000b64811408000df0253bc813a0800463080050b006509046267217c001e080024b00921880040803995041ac0801a08000973fe74c803410d73c008a024bd000b459ad0800140ef38001ae08011c50219e4806208015490750a080460800b3f0176f4805408006d9057e64800608012c1003ae0800219a71c006c14b76c001e0808d5f000248802a0800d2100152c800c0b17f4000c080464302260c814808003d108004550084550212,
  0x80064d034d44802e08001bb080034702778100fe09bf5c00769458b800bc0a606001e4403b780008080118d00bb5880b80804a450276a8801e05712c000e4104800010080016f40cda08056473e84012c1110d4018008016f701ab34831009b54400327c1d280040081715f001698801a082d1c900019c801808029d70944748006080268f0011d880466329f400320805209000d58802808008bfaab638802a01fa7c003008003fd00eb2c80180800dc90015fc80c00800241081714805a0808a0b002af080380831c430000a0804066c1e0000e08004c700d4fc802a1ff270018a082c11f00006c80bc4bdedc0246080320901b928802408096ef000910803401ad1800441983e000e4080009708003e503a2b9005e10e3b4002a08020510046388018d9b4c800740802c41000d908064793728000e080085d2e21e4801608006f700546080cc09c506700001880ae0803cbf016e9c802c,
  0xb0a10053408b67eb0000288016080833f0008048002083f4330000388054080002f08003c70fd7310022080031d03c18c802608004cd007e40806408000e5013a88802a82389c00305b7a8400145ed2c4000a08000c706c5e8801e387444008a080009508000ef38b1b9017c08002e700efc080600812f2b001a00802205a354006001d5d40012080c99d00514880081e9a88006408010a500b400801e0800943470acc808a0809caf0002108036bed244002608334390000c880540802b990076f0800a08000e5033f9c807808bafa300005480120800c6d1ecd08806c08236ed000690804a0800c77225dc480f402364c019e3e380800bc0fad200066080363100890c80e40802d1d00440c800a08000d308653884ee30f0bc000a080010d013008800c080065b023c70804a032ef4000c0805bfd00035c804e118798000a11739c00422488b000240f4f3800b6,
]

theorem S0 : RSFrame.seg 52065203000000 52065203998796 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014414415551510500555514554104554514411555554155555514554514554554015555155555455515555515515555555551555455555555555551555555551555555555555555555555555555555515555555555555555555555555555555551555555515555555555515455554555555555555555555555511555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065202991808 0x0 D0 7642 = true := by decide +kernel

theorem F : RSFrame.finOK 52065203000000 52065204000000 52065203998796 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014414415551510500555514554104554514411555554155555514554514554554015555155555455515555515515555555551555455555555555551555555551555555555555555555555555555555515555555555555555555555555555555551555555515555555555515455554555555555555555555555511555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065203 * 1000000 ≤ n → n < 52065204 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065203000000 52065202991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065203 <= b) (hhi : b < 52065204) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065203 52065204 RSData.cov b hb hlo hhi
