-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065340
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:31.593415+00:00
-- url     : https://prove2.me/submissions/04c475e4-9f77-4517-b2ca-07d7d4b11214

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065340. Every even n in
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
  0x80033b02d0ac80600bdd23d000004840c09cb64001e021e10002c08006656633f880640ea03000380294e0000a07d91c003602796000363cdcd4002a04926000060804fa500d85480121aa5d0009608248f5000f5480b408010c10012b4802c495f8c00b20b41e000e40801e3d002448811c380660000c0800269adc128804208062db002e7c803c08026cb0052e4809608008e114bae08034080234504c2788006c561cc00b628000055a0a0080e468ec48041e08030b9004b54805c65df2c006c080c63500013480120802fa501ffb8804026b27800380800a131a5478803a213e94000c26109c003e3b31d0000a0b95ec0006219ab000a2971c4c0048080c8a100075c803282988800060801727098b6c802808008ad14f7248002032a280094086416f00009080cc0802c390031988002081000f0036f480ba0800527364a2095b4,
  0x83e75f000504805a0801c27121110806c080102b145848803c180000584b580c06207cef4004008001eb0f255c800608007eb1879b080541262e8001e33f2dc00ba1d5b18006e080072700a694800a422178000223c8dc00120800a1f01814081420800a8b064bcc841c080065500496c80167b46c8002c080003d085a808022342d14001a08002770ddc6880420800ffd001c1c80c60734f8001656229c0056124120001c08006df00a3f88048080e01d0009d8800e08005cb14557c803601be50001e0212cc00360807e41000518805a04785400422000007bfdf70801e0bb24a70000048052080028349b330808a080543b018dd480b00acd2c00360d13f000dc02fdd80006080029503e61c8012aa4318002a359574006c081bd0d000084809e080002b1f63a0800444bc080038080011502aff8810c0801feb00d170802c080035f0800443010989007e0808e690006c481bc,
  0x4452c00c808018f503f38c80340804f8500264c804436c6ec00600a23f401540802e1f02eddc800e080187f0293e080880837c39000450803c4ace9800186071580044891ca000120224e4005e13080003f208004cf01c43c800c09d81c0028653544000608009890124f880621163ec000608009ad37f0a8805e03abb4002a0801949038298804404f04000340800757d71d38804832d858008a080038b0064148050034e7c00480b227c00167bdf38006c6e5b00002611e324002a0801cb503fe2081f608013eb0b3bd4803204ae10005a08b8d401d455f1b400e460895c0334100003ba60af4815e114ec80004080006705b4408060080005308004b10b0401000c0d3c38002aa33efc004a08015c5061700801008308a700006080081f1230014808006650bbbc080300346e0004a118d440064,
  0x7a23800142c6e60003c04c3d8005a0804df90004c481a88dd6d40122080361100346080060806745005dd4801c0802531007fec80780802467001e548006081210f000660801a09abc75000014800c03aa54001c08000bf08001851458fd000c08004270111cc854c04b69c012e3f1970001808000df504aa08006081394000c4e8e7c00340213e4002c08012292f1f2c802406491c000a0d752000420802b1300210c802c080025f08006490078450006080416503f458802a080da3f00019c80dc080049305708481ca08dc7a7000028800c0801f39003100804c082f0a5000228813803f8b800540299d00050081641b0022f080060b05f40004512b5c00180807e2b016ca4801a08093800e45617f000340801645013a2882ee080b17f00b3ac822a080045508142880240869cb900013080826ace84001209a578001e217d04005602e880000608c1140328,
  0x6141c004408456f700008c800408250550000e48092347b780016429c3c0002089608003c32e040006c08335930004e88042ad1e2c000c080059f029dec802a01ef0800a608044a100f7a4815644fe800374080fef500567880240552d0003c08014a100b3388018402718001c080028108005cb007f5100f0b90010009608082310107f4804e4b9858000eb315ec001808ae85700007c80660800de70868d080040806a8d000d6880560800655019b7c80229e8ff8004e080023300848480563d645001081356e000300db1000034027558013201eb9400b60800dd508f45880840805f47013f4080ee11745c008a0801951000db0840a082818f00016c808208007f70493388092080028d06589481140821c4f000074800a9038b800d20336cc002405076c001208001df009b88801a081cf0f0000bc80760802f75001758801a0f45a40016,
  0x162478003c2aca700022081eae50008f4801835421c001407294c00060803923000d288048080dc390043588036080061f0642c48102080399b03f418808408020e30022a0804e133a2401540800edb01a84480ec12277c02f808002ef03138c80f20232d000220802abb000c9c803236f508006a0800d0300120c8066080ec4d001b488024102ae000720801877000984803e8fa1c0001208002c50057c482640811327000e6c80401751940020080241701381c8018082cc5100032c800a08002590939f08096095fad500000c801808198bf00032480600c0a1400720803afd00327080243484c8000808024290007d8803a08012c100102c80540422f400060800c9d0818d080860815bab00010c8012081102d0001a080122934ac004608000290f40b082b27e8484000201e23800a8080119b0d6178822e04184c00a6101c70014a08014750079448012080201d020478801e,
  0x2c0bd0002808005f3011f40801e04bffc001e08019810b31d8802a0800359008acc8036080dfab000798801e080283f0d78ec805a080bd59002fb8807a04d2240034080035b28f554806258496801a40801645005d7081260846d4700011c8004dad63c00f0080130700a41c808c0c6ea4001004722c005a080739300033080ae4355c4001e0800061080011977b30900240801b65000bd0804408001250bdb1881de0800ad9009f248018080e00300036c804e08004070800469009ea1005acb98440026520ee0003408024f700a518807e0805e1300033c80721a3478003e02cdf40004452214006809256c00120821fe9000aa080ac0556f802cc0812f9b000130837030000036ceb30801a080dc610001b480222fcfe8002c0800dd31e2cc080580801b550275108078080076d0a4a60808c0802b33001e28806408003d776ee40814c08005574338c8810c080e7cd002490800c080cea70004f8807e08002590f3954801a,
  0x8003d70049c8804e165084004e01ec30001e121c2c0020080fc4f000fbc80c40800ac100afd4807e08538150002708024b6401800c0bf12b8006c08000891f8ab0803c080aca90014288014080020b02ef9080d208002bd0085ac8108319204005e080035bbc6b8080c00800259080040901d10100140800c41001a68803a0800d3d0d470c810e6aa02800140945ca900002080880811ec9000db080f65e5114036878f92c027408001eb21537c801e082a8390000f0800211762c001c080061749410c806c08041bd00045c801a40e028000408005ab083a60805c0800a9f007aa8800468b9e0000e25d8240004d47b4c004e080002f0800115076f21007a0217c4017a08012530387e8808208001df0b69f480c201b73000d808000bf08000f1031241001c141678005a08094450005048050080dd5700010c8022080087125c710800865266001ce035044003c080254b0783448016080175d000ba08008,
  0x80089f003e70800c01dfb800143a883000ba04829c001e08184f9000140804e027584004008edce50000548092080136900448080840810f5b000488800c0800c8300d8a0811e094a04005c080035500b55480461bb16000bcb0ad5800c4058ce001d008b548900004080160804b25004e0c81d008013c328829c8136084c04b00004882040800059041a00800e05b3640030082a11300005c800a08011050176d080aa020aa400528c4c48000e08017b301819c800a1db4280024074700000605d26400aa080244300a1e0806402d25800980809199000ab8803c0801acf000bb0807e08000e5017edc803408036ad00189c803c08006a314bf2c81040c515c02e608002410ed1808014026968000aac580400425c7b400014321208007e01c4fc007801f74402e2080543b002278830008017c9003e088018080305908dc3880100fd0980018,
  0xa45c4500000c80d4080121d1be22480a839ff8c00105f5a7c005052c01c0046080254b00196880140811be10001f080400d65f000e404c33800268e1cd400100800c77656ed48054080028703b73c802c08075910002cc804e0800acf6bad00803c52ec98001808041f30215d88040c406680006081152d00138c8056c9c1600048082bb9100031080ac4a3e3806a8080100330c3d88054080013d010140806604f8fc005085039c003c0818e7d000194800a16c818002c58d5700048029860000c1c15e8000c08000ad08000e38ef7f1009008005817ece50800c0984b8003c63b7800058080476f000390803e0812b3f002a448016727458001e087e0400120800e1d011c88803208065a5019604801808016e50030148024080d5ef0045748064080153703d82480321c354000c008009a300d4c082448f0058009c08007514a8680813202ef4401b6,
  0x8011590a968c81380b4984001408004a300d6e48064081727f0002f4802a08298d50002a0807e08003d707a88c824c0800119048894800208004cf0e5ad8801c08004d51ae290801e08001b102cf1c809808005ad019e7480e8080d661000c54802443fa4c027c080d4b1005874803808004eb0055b4802a08001fd060070801e16cce40010c61df4001a0802077140e00801c0b0c880024080010d736f80802008001c101414080120805a0d0265b4800c1306b4004802221c0012022f10001e16aa1c0078083045100008c80720800b115039c08060249280000c0803ffd0100a88030c1491800480806ffd00f428806c080cc4d000aa0806608f524004e66faa800520804aef032f94822e08000a3021f488026080490d00089c8066080391d051d6080582de19000381a0f0000127b4fac0024085e6ab00007c801e07c828000c2b5340005801bed00036080033dc43cec80b4,
  0xcf888400d608b7365000048800e0827d40096a0e6b0001e4d8e7c00a208008410072b0801e080062f014564808216215003566de67c00a60800685011b9880f2080243d02354c814a019de0003a04e624000e0d7450000a6bd8dc001408006fb0103f4802802bd940012095b2000260e770c007c080024bb4d434801e08040670534608186083b66500005480ba48fc6002162ff52c000e0b0ab2500000880040801307001d708012080078b006dec802608033670256a080040800371020ef8808c521b40006c0960bc100002881f8080055700fdb8805a17b62401984ae6cc000a05940000b408001f308a3488074080f74f0002b0810659cd9c0078d3458c000c080e203000c3c805c808eac002846d2bc009e089948009c02a0a000f008088f3000a4080dc0cfa980002082f063000154810e0800737ca45b8800a,
  0x80374502b1ec8040075a74008a080003d0738d8800210057400040460bc000c08029030e0cf4806209ad8110000108064080031d01a0288084080120d1d5740810e050154032c07ed04004c080074500a224803c08006551f62b4802a08001fd08002cf01e9d90026cc074c0052080cc41001428802608a56c01420afc0800fe084939d00025c80580802ddf0147b4800c080058f0c030c808a1bc1b0001a206d7400ae258ec0005a0800f53036bbc811e0802ac501a3d0816a080598900148c805808012b9001d9480060e4cc0001a08bef1b000014800a080c7c1000168800edb323c01180803c0d068a54809e08000b502e49080940800425015978821202524c01a86d21ec004e0801d71003a68801a024eec002a08000e5bde1b0801e0ab34c005203b9100132082c3bf0008c4802015778c0034043adc01f2c5832000260c8dc40046083d5230001f88002,
  0x809887001a90800a080017f0cb214802c150f4c0060080051b906604800a081460f0002d0807808004810099c08018038d90003c02dbe800788832d8003c080059902c070801a1705ac00040809f6d00d86c801a0800b03001f40808e08002810be5e4800202cf20003c080220f007088805a088c00b00005c80fa031e00007205253c005415951c009608042f100d5788020088f6e900009880100994f80018080205f002178806c088d48d00012080021a5e44002202cc5800180805345007578802a0800b2900473480e00e29040082080109d02b2908084861618016208045c700039c815c4109f4010a080028d0e1ab880104c6cc80050052e3801848a0990025a9eba8c022208282f7000208801269cb6c001e08005db011e88802aca8424002208111fb002400800e6b143c00700420cc005008050c902806480b401e1f40078,
  0x80125f0044e08004105eb80020c134c8001e0800cc7004c54801c0800bf54670f480321652c0002408a6aa1000038809a03966c0038080222101af0c80a008009a30121d4808a0800a8102100084c20f2f1c0258081f2a100012c800e0800a49002110801282dadc00ac61329c005a080031d07ed80802c4ca4380006080da7700205c804048f6e4000c08002dd609834800e0802c39012178801e08566690000348006080031302dfa0805a149bdc006601af2000309397c00016080568300a23c8096080166f0195a88002080b0cf000184802808079670002648008b4f0d40078050fe4000608033f103bc38802e08138110012b4800e08059e301ed1080040800a3d0d24088008080011b011828813808040a3027f5884620453d400b208000fb1e2d6082ae0800a1f075ed480b4082819b00022c80220800eb70d07e88002026114004c080519700ca44809e08006b900da80800c0830ae7000118803c,
  0x8277930000d880e6081fbfb00037c80d2083b90500024880f008b52802a60229ac03d804094c001c0c6a7400082876fc005816428c006608014b1000e8880a208079d900020480200800f17001b34801008196d5000ce4802a8e66e000785d91500002c42d64000a0800b030a67288054080aa710032708020080004903bbf08028a280a0005491d5c80036767d24003e0800e8f00cdf0801c89f35800d29364a400560800eef0013a8800a0802135001ddc80440823cc002e060f3000241a8ff8001816d268005c080041b00e7e080de0800dab05b2c4846015ec0402b408115ff000f7c80fac11e6801040247000054081600f0000f8806645c11c001c33d5b4001e0402d80048b1f918001e0802665002d3c806275600800280873907000108802a1800005c107dc802c0511c40088080943f0010a4800e,
  0x406cc003a080004f08003010b86e1007e025df400320801aff05e7c080180650f000d002cb5002c60bcc14000408000b5033d2c8276600b100018080a8b50036c080aa08045110011248024026104003094db7c003c0856975000034802a149d38002e065bbc0012080032908006c5009a6900b604e8a4009a0bcd48001408010870099b08010080022d166890800e022bd4008a080065301eda081c80803469000bf081000800dab004d7081860490a4014097fa9c000a1e64b0000808029ab00e2a0810008002ef0062a0808c17ef1801c20c33ae700000480ba0800d1f09bed0809a0b850c000608003b9080cd0804a2a00ac00160b8fb0000208043eb016d54801c34af1c00d208004ff13f65080960d1c7c003207de60003c0804d330002f8801c94dcd0004a080150500112c8028079df40002142a48009ac3c57c0036,
  0x808893003858800c231c000012080359b01a094803e080050b0171e080a8082e96d0009708070618b70002c5cee58000c08085db0026c08084080073773fc4880348f78d0014a080008b01e81c80440fb12c001e026d88008808003733f4188801a08015c503568c806008007db946ed48058080285b0d460480fe0323a800b208003f50060cc806ec64be8052608010690e5e9c800e0284e0002a04b6140054082ccbf00016c80220861b7700006080980728f00022081095b0054848024080008304a97c808c1064e40018080069d038e5480549b19340064080087100ae6c8048080120d00537c801e08004c70618608038080024b0800295045a11007c101bf8008652cc0c002e08000c708004eb0250510012080a8a900239480b4890f7c01140809241003abc80ce08000b51f9400801003eb20004a0813987000184800acae3780006bc3ff4005c409ae4003a080001f1ffe008176,
  0x222a20001e0802c5901f62c80140d5f44000cb8fb7400782ab71c00780804c3300247480100804813029cac801401e6a400460800f251001d0802c08128dd002798800608003df080052700431d001829e624007236f81800160818d1f000294803605f9a000ba182acc003c08003ad2cabdc80620cc2b000e208044830082d480503406c4015c08b38db00001c80fa0473a000e602dbbc02a60854d130000c8807808013690030e88034082c8190003f080124c359c0018080375d00135c8012080166908fcb8805c08001b701c640802e08018e5214a94803608008ef00d69880380a4d0800126b4ed4009c08007c99c5a6481188b91f400123f84d800060800c950047ac81260f4f80002403e74800320801127000e5c801e09e6f8002407a0900418080605f0074a0816408000a342855881c633e7fc000802de9c004608013d93d2930800c,
  0x8026dd002048803a08012d1002cc4801208042050035408186b9cc04000c080041900ec0480020ead78001e38ec54008a840a580034086d10b000120803e06044c007203748000340f787800180800d6903ac3880380807a570100b880781dbe8805a04b7b98021c0801105001e5080340801c99002da8800c08002b302f9d0802408004c1012d6880480818b650000a880f2019c4c004ec857c8001e023984001e0800593b6dd4080a208000710321dc8010024234000c01d3dc0026032528003408006fd5b5d50806c0800119bd526880540800191080040901d611003008003730059d0800609c44f700000c80745d05e40010082982d0000b4804a72950800d68ef89c030c042c2404fa045ad0001c01fd88000808bb68001036dde800560ce914000c08025730011cc802a1ba0f000b8080008b01b36080a4023ab800dc,
  0xf127c000a080116f2255b8800241c2ac00b20b53e0003009e700006c08006238edf888060080269f000be8801e084306100009c8006044ca0001808000c5022b308012081612700018c8042634938001808006f7002b0881820800683029a8c81ce1b8488007008000e3088038802a08044d70009e4801e0800a850dc5d880309ed6d8003e08018ad0010ac800608005770b5720807808024df00073082ee08f415900001482ac080187f046dec802e24a860001e080223901ce6c80080b411c001e0f7ee8008211ec8c004207be10001212897c001e08000531d9f10801402c9a8001c08084f1001590802a091ef8d000024803808271010000948100b58bf4001209b6a5b000018802ab96cc4002c074a94013002f784038a02dc78006e080061107980480f612820000fa5cb52400aa02d1d8000608041f900c7c480220802a2f03a5a88008,
  0x9e07c001a08035ef000c08808a02996c004607a178001a01d02c000608005c97967d8808230026400204d3714001608148af0019388054080014b1d6e2080480800095076a708014080156b0a502880720c77740054080e83d0012ec8042027b3800ae0803299003b148052080137b001d8880bc0800d85002ce080e8080004915b67081e00800aa90429f086a8080155f0d2540802647a6ac0024032c2c0010080018d00c21c809601eba0001a0843c1b0003d4801805204c0004393e640018032a9c0014044eac002e081e5bd000240807a0802f6f00076c80120800d550216c880f42775c00006080660101a5ec808c485764000630a870003c06cde80058504738006c0801381003b108206080ed790005cc8042080227f0026008018030bf0002a0815bb10016948096080150b1c93f082700805f99000470814a080020b018a0482160800e8725cff080ea,
  0x7c747800c0080413f04d9e880baaf03a4002a0801d23000e10802c53df2800309ce9a80010080010102c478808c2cee2001000800f4d002520802601a69c03040f07ec0014080275503d4ec805e066ee8005022aaf8000c0800e2700f190808e08009f5002a84821c189414021e09bf2000420800751037244801e080577d0038e0801805e9100024080015b00b15880180411e8001c1cab80001e0841f3300023480125ab5e000620803ec3001e948130116b5c000c63d89c001808021d70ca1f4800649dbc8000e08071e100088c800c0839cef00008c804862ba3c01660800fa30048a882de1e9f340018111d84001602d000000c08c7f130000188044080008908002dd09aa61000a080008b0cae5480120804f6300067880a4035ea001900324c0036275ae34011e0800a63414cc0801436c208001c0804a03000a20802a,
  0x800ec3076ff8804a11377c007236e8300028a0a34000440802b97036a88800c08073ab00026080342a220800603180a8014a08062d700065486a40e239c001e03a520000c080c691000368801e0801d711bd2ac80060800503021a0080160802da1004434801220e0b0001e63e9c400906acf140044292bec00f49df5b40036083b32f00004880ea08008593720fc800208012af005de080240b26d8004850bd98003a2219c4002661d5e8000a0802a8b04400480240819f25001e84801e05c190006e08000c101f73c8018082890d000b3c81900803d37001cec82a247d800002a95d19c00ba0774e802fa08379870002ec80ba0800e09004070814a1155ac00061c3690002e080181d02f0948066316d280006080d82300093c8006080014b0fc450807473fe88008e086f99d000024800808051c100251c804008004250325ec8042,
  0x190760007c028d280042362634009c08226f10004ec800e08000d30d69f080040804ac5039d0880060807b55002f048068080023b07039480460802c69000a2080020362540052108318003cd2de000020103dc000820802573075b1c801e0800c77001980801e09284400060804997000ac8802a0800617002cdc80200eacec001c127e84005a08018eb0de88881d40805c8702c5b0817008013af0df81080162b8d74001208025070007e08036036da4000298821000b2080ce47001df4807e029610000204eaac0016080153700846084f8080487900075080785c46000008084f175000170802e2b7754002001ba6c00360808baf00e7f8810e35737c00120a973800780ff1a8001e1355140024968fbc001e13ffe800288e5888004a080015100f74c800c0803aa503ee6c8040080003d08000e3040a05007a08066970009888040,
  0x3be314002cd264fc005a080b3e100be608028080238f002790802a08007d35cebb48012080135701b708804818000172b3308809c080121d0e385080440809413003358801008002bdab2ec880060800b2d01d13c803c0804229043fbc809801a62c00f60337d80034081b9f70010e0870a0807673014abc803a08ad6800180801cf3001db88018080ad6500031880240800337237bd0801e031b9c001262259000061f034400680f7f4c0016486588004a0aeeb4000a41b920001e08000fb01413c80b41691ac00020ff758003a24351c005408004630f8814801a0806dcd001538801808020630513b8804c01a4600020a407e00012081e4f900099480160800295268590802a080049300465c8048080396b03890480260800bc30084e0806a0551dc007e080963500d95081ca96e8dc01e00ece6c03a208507910000e88198cb13f8004619b1bc000e,
  0x80017b080047f016045007803a5fc003608008bd06b01080080484a0001c06d308010e22322400960800b8908f160801208001cf08003710079ed004808074b90065f480540802e5700051c8030098f3401ec081830700032482760802f7500066080aa0800a4902f87c8196036f6000500800fe9016300804608043f900524480f20831067000070806408cb8b1000048804208002bd00867c803e081aef30003e880d008000bf065f2880200800557059f38806c0a58289000010801805c2a000100810ae900444080060829e6100080480440bf5e400840800425b4b62c8006da487800160800e1702ab1c80080c80b4015608000bf080011b0c865100c62bb61406100800a6f1bdfec800208002abafda808010b2c6e0002a19feb40060080c5d7002d2480020809085005668806402d780003c15a3380084055e00008008e30000e40379280016082e24000e0814afb000110800608009f50e7be4801c,
  0x8004a32c0bb0805a080025f0103a48030080cc43000e94813203e3b8002a7309740030080103901fecc800c0800a930049d480300800287495a8c809208002f504101880d0081123f002868866eba4a5c00064713e0000a056c7c00260801093017740815c08000d323e8f8801c08006fb018b1080060800925d6959c804e1270680038080040900c4a880460801aff0197dc803c08007db00cf84807802976c0020080064900251c8058080062f003c9c800608000fb019728801e08009f52925cc805037defc0012ce78c80010035f58007a080074b0134848046080020917a318803631b39c00bcd92e8c0264341f2c05f4019a54003439d88400320804be90007a8802a1738dc00120800bb90b59f0803a080092b002fdc803813906c00ae08007eb0041b080101ce6900072080844f000864800c08050e300ac4480180800cbb0014c48008076f9c00763d8858001e,
  0x8007db0214ac8006081997b0002808040080011b0189008068080010d065cb0809a039b7c00020800d8b009c28801c7802400024080d21f007cc8810a031ebc0010438dd4000c1c9be40008080e609001964803402202c006c080010708002930151bd003208022310015688004080770500045080383a700000a80802ce1004cd080c0270290075c03acd80058080064d0132488032081c1cf0004ac804c0802627000f54801a080296f01faa880e20807f6100d9448026037f58001e31573c000c080015d31e674801209d8be5000010801609b0dc00480800595003774801a08225550001a0800608028610a6f3c80280800b9300ef94800e8c9a9800041a9220001a344dd4008e1d6910006608015c1003c24801e0818253000138800808000ef080013702bb89004008a5a3f0000a88054080002f0765f0801806cf600012114234000c0800269c8dbf4807ec5c3880084080103f16f2608018,
  0x8057ef005750809c6cf3b8005808019b509c16880020806a2b00053c801608037070011b8800602fbec000608003a1008460804e08a412900002480a80805b0f000e4c803005dce4002a0800e1700a50080200800047080063d03fdc100580800097084b7085e401ab480042080062f012094803a05ee90006208371f500008c801e08381000481621c0003408006c5008a7880127e990c007832f4e401320800dab00b6a0819e080052709e0c480321ab04000061d4244000c0405740004231cb40042080127d382110804a04f7d4007c2884ec002408006bb04a27480061711500002c74974004e08000fb06b530801e080017f025d8c807808019151a048c84b005bf7c02823d5c8000340800de700cc18804262ef4400180277740012084147f0000c0800608033eb008bbc802c4f543c007008008ef0045fc814418d914002a0813b2b0001e0804a,
  0x286c9801b282efa4001e0e9948001c046560010e10806c00380809271005d1c800608001f7b518a8860408003470086408012080032b00ab3c80260bc6b0008ea586dc00260990e8000a08681a10000b4800208022a3013f9080100be3b0001e0505a4001e03bfb800721caa9c00080bdefc012ca0a5b4003c080285b0e8e04801c6f68340020080f8210002bc801c4acb14001aaac8d000280802ecd0048c080300804b1301a2e080c044982000682dbad0005a0805fbd0004f48040080343700264c801a083938016c106b90006008009fd001e30803608030df000c9c803c08025bd00627c80de080017bd625d08018023ac0050008612eb00004080180846e730002b0804c08075fb008e98802c025d20000608052ff0002b4806a08001a30f804080620690ec00128199f8001804727800a65b5cfc0086,
  0x803ff1001654802414d3d403b20801727139278800e0800d010068e480065510e0005a08047c30098bc804034341c0036522a80005008001cd087220800c058e58001e08039cd000fdc802282dc5800080800dab012b0880102e35480096b915c4002006d63c006417b3bc000808000bf080023301bb9d0024080275f00220c80460806673000600800e0800c1100cbec80a2306a600030080033d4f12c080fc080366b02b868835209345df00003c823c0803bc30085c480280833a330003548002126ea8000a0803341063f0c807e0801f1b0822a8805a8d183c0008080175d0adecc80a0084d83f0002c4803601b5b800140814e43000fb0802401df4800e2080cce90001d4801a08086c3001c7080b20aae15f00000c80780800cc788f2cc802c68a034001c080a76f00021c806e0801a1100b81080a8093a179000020801808008dd019670806412238800080a2e18013008009e301aad88060,
  0x31bf280004940dd000da08066b9001fac817205c3580024080c5c30024308084082009f000168802c065d7000062ac1dc0054080085db93594805e080fd6d001920803208001c109b66c80480803a5b0324ec800c08007db013b1c800609ecf800467bccfc012e08000890800167027a61011829f6d002483f4ea001bc0db548000a0207fc002c3aa9a401c037a6f4007ab8a73800280800d0f045288807e0ab6f0f00000c802c0a9784000c08149a700059c807808089ff0020fc8022d512a8000e081916900140c804c08001850a5024804208005fb0523208036080010708001373707f5001ebba0e8006808052430012688046347a84005a09dcf170000188038308db800706f2b38017a0284040186080eb6100037881ec08003a915900080140800e1d1690b8805a0800edb44035480223e69a0001e0800265048bc4806e1c772800be308b74002c,
  0x8055fd0009c4809408127f700062480380f2ffc00580800dff0da454801a0800115014f90807c03fd0800200c96c8001e081577b0005d480060801e17008a708078100006d0451008108038870030a0806e7700957c81340800115156ddc802203285003f202d2740006080040900a3c080a0325500003c080037703577880120800851a7391c80e0193db4006a08003a151e2b0805a08009e3939bc4800208005cb12dfb8800c080510d000b008016100000dc5f214801a080004303f7a0806c0800eb102624880104febe80090080a5e300064880024a0114007c080adf900333c80146551d4004c16ffbc00480cffb400420841c8001e08baf9b000024801a08003e5009098810808004a90eba18831c080230308cd00835626dafc004235e330003c0905a800880802ac500061880309023b8003e06ddbc00deabc1d000246044a80004080bacb0017a08044,
  0x8000950cb90480380800c310019348006077060001605b9ec005a0800509012180800c0b03e80006023f64001412f0ac003a2148c0002a0806f6500506484e208004bd30da68821c08017090014f081f88b8980000617df7c000c5c6d8c000a08002f9096fd8801a080a3870005a4801602749800301ac32800540801a21021ea0803c20ba58005a0541bc0006045108005408023f3004200801208008155bc32c8012291f18001a080183505d334805a138eb000040800eef001458800e080040901682c805274668800300801777000978801a0c533bb000004830406230400f0d088c4051c08004cf0041048002081d55d000f5080ea08002dd17e06480461c63b0004e080049d00cf2480323a8d900024080fd9f000628801608004ff060e648030080349d07134c80361b3db000441bc3f8001608000a718f2ac80060800fef0025b08002,
  0xa7ca40030080085f01741c801e0b18c800400804813001218800853cbe800a00801549140ad88014080022d0218b0802a080016103e0a480180bb64c002808069170016ec8138085b0b500003c808603eb000676080de61001aac808686cd08002408084ef0016c0802231926c003e082465500020080d0346e60000808009c7002cb080a20f9d0c00280df16400a8080319100065480020800ffb1f1a88801c08000970e2b30801208038ff00e78480200800e1748f7c48040089c0400380812ea7000fdc801210199800400800ef90a93c8800808f31800340806dcf00f0c0823c0896e41000038808a10191404b60a88f800542163e000ac08009fd0b1d98809620a654001a08b8363000028801c03447000600800617006f30806c080394d000588800608091ed0002348072099708014c080031300b8708018113c200004037368004208043b5000a74803c,
  0x22f34003cbbbe540096afeb30000408007db0434e8803808073e70002688012080095500216480280804cfd0014c48060081c3b500039c837208001af251e80812c081f6090008e88032dbb014003646bc0800229638dc0056080040705cfd8801c080165526ff10801a08003fb01cf4c808e0801f01004ce0820c041c78021672f374003c08007eb0432f480600801a2100997c80420308e0002a06721c00122e1198003ab6f5740054089db5b0000248030080070912e81480186bd05400360231f0003e0801dc500251c803054f80c01d80804d510024cc80320701200012080071306784c80040800175025eb4811616d398007c08003e50090f084160800a7f00b64480dc082bf6900021c800e0f93b0003a02256c005a0800d21140778809c0826245000330809c08004d5882b5880e40c045000065aa31400380800ad9002f14804208006110507d08066,
  0x396f7c005a0801367014db0837208b336900002c8262080051b036918804e032de40020099e54007e08003a9004790802256d41400261b9ec00094152ef80078080027705b42881685f2d28004a080007f023d748012026ba000c00803775000b608018c29410002202121c003201a40800344bfea000122ecdac001e0604800038080118d0031f0805a08169cf0000d4802408012bf025cb4800408d0f4f00006c80fe15ce90021408001bb038da883b408250db000a8080200800935007040803a020214001a0a0747300000880400801d53011b68803e08009230bd76c8042102e08004808d549100008880160804bb500105c816216cc0800140543500018062740003c056218000a081fe4f0002dc802401aafc00c826e6b4000c3521cc0022058380006e591bfc003c080012508001a5045cad002408000890557bc8018,
  0x31f2802be08000e574624c81ae08002e705fbe08008439f3000280803023072cc08038097c923000010803c08006df4c56688004080017b043bf0800208021b3078ab4800c08003974abf0480942a489c004e085cb01000030801a0826b750000948042080411100de58800c45ade000760a23b4001806894c003c029f640006081f7e9000780806613370400b6367498012066fb1802b007b318013e0808dd9001d048020080006d0661fc803a0801acf06ee088092114db4001808d9f2500002c8082082f429000360801802f4f0005a0e23a4005c0804ded000c7c80f408032b3002c9483200977cbb00001c800a081d64d0004c8800e08019b1014c14801c081e3cd000474803c08008f5001be4801e248c40007208003f10562bc8008503ddc00060802a890065c0802801b81000202151b00018571d80001802785000be1bc444001439824c0054,
  0x800a31058e00801401ed18025808077d50074f8800a02b83c0024080010d017124802c03112400044de5b40018027e0400b086c014006608114bb000af0803606d88c016ea87e3800a80801ff30053c8825e0d090400304ff9c400161afdf000960edaa4001208009d900efa0807802697000780805b2b002700806c0800a39018fd880780255a803d815b868003c04f6b00036d1ed6400200325b400580807b010034ec80140822d0f000344805e0215d000382042e000460800cbb00aecc803c0801e4d000954800c080052702f10c803018474c000c280d34008a08007c339b2f880244b2f1000145faf88001802d03800360264a400f0097fc40010080f86500039c8282445bd800322cf27c0096080169f002a58801608dad400200800edb03d1b4801c5d030c01be,
  0x190dd4000c081638b00047c8076080015d02bc5080360e3d6c002601a66800ee0800a75c8feec82b408477c70001b4804c06dadc005a08006b903ee98802a148fd400021edfd0005a5ab14c00840805171013db480185e0804000a0800ed50c77d0803e07745c045008003a9007214809003088c00160800b11101b98801e09ea0c00300996540054415ca4003c0818c6b00033c8026076840001c09057330000188036080040701dab4801a080075500cab880d679e9e4001a0804c2d006f0880241f2bc00006027a9c0022758c70016809ebe0001408009c70066b880400801a23001578806870abd8030a1faacc003008037a30493d480060d51680042742ee400500800de500256c8004162d8c006008017771f6b0c808a080011b00d2d8807208040a3032c64800c0801c990c2184805a0949c5f0000188012080028d014124802a,
  0x42388005404dbf003480801bbf000bc081e608013690812cc8126080419301a348804005767800720843e670001ec80660801615003558801a0800841d6e8cc809a08005033567f0805a41f874004e1506c0005a072804003c0800851003e04801e08029750e0e68800c8586c00026911a3400160800ac112010880080899e2f00008880100800b5d06505880660804f6302cc04802a08000ef02a588807e080374f02f424800c08004b100fb7c80b40800175a61ea4806e08001b70353e08004080152519a6e8800e0800ce50a813c805211e7e8000222b95c001c040d1c007a046cd8006a292254000c255ef400300689dc00fe080006d8db1e080122c1f8c0058080071f8c547c82fa08000c108000e30407b900c608008a57e56f4801a07f58800120801ead00221c81ae0821119000108811a080079d2edf3480442763dc0012086724f0000c880900855280024071570001e,
  0x308f04005401c5cc00ea08004432b965080b0080715d011590800608012b5001e8c803c08000830386e4805a080005303b30880a80b0480d00000881908f47c8004808005651eb0b880aa069d34005e071a780014080003b08002e71f7da101080813fdb001550812602952403fa0811e1b000690800c0b01d8002408000df37e450800c03a908001408048f70007d0800a08006bb1a6094808ccc3cc40022038880000e81eb1c0016cf3d9800260801d0900a2c480dc0805a77005c4c80840800a216b2efc802665a76000480800043071a70817e617db402640811ba90002ac802c080a72d003c4c80241ac86c0012080748900ef08804e125854003a08942c7000048802c2cd020008e08029c3001d048042080005903bc40800812e4b0000608013430ef9bc8022080033d00bb2080140803277005f18803c08001c90e32c0802e02f1cc00440f06c40120080099b0335cc80d2,
  0x8eeec00720800665711ce885920800e6b067a04808ccaa4ac00ba0802ce900051880cc056b6000040850e3700004880c008000890ae6a8804e08129d300089480300c7b3c001e08001b108003cb009061005a080a9850032648008277634000c0801db30339dc807cd078ec001e0800097410a908062087ca5900007480a2082fac70006e8800408148a3001080800608003970800509008ba5001a0517c0000a746184002a09581d30000188056080a4230001b4802e550bf0013208028bd01fe3c80623d545800a004cb18003c0806ae70154b0809219c12c01d23d0248050408011d1140520802c22a798004c0800cf7036b10805008001b100d49080121746c4001e052310003c0800b2d45461880161ebf34006c291384003802e9240042080085300ddc0806c081500d000628801c0800b2301bb708014062f48006419cbc000cc0706c8002608001c1008c748058,
  0x80e4c700052885960800371005dac8354022bc4000a100003b043a40802408006fb230b08800603983400680856aa700011c807c080f7cf000414801208005e712b88080120c8db40002080445102e5b8804008cc647000018803c1e0060005657bf0c000c0840f630000ac80121c19980018029768009609968c0046029cd0001a0a0e74002808008c303582c804e080001308007510e7b7100200802303029f90807c080074f020fb88056043814000cbf7284002a087f367000020803a019d1c001226b3f800aa0317cc010e080127d029798801608237650002c481e60802291002ca08140089349300002080b803fe70000208042550009a4802411f51c00960809aff000f288046089417500003c801808000a7080051b0234e50024080b2b700038480141fc28c003a2a7d2800b4163cb0002a0803c1101ca3481760800d1306e090801e05734c003a08148310000c0801a,
  0x32613c01200823ecf0001ec8210083d0970001a4801e025e90000c0238f8012c0810c67000420800608000e501a72480aa028e80002a0804969020a448018080d4e3000a24807e32c800003a08017cb0cc2ac803e0800f5303d4f0808408249d300041883ac10f7d000140e83b8008e0803d1b00d77c803608083e900b10080020800e87076354803605815000220806079004adc8002080531d0003e88012080215b0007048018080030503383c802a2222e00190081b1ff00198084d408001c912aea88032080348b0012ac800c0391f400280781d4000208044ad002cc8802442cac000161f6efc0042a580d0003808001f700dd6080540807b710013e880ac0800b47050820803e080332500232480c004672c0058080474d021c2480aa08ea1430000208012080021d0a2904801c08001990117fc8002080e0050001408048882af0004e123a7c001c0925d40038080280300354480e2,
  0x1e5bc00ea0800d3d0079a880c00821e4d000068805426a08004420200c40078081a42b00033c801a0815e3b0000e8804e08001b108006bb01110502560800fa70013b080440aac7d9000008802e08012792276dc8044080099b1467a480289e44d40012080008b0379b0802c0809b51001af8800a080010108001c100e4b5003808c174d00008c801c11370c001a08717a90001588040080bd9b000798803c04953000920805db900c89c80ea080220f01aff880040800a9f004b30803c0800bf51e1458801282350c001e0808015000618802c08003f50c17c0801c080169f028908801a46c264009a01e120005c08047350184a88276090493f00004481303e6544006e8601400010080a8290035a0806c08005170036188030028c080072080c57500336c8062048ac0000608010af006434807c442f2c0006b4da1003620f0a1c00e408002bd00b04480066f2e78007008009ad025b4880201453d80106,
  0x803a1f00f76c808408197590000948030080010f10c17480ac08015170070d480244e2034002008008db0580ac8018080021d080047f00d21d0006080023b07f23880ae588d3400d8569d3400fa08083d50087788536082b3750000bc819e17bff00010090c3000247a90b80054085a709000120802408001b10b84e8802c027d4001300802d61003f60801e08002571f092c80680804f0703232c801210000c70ae97080ac1c99f800801379c8000a08000650fcbac800c08005bf09a08c803814f98c002808004190266ac803808097a500aaa480540d6d84003608123dd0000e880483839c8034e08030c7003b24824401ad9c00ea080021d423660802402f5f801ce08015110e5df4805a0567d8006008043a900055880240afec000a84abd1000e4d75398003208035dd018e5c801e02cd08000c08001f7080029502eff10016081fa11001704801e080042d005a48806e080228507b4348018,
  0x14ada4001402fa64000402feec00020431500004080012508002810351a9000c080021d00be5080bc936e18007e09dc6401a20806e890021a8873253bc5c00061bb3b8005c4a6090002e08012b50014c48078d30314001803d7dc001a0298c000240248c80064029eb0000e076db4001808006850049b48010080269f007944806e080064100de9880400814b390001088002324bfc0004110b8c002005eb6400b2100003dd7c56880b0251528004e0f962c000601b110014e3044ac0746081bacd0001a8802808008e900b3288044081dd590001d080480a89a0006029996000160801073000ffc805c080723b016b048054030334002845bcac000c05cdb400182ada7c004208001a31946288080571298001e0c0394007c080094f17742c806008237ef000e7c803c08005fb148cbc8098,
  0x8010854a00f880166d0b5400242b11b40080080110b003cec806404dfac00360410d00012080260f0fba54800e08002c511c090807c08cb0801ee04f0dc031c080006d2946b48002039440003404cf08003c1e69600012a4aaec00260b46b0003c085c8df0000b8811a08559ff000064814205d9c0000c229e780122034f4c00182564540016d31f58002c08055c9000b308040031ef0003208021d700e39c805e0807b5f0010b08012056d9c002601e86000c0080141b001ae080340f031800a806c6d8012e082d06100011c8294d24e2c03665631f80114264e30000409b298003e04a87c0012080049303d7f88082080b56900039c801e08011ab002e38802408002930417c0803e08003e50241e4800a01bd50005a08031190048e4800e0800f5b010ee0801001b6c0004a0b2e8c0004,
  0x96e10009008000830529b0805a080010d27abe4809008002330280ec804808114b900012c80fcb74d340030080074b05beb4806c1fa514004808023a7037a64821608000ef04fe00806c5f332800262eb47c00780816ec1001d9c81a20802c59017f58802c080571300029080420477bc0006080467f01804080460508a400060805149002d788014080109d09bf0080340802231004a28803e5c7e14003008083dd00165480c408006d300d26c803c08000b36121bc807207f39800b001abd8004c080a6cf0047a080081d79d003f008001af0226f0825204fa5c004e080a1c500017080a60800fa70013148048039abc004e0e30880018080222100163880120800aed5da23c80a2080894d0007e080441be42800701f22e8005a12423c002a044130002c0441c800227fe8040006080060701c87880060800fbb002fdc802c4062040016080018d0128b88020,
  0x26410000823db29400180cff84007e0800935001e30833008001f7080026902f0d1002c2477380024799190002804998000bc056638000670689400420800c11003d18804002ac78000e0851a400184aa994004e08005d504b7d080548ab908001001e9d80026058d24016e080002908002ab1362a102c208007cf4ec0b48078204a2c000c0819f51000174804804c5fc001e8c3b0800140a38a0002e080007105f9c480020808369000340804860e8900046d9737c0042080006d093c6081da0800dd300a11c817003f5540210080016f0b624c8084057ab4000a08003e500417080740804a3900074880a062e068009808036bb000f28804808125cb0008c880280801945000c488042b5f8fc00602e73c400c20f4d900088080123105f1c0806e03bb9400ae445e98023a6505fc002408026690471ec802e,
  0xabd25c018a514110002a2dbea4001e080582d003300800e081040b005aa48016080013d01d80882dc080044503e700800808059f5004970803c2fd6b8008e08013910acb54800c028374001415167c006a01add8009e0e267c000c08aee40004080014b00edcc80c2108c5800161884cc00020800e593e409880120824605000064800a096f000014080ffef0002f880de06076c00be080038b0059a08008080ebb10007d08004080064d95c628806805888800cc080d3b1000c20819c080118100bad881820801169138d64805a0800e17031b50801808011c502a200802808030bf0403508006080159705c01c80120800f4d0adb80801a088e93d00002c800a086109d0000a88050096418002e080003b0800059778ddd003e08037a906c74080065f64a405320800edb011970804a0b7b8b1000004802852884c001208002dd0270d880321f65bc002808012af08091c802a08013df04b8408020,
  0x4eb04c0186025008005008004690054388012081b7af0000f4806a0800c11170400805a08002830225cc8032044f1800280829767000cd8800608030df02ce5c803caa517c003628e738000e0800be160e24c800c1c064c003a042300004213364403800831d810003d481b00817c7500118c803c528634001608005a7007848802608000df016e64800c4c0424003008009fd004954815008444050001c48216080026b79d8288078080042589e8c8801c174e400012080d3430005f4803808003ad01bb6c8018080052700914c8028080481302d1748018cf306c0014080139f0377848028080007115afbc80a2735fc000a8080002f099450802026e5b0000408ba78b000018801a158ec4001e0832417000568807c181a40004222e14400420800071032208802c64f120003a0e3e740006081d86f0008a081a008001750162e0805812bdf000126dbf3c0314,
  0x800017080008b126985006606a7b8005c080161b007e50813203550c032221fbe80060080c45500040880680800827852ba88064095130000608dd8c000c0802b6d05247c800232a9c80006086529f00004c8070b40dd4007a08191e1001618806c01a590002a08112a5000d6480b208ba5a700007880e0080033b009658800a019d6400240d508400121f09380090215898005008007e1187ee881060c566401dcd6e32c01020224f000e20824539000084801808008bd01e15c803c265d9400ae05062800145bcea0001008005090c6b40803655695c001210239000d2679b84014010001cf0217dc82700388e400120805293012f08802a7d97dc000a10000c50b96a0806808002f99e54f0809a08001c102b26c804454d3640012080aea70010708106478c2c00c8092b6c00e80248640020a4f3840010,
  0x8092bf0009e880527df51400180800be1108ffc80060800d0141ce6880361430c40078085258b00006c806eb99230001c028db8000c080045d01ce00800e020ce40018080b3f900b8ac803a0774c0003201fff4000a08000b503d158807208001a3035f7c801e13b3a80018025548003c08002e76c8100800c08040a304021880182f3f58006812957800ae06876400a0080103f001a4c802408034370181bc804a0801b37000fd0805204e1d40018088d64004826e65c017c08122c900350c82ec08006a16be80c807a04bfc8020a04e074004c0f246c0024080047f96b04c80300800101072864805a2ffc4000f0080b01b007920806271f1ec000a0800f250224e8800830c238002e22af64009c08021e9071304817008024cb023aec806008b97cd000044801c50ffc4000608000290800049d8f301001e52e21c000e027568003a,
  0x24a3ec003c0cc204006c0809c402d63c1530005608016f70155a48064080035976571480d20803dbb0022388018360528003808002dd0881a88052080ae9d0026dc80141eae5c008a080667d00dd1880160800e4b21ed9c80380caa5c000607a75000a6080002526bd948002065d8000ee080024b2ca18c8002ca6be000240543c800c408003a90073b0800e0808ba90001ac8052a2a53005d2092dc4034608000ef080022d025e61003ca74dc80006c5313c0026082fe550003d08024080035f0537e880700530e80066073bfc004e080089b4acb8080541861f8000e082ede100004c80061c67500028080178d00ac20800e15c074001608004090fecb880182a7278000850de48005a127c04007008012d1007e24802622538803b4031f100108793580038a19477c000a0802ba3006b5880e017ca580018,
  0x8003e52ab3c4800e080024b138818811a080e22d000784806c080024117b084800c0806c8f0042ac800683a0b8001c0801ee3010230801a080037100bee4801c0f6744002a08004550072f0800e50f404004008066f502058c801e08018d9013d28800286f77400a6082dc31000078802c0352100100536d30000e05acec00b203d470000c344208006e628b3400d21cbe78042c0800aab1df2c0818608004430094e4820a08000a338b5e0800a0366540024080109d00486c80180803a1f003204801845468c00540800277080047f009f85005cbd2cec0004080008b170d24801e080030100bc4080246297480038696748005a08c0a010000148022091d10002ca0691800162f46e4008a080586f00064880fe08001610aef04802a3d9dd8003004c688002ebddfec0084080050300a17c80e40805afd003fe48392080815f000a58804cb9a720002a,
  0x81066100030c8012a333c8001e080072700c384802462457c00060534a800720800959174474804a1395e0007c056ad8006004d8f8001e080061100cf24802c213d84006403540c006608128890000c0836c08abbd1000078804808009f50366a8831e146e1400661013700020080009703b090803c081032b000ec88024080071300fcd080220800a850022a4807808001b1b326748008080014b00b084800a08017e10291d881860f70ec001415bfa40012080015b02cce0803003a6c0009c08010c1078268805a081ac0f0000d480120810e2b0011f08058080002f080003528c8010032093069f00001480660f94300024081003f0001788006c3a204001e0ca640001e0802f4b0008bc80a008032b70311ac805a29673002d003b190016445161801541bd50003140bc8a80040080850d01030880380807bfd00e24880460805047000bac80603b76fc0054,
  0x81a8c3000114807a08025b10198108018154d8000b811c9d00044b7252800780805d3d00273882560847f11000084808c12c6340022080dcdf000750800c08656800fe08063e9004f3c813608018c10f6d5083080805e07001a00805e080139f003954804a080dcd500289080a03b5c50009808b4ebd000040802e03edb400186780e4000e6bbb68005a08005511ad01480340802635020724802c093d09500001c803a196b90005620cf5c01360802113018a08816208006a30817bc82240800b890541b4802208018b300a8788024080021d008700800228d3fc008408003b900446c801808b0ac001e019b9801920800d2b0019b4830008008710103b4802810412400180802fab00134480260800a610187188052080017f7bf3fc8014806fcc00660803d9702180080400806efb000d80801a03d904003a0800de534fed8800808651e30001b88084080078ba5764080285630d00012,
  0x802e390153d080ac08077f90006188018080f0d9005808803c3b6e50001a1000013080006d4d812d0118080020b521034802602c1800090080111504c12080ac080363500f19881280803923035f48815c0804fff00470081869055cc0096080074fb87ea881da080f48b0026a4803a08001750131a0802a0807807000d8c80140801d7d081dc480a2080030565e4e080580801813005b50800c080047f011c2880360520a4002c8a8d8c00100831b3100054c8042082dfc7000270801e080120d035f4c800e080098900f458802808001c9012dc880020671ec0046080003d067f988012080813b0075b4830c08026dd00098481ce1112a0004808005cb04aa30802604ca2c004802aefc003c0800f7f001b7c803a1204f8000802e3280136084ca4d00017480980800d3f0030ac80c604e8b0007c01cc0800b6c6562c005e0801aff0535b0801807f5c000260800b7b5e90ac805e045ac80086080103d00d9048004,
  0x5b938c00560812c71004070800a08a1cb9000024801e080045501eae0804a0802acd007c3c802a0805fcf001b8880540a37f5f000010800c374218002824e6b8008a08011ab1a943c80ae23a408002408009f70a8a5080ec0fd94804480800c0b03f5e8802a177aec005608088d300b128808e08006a106615c802a040a580006080047f5ae5bc814a080052f00f2b8802c080051b006260802a6e0aa40012080187f00887880669d86740006bc13d0014e1627bc00b4080006b0a2ffc80426b73a800362ef86c00680ce1dc00282960dc00848502b4005c5026dc000c0805639011a648028080016106f90c809208000d303e5d080a20b0d4400ee08003a1398af08438080040f009ba0800ccd9a58002008037f300153880580800107080014b04762900a2080562300a73480080652b4006c0375dc003c6f755c006cb6c3a4003c080bd19004084805a,
  0x801fd3050f60801202eb4400ca08002f93cf1f8807e081432100015c80b005155c0064037bb40054081fdb9000eac8032127508028e412c1c02feb8626002a8080249b002ff0802208004a300d554800c0819ff700228c801802ae64000e0d101800160439d4002c0801e6d000aac800a080092f27fbd080b60802629002b84801e045a88007008511510001f8805a08002335a85bc80a2080394d040b9080380208a000d60510fc00380800599149dbc8018080fb170016348004087f6fd000174801e07815000061d24c4001e086a3c30000a88074080006b080006d04ef2100a20847a5b00007481980801a1100e63c82b0799824030203300800460339cc001e08004190e61008006080016f0800293014fc50024080036d20e914802a0800515849eb880143ea77001500800301a51250810607b9e400fc08029c304424480143d879c00100868d40042080084131cbc08012,
  0x80018d08006f700ca2100c2a16c84011e08000b3080013d0241210038080282101685081c6085220d000084807801cadc00322522f002f808062e900642081622f2f2c000e041240004c841c38013a1494bc000c0a94cc0072080154108a8f8800c08002e3080032b0074e1005208101bd0029ac80b608029e90853f0809a02aa2c00180264cc00020800bcf0028a8803a19c3a4005009470fb0000348046080043fb52798802408023c9120240819e01a2a40008275984003079ce64001e08011390a07788010bbfc9801324d2e0c01a69ee1f8014208096a9002fac807401f414023a08018b911294880fa170d5400c012f8dc00f8080002907f90480e40c608c002208000e30882d8803c02b14000500870d65000020801008000df0800443013981002a08015f715e49c8086080049d02326080be087b04700006c800e0801ead001268800c5ee7f00040080305501f6508008,
  0x800b9317327c84021a8a60016c03da58029408004fd1de8608072080074504110c8050186fec00367d65f0008204530c0024021f9c00200800281066b5c80040801b4f0012e480080802077005bac802e08000670317d0800e080203302e5148024c0910400160800a8b598260800804f6900022080ad5300219c801a0800bc30066b88024658e500004080000d276c7880c0087ea6700007880020c402b70000048060080514700a91c81c61dd3a8026c75202002fe08009eb06ff24832c0800eb70021d480180801a3f1c95a480221260480068063aa80006077fd4003608005d10e60b080060494b40024ad9924003c0899d9900004c800a1aba10000608005293aa5d4805407833c00124fff680038062758006a0802d49000aec8024080233500198c802a080e42b0007988002080004309ab4480644a474400429394c800e00488480064,
  0x80061fb23c40820808000a308002b30d72b1009608001c98c24c4808c077824000a080003b08000493a666900080801367005ac880227f5b04004a3737b000420801d210bc62c80120f2d58002e1d85b4001808001610fb76c8024080e1610041ac80063ab1f8001801a5c800508114c8007e2a179c00960857b0002808000351dcb2081d608204d900038c803632744800180815f7f000458824601a50c018609cc40022c08000efcd7328805a7100ac003c080143301683c807808003c7040344803608005030061e0804a21103c000c027e840046080011bb9c508805408030df002100801abb2ac400040800c41028284804e08668800e60bc093700000480122eab5800d66435cc0026209bc0005808022090013b080180800e35281ee08008089ff000240801df90f5308804c423db0007208016ed0009e480140c26c67000004800451e034005c,
  0x75aea4008a08014bd00102880107669680006ce3d6c0002027748002e07893c00cc080580300507c80300805a7f0015cc807208005e7371c40813a0800761a58bac8006a923400078082012b0001708006080071301f5f4806c9c9cc400160800b110bc340801208006d3002cac804208008bf014b98816276aed400a208052ab001590803e080421f02318c801008024790de3fc800208025970ba5908018080694f00a24080d60804ecd01baa481f4080075500ebe481122dc85803800e144800a20800653012a34800408020c3005d9c800e08ef6000604059a0004c080128f026e088054080820006c08006b909bda8807a025d0c001008000bf119784801e08001cf0800407013039004a080210d0760c480120800fad4d9ec08048080051b042b9080280800ad92066a080186febb0002a0e031c002a080329906b3e880bc87ce90001c080015d01ccf880de06f84c02ee0800083080013901e3c10200,
  0x8020110141208010c7cd4000188e7070000c08021fb08f35880a8080279501435880243b96a0002a0f092400e6080378d002e408160052200017033b4e0012a0800bfb018b4c800e01b050000a080d159004f8c804e08008cb0078008020080002b0800071701a41000c423b98001e13c47400040797dc00e6080008b5e3438816e03350c00b44c89a4010c0801ac902460c81889eff140040031be40006080064d0d0aa0804e0266f4001421cf9400ee0803d3700c300808c034198001603c8dc00785af36c0048038b74008c066d8400f608226250000c88082080093537224c8020080041b2c6ca480462e94e8000c081ef8300009080081873400088081e76d000090813a7e6a04001225415800040800c0b010cb081f26e1e34002003593c004203077803f039710800600479480006,
  0x8000670237548006080065343ddc08084080456104e858800c080233303312080320b10f4001c9f4224001a0802659001e708052310bb4001e0807f43004fb0801e080050b00f5dc8002bae4d0004c5218080020447a28000c398d40007e052d84000675c36800540800d130558b08028080017509504080ce1c7054003a0800a2100bfd0812897b820036c0e6038007c085cbf1000090803208008a50057c4809c0bc3c8f0000048028529e0c00440803f8b000b8c8016080202700123080120807a9f0027b4800608031ff0612c08054095c6c5000018803204fafc000c08dbec02260297f000541c0d88001e24bd24001a081af5f0001d8802416bc500004080249b02c028807e060b1c009808001390601dc801e0800133080013709760100700805cc30095a08026080008906dc9c8120080016101174c818a080015d010980811410885801c406d9d00078,
  0x801a69014a8480540812805000d2c802001acbc00b20af5c0003c09e5eb10000188012080a795008afc80180801feb109e6c80680cb2c3f000004804c09cccc0254861c94000c0822fe50012f4802a080023900c5d88006080030504d9cc8094a3182c0014080534102968480185ed1040094361dac0246082545f0000a8844a08182710006cc8008077c240006080098900392880040800329080035f023401008ca6a72800400802fd1003198801e5b8c9c002001a45c003a4b3fd8003e08442a30003ec80303fa66c00120801f910f0d48800408001df080020902ca910008082ae0002a0800c0700b1d48006080080f0d4800801e0a0735900001480180801b5503e76480361cb86800060806b3900041c806a08096650009d880f208022ed00f36480781390b4029a08002e305cec0813c0800029177d38814603da2c03de08008f90c3c80803a0804ffd0037d4803608003711bb760800c241338001e,
  0x11f288000a08000292cd0e4806c080002f056b8c802a05a7f8004e1a36f4005601b98001da03994c00348f64fc0030053244003e40ad580030080329f0004a8800c080050b0b88d0805e08008ad001a648072082e4e7000150800c0800137080014b00d369017c080055d00e7e0803016450000780802e33003170816c05b6c80462183cfc0008522cd4001204f4c0002808006df006810800c081a6b3000108802a08001b120e62c80300b2e54000808002c50097f4803a3145e0001a0808c401e00801079001a5c8022142728004a9e827c000609e611b000008802e0802a2f001a34804a080110b000fe881ba080143b1b849c805c02e12c00100800db700a65c800208002dd5a174880540dd420001e0f110c01c0080748d0041c480a83ddd6c00e60301d800a233c014011e0800683160f6881640800b990a6e4080360800a31001b048064,
  0x3f7ebc00063a3fa80052031254000e08214bb0002188024080024b8bb8c080401bccc0002cad83280084080597b001ae0801cc18468000e0800eb11fdce480240812f490011d480f00f309400b8080006b91467c83c85d1754021a0802ba900e250802a13fa4c00440830aaf00074c80540b87f01000004803c08001af08004eb01f81d000a34cf20002008014b100d820805e2fc76c002c080158300133c804c0804723001d7c802c07631c00a62f2f50005c02cb28001c03e5e0006604b6cc003608001cf0398b8808c08007f78690508090044c900196080037102c454800e2dd5b8046e235a5401fe022490000a080045511c6048030179904002a286ea8004807c90800360801ec113041c8002080006108f13880340800b890c3ea0802aa861a400240800d014cf20c80260800f5b014af88088080028d0074588026809014008a,
  0x2a210008a080d04b001d0480189dc38c009e0d1650000a08005d1a89abc800c0986c4005a0800053080006db84a31007a02677c003cc0f9ac00b808029bf002e8c800e307408004c080003d0800047178bc100a40895b93000038812c0cc3a0005208005b32107bc869e082a9850002c080480a86b0000a0301ec00720ccb88006e1d4604002e080001f08000252e6801001201aba4002408204400060d018800026aba24001608e89070000188006080052f5ee2dc800e37f030000405ec38003208002a510843c808e0803e09000ac88080ce8118008808be9a3000018803019fe1800ba04eb34005c141f04002a0809751002258800c1d4ce0002ed5546c0062082a5ab0000808052028e9c0522080146f0835c880ae0be56c02a0080002f0cb3f480480658a4002008000e30186ec80060285a00048080993d000290801e,
  0x73c4c000608003c7083738816c0806b93004f2081e0084db6f000360803e44a854005408192b50013ac805a06d2c800104fe5e8003c01ce30005c0801ad7033328800679c1fc00d6080008b6e160080a808001eb0861f0811a08026b30012e483c84af11400309c1f9c0016050fa000800804e790107e0800c0800b7b2aaaa88168086f6d9000118801c083ff530005408038899bf0003a0804ed7002dfc801e0524a0005617011c002401f18c0018753544002ac45338008211e98c004a081c35b0000b0801c0801f7500b7a8800808000b5260098801c080033b01b1b0802a022d1c000c51abb40078080036d013eb480140306bc008208001f700f228812c026df0002a0804d510037d4801a1d98b8001c08004ff03f870803e08101a5000794804011eb9c039808000d304b5a4811808053db00aee480fe08007bb056ee880240d23d00010,
  0x802ed300075c8020084fdc002ed651c8000c03669000b608a3bf70000d4802208009a901a340803e0801a05034c2480460812e050007f8801e08025310094d4800e080068500aae0806a83528400de4284f004581a4f2001ae081008d002ed480384b0f140034080071300984c803c4549ec00440c52c400b8080011901f14c80860801d630c4930816c0801505034c9880ba2435f400480802867020ae4800e0597c8003c230d80000605ab54001e080a3f10002f8802207872c00c82e678c008a0afd500012080064700323c804608001fd080034700a321002608189f5000cdc80240805b010003f4805836c98400c00802e3301275c803c01a8d401ee0804c5701c508809008102790001d880d0080021d007d2880360823f090000fc808a08002e3030dc8814a02aeac00b60585f80030c84fe8004808072fd00ad78801e09aeec005e061b60006e,
  0x803109084f3080621648dc003c0801bd10677a482043e1b140486420ee0006c0807bb3003ef8804e0800971003d2483520801b47004c3880060803db5055b9c8024081a0f3000c6c8018080443f00051c80120248a000120803235002904800c082342b000084806604ba3800180bd078000e0801a9304ed3c801e0920b0002e18dbe400180800a7574ad8c80021bf380005e0c84b4006e5525d8001801a8a800521fa6ac002408007eb0065f480020801675001148801e0809fb300383c809608006cd0040a08070080003535178080d2080ea1100084c81940fd1e403d808002e3010274802a0801ec7007d9082520813bb300029c80dc0801459012c54806609751800440800683944e00809a080250100578480144c1a5c0012080026bd3fb80807c0954931000018801408006d900266080649142f8001826899800540eb5c000c008013f9024b4080240809f910052f8802a,
  0x801b37107dd88038080dcb7002128804c080003b254a0081444e5928000208050d50279d4800408001510800355011e45000e01f69000240815e210000b8801e52c43c0006231f40000c0805e9f003038803008004cd1508d880ee08063f500516c8048067d7c004a0800ab5bc0678801e08129e5000f44807c082d3490001ec803846e4cc00360803d1f000428800634a44c0006080004908004b1092861001c089ab9d000048801e08017090adf7c803e08013bb2611f080461cf7dc0110088bb5b00002c80c608000bf1380f8826e0800511027cb4825a146ff80334080016700a80080120641c400300806839005604806c0432e400ae08000c108001f303e6b90006080018d0800313045f6d002a08038ff000e888008082a2890000b88004081dd3d000b10806e0801c4b0095848012459e3000300209b0002a0802b9703334c80341df43c0024084bb030000548020080544901a464801808006170142c4802208009eb019728805c08000e5050f008028,
  0x8004c70953608018067370006405dcd8001408056ff00ba8080a2086406f00008c802208007bb00b778803808014b7004ad880460800821042b94805c066f4c00b20803871007260807a089e4410000f4800608001e7013ae0804c9a84f8005003173800280802aeb00bfe880720800a6100d98c8306079f9801a4082a197000060811a0800283840d44800eb76a9000d208010f10034dc8066080010110e46080661f8b44008808057770020ac80320808af1013ee080f4080092b13ab0881340800265005c3080487d68c00024080678500f59880240ab1700082b1d89c00080801ab909994c8048080071f002d2c802e7a1cf0001e02367c0008080043f00d60c802a0800d4f091e1080d0b48550001a8eb8ec0006bc2ff0003608057d3000c5c806407a664006e0800281009760840c080000b4ff128800208000ad023fec80820800269023100812c08002650c562882b2080050908b92c801e,
  0x8003df003984800c0917f9500003c80c0b7de840026080040702861880a0977598014c08019c7081e00804c0833f6b000678801e877df4000c02a864000e0512d80022080052900b664800ebda898000a089c68900009c801a080017f00b87082da8d605401ce08045bb00e100840a248c84006408017bf00d3148044084dccf000314804c591984000208000ad02ad00801e080cd63001acc8028080020900a53c80080804d8d00091c807c080493700674480380801cf300a24c80880823d910010bc804a080130d004b3880220801b0517f5ec8014080028d00700c80280df1ac00020803383004378804008000831015c8802408001750b63708050089df4500007080ba099bec01c0080224b00437481dc42b674004605d888010a082d2bd0000dc82560804ad5003918802a12d5cc020a08001f72a9210801e0801ce10020c4800601ad48000c0f96f000320806c9b01af2c801808008f5003074801e,
  0x808d37003f1c80600811e4b0039ac806408007c905424c806836d6c4000408216490000cc80b002e21c002a0800a39021d90800a045d4400123623b80018029cb8006e080472f0015bc803a08013693e9ce8801805d52801d008023090172e880ac080014b0a1a90808a08a3e4078e01a62000240800c9d0016488006090c34004e2a8210003a0226140066045b70001a46843c002a53aae8002a0800dfd00b68c804c08002e71e9f84802002fd640034080002f07aafc8008089001700008c800a0800be90a7df080320852dc001e036dd0004602b23c003c322b0c0002083bb6d0000f8808208006ad11d3b4807a100e7000cc174ad8011ea11d7400d211ce0802f60805e1b0037ac840c08f9ba1000054800208000650496108048026680004e0834e4d0005b480540800107080016702354d001c0845839000144801e08003a9008a788006,
  0x4e610000c0800cb3004af8807008000592119c88060551ec8013a080161b03526c805e387fd8001a0a8dac0046084cceb0000a8805a0823d4f0000e48068080684d0002cc80040800e5903b7fc800809e26710000148018080b9d10010dc804008382bd000054807a0801619019898804e5bec8c005208068690007f880501bf2d801cccad3700066080013907d91c8002080119b084e0080fa234d8c01be156170047e05ed9400480804b2501c6bc8002080021d01970080180783b0005a5a685c001801a8ac0010302f4c00480223440030b9988c000e08000490718c0800603b8ac000a080b8c10002a0807a08008530ca06c80dc04059c0398d268ec0004081949f0005c48050049fb4003c080314b06d69c800608002c50220d8808a61685c003432ee8400c0259704002008196d5000a0480280809715000bc4807e08036e901a4f08026,
  0xa1873c0010082996b00027c801a0a4fb000760807ebb00051c80b008b37c10000ac801801ff1c000a080007f0800097436aa1003e02d8d4005208000111332008048080098f05607080ba0801a890017ac80089a1be4001008043af00aa7c803c055284004a040640001846693003400801979003150809e08000e508004070436cd01e0080a7bf0095a48268db8cf40018151b9c00080407cc005808002e3084b4c8038080b0cb00889c800608226b700039880d208007b50024f4807808012af00445c812c19b73400cc08010c9188834800a384840004208025970f94d4802aa7f68800240800a6320cd60800c9e46480008025c58004206b34400d001f26c000c08017ff077a3c801e039180001808012c117085080680c5d80010c08001070217c880080803325058268802a081a5af00017c80165554680548082060f000188805e2a89f400182c4b340116,
  0x801ec100aee0808408019fd00cb98806408217bb0000f08078080799301752084fa08017e100115c80240a0d0c004604bac8002008001b7040f588010021528003e08037010011bc8054080c4910005a4801e10eda800fa260ed4009c080406100189c802c0b9f7070000048042080024b0106d08016080a39f00156c811408085090153cc802074c5ac000c08002ab0524bc803a0873b0b0000f0800c4d02c8001a080328d00aacc8066ccdfa800a276c0ac000c081195300013c801002952c0018058f44005608038d7007d00801e08006f14630ac804672a6c80096080039742372c808001fcdc00fa080c8950001c88686257e6c002e312d50004208020ed032f64801214b7b80002cda21c003c0801b5500134c80340807e550001d480320873f330001c0808408005d5044948805e0fcfcc012e11daa0000a0f0a14000c08001afbdffe4802a036de0000e,
  0x20bc8009245f31c00b20802b690016b08006083332b00015c80180804c670090b4806832581c00300803aa900e0ec805402b0dc007c0800bb900177c80ce080006d08005cf02351901f808002ef006148803608102bf002374803005b96400300803f3702261c8016080085dc885c080b608000c701c45c82b8080a8b5000184809008337a900074c8016083d249000048801e081a3050003b480120837883000138802408050c9000b108006080cee700158480a8080928d0084848012227a900072080062f007824817a9838f8011615b29c000a0a59d8005a0810fb5000dd4802008096a1002df4800a0821bff000090801e08006a12dccfc803e0801ca30af588804c0800067daf700807a0214640012037028004608566fb0000b481924f88e801561ceb4c002c08008e1036034803453172c00201eb00c00240821d0f0007548046080107352f248802a08008bd024cfc804a08031f7001e7080f45c7bb80104,
  0x8003fb7c92b8803c080f1150002b080422000005bec27480040800bdd1c056c80420a5780005408024df097c388044135d10008e17d54c001e14b48800260821a310008cc800a2d4938003eb253c4016601995001200f8250005a081b991000564806c14e7ac01048c2e1c0330094a44500001c815a080027701984880020800acf001b8c8006080733d0168988040080416b006c18800808001010800107015569015c01de10001008013d51f9bf08032080007124a9cc805e08000b30d3dd080d4096118003a0db69c0126488dd8009e31eaac003054181c00161f6260008a100025901920c803608000a708002d705d0610048720ff0004a0802a0100e7d4809a0802383038988803c6e6d90003008000494acc70841c60b3980172080be6f0002c4805a537c60000217f7a4003621bd50004212cca4001c01afdc00202a844400be,
  0x227100188082c98300032084321a292400280802d1d06a884816403c9c4003a7de350000ed820ec002a0278c000900719e000b80802eeb0010b0800c080080f001c688008083097f0005688060037888001008223cd0002e880ec080193300bef080541c26f800042acde0003208029ab019b5c80a601d0d0001e0805dd70023c480420cbbb0001203614400180af89c007e08003fb0290a082ee1b4d7c002a0301b00032080006b693c8c801215b27800040838f6b00042080fc08078d30010c88134043240005801c2f0058e08012df00a764801464b724002a0805671000bf8801e080317f000e148046082244b000450802408029a70018d88026081c2650004dc8004a029fc000808016070047a480120a5b2001903033c0003e08002a100c29c80be08068b1001e788062038cec00041000025536bbc801208001cd01afb88068,
  0x32a42c0018c94b0c004205db7000240801613020e68825a053434002408014cb01f21480525fd8b800a83e527800680305d800169265d40026340570000607e73c0046129d98003808002e30bf9d880040494a00020080cdf1000320801208035810019fc801016730400d814b464006808121c10017b48556029a900008080458f00ffe0805208008dd060cfc801408007c30216ec8034238b6c0138080160f17c43c801e08005db029340812c08089270064388092080340100e6b4815c07396c002808273d30000cc800c0800c915f96dc800808006d90128d4804c080003b5dacbc80380800c8900346c8016080008305a7e0805a08001cd04b2348006080568f000ae0802008016550021208018800870003c08427bd0000e88004080119b0253b0801e09e7e0d00000c800c080031d08003df01e565007a061108006c02f530006408001390945488168394e7800e4,
  0x106494006008011f5215f6480c2080092501d8c08016058fd4008c9cefb4037e329080054c080148d0041c8800a082dc1100012c801216bdb0002c18a708006402c490000c033468000608018d10010a4804e08030a30007b0800c0800821d7bf68800cd8492000020801fe10038ec801802057c00160800493004740800c064d28002408037a9001920806e0321bc00100801a5103f8ac802c0800df3063ddc80b81597d40012080003d0c6318805c0890c0000a0801b6b01cd4c8006b1af200038080004f279190c010080406d002490802a09f69c000815b8640004080025108006790066cd0018081d2d90007ec80060800b8900139880240800ac10122a0800c08a5cc700001883c80812b570015b880b41baf30001c0803d1900b11880661790940012080074b0661f880240800ddb00cae08090080194505d000800c080e90f003138805a0800a49004f7480d2021b100036,
  0x8002ef280ec0806208063c1001a3c80345126f4002c081cab300052480340214bc01b602716801aa08038e100552c801a022f600018067630003c258f5800300802e0d04c11882460803cdf005eac801008011e701d48480c8347e34000a8ea418008a0815a910001148048080adf500765c809e0802b3301487880c4080de610035a08024081111700214880aa103c7c0022022d40001a01defc010e0e35d0005864a940037e325e3c002a080006d08000e51cc3b10044080035b0092c8806c06b5d0006c1e3dd80204023810001008090b9000a508012061c8c004a0800c0b3759f8800c0637c000d008006233cb46080500800cf702bd00803408203090000d8806c080315d00804080b68cfe3c00060807e47003d18800a080496d0004ec801808000b311a714802c080005304861c80063eede0006c02b618000c08237e500011080940800649002cb88042,
  0xcae87100000480d8080152501492481361da8d001ce080085d059454803c1aae34000804edcc001c080063d59bd1c80140827cc000a083680b0001f8801408021d7003df08042027f2c003608002770182c0804608113e300212480a4285644002e097050001e08024b5002fac802088921c00a008005a701098c802c080009d01e4dc803a1b67680044035980003aa360bc000e08010af0e70b080f0b0d370055007b27000bc080018d011be880e808004b100664880b6ccf184001c08077f9000e7c80080800647025b34800a08001992af4e0803011b500002005c44000460800d2105634c801810fa1c00d208002e35b1be0807e081b18d0003fc804e6b31780020080119b1ff888807c28b1b0002c080071f04c8c8803608003b900c91c808a3fea0801c0550f680086023d2c001608002337f830080300801a1104f4a0809c7c26480114,
  0x80c437000134801c4fffec000e08f8687000038800a58e2dc0008084863b000034801008103f900017480060800595061ed880380800067062638805208817b100008480628edb4000a80812eb3002bd0802a080048111c2f4800a0816d7500025880540851647000360803c080115f098d188054105b4000204000002080009d8bb141401208000a704e8848072a8cd78002a03ac9c0028080033706231c802408007ed00585c8350103e7c032214f2f800f208009d9240584800608003f100c298800c0800853002120800c08013af0e5bb880585de148000e06ae5c005a0813f07003cf8806008006a1002698800412d8c00030080009d0963608008080a22900023080226d27ec002416e93c005a427e30000c081543f000228801e5c0b8c00ba080817f0032b881563983ac04940802593002aec8024085adcd000184802208068090004f88048080c01300049880380449080052080114516d8bc805c,
  0xd8325000220800301029dcc81320800679011ce8848201d8dc000c1843840022326868003808000e50255c8806c08005d100bd80800a0800a990017dc8012080b65900025880900801e0b00a6f8801a08005ad02a56c805401f904001889b6f4001e9afde0009c0661780022080035b16d4cc8020080b08700143c800a0800dfd02c0108084b38b78038408008f9047a00823608050fb00ef8483a805717c0010082a8db0000b4806208001a308001f30d4f2100101f26c00062a5ea940028080002f08000ef286d05009c080011b08001b10237550002083c937000190803608003f1004b948004a042ec001e01e54000185d0e7000240800071110d48804a71d2b4002a3296e0003008054c5001780801601a6f4000608097cd0008e8806c041070003629a474017c143e5400e80ed0b4074011a79c001e080626500ed8080280800cf113f290800c0802e6f051eb8806e,
  0x8012fd0357b4801802c10c004e0290e8003c08032290106b080780c29a0000cc72348001899a158003802e6780012107614001c08005813f10ec801e08033a303651080cc08013070086e8806e07cf6400765e593003bc025568006425eb700060080617900723080ba080f7bb001644814a08014d502f7d8800c57d2f000480854b7b0000c080680800755004270805e08043e700044482900b76e0d000004800c08009a95985bc80a004ef0c000206fe3800340810601000150800e1c1da4000c083cb8300017c801e08101f50015e0801e0b41cc01661bf34801283b6c48006008000fb080035501bff900660800059080008980a40d00880809d5b00018c8074065f8c00181a416401540802e9301134c80d80cf39c018e9149600016322cd4004e2529a800ce3a77d4002409120400280815ba10001d4801208106430006c08038,
  0x80116304f3f880e08b48880078d9cf78011e08051a7013c2c8044511f8400400800e750a334480ce080181d03b9f885b07cdd4800560804eb500975480160802141060de0803208224710000ac801004ed440020dba9ac00a00801105006b1c801e03a7a0006201edf40190531f84004808008f9002c4c80442499bc002424bdbc005402480c002e6f6b88000e083be2b000164804c080045500b27480320800fbb2ba44080f00800b5d0026e08030087a7c7000080804609b1fc000885dcfc00040ab8ac001202329800a2ce4624013408030c70008a4802e0800557bad710802c447e6803d27b8cfc01de9323b80074273cd000880800a6f3ba600804a03583c00ea171a280228022b280054abef600004080023b034038801e0800049571adc803e08ad6810000a0802266a98c000e08007611fe0808016,
  0xb193f0002408266d1000918803c08026c30035108020085121d00023080127e4e7c01aa06369802260800dfd02e88480300800b5700147c800808011c3005c6c807008022bd03aa1c816e0800e6b07434080740a5db80180819cb8000608016db194d3480242175640016acb8e8003e366494002e080787700078080540dc128006229ecf400420800f4f3704f0808e08000e30800107058b25006e08078610004d880300802cef00a22881ae2bb954000606cc3000420800017404b74803c08ed2e300003c803608001eb47680880560803e2f03e06c8142080059349c8788132080476f00033c827608006a103d39881a008000b3046dc88088080064d11fc88807224d50c004406241400760801d3501dc40800c08002930370088014d18a000042069404002a080033b2cc2e8803608014d5003c4480360836ae10000d0803608803c900007c815408006fd04146c80140800359011834801608066310171788060,
  0x802d49031038806c080028d8781008006535cd4010e04ee8800e4080050b00ad10802008489000b427eb480060080040f00b1f887f201cc24000a1f4130001208165ef000d74803005d1ec0008080793f001bac804807bfac005208001a500ee388014080183b1e40c0803008006230037a0800401def8001202a87c001a08001e715f800805a082296d000394802a0842afd0003e8805a08016a902d58c80eeb89128002a080017f08001cd0ffbf5004e381138000608003710978cc80f60800b2300258080866dc2f4001c080021d05fed4800c1b369c006008000c1053c64806818102400be08000df080025110b61900bc02e3a001c008015c120fee081700814441002a40817e7f2e3401445d13ec00d20804505007068800e08002c58f0b048004028efc00321dd11000a80800c4159ca4080fc08000e30224d881785cd018002059df58002a08150e900191c800a,
  0x8001cf012910805810000b5022920805c080085103837884c61c167c028407df84004201d230002e06bf1c00661e8e98003e1a54a400940804787030ce480ce08002a10900c88016d379940020080888500ae04801e08006fda14700804208045f5022d8480280814f450007748048080028d08febc8002a1f8b8001206a6e40034080191502283c801a080178d0018e8804c0356400072080552700057c80200800bb9025684806402e64400d2080e4310002d082be08983290000fc800201ee30009a053844000c0800851546f3c811008030e50984948348082e6cf000a34808a08001010ddae0816008008a516c32080145a7b28003a0802a1d00e0c4802a077d90001a0270440010081006f005454801a0893780072126d3c000608011a50192f8801c080008b080018d01a4c1004a08024670291ec8048082f0e100004c802208003b3080059900a009002408cce9f000090801e080134504ee4c807e,
  0x80b6b30005f0804e09faac000c08026b3006f2c801c055b84002008016f900f62c802a080040f1ce3708034bfe00801040517a00514080038b00e59880440800e2100905080340803899032cb88060082570f00007880080a23580040080b1f50040c8802a08008bf0060e4801ed336680042a6f5cc008cb454c400160803d9700462080140b1ea8001c0801bf700ca80802008002650c5a40803c08006d90c4a3880160da9dc00140849961000074804208000c10800125060a9100ae07c19c0022080538702187080e60800097020b64809a51369001f229654400c6080094901bba080980a5550001c0271f800320b9d14002e32a3a800140a3a5000120806cf5017014802a0800139609d288054a52a70006008010e7004a90803008018c7001010805a083dffd000044801606b5b000ae08002f98bc35c80a4c2c9240006080015d080017b00e6c100100800e5d0fe1608008,
  0x11d2bc0028100003b503bec80442ed19402500803acd0092f483fe080db1d001828802803d78801560801d990107f4804208000bf0a93f88044496a8000160b7b4c013408004ff86e6b4803c08b35c30000bc80482a32e400d008284630000cc800e20ce28002a086c6c005e0837ddd000048803c080254b001020801acad11400046e340c003654b38800560bf0497000004802430b4c4001e094df802ce0800d1305460c800808006b9004a9c8144080262904384c8042084b1ab00005080dc08001dfa2da2880500800a7f004678801808050710173c881a2080d6c7000cb481a0080f65b0002ec81120802ec30046e0807e0808ddf0016a48098025d14001c080008b080010106384d000c03bc04002a0823df5000090800204799c0010080013d017124808006f4ac000a0803c4300385880c80827e9b0009f8800a0851e390000e4802c0802f75047da48028380000390b2748198080102b26f21480e6,
  0xdbdb0000e08005fb00e53c801006d92c000608048f702ee788036385b8400180844f290000548084019cbc008c38467c0022512808000808826800700803c6b006558804e23970c074c0802f4500053c80a20df120004208005ab0168ac801e0c52a000a2080644f0006f4801c08002810105e480140e503400160800dbd060090802608003a94efe2c801e59ec480018026c9800068e92bc0004020154004e0800137048a0880b6080177700109c800a080112d04b978800c79c1d001400800a391b5b908010132f90000208001af3cf124803a0d0638002c81f4a000540804be9000418800c0801af3029ea0802808008e12ad5f0808c081034f000c08800a42237c001208225bb000540800c0803c89006978804a14eafc0082a765b0000827e500006008003975573c080220d443c001e60ccc0000808000670d2af0805a,
  0x2c7940000608003350049b480700b7354005a0ac9e00054080aa39000eb88102036384003c08016eb019b24816e020be00194085c3c9000038808a08011ab068e0c80d20800025080013d0cddc100841367d801a2082a983000384806c0557040066064410000208351110002748046080178d00bdc08042083511300039c8122080d7b3002b58800408038d70588308014a0a0a800340806c8f000720801a045484002808019ab00cef4805c08006ad00fea4800a081ad5f0001b081140e671800240882745000060801a0b70d4000cc3d67c002a0800ad900e9808012080160f000d9c804e080001d0800137286f41005254f78c016408008831d38fc817409b03c01da08006fd16f34884021eddcc0030094ea400220802e5b000750804812558000740800f5b002008800a08016d32147c48036080063d003be880720500040036a989d800600802a4f004158808622cad40016,
  0x1fe50000a0800d3f059a24809018ea3c00569003d0001608007eb0033fc80600800bcf18cda480067a7438009c0800427343500800e0486dc00b2126a800006081cd2900018c80420a9410002608003c753153c80100813c43000d7480604675d400120835e55000360801e2b5ef400140800d6900486480100a923c00a208005110589f8803008001fd01333880481215d800d408058030098c08198027d3002c8080022d080037100b581009c0800fa1005da880145654600004080010102086880bc6f9aa0014e0803d6f00ac2c8036023328002c1dc3c0000a07ddb4008403b6f400ba08015910f8610802609ff64000a2314b00056080392300abec806c3d0384003008008a50045c4821a0c3fa800fe66feb4006001be84001e080079f0028408070080017f080042501cb610054080a40f0005e880301bb9b800080800fbb0021e88084,
  0x85b2f100006080740a831b1000008804202a79c001608013d9119e6880d4052720008a08015b502905c80b455376c024003010401ae08938800ae0465fc006208061f1006b08802a9ac30c00c0100003d13812480460800b7b00a308805408002810355e080486dbe1000540800059091a58803062ed88007ac1d2dc00045e89e4004a080653900a2c8801608085e101463480240800755018f9c800e2f2d38003008006bb027e68806408727690000c0806c8add8800aa0e059c01020802cdb0049d082be08596570000648534080157d000de480060802821000e20807e04637c002e08013eb038ec88018098298001409a910002e0ccdbc00120807f3d003e10800608009eb00513c8008724eac0016352f38005a25d484004408001190b858c800a08092bf000c78806c3a3680003c076bd8000c080286100cab0804e0808bf70006548122,
  0xf8a6000788b485000600801393009b10803e0801d23000eec805209ee5000384171a0005208008bd0223bc80b614e2100178080013301ba2080660801b5509f72c803608003c7004bd880126345b4007a574a5001c008007ed0155d082000804f07002930816c0272e8014614212c001c1f0b540056080169f00dbc8809a08009770404f4803e0571180010080705100ccd880260801565000fbc807e0800133096070804048aef00020080175d11bb1080460c2ed4000c08001cd01cc74806e0801aab1172b080240b327bf0000088114020ec000ae0236ec0022080d71500846080ba025d4c00660800611002ee0852808007135b1df0809015fff001261fd79c003c08072c7011a548056080017b00fb00803687263c00f40800c7308c22c80380812db700012480060d865000ba08000a308006cd01f07d00340496bc001e0800821500b08808a080c7070065048012,
  0x8004d50077588024714e40018e0941cc05ca080094f62543080180800209296de0804c0d55e8009e080020b10eb14800404560c0006279738005c08078d30008c0801c08000bf05e758800c214170000c0889857000108801408004a301e590800c05ec28002203b64c001a0801a4d00376080100800049080011b048a81006c08054c50003d8801e026d8400487b0bc40012080151f00a188803e080dc9f00080c8028073f8c003c080280d00128480a81a268c007e019968007208556c008608002a1048bf884800802f0b008eb884382f4b78000ac511140024b45eec005449529400124b21600038622610002e02a624001e080022300a2d8802408198f50013b08002080c8110064ac804608008bf18dd40803c0805c090005888006c38ae4000608002a1011af080080800e6b0011e0801c080215f0025f880200805e070155d8801e08000c766499c8046,
  0x144110000a53e074001a0b93d800960ebf0c008808017d50086c48120080411100f084802008006df1e5a14801608000bf0c9e4080380803c11000df0801e0814f570001dc80180800d4f00fa0c801e08034130009b8804808016f7040378804208001a311aae48018083560500005c809008004810057a4804c0801fbb00156c80440800593034d5c8006082eb8006a080413300101481fa0813b79001a9082e87ce500039c08032ed0051e88034080018d073aa0803c2d9d08002a081e7af00042c801408b32b700002c8066080452b004fa0805a10933c000a235d280036081f8590000fc809008e43730000248006080045d02c64080661e16bc00020557f000c60682cc0046081fe1d0012488036087affb000024803613cf800002080800f0015f4803a0800083080009d04dcb9001ec295bc008c080024b3291c4802a08030c70141e080523324b4004e081941b0005a08030081be5d0000c080420800107107f4c805a,
  0x84c43f00013880a429a470004808005bfa12520801c044e38002a0503ac000c080afbb002c04802606a4f001240b76a8003008073e5004a88808a02b0bc01620805e2b000f90844a361a640228032b8c0026033b80004e0803b9b001abc8024083c96100016c80600801a170259f4802a080058100f598801205f26c001c01b83400560802653002780806003ebc00034083fdcd00022880120a6cd4000272bfb0003408106af000c788042034e54003c26e1ac00443c027400d8ae8bc400600829737000064803417bb9c0032080eccf001f78804e080029508002a5015e8d00360800b930c88008012073084004e2c9fc000a236410c00fa080625f004848802a0801499003bdc819815108c0348737004043856703c006c20d21c003608006fd0024c0801a100001f2c77fc801208051df0093b880361d1ee40006,
  0x8027730011a082120802f810026bc844e0806e7b000ea081f40800acf0041a8803a10a1fc01be0808d71000298800a0800e5d020b74801e080206300da88803808e100b0000388018066268004248ccc4001808001c90fc7348004133d4c00ba0220c8002a0800cf7057d14804a0807fcd0001c080120801c3d002464802a0801bbf005af8802802e0080012080185500107480381e8a640046080098533aae8803e0805bd50089bc805408474ef00004c802202be90005a08001a34b9edc802408036bb00f00c836e0a0388013e097cd9b00001481b612e3b00324bbfc78004e0800b1b03091c803608000c107ab60802e080017503096c800e0849037000088800a080048100336c800e38e0e8004c0804b5900d860804e08087cb000dec8014080486b00095c800a080049308006a10055f90012080089b01d40c8018080062322fecc8056092c98001c08001b70167d080720801faf08835c801e08ef5000f89ce5000004,
  0x92622f000024802a08036310276f0803e088aebd00004c8118091a3401e224422001ea60c42c000856fc54007e0ab8c0033405eff801ee0809287002bc48016081c3000180800b9b0d6da080066a4a54004e08015cd000ee8804420855000180800757067cc0801c080560b02f0b880120800d3d04e26480449a678c002a01a888001e934e14003a4446a8003e7768fc002808000430800095076495003c5b3d94046a5c0e4001bc1bad380030080f21b0015888006432d54001609abf000800800dbd023e70803c0a6d5a100000880640868a59000030800c0c2538013e0800e59001404800c0801f670c03b4804808001c905111480560801f0d001d788028080022343df88800608019cf0095dc80865400e00052b3f22c002c083f44007c04d484001e020130002c03f7e800641714500006080e5670026f48072,
  0x2bf638003e084d8970001ac80840a1e6c00602cb7bc00660b7e780064026040005008009434f8fa0801c054ee800541956c000440afce800064aa7b400220674e800082c86e80012180002b0cf3a4800a080049d2593e0800e0eef4c002808107150008948062080006108003fb02f03100dc080048b0272b881986c03d8024e0803ae1005f9c80e20800ae70026288030081c45f001c08837251d9a400603559440062080298700286080400f94e0003203d364000c4526cc003a9773d00038344b00002813df700014081068b0003288108080364d00065880100800b65727548800c0a26c0002008000a337180080161b258c000e504ab8000c080008b147ee0800401e7980050080094f08e7088010080bf0b002328806e0800557009de48072469c8800540801bd1005770800c090d3ff000028803435edd00006,
  0x2823e4001a083be09000068803618296c001008005513eecec8024080069d19eeac801206ae6000780812c2f000990801407f1d80048136b6800760804f75002d0c8014080353b07163c801009dfec00380800a8b1dce64803003a24c000a080375d00a56080380441d0003c08037c9054b388096489724001e0804f6300065080c608000c1080016f0d70cd004e0e30f8000c08029a1001070804808003a16fa6008006080239501ffcc801c02559c01aa0802a9d000ee882760802b4f094fbc80ce08006fd08007cf00352101120817065001fd4830001fbb4008a01a1a800140800a7b0b2e80800a15705c005a833da800083f2f38002a08000df014884803a08008270b00a0800e080015d03ba14801c0800059988f14800208035bf001438801e083818b000094805a08098510022e880120844ec900008c805a08007eb037b408036080029508003a900947d00060807fed0079b88040080223900c2b8844c01f550004c,
  0xc57c4003008052e50006ec8004080016f05fff48038080352d03f3d482f254f34800029459f4003a7b3e10003c08038c9005a18804443d410003008030fb000bb08040030f30002ad736f4001ed813e0003608066eb00770480722e0dd00098080055d00e720806c0800833053158807008186e5000c78800e07894400a0040b24002008027350b9fb4817430def403720845bbd00004080104c4820000e0800a219cd6ac805e0824e71000858802a1051bc0032080810d0039d08012080021d00e054802e0800a93002eb08024080008908001370e9599004808020c504b6d880de09e492d00000c801e080bdd1008dc08006080630d000c6c801208af3000380800611073ae080220800b2d04a0f4800c081c68700189c800c08018fd20b884801a08044830060588006080264b0984ec8004026acc00ae08127c9004518814a083413b0006b4845c0a140a900000c81da08002b3009f788044046280003a,
  0x80fda90029ec800a16371000480d8960001802d810002a0800047109a64810408004490304e4801608199e50000a8804408062dd000320805a40caa400180827653000134805e08000670e70c08024d05eb800f0080041b4c47d8814a0800f0d00602480420802c0904038086e4080067f425178800601a70c000e0ca9f0004e08016af002104808408008530c205c803608006850bcc808052080030100bb44800c080156b00d4048026080091d08c2a8802a080b9dd006afc800a081d0810003308008080010f20f800803c0e7428002a0803263042cec802e355308000e080b28b009adc80c40390b400140800c5b0b06d4804683ef80003c080006d0800115144b8900021edda40016080554f0041b8809c0800d1f01d52080b0041cc0003c080351d0013188010085db80062b0acec048a08030df000870800808014cb001e4080600800b7b028600806a08c424700003c800208a89c5000038800a08131e700015c8008,
  0x80504500952c8010080227500174c801437330c001c42ccfc021c0800049080005903128505880800a85016b24800203fbb0001e08588f7000244803c069514000a03ff48000c0800c913c9ff0801e0804453001efc807a1245a000100800053111480803e0c1d613000004802e03ff18003815f99800100800e2f009d08805402aed0003608003e507f2b4803e067f48003c082daf700037080660800dd51f5f4c805808055e7000f3c800808015b5000c8c80280800199080026b0298bd003e0c7f8800d62cb584006001b42c001464d0d4005408013eb004dec806a0802753009768802c0803b5302d83081c80809c9d00604083360802a6500106484e0b8da44009a0800053072de0802c08001390e15a8801e0802f27021e5c80040802fc302a9e4800c02901c00066d506000200800d8b04ade080580800515003ed0800c65cf88001a08019db001b74800a0507f0003c0801df909d8a8804a,
  0x1f8780008a3c4c800300855687000208801c3d07d00078080d20d0020a0800c08008bd003b8880bc03c8b0006620fa1c00360802f4b017dc88012080048b0152e4801e080049304ec08804208032d1050eac8022080d3210001b080500f62f0001c0800dd5066918802c0801f91003040801c080161b002838803009d78800620815ae10009d4802408027ef0e480c811e080035f00db60804e080d32b000b9480480800c311d61cc805c08001070a2164820483824c043087eed401ac05057c000408016d9000a5c800808016e10575e4803c814f84005208112130001f88002870284001e064e080094028b60004808000e502c0d080060800dff01fa0480542e53540008d3c4ec002e080f4a30041d080187587c000602ffb80006e0803a27000fc480820815e450007e0804a08013af002d1c807808015110319dc807008e92df000024804e0c8ee0002408008cb009108806e,
  0x8004ff0126a481962cb518000608fad59000024812016bc0c012ec1e370001287e474002e08175f3000150813219b30c02a81423cc00d2053438004256854c002808002b300882c80020800b5d026cc0804621b79c0056078128002a5b6bac002208021af0473708008747a6000100800709002ac0806e0801343056dbc8036203d08038208001c90bca8480c615e088000c117c900026b2d294005e0574f8005c0984d00042080062f01d4ac8046080064104830080980803f91040190802e08009430248348024097566900000c804a0800d812c9e78802848f7c8000c08137050000f0800805b520000a09585c0056080015115ce60805e067d9400066bafd80060100009573fed880021281c4004e080f6890016a880480800f43003218808a08010b1001dec814a080b2b700550080b2080060d021e7c841a08028db001bd882b8,
  0x1140b401163156a000900800d8726dc40801c092482b000018806c08000c70800509031a11000e0845d400060823561000208806c0b9b700040020cd0000608019a90009cc809609e8563000018800e17a98c00100807e9d00bea4801801e96c004ed23930004e08013eb0020ac8032042010005202fea40176026aa0055e044ec40114080f4ed000dcc80280801f8500b88c8054080062f0177e4802408000a308005e7020a25008c0802c09048a0c812c0800ffd00151480c6027bc0001c08455e3000438802a191b14000c8ec1c400380cf904001c0a4ca7b00000c805413d76c00080803a4b00bc84800a03e8c8001e080146f0012fc803608000533d47008036021abc00681b7ec4000a3d2e10001a01aefc004c084e55300014480060839539000078806608002770800685005b8d008408698ad00011480240ef3940054080010f71ab1c8030bf0c4c01b8,
  0x80269b008448800606d914003203c95800be080013900db84801a0800071263c4880161f5fe40006317940001a080065300286c800a0812547000558802608002bd01706c803c080395b001b8c813c080046300d1ac80380800283037f0480a608004c70177008062081069300084481181361dc0204081594009008017d500771c800231466000666ced5c00340a953c003c080033b171774846e0801369000ee880426a1d0c00860b2127d00000880480800119080035f02ad7900302e8608002a08144ad0001f48064080064d01449c800e0800e0900e86080240801ce1064258803c135a60001c080040f3ea048800c08113db00465080a82af9c000481707f0008038407001060816b83001464800c08441400029aa7e800121b20bc003c080443b0095b4801c080008b0800233024fcd00a241469000440af7f80094080d8d7000cc0806809557fb00001082c4090c423000028826e,
  0x80013d039f3c803c03f4ec002c195c5c000c08000df0283ac800a0800463028aa0801250e98c001e6d8900007a0f337c0022080006b02f4d880b005a3e80016081a08300060c81a40812b99000c5482f0080a43b00653c823a1fe7a00006080430700260c8016080135700bf2880200cd0d8006a04d1fc0020080ae9b0006ac800a0803191009f008012080139300e40c8030080009594c9d4803c08000d30800139027bad0074094a1af00001c80a60801a350197d081b20806fbb0004ac8006080006b81c860803008f600002208005ad006e1c80aa0801f97018248804e0801fe1000d8480586af494000c0800f310eaeac802a99f7b001520831f3700006480580800a7f0016d480060800ad9084630829008004490162b082bc08003b309c01880aa0804be9001d9c8078739a9c0022080135d125730803c01fe18001e0800257be61f4802408083b10003848008080368f0022b480060800cf120c8b8801e080059f5004bc8022,
  0x8069e3002998804c080141b0b9fd0800802c960002408002a525b9988082080ff4d000534800e267ce800c008ad7ad00003884c037a6b80012080010d4b27e4808cb0bd2c03ea04cf18000a2ff10c000e0811aef001d08801c5f21400012080078b338f4c80120800e710342188038080077306a3788046035c04003c08007d39644948030332e1400620802209002c6080cc0806bef002ed8808a09d00c003a08017cb007bc0814408ae607000048800608000b3080020b01854d0054080377f006cb48062964940002805cd300014080120d0474e8801608001150fdfa480c6080684500063081880f9a0000b8080025100f8108038080955f000b6082028bbb1c020a039a08003e08136330001b48006081d60b00008080280805e1300a3508006080202d029dcc802c391dec000669c8c0006a0936e1700003c80c0701acc00140805245000cac80f608733ff0000388072080002f08b234828c,
  0x800f4f0021ac8004080c5d7003a8c805408031db00192c804a138748005a082bd0f00020c804c05b56c000e18d810000a076644000c08000f1010fbc801a08005930547908064117a380032080e17f00044c802802088c00140800d7903f23c801c0800107080023902a3fd0048c0eacc06862e5ec800c011ba180012080092f08ba74806608014e3000e08807617433c00de080038b5a6d20804e230c1c001e0722b80032082303b00060480581025c4001808066470002f480660800a8101db38800808000ef09fe78800c080507700043080309d637000de07d2c4001c025824004208018eb008478800e08005b30264dc8064080151f005814802046f5ac006c0335e4000c39525400a868236c003c062fa4003408378fd0000848072080107b0021f080060fe73c0026080268100ccf88066346f04000acd27080030080085d0cf9d88038,
  0xb6f46000325d295401000f0624006825328c010608000f1aaf2e08018476310002408abe80014080153d025780805e08047890003b480600867a2d0001bc81500806dcd003264803c0800679d7256c80c802b4bc025808001c1042fa480360800761030740801e0294d4000a08003fd00381080ba08c7f2100003c80360af4d00038080007f08002330380e102e20802e0700448c80a2080002b08002f53b4f9900ea08019a313114c8004080022359ec2c803819324c00b846857c00960800fad55215080360802b3d07197c800c08000ad02910c80540c0aec002c1750b4003a08020c3002d7880860801f0f00322c80580849b670000fc8030080101f045114803608005ab115a70808007e110001c0ca2d80338c935a800460800151030504802608005570049108064080e753001c0880da08457eb00017c82e8080015b019a8482760902c80040080015b080032b01e979003608009a31350fc8002085c5270000e88006,
  0x803afd05336c804c080a3af00015c803c6bb61400124fd4f0003e080a1e3007664800a088628700006080324a6a7c0040080786d000bac80b008009f7642fa481fe05fa2001c0086b25d0001208530080038b19a140803c08002a51970f8803c141d100004080010d086928807208042dd00e99480ec75af3c000608000b30c5a8080120800cf7001364800428ee0400120807d59003930800c6fa4b8008a3a9ecc000c08013bb00294c801a08099410019d880160844cb700012c80021015e8000a0a6674008c08051e30003a480284fc0ec00d4827ac4013c080021d00738c801804e54c002408176ad000b7c800e080051709f668801003dd88003c0693c000627c6a44019c08066c500c6fc807204806000c837c010034208001a501ab0c80de0803e09024d10801608009d9003684800208038530692e080580800bcf04f17080620809631000ba48072213e480094,
  0x800e096a544880fcbcb880001c080156717abe8803c07b4b0000c0806f1f00025880b424c390000e5cef1c002e6e16a8003e080c8d5008a74846c163e3c0182750f80004008168f100060080120803ba5051d44805008038d701a0bc80600805b4b0101b480160485d0004a0803ff104ce1c80c6089426d0000b0804c02d378008c0806a8d0038808082080aea7000594800e3efba0001c1108c800360800eb1429aa48014082c0ef00081480100800d2d56a414800c2bc584013402572400ae09ecbfb00000886ee039aa400b60800773ad1d30801808026ef00ade0801c08048e5023aa880120e9d54000c22ba44003e0802273005dd080900505d000360517f40046734b38001422cd3000d0061ad00020311cb0003c86cd98000a0a8639900000c800608e9f690000188024099ff0003008f6265000030801e01c7c40038,
  0x704d0008408000f10979c8802601b004013c08001a507c464805007ec04002e08011a50a7e6881ee41aefc01c019778400302c0a2400180824337000e7c80d20801cb704f458803608000e514c73c805a080082904bc48805c08000251a702080c00878ab100002080060fdfdc00a2080ef710023f080e808000e3080026b095281011002b1e000123894dc02fe06ce4000200800251023000800a08026cb045e3480300825e5f0003548020069b54000a2a2ad8008602ffa40244080ed1f000504806010d5ec0044086bad100019480e82ee4ec002a08030ef00178880060884f4000208009890d7cf8805408000bf08000e5023a81000408001f719d988807801a0e8005c080aa71000910803404672801700802359003458805a08005d10028b4801e0cf9b8002801c098003e03308c00a84824ac004e08011ef15a1208016080c3c7000294801201e3f0008c,
  0x800b93002344809c6249640004021eac00c0020184002608000a708000ef03dc31002e086bb6700005480bc1e5f74006a08008c3496a58801e08032ed001aac831a080006152632880a8080260f007378802a08b028b00004c80120800463096550800401ec18008626d764002804e3fc002a239088006e08006550a2c4c8066515dd000522ecd9403b612ce2000a008017c9001da0803808008716979908012080748900c14c8016023460004a02036c0088080006708005270528b5000c6c6f3c008aa9c1d0003002de70003677eefc00b4080173328c3bc809209e81c5000008814408006a315367081c0080015b217d70804a05c824001208000e3039bc8802e082cb3100018c81dc080502900545c80ea0af31000602620d0003a080116f23127c80560b7e90007808ac90d00004080a003360001680810b95000330802a08006cd5f8df4806e01ae000058,
  0x807a57018bf480386c9bb4000a083268000c75fd50003230f9bc00940e232c00200998a4011808016af01917c800c080265900429c8014088a08f0000ec8034080166f073a94803c093acc3000024801a0800f475b5b808034694f68003e07b47c00a82c0aa401ba0801a6900202881b6383214015e080008b080009d0197f1001e08000650800a390235fd01020b2cf001020801a9304e4848024038a94002e31bbb801223cc274013608006d95374388014c710500058081886b002040803c24ebf8003e08012af004eac8004255dec00127f0920009c100001d08000bf2480290074a6120000280ae21000fe080203300515c8150201b1400760805fe3001d58800c08000f1187e3080080dd0000064080393d01aaa8800c08001070275a0804405f158000c0800fad0b2b808058067d10034808000b51673408104062b78000608046d30038bc8078,
  0x1dd6e800dc0800fe90ad34080185a3210000e08030ef09bb6c80401b15e4002408004fd00c87c803c0eef8c00ec080429102c8ac826a081e3ef0002c880de0867b4900002c800a0c5868008a31d22c008c080232902e5c4806c080266f046a148354a7ee4c0192080a28b003758804c86a6f00030626f70000c340e18003c0d12e0000208d5ae100002c803c081517500295c801620e1b800504b0718003c08004bd062620804611832c00362067d8001e080165506105c80380800871093de4802e080031d006360802a02d0fc00249ff0cc009cda922c00260803f65000400827c088913500005882ee077e6c002209aa79f0000188026a22bdc003a080b8550015a8807e8439b40018c4038c00ba0800805001c388062574544001e07277801f20eca7c005822dcac007208663e9000030808a1ae8fc0048,
  0x8015b5001418801206caac0004080430700057c80560800a39006fe080040245e8002602e564001c08059ed0033cc8066084391b000198800208011811224dc805a081adeb0006b0809008099fb0005b0801e16a9b4007c08004a300381c86b6132770000a08007edb37c8480320800b5701c3b8800a04635c00080800655009004805257c150000e085b6e50000bc808208031a9029b5080f6080037712f9e4815e420e78000a10acac005408cd24003009e6f6700000c805c0801db3003224803a080a56100b70080020801ab9000bb4803608007bb02bd30800c0486e800120800745185bcc804c08110d70004d480960ede70001a080017b08003b9014565008a150cc8001e01fcb400d20389d801f00810c79004188806e0b041c0096080010d080052701a781010808099cb00c13081e408019b5021108802a03a25400d8083b2c300003c816a08135b3000670804808012fd0095c0801008000890320a08014,
  0xec934004808001c12c274c8614087bb170000dc802808072b3013164822408002090c4d848018080f751002efc807008001cf0107c480360e4e8800542b74c000b4b029c8018609053400080366dc000c403124002a080163900cdd080180ee4e0001608033cb05a65480148e464400160a16a000782677b000500800d87051c50802a080521b000c6480460c6d500006080194503a6748012a88e8000c20800c112326dc80b43be27402a4080009708002591553650168498384005608012c10056b0801808014d5003aa080421f4c14001e080187d02c2a08004085814b0000488048080067913f7b881ec0802bbd00141082d235218c0046080019903384080120804a0f000324808008034690190b48034063b7c00620801b6b001090805e0fc96c00060aab680026080359900d33480100805957009594801abd2e2800180a374800043150f0002c,
  0x8001996b31f880120805cf9002c24801e0801b2f05390880ac2cd9000002b1bfbc004622c71000143201880096032714004c219d8c001408084ef0001cc80284bce7c007231a658003808000971762b88012082e53d000454800c1eeaec004808024b50986cc801e0802803000a3080240872bd10001a880600895b450000f880a0060ca8000e08c688f000034800c39f1fc00700800b1500f51c820a08023950fabc0857e080003d080023b2be7c501900f0474003e02ae78002a08031c3001eec8078084cb3d00004480185b1da4009603ca18003c0800239080025700ff11002808150b500024080204800002b2287ac018775570002807908000ba08125b90001a4800c08cd6c0012080001708002930b13f100120b9c340050023c0c00160813b250005a08050029cc000160800d1309d074806e0800c6100dfa8802a08018a717828c804c10c9440008abffc40004,
  0x8000e9080032b01fb550032080f8e7000a3080403a56f0006c15b148005008001c10b01588012080091d186554804695bb78000208110690010048030021434000c0805d65013d6c800a176718001e01d394012608038710074d08030037710006c08004270eb1b88258080166d00b47880f208007571a092484200d2c04005a17a6700010089860b000030803608799990000e480a208c280002c01a878001c040890000c0802a83000ee8806c08001a5058500812e0800647007604801208280e7000080803408a10390000a880567ec23c0036082860f000700801e08000ad06a03c80ba08001b70126b0800a11c1b400360800373022b30803616cbcc0084080a72300030c804e08003f1306840804a0811171000194815408144770000e4852e0804937009be880320f632c006408591d90000cc81fe0800053080010d22aa01003e0800463010c0c800408026ad00063c803c080073704fbe4801a01d150000c,
  0x9f3f8004e241f24013c04988400a4080158303cf2c811a951d4800b2267c9c015040134c015008212db0001a480260a2e380006042e5c001c0800c73053e2c8044135d6c003079a204000447595c006c080016100e31c8102b1d338000c08002a500bc708020086341f000070800c11a9e800c6081d50d000674800a086f41f000048808c0499a000a2080976f00276483fa0aa568021809743801320ba154002408057af000e9c802a08063f5024f58807608001330508d4804a084511b000328802408008a502855080180880771000040801c99e3880042aeb2ec016a0b70700018043280002e0808c3900d8cc802a4736100044080127d0069288052966534006c1acfac004e0b29b000561b4de4008208554d500018082d80802c3501ebf0837201e9f401e03c9af40064081a2450000cc8018,
  0x801bc5031344800c0800191162e4c802a08030a300336080cc0815967000108802a02c6dc004899e28c0030080005303276c804a465590013c0e72e8003c041a00006c0724c800200801c4f01f838801c0281d000744d13380040080022d01375880020800239114004800c080de9d002494801011aa8c00200b7d54003a080db11002da8801807b85802ae13fe4c000a96b5f8001a051f9400240e338c000c08002ab0a8884805810980c0050080f5b70004c4801808078d300057481960801a6b012b888564048b70001808000590dc380802471bc680012080187f0014ac800e09fa58001ed98dc4001008019db00093c80060800b29aaa630807801b2a000080800a6702bc308024c5a218003c080388f000e508352080470f00314480ba4b9cd800260801079087484800608013bb2d26e0800c0800049080035f095129007201e3ec0006,
  0x8044ab0410f080640800a679e4eb88036042c5400060809ef5008610805408009855ad848804e02b10400023763280004080150b003000801e0801813002de4803e080010f015f6880780258c8006c0cce80003c048278002808008ad0c493880060802e1f00669c80060802ac5092220808c0626d8064c080059302c310802a081e089000c548006083c3730000f0806608001eb08001fd08ac6d000c0800115017b44802c6e734c001002daa400080812815000124805a0800ec3041810801608e47b5000024807299e2e0002406af9800d20b237400302cdf9c0102028410002c0806467006a7880d608109f7001efc800e0822b470006b08024063ef800343537c0001808012bf002e50801808144850013e0801a13b034004e038290012c02fc08007e0800ad9173ac482520801bbf15a3e8813e08014d52a9e148384080406103910c8018446be4000a08023b10045f08042,
  0x810f0d00020880660800b6f06fa34801208188410011f8805208010af00c654800cc91884001ec0bdf0003c080010108005c900eb090558081db210009a8805c08035bf0165b0801c080075502ec68816808000a7080016701cfc94026082386d0001cc8012080700f0012c880180804d81000fb8809c06f530001e02771c007c364104004408223af000d848096947078011224960c00d808024cd012da4805a08001bb008160800c01d1d8004e08030ef00864c8050080015d0e3d14807c08003fd493e9c800839bb6c00060803455005be880d8081889f001058803c10db1000603045d0000408c4997000048807202211c00aa0803b7b049310803c0809f3b0007b880480800443008f98801e0805ffb000dac800a080632f002d78803209af91100001481300806c65013a0480ce0801ddb026188813e6322c405022235a8000e0804b77000f34821608320e70000b0802a080187d0065a4807001e63c001a080191b017b18800c,
  0x807321002afc806208000e9b957f8801e0828e050000dc803a089df5100001880b01a0a3800c6080046302546c800c08195ef0002cc804e06efd8001c0802195005cd08138040e00014c02d71800460acd7c002617d470021408002390173588176081193f0021bc80820996b9500001880861b7cfc0118080020b058b3c81c403afcc00580801727000b4c8024081cfa30011f480020a881800820495fc006808499150001e48042080004908000ad058161006c0216f80048080132d000c5880220800805c8f8ec800866f14c0010254ab400060800a93003af880320fc19c00fa04ad6000440805afd00134884263b7d7c002e080095f7334d08080040ed000040817b5d0003a880240b8fe0000e0800c95016d5c810c6fd2cc0054586ddc0042080006508000710524410020024200006c08072a3000668801c02d9f0001801e0c000200801e890017808024,
  0x80045500f1f8802408082d50126f08032080373f0029748072080018508002810153c9002808bf7550000a8801e02affc00a20804a45001398800609d13400261ae340000408002a1007c98805007ec88009c081fadd0000e082e687c4a40068c8ac64002e31d0580012083112f00024c805a020370000c08678b500007880fc0800071082b0080aa0e537c004e96d7f000c02f7670013e0dcab402b6080428304a32880380802f83067d68801cb7ab00003e048224000a0800277080051b00a231004808b256500006080080809113007fd08072afc304001e080470500989080180804ad5007280807804bdf0002801e6c0002c5271e8026e08005955dba84804a0552e800048fe77000f626403c00e008000e505011c8088080006104646481926b8d70013e05142c01e008068990011dc80842264c4000808288c100028c802a1f07480016,
  0x8020110ddbb0805008001c100d450802201bcfc006e220b7003a008007c30121b080780803847006360800c238a8800146a8520004eca06ac005e080078b07dbc88014022ee0004c08002a508005bf0084a900c00809fb300c2e882c608113db0005e48034a5e3f4003c23c58c002697b6d0001221b434000a08070390007f880ea0826fd500008480781baadc0038080015d01b1fc803cd16654005a08001b108001f3019259001208031d50755b4805e028b78006e08006fd0c898c8198437d94004e0801387177ad081a80800409be9fe0809c7498c800422911bc00c20801885000ee080224f875c001a0823c05000278800a0833c1d0000548042080329904d190842e08fe49700002c816808548f90000ec801208f1efd00004080160801f67028c7480ba080015d080039704c4a1001e39365400080406ac00e810f4640002080159b013f00806c05499801b60803f3b00347c8022,
  0xa0d99400a4da305c000a0309c0001e080178d0022bc806c3861e4001208004bd006108800c1922d0008008057d300ac30804e08017b9001c6c80640f1ee400d808218dd0004bc82ac08045e3020b2c809c08008a5018da4801408020ed0716cc805a853d500018080009d0938c0808408018f500ba688034080038f008310802608b76f7000014848a08045ef003a5080da08105670001f480180800dfd0021f4801008012c104520480480aa64c000c266b5c001a041870010808007515485008060053d40002808002bd028b90801408004559044f8802808008dd0037c880026e2c84007e0802a890019b880d6b285c4006c080fcc50017ac808c97fcfc0040124dc400e6080156514ac50808a089b24004c08e50c00780c08c4001e0ddf58002408000bf08006fd014b510018088d3c10000c0801457cf08002248ac1400140ac72c001608700eb0001808018,
  0x5d0200054b94328004e8e0b9400420800101080067f011db90034029c700030214d10002a0800d55001dc4803c73eccc00c208047a500de40809c0800971001ec884147d31a0002408013450012e8801645ecf4001e4e4b30002608000c7015d24801c08a089500002480060800281008d6080180873b0500003080ec0823e57000068805e08007cf5b5f6c802a401e3805280801acf1d4d68801232532c000e1986b8002a08324a90001348036080032b019888800c03e4e000400802861004260800808044530006d0801e01f96c000a080112d00eac080b01487e00294027938014e0223ec00260e015000304e0a90005408dc6800881eae18001a080045d080080f003f1d00100801e4d0d122c800208008cb01eee08010080b3e10045c08032632f1400ba03ddc8004e081a7370003c480b4029f2400ee080152900aed8809e03df0c01d8,
  0x18000059bf300809a080061f86c8bc805a0800acf01e138802673448c00280809c5f008d2481982e101c0018115af4032a6121f80012031a940390036a4402c4082f1d3000984801a12fc080028080202d00d4e8802c0800e9b03c620800c2022580022278394001a0814f0000608c4ca3000014804e3eb6b8002a8d9ab4000472651c002c0205fc0018080059f00caf48012080033500a5a0800a08112a500021c80fe27c6b0001e081583500038c8004536d2400020583b8001608029690d5dec80080800653419024813e5d10d00064080c457003fd88060703bd8003808014cb001388804e0861b7700019c8024056c8c0030080820701117485e8081890d000c0481120368a0007808043e704ee1080680801951003be0804e080016728850c803408025cd001794801e080092f061860801a55a984000c0801a69000a64800a2540400050,
  0x4a400005008022251187e08004061458001a0809f9500a31c806a08007e1007110813a080090502d0c482320803f41018ee8828ecd569c0056064730003609157f900001c804608000530e3ad88018080002908000b30ddc890018080191b0045488042080041b0800581003865002406296400080fddbc00240800af3001534800c080037103d84c80b21356d8004a080177b002644800608002510599c880161488cc003c3dbc24002c08110830037fc80ea08008330058b8804c09248b30000308072080038b5499cc812608023ef0523808288080019900f690803e6ad6ec002408006d30108ac806604e7a0006c0820f090000b884b60809d5b0083bc804e08001d30169008046069c540078080474b00063c800c080038f00720c801405f6e4009a09c4b0001a0803d1b00fcac800a080013908001b701f7890044059e4000120800c6d004c04800a080042d2310188026080083f2e60f480a20800cf1022cb88034080010108001252170b10008,
  0x5fa1a400ea2c82180054080300d06c90080200800061050140803a0801ac918fa5c80e0082b5b5000acc8024c43244000c0803fcd017c3c801855bebc00ba080074f00a5c880584fdec80038080096b003838803a03a284001208000ad32a8708044080021d0512f88018037e080142064d640012080059f06ea3080440c3de800dc08059d10002d080c20c0ed40042bdee5802100c7c580060080a91b001688816e64b07c004608006f70da8e0804808008bd006e70800231ecd4000a27cd68001808188a5001d28838618039400f443d31c00180823bd5000084800e08007f7001d088024027280004607572c003608001330171488056080033d023e54800c2c3d640028080020b140c9480720fdcb0009004d4f0002008043f10208f080340800c9104a4a8834a0800463025b1c8006119d38005411858000046c4368003c,
  0x6549d00030081f295000250800608089fb006c44808266c6600006b8955400620292f00016080146f002a548194080286702dff4811809812b900002480b047752400886596f400446fd184001819bb5c001e026e28003001b148002a080070901459481320808be100025080ea081d7a10000f480b4080016f00ef1482d00800c61017254801c943644005008024f70d39648016aaf4f00042092a11d000024801e7bd6b000720a9d4c00120800347d00ae880c60306fc000608e17d30000308078046ce00072080732b00063c809c0807393009f548056080031d4eaa4880ee8ef6a401864d0a90000c053778000208bbbfb00005c800c42a69c001c08007450ff18c800208002690900808018080943f0114b080a0053a3000020800a49006d4c80ac0801cf901313480080800d1f00607c8022080569b0176a0805008000c501a6c08046068304045c,
  0x28c1c00167d4ac8003c086659f000150800c08008e1015e588008627418002e08006790303848054080875b001224801408162ef0001248012088658700002884cc080098f00576080b411e3f8000c080041b597360806e0801d3f0111348016032b08005a080568d00894c803c08001c101ad8480062e88a0004a08082cf005d048024080cdbb00046c802408007cf04e914803005735c00701efbac006201e51803d008043c700073880540331b0000c0b83c80056080c3cb001acc801e08016d316a3f080900645b000420f48940046080096b0021c080320800137080021d0d226d00700f530400060800427319ad08018080507700abc08048080024b012210806e080467b0052c4801c0804c15005b7480920802353009de880242f1fd00058080003b0800137598c8102b24ad6b401f2030318002a08019cf122dcc803e088a2a100008880221c52c4000e3b9948004e189aac00ae,
  0x801d9f00fcbc811a1eb858004c0800dd30035408036080801d01182c801e081d4290000d8808a08006650a7184815208007273f706080e80802a1d096e10800c0615d8003c16110000140af2c8001c0802be70005a08014080065b004b28800c0805281028de0802e080095500b6c4801828d01c00140800be928239480120801c990033b880305a3f28002e08001bb1215cc801a080139d0149388054080079d07b05080ba08000b502b3048040029244008a035a7800300800337cc0fd8804a55f7b400226ea990002a0800853015e648030080177b00ad0483da62fc6801a40800f95089200829207251c003e4835e00004d777f800380800517016ee880220800935002a248068623ca4001e0b86d800280803577016428809c0803a1306549080241000013ca051880121c542c00060827e510009a8800620de3400180563ac000e0800277080035902264100e254473400d4,
  0x8002ab080033b00561d005008aeff50000c4807608058ff001ff8817a083315100012c813402aebc00060802897094e20807c01e85800180801e710bc35880301f0428003208021591039ac80a20805c7d0051d080764a6dfc0014093cc4008e08000d3035280806008040a301a640802a08084e300981c80a2080094f02b4e88026080017503de14810c7ffa3402a2ce5480017e222a1400140800fa10358348010055c4400140a4f9c0070080007f080017527237d010e080042705f868806e611b34001608050d50312f08030080f08f00189080aa03c49400760cf7b002600a6158f000010806431c7b800360805381004e9c800208014990fb54880300613d8002808000fb0156d880d80830e65000318800e03261400100800161016734806e080016f014c00800608107db0001ac803608082f9005c188004026580004e0801b47007ecc804a0803bad0237508082af500c00da08000ad0644f88486,
  0x8005d5003fe88064a202100014080060d0141b8804e08f68c004076080c0006601f20005a145e84000208008e1066328805a66e4dc000a0800ad904cc20c0205ffce0002808005f3011bb0821208038d50771ec82dc08e93f300004c80d017919c013408002592a088c80fa0de37800120803d73004bfc804a57cd40004617985c002013aa3400a6081fc9900007881b80803701015ec8804e02575400160800d0108a930802604b0ec000402b62c0008080ef45000dac8046080001717610080300802519000ba080d8084d473000270803608147910000cc803c080009d08000bf03b005012c61185c0018d4226c00242f012400c008003d156c4e4849e101b800032080b1d300acdc80063e2990006003c6b000061a76ec001805562400220e8830002c7a40e8001208051f7001874802a08000fb01a200801203d1440004,
  0x80b179001490802a04097c001c08003c701038c8038073eac0022095a8df0000308006a9eb1c000e0b541801a210d5740012080078b0e3e2080063ddab4004e0800bcf002bf8800c11fd600036c3d56c0078822474003e604988009a080116f17cff4804208271750004b081f40834a0b0000c881bcd309100058080a89700048080c008001df08760080e6c0008c004c617cf400b6080020900cd908058bfbf8000500801f990979a0803c08139eb0007a8808e0800ed100240c80b40598ec0030080002f080035b0df5fd000c5c238c000808083510027c4807208015370a86c880541b24d0002a0801ec5035c3c80180815f7f0004348082080002b28dbf8800e1dbfe4016c08576a30002f48138080b37d0068948302080203301ce2081e6032d340022175f5000080820c0000c116f0800220be344000c08007b5004ac4808a0745c80020,
  0x800d21042e20801c043e18001440b8c0003605aefc0006cec9f800040800fa70078c0803631b68400140808b930075a480102db72400068b47000036080629b0087cc8030117e4c00260696b800528177c401d608016ed024c6882469ff56c00e2080023b00a75880500431980016080091d0056dc801e08014990042c080080450b0000408053e9005fe8801a080021d02545480280de33c001e0812c01001e7880e40800593020d60820403c1c8003808003b90e2ce8801e0ba1e400120315f8001658d784002a15ad58001e080263b007d7c803233b068000c08006a12acf708006080018d04d6848016b98e180060082dd0300079880c0080424302a648808c48000027aeb44c3703076e00026080028d00f394800a10000251b45c0801839633000f208013c302f3bc82c4023774008a080005349fb1080ea0800fbb0127ac80c6,
  0x629d58004208003a90669ec804627baa800245532c00032092708d00001c805a080028d7ae28880d0af0998007830fe2800080a2058004008002ef08003df006d99008c3c6cb001960770c400260c58d80034772b30001208047710009b4802c0835821000464801008021e9056c4c8014080132701e19c807e080383500169080fa080026502fab4800e080163d01c3c0813001a16000f02e6680045c024738002008000654c36788078068218004601ae8c009608000b50178e0808a40370401c8080026b07557c80742c2c0c002a39b500006608010a5011e9c8030080148d01567c80660fa288006005b658004608000ad0800209032c1d000e0800191012fa0802808052970026d080140801073018a78804c080beb50004b0800202ae5c004c080144502d2c4800e030b48021a09144c0396375c180054234ff000560804e6700a72c8342,
  0x864d0000064e98b402160b36a801d20806e9f00038480320d3540001c08009852d5178800c7b2af0003e44a284004e298da8004608004ff01ca34805408067cd004f8c8008080028100e93c80a008000c7022224802a080009712f78080262ce13c017208001f708003350233d101c80818f61000240800c08015911074a8803e55709c004208052eb000ef881420e32ec00c21332a000f6423844032a081f2bf0000a080b8080c665004170801209333a900000c80620905125000028800c03de10004808c03e3000020801e08b7835000034801804533400522fc79000120238440056080e76700418080108cb860000c0a2d680048297798018c08000fb01176080bc1dd02801bc540b3000280800e5d01812080e61fb17c004804f924000a080035500999080680800c83001520805e0801e3d001854807e72a7880264080001f08000ef0848a101c4,
  0xa02f3c000c08167d700012c80a4028b6400126edda8009497158000e616df8c0192992810008e08000ef0143dc801e08151750002b881080800463011838800c08003a9052cb080300ed15000600800fb5082650804252004402e80812a730000fc806c0e2e8400200203ec0042080047f6cac00824408000a7015d38800e080d38700137c803603869000460800c2f0238a48140080089f002e9c80060802be700119880360800cfb00194c800c08057a9018fc4803c08012bf0174bc81920801b4f02fc1880107ce34800180811cff0003a8809c08000250e769080d408008dd007aa882bc08002650415508012080348b00c7148054080006b1128fc80840803341006084808c080d0cd00103c801e08f4f1b000038804601c08c0042080010f080035b05eb7900181b4b4800421accdc00e40800e954d1f548194114304000c08030a300077c80120870ec1000058804602cd54000c045f0c00aa,
  0xaa7d44003208dd55d000010858e1eac94035a01fdc000280901dcb00003080480800e8701f0e0805a08e2240026048460002a080095f006af48004234954001216faa000c0080443b008be0801e0800de5005934806e0800061080008903747900100803209001158801403e300000a08028310d7064802a081d41700073880120922d4001e3c62e800661fb3240002080132d0070d8801e3bf32c00826e716800241fe96000804f08a0004204514c050e3105c000327ef5d4001605feb00018022c80000e01a41c001e78aa18005418b680000a0801b2f01a04c80301b2ed4005a1b5148003c080002f248e20801e08002578bcf2c80a2084b7e7000120801e084db4f0000e48038080804b003244805a08000178c84008022080085f055b6c802a0800119348be880080801d75003ed8803408002a149d2b0801e023cc40144,
  0x800b7b23a8c0816008006df061380803010cb600012028f44003816db3c000a2b3b7800300801b3b058758825a08001c9231c7c8054b4b0e4008208018df0a82b8804a0c1f9400100800a75001d648002080003b10450080580eceb0001e0800185010c44802a1000047d4d3c0800874ad70000414b698000c0801079001410807208004b11de29c800201b3c8000a86bf14007a01da20003a01a8ec0036080ab0d000cc0800e56893c005202b200003c080057703bad8808a,
]

theorem S0 : RSFrame.seg 52065340000000 52065340997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041440404011151055541011450451551555451455555555555455555450415551451515555555551415455511550451555515454555511411555551414455141555551545451415555455455551451555454451551555515451515455455555555451455555555555455551415554455555555415555555555555455555555551455555555455555551555555555555555515555551555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065339991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065340000000 52065341000000 52065340997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041440404011151055541011450451551555451455555555555455555450415551451515555555551415455511550451555515454555511411555551414455141555551545451415555455455551451555454451551555515451515455455555555451455555555555455551415554455555555415555555555555455555555551455555555455555551555555555555555515555551555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065340 * 1000000 ≤ n → n < 52065341 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065340000000 52065339991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065340 <= b) (hhi : b < 52065341) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065340 52065341 RSData.cov b hb hlo hhi
