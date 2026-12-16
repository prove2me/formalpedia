-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999956
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:19:52.026486+00:00
-- url     : https://prove2.me/submissions/9b45452e-0224-4941-b3e4-a188f515ca18

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999956. Every even n in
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
  0x80247d058bb4800e0800e59001ee080040800b51001ae8800c08008150609c08012096cfc005008003f100a8ec804c47d84c0042083c2a70002a0805a0a81e1300000c8116cf8b00001008035330008a080540802c1706bc2880b4080116945aad0804e08000c50800265087b7d003c08000df10287c8054080aac50063cc806008000c7253dac829c2ed174002e24e4c005123135ac004c0803215008e2c80c808009ef3cffa4800a1463a0000c0800047080004905728900180658f8001808143cb0000d880240814e9d0007e0800601feb4002608038d50148188018080c91f003c5880280800e71003ac880480800853029d188056080023b01093c80700801ab905241c8012348d98002c0800e1d0e0e90801c080560b00526880061f3c74007837731c004a02da18001608003df71f784800e311c60001e08076b700329c800a020d90001a0800f7f001634807c080222513a4248006080c81d0003188050b886681600,
  0xa060e0001801f170008c0800c0b002e2880220814ffb0005c48068a566c4000c08005fb698ce4804c10f0a4004818e36400241d5e9c000c758eec0030080562f012144802c0800ce5100f6c80a00800a8103d35c803ed01c3000dc0265f8014a0805b0102250c80e4067824068608001670449b080e2112e3c006e0822cfd00007080040241c80006080319f01fd34803c080e44900101480020a9f600028080040f006f90802c56c9d8002e0f9f9c0014764c7400760f559800500800fa10f128880180afee800120815ed10003d480580800e1d016c14805c0800e5d0ce0cc802aa928480006132fac012437a06401ee080a9d90001a8834e47bea402a6080438b029980803461dc5800660800551080069d004cd500140a49ec001e09cefd700000880c608018d9001324805401a9240030637ef4002e912fd8007e,
  0x80bb3d0002a08012089e25b00003c8036333b10006210b344000a08005e75e7c88800c080023300ff6080800800b2d08e820802403efd80070081ac15001158803c0800ce5139200803c080074f1e91c8802c080c49d005450840c075dc800d4b3e69002b80800d69009a0080360802ba304c88c801008001df017c4c802a0800043097c20802a08002f900771c806208004e101cc78800c0572f0013608019b102408480480b9bec003808006d3da4e2c801c0800955012c848036031b60000c0805a010006d88006080003d420504c04e0800095080010134ff210014080181d000ad8800a0478d4000c4918bc000c08030d703c3cc8038166ccc0040b6067c00620b1d00008e08012cd05ef148020a6567c038a180290046808002e7031fc080de048e54001608005ab00e958800c05964000420800a971c51ec802c06a48400189ea974004808003290bffcc807008007cfdc49dc8012,
  0x80059f0242d480040804c1b0020348054234ec4050c0c8ce4002808df54000e080018d0141288012081f46f000fac8064080097125530c811a0f40c802340803c17012bd080060801511003894801a0800883180dd0800c081fc99000418803cac9e400012080124100611c80a0022344006808aec8500002c806a0801549016d28806205904400d602fa1800260804091016774801c081180d0038348014080003d0b185480a20800cc70ac6488028031e4800020413a400ee080002f080009d0522d90014080ac8b002080800c08003a13bc528804e067124005e08042b500fbd080960800b3f93f5ac8008342ab4013808085db00fd6c82561462380030d3d448003c528960000808000e30e7d90825e080e73d000a948270080139d0e878c80d808009fd00313c801c01c464003009bab400129a6008000608000b3042c5480120800a2100b208800608109c9000a5c801e08003ad0065d08018,
  0x1ef10004642ebec00440803df3059524802a08075d100f4a8804c590a90001e08022bd0019bc80860808491011ba88024038f800066a0b52c001e080194900449880303cbb18026e080150b02f54481f4080246b000e2480660296180010080015b806928801406d540002204d6dc0006080049300cab0806e08019a3054c94801008014cb00489c804a6362e000ca33075c037208005930029e8817408001c908002d705ee01005062a2e0001008012530021c0802608003a169f2b4802a08031090694608018099b50001208009a300827c801008010850de354805c0802029005014802231f41000260a810c006006583c00c40800841020244816202b998023008003cb00c0b880424cb6dc000408001bb2518ec802c795c94001c0800065080045502529d000282afa8000608001df08002930264ad004212ed3800040c5040002008000c5039f8080580801cb70014708002,
  0x90cd23000044804201dc80012c08005ad970f8880ea08006ad0028cc8364081154f001f2c804803567c000ca76dfc013e08164800080800611075ff8801e10000830216c4803c0851a1b00024480460803e650061f880500800bfb002a08801610fbfc001e080020bbf07f0802407d448000208003136232ac800c0960a4005808000b3aefd44801801ae5c005402c1fc04a0085529b00002c80240806c8f001444805a08006070028a880061e2924002e080003b244c80800c08df7800080802b330027888052065064002a082872300012080322c65240036279b50025095a150007a08006f10d8904821403135c001e061cf8001e08000bf080023b034ee50068080103d0c4f648034086c14f0000b4800e3ffc68001c080013706f2d0805c74ab48011e0455c4006208000d308000e908d029003c08079af00026080900800265006080812a08292b700083483060232e00008,
  0x800d69025230800e0848c2f00004480100808c990049bc80140800107080012500e955005a080137b1e5918800a01c3d4011608093b50007d8805203d7f4034808020e3002acc800602ed880026062794001e0823f77000070804808166990000a0801608008152df48c8002080072716cff080220859acb00006c800e0fe630000c0800dff15999880720210bc00220801c4f003b70806c389118017a0828fc100009c82b808004fd019c5c8056080013d023a28806c08364990000708048100000b08000536683c1001c08080ab0002e880540800ec30055208002b991a4005e08011e72974e0804a08037a9000a6c80060802beb00fe8080cc080da7d0001d8800c0815c19001750805810dca000e622f9dc001c080059900639c82460800779013ad080067e1bb40032108ee0009639197c00f60a7505d000008800608058a90175ac8040083cb0b000624803215e0180042bbf8140012b810b000102948d00026,
  0x3fed4c00d808001a307308480c002128c002a0801433001e108154080019912b92880ec02cc3001600429f0002008008c3003a9080be0800d1f0182348026080010702b59880580845929000498802a13cbe4006819a4f4007c1b681c000e08008ad019cc080b2354684000c04ef24003807ca0c000c9f1064005a08298250002a880cc0801069027e90800408005ab00cac8803c08b6597000030803e02222c0016078888002408000ad09a6808110080a5cb000e60803a563f7c002408002a5035cac84f2080014b080023301eb4100180801b9d013a708038080479902d6e0802a0429f4000c6e287c00640f1f14006c0800ae5004c8c81b80cd93810000048030666c640012182260003466e65800260859e9f0000448022038ad800b408000f1671340804e084b9e900021c827e08032f90012b8800c415190001602fa84000c0803929000c84801e,
  0x8002a10f5850800679dcdc000e2aa2b8000a086c9cd000024809e08002c5007148801808008ef12731884b4080341b0029a08362080076d02291c80a60800c7727ebb0801408d815b0000288030080ec21003c8880546e54e0005a0a53f4000a080114712de48802402cd9000c00809aeb0002d080540804e4f000be880088b3dd800340800d0107311080060490d4003c080d82b00012c801e1b34b0005c399368004e08003f1011d8c800408071ad00668480264302e8004208030fd001c9c808e64ca5800140801697029a408040080082300cfc0804217be8400bcae6904002e0801085019d288038080c18d0013d8801c0812c8f0000c080505c71600036080094f001abc826808007cd1d8d4c80de0803d370345a880aa08003b305808480d008004c701a55c80f2080025703d810800408013490af9988042416a540054106824001a8a9d78005e080093500488480060800761002b208296,
  0x4c96b8008a0f1244000408052c700033c80264223900028080010d023460808c08057d3016e6882101b80d8067c0810b5f0009f0800c706f98008c01ff40001c0996bcd000018805408007370121e08008243a10005a07cc7c002815c87c0002604558001c01ac70003c08008711965188014079630003a0868a95000054801e08001cf00dec080b69d2754002a0803a03000800802a080811d01109c800408621f500006c80ae0802fdb011a788080495cc800184170b8005a0904dc000a03e070009208037d500763480720804b0d00143880463f5bd401ca138d4802e2080138b076a5c839a0820293000390802a080065b739bcc800e8dd640001e0800cb30013ac802e08015c1018078808a4b28ec00140802ce305f644801608004bd002f4080120801597008a3c801a082b9a90008c880280800f4302a1f8801405f890003408061c7023028800c,
  0x80002b080025f089f4d0096080433300a8d88014080b82b000a60803a08001bb0f9eac800e49d0b0001c08ba733000018807a084f2df0000c480220805345000c6080140d06e80048080095527bac8803a080335b00a3ec802c080361100083c801e120da00058045e70007808015d703bc4080080800925ccf550803c56dc8802caa6e364003a074c70000cb103a800020a29dc0028af48a4004a080030502f2f080340800883ae4908802a1282ec001a08048cd001dc080040800443004ed88084080044f44b170805408043eb015f78804a1519b402fe080c0370005b8804217c97c004a0b6ae0019c080221b0d27f882420802e97012d348006a13818007e0887ec50001048064080067f0304bc80360801ce1061db8803c421c5000c62906ac003ec5178800900845847000038808419b7c00004080004306efb880320803c0d002474800a1862400030084159d0000608044,
  0x34c614005c0805a8500428c802a080649f000980803c08d4f23000038800a081e64900011480420687900078080008b08001a52e248100540801e070c2b3880440810e8b0014b08076080692f0012fc8002080025f00f0e0806008011f53188e0800608004550388cc8040265b84002a08004630990c0802608002bd01b2fc804c02da4400327321b80060080149f001d38807609b55c02a21bf95800880804d5103b74880ec080586f01f3a0840e08785f300005c808201de8000320209d4001e080010d01f82080106c7bc0000c8e13b8006208082df0003dc802e0802fd1006ac8804e08001af146dfc80841a92a400420800577a59060811c080534b01ea4880126985cc0024080098f01528c80a2081f3eb0000c88030088328002a0800b8d0098e4801608125d70031c8801401eb300094ad02c800a84ae668048e0cb5b401ae396780004e0ba42c003208000b38a51808046,
  0x8002f5d730e8800c080d42f007110801e086fb2d000054806008007c3080082100234d005a01f3800002085a2270001548082081b635001338806608019b50243cc80480800167221dcc800e08009f710c00080600802c23023fc081320801bef003994808444144c00967b2d080460084ef8f0001f8800c182250002408010c900ccd8806c08017bf0062d080240927f43000018800612053400020879fb500009880160d11fc02a8080568d01e9dc802253f5f8000e081133b0002b48012080014b39d9d8806408589000f0080036d451b908018020e8000446006e800c60812aaf0004248012095d3800060b3cd4001c2642040030080108505ab0480305433fc00500636440006060508001c0800e3502e6208012080db2500030c80321b9568005a804ea4001cb5b7a4043a02edd8035e0800d8500b37c803e79dbc0009608e71af00004480181233a400ac,
  0x1c374003c08000a30a58f4802c1f126c000a080ed65001a28802a080686900029480200cf164000c08001192c2e94807c03f51c0036050f5801a00804d6b01815883f608001330c9e6c80e4080265902173c800402e3d400360800c892bdee08002080007f037eec8004080280d01ac9480321db1f000720824b810000a480c4a288ec015e5c9ee801205869d80006080efad0019f4805e080006706084080028d8ad4001e1cb5000018095011b000010800a080025700a2fc80660800a6f0077108048405a2000c00801da50460e0806037e420003c08000710c820880aac0c04c03700be08c019208000c72db07080560885bb300001c808808000c102ea4c805a081f267000120803211cf3c001009c9b400b623fb10007803c400028804c8b000660800115042d948010834edc0002a5e600000a08127c90008348044662e6c008e,
  0x312c00000608014710487bc802c1e6e0c000a0803c0d003018804251bcac00081d6b64006a080025f01d0a0806008431b30004e08032081a701000704808a03d4680052081bf23000324801a08007bb075710803408010fd001188807ed7ae64000208c733d0000288084080064d00422080a823e3d00108080b3a500034081c20803347009c8c800a4bd87800bc083c4310006b0801671c55c0060080e1350005dc800e22a198001208002dd00881c85c8044acc002aa6cda00044075ab8003c0801c730079a0801c08001070899b88012080ce21000624801e04abf8005001d1080070969858000c0873e05000150801e080564d0002c4801a080013d10fe80803466370800aa01a8c4001607b288008a08000b33f528c800c38adbc01a6080531d0030a08022080061100570c80780841b7f000114802408b884000e13f0e80078dab3b8002e,
  0x69591c011c0811c3b0026b4816e080002b0cf9e8801c080b8c10001b0806c08000299ed888808c0800cb52568e0805e0818af7000534807e08002cf0352c8802c0800565013e50804c080b82d0018d8802608019db007444802a0800047080010d03707900700803be3002808804808048ef0028f8800eaf7cbc0018080394100050c80ca08062ff0003d881340844443000220840c08014450096a880c2080352d0012a480ac378b3400b008003010664cc82e60800ae7a44f00800c046f08000e0800ad953318c80040846b07000114800c08003e5be635c802c08002ab038bdc80040430ec002664460000520800dab0722ac805a073bd8000848ed38000401e8d0004406c41800520b4dbc002c035234007c2b154400066f07f80074080023901096080940594d80098841988001208104b300106c81d207d70002b80800259027270803c7c5dc800320f96f4001e0800be11a0ee8843c,
  0x802975000898802808017cb1d5d5880b4080032b01bb7081ec0809947000888808c325a8000880801091018ff0804836f42001e808006f109eef081a49869d800ae087acc01b0092b4c002e050730002608017a50011d4802a0804c0701c0708018378b20001c080263f0013f8809204d2e4000a091b285000030800c080059501ebb8807208001a3010c8c807e04648800b4080cd31000ff0802a0800c316f483c8084080f10700027c801801ec2401ec0800f0d015d7483b4080622700054c80b00803cf700d2ac807208337a5000400800c080033d0050c8806cb7f4f0001e080049d049bf4813008b554008c084817b000094801008003d705d204803c045cfc00060800a7f002e0880120eb494003e0a1ae2f000008806a08000d313248c80e60801db70791f880ac0891471000120801e0800469ccec7c801e08014e704d11880b6080064d039fd48006080585d001270803608009eb0127048186080025102b5f881ae,
  0x8008532b66148054301e6c008a0800f290889808050080062302fce0800c0800a310fe0788010024978007208010872982fc812c0d8e1c013a497eb80016080014b2dce04808a1e7f98000e9ac3fc00060806b0500029080545db10803760800025080008336cda5000205ba6800280930a8002008045d900ae9882380802231008958801208006d316d7b4802a01e7800192c5760c00320800c5b005a088034088a6e3000030800802938000103d38600002021764003c10b134001803331c002e0807019000e8880b60e221c00c69060a0006c0803c5b00a0b880d2b881e400b8d7ee9c045c08005ad08a6848038378b14000a08b570900004880ae08136250007a48018080045d00b93480780801e4d03117c802608008dd0019f0810808002ab01102080302e2e0000124b18ec001208018b3033878800c3440e00036c0b20c0006,
  0x131298021e14ac04003a1453f800bc01a77001ae0800029084bac80500815c7d0001cc808a2118a00118080002508000713d0bf1003608000950f816c8012153420002c05e4d800400800067992718802c14ff900052080e58500177c8338080b00500218c80460817419001c508068035a80001c08003ad774e588096a5a104000c0a73ac000208108df00010080120800d21070afc80ac01e33c00500800de500172c8088080b07b001dc48134080452b04b6ac813208043390074c8819e42c3c400cc040a8c004c080ff0d000aec800c08001cf00f99c802c0803bff000b74803008010f30e0954800a080c4bb007b18802008004c10511e8803a08017b9017f1c808a043350007a1889ec0318b9bdcc007288f8e80214a995c00018080052f004110801e087f35b0000fc8036080016f095898801e08002b300aaf4804211aca800924723cc00283118d4003c,
  0x802cdb0082f88086d1d8740024020a8c002e043008002a0813b9500051c803006b3dc008608008c3182bd8801023d6d8000e86c1c400ae8e0150007c08001510a8618825808760d50000a8810202ff940138080cf6d005afc81ca08000bf4d1e8080280801c2b08859080a4477418005a5d17bc012c0ad8c40012080509300f4288024081e1510011b08048080028d00f32080760c26c400787a85e4005c0800409647ddc802208016f9003798800e0800b9b0821b48040257afc0014080490d000874804e0800f9504d5a880a0080112d00133882700800a750470888114683ee0000e03206c00403e67cc005c0803ec901adec801c0a81e7f00000c801e080078b003fd8800e1181240006080189d003af08010080098f04eff0814008000ef048050819e0803c89011aec80460800337008e3880540800125029be08014c3c578004e0918ca50000148090287dec00b2,
  0x80024101e81c8024b703e400120d585800660398c400300801541005a84800c08a147900006c80680813d8d000c148010097898500000c808a080061f050d008042b33e14004a0800bb7004108814214168401620800eed0521a081221c4f2c006a08027af034cc88030dc8e8800080800047080007138a5190046080904f0017ac818008005fb3204e481ca08062090046b8812c07f2a001e60802867019964800408006b95c6b8c8044037064001c080480100356480020801633273d78803646e8740072085bc19000088805281d0bc00023c80f0004c080170f04cb1880f049cd58026c08000df01b5c080360264d4005a66f6e0002a0bb933500000480040cee5c00542361cc014c0802c35000634800a286a100024080001f080060d0c1189009e144f5c0052080036d020aa880fe08000f106010c80a0192e4c01ca0800e7d006148803a080051b141a2c80bc4ac714006a,
  0x800ceb00144c80080801763117f94801608010794b65e88060080652100f52880a83c4cc800360800a97001ac4801e0803ebf0004e0801e1cae2c003c08003a10233f480e6080103901d02081920ce8ac02f416934c0030627dcc007c095f253000024802a01a328001a03d14400041286dc006c01d19c00424385d0010a0213d4004008003550800371010885002a03bf8800300800f53276b888018080166f00172880441a5a9000ea08030910014e4805e085c3750000c0800e039dfc000a031b9000bc127348039c02e66000a60837cbb0003fc804e08009eb0550f880601e2178007e0800cf1003b4c80260a4368f0000108016093908b00003c80320573a000eab70af402b836a0c4002204e198000626e9a4001808000b5080045d014485004417a97400de72488800d8082466b000398800408050fb000a2080240809580012,
  0x1159e00036080240500743480b40841f11000054801e1472d0001813ed20007e0800259021384817008663df00005c80ee0802275008ef8802008049b50026f8802e7edcbc020008003fd2397f480f408000fb08001750799bd00c6080d81100037880f6708d440204839ebc0038082a9c50001f4801e03de28000a57d35c000e0800ab501cac88078084da9b00009880a804bda8005a0227ec00c005191c002e08002e300598880020802c570847f480640800cc701a4e480840808909005b74805a08095b900045080c2080d1ff0082ac832a15cdd8001808037d5002d8880102e9128005a0802fd108fd3c80b4441a2c00023086f804381f09780090319618001c4e37e000060800edb001a6480420800a613d3c50809e0800f7f00138480460819637000d08800c1991700062080193100c614806408441c50000cc800c1677b40012083899f0000d8802608000c7bac5d48004,
  0x8000653556d080061e188c0066080b1f1000208813808003590085a8800c12bcb000f061d75000c4835d8800e6080b46b00026c834808024a10020e4815c3d4084001e44a7b8001608023270c1e6c80020a1ea5b000008802a0a7d2c00d61f64e8002a7b66b4003c28986c002a081e475000c48800608c1b40024080266500b66480141df80c000403210c00320810c330001c0804601b80400e60a1a211000008808234b7ec016e08001e7008dd8804405698000960806917008ccc804226fb9001e408000dfbe861882180211280004080b39b00105080480800d550423c08024080006b0e44088066080c18d002bec81520800fef00e948800c0e9dd0005a57845c0120080071f280ce48244078ec4004a080ff71002e60801c0801c8d00de788050080028d3b2fe880100802593014538802008e3a4f000028801e080022308002bd00d64d000c1b8f6c003a,
  0x42e2c033c1b987402b2080e86900014080360807e670005cc80280801d990087cc801e0301c8001401d86000a608000471ee04c801e082076b00016880367432440042080307d01fc98802c082e79f0003d0800a080099b646014807e0800e8f00fb40808c08bad800a2842f5c000a63b5b0007a08024b500a1e4801e080024b01c460801e08001b1008a2c800a5d38d000360800abd00de84801808018f51c1b5c800608033d3019bd8804a080089b007144800a08001d3b6298080e4143a4800480800e1d362d78802a18000112abd0c8042080021d1fdd308018080378d015de081c80366f00036080394101587c809e0802ff9003aa883ee051d5c00b6133ee0003a0803df300f0fc80060872373000060804e080850d00153c80c818a924003c08000ef057d948052084a5490000488074084d789000050800a080094f005eec80360800c2f26f6d080d808000ef01b6c0804e0800ce50049bc801470654c0036,
  0x81ad4f0004448036636a20001e858864004208000ef080028d01b961001e1dbaac002c0800955010bdc805202a8b8002499192000681102f0010008003b905f370808c082383300048881c00800d2107b19882662a6e5c001c080ba7d00120c808c744d84001c08c55c007408018eb0025cc802801cf74001a0800f31002878802a03f4b4002a0e4910007e080022d08006df00cf45032a0800ed1005140801201c3ac002852b2f4001a080015b107708801c08021dd000a20806607125c0042aeb550000236682400340804a4100071480682177ec008208005150800977002f11000c8cd40800c230926c004608012790021d88042080040f010f2c803e084846900008880be080074f0e7b6481860ff4e000ce052fac006a2499f000600801337004dd080a8ad6520003c08053ef0014e8800208f4e65000014801c2920bc00560800083286c408012,
  0x80049d9cae2c800a0807dad0062b8801a034ed4007e0800c310386a8817a1332f4033a2d3b40039c0800481024138801a22cb7c000a0333c0001202f244000808058a300dad48054080071f00511c809601d7c80006723454000c053a74003c0ac2d400840a8c4400403badd40036a61748001402cf80006c8b8f58001e08000710509ec801e06e5f000180801e3d001c0080100794a0006c080230b046158805c08000a7019e10803c10ce0800300250e800040802c230005d0800808029bf06c8e080840845eb900012884bc0800c6107126080ae1a445400040a8f66f00000c808c0bb7540034080023b0402fc8074080031d1f82cc804e1854b8005e0800269029e5c806e0801b3101f960830420c0e800380801d87006158802808003d702cf88804491d0b0004008008f9005c10802460c2b8000c08005990329108012,
  0x8033c10018ac80de0804e370003f8807208000ad08000c50cb15d0016170778000c0805705000b10807e080345704a88c80fc084166f00012c800ebe5ca002941c3da800220759840002080d973001c70800408003b90051d88018080107b26fce880480a5078004e08298f30000e480242a01ec00d2084bcd100006080260db274003a01cf2000021772b400420bcaf8001e08005d100650c8028080014b08004fd01b4bd000e081b01100085085f8082b295000b40804e15be7400380800acf432284803a08067910009c080069639fc000e0803d37001808804608006850030b483361ec5a00042080076d1c3b6c800808001cf13b4e4806408010e7009a44803e08001af017188803008005e721359880180800aed9b2868800c10be60001c082f1f500022880240fcba0003808007cd0473f08004025a28002a0806839001af480080803afd0149e480ca067e30002a083d94900051c80322913e80006,
  0x9883480192311f54040e080030500d318800a077ed400127bf45000480800133032a0080180800125080023b01cbf1000e0d84c4002808000b5015c3c803215c500008e0801b2302c2a480320800851318f8080a81cd510002a0410b402449aa66400de2a1a58001a080af270014d4803c7bf61400241134a4002e9c3ee80002dd81d4002e0b51b80018037a580098053e8800b20bdc2400ce0800a9f0018c883120809b9500415c818014decc000a080065b003090804209f2c5900000c801e0801127188190807e08d75c00120802e97019110802c5286f800940800971029e50824208023dd032114818a08149db000648800208021dd0b7724800408154010003cc800604f8c0001a7f88fc0030080159b001424806a08002bd00c5888036084598f0003b480781a8adc00740d0414016e5c4568001c080008bb50c808356,
  0x188c24019c087164b00018c80320fe25800960811fb30005a4805a5f481800960c2e5400f608c07ff000020800a0c53f4001e0800737d60e90801808019db00126080660803b7b0092dc8008090b7400e80a9029700000c80064bebc8003208001e705b69480780db0ec003c0804919017c3c80ee24c3c000320800ae700438481a8c34cec003c0802f7d040674818c08502970003b4829a08011fb00277880b40804603000660803c09c528000808008290028e88010082a47f000138803208038cf00b764806a1a0d000150080006d0800251222361015c08001c1b0fda880020800bb719d69c8018509554001008002870264e480080800b03031e74801623cf58002c08029ed00d54080060806cc7003df480d2328070002a084497500018480d20806c6700521880100801ecb016ae8801a01b42400600dfad4003c0715fc001265d1d8009c0781d0007608041150003b4809e,
  0x80e70d0001d480240685a4000e11aeb000f40801e010013988452328834000c08000d34ac89c800a03478800080802a5f00095880a00802e79000a0880ae08009495fb77c817a08000ef29fec882e807a8f8001a032f8c005e05a3180050080048b013b88803c04fa0000220801d750139a4801808007db4569cc80440640b4002a080316102ad9080120800cb50064dc80b4080503f01e9ec80120800071087d00800c0800d13030f98805408e516f00004081720801733011214814408005ad022b548014080095f113524805a090151300005880064f6034007e080002f08000830713910018065fc0009a56f19c000e09d9b7300001080fa01dbbc00065fc070001e08006f103fd5c8056083f45b0001788280652608000e71c59c000a555ee8024e167b340214080027740284c801e0205f800440804e2b000770800c51cf9800a0080033500b838806c08000f108000fb0a7d6100b6,
  0x8156bb000158800a1e2f64000e0b5c19b00000880700460f800320800455082a44803a08007cd3cf0308008081930f00014080c6180e8c00107c0ee40054080d73f000c24804a08004bd449108802a080127300ac0481ae48502800e008065570017d881ea080041b02efbc800e0802cb7002488801c03624000500818c5b00082080944ed1e800240809ef500021080540804955009138803e3542ec001e02c0b000305d8170003616472c0030c0fddc005866d4640036352158022408018eb0017c080900806fb5005720804e08083dd01636c81ae04bd68003e092dbc00ee080048b7a7ff0806e672cf403360fa4a80030d8779800300800c114785888046080b609005244804a06023800040800ceb9116a0807ebd6ffc001a225970007c08037a30057d8801e71583c00180824605000e1c800213e8180004cb97000036,
  0x8000d303a740807e613b24001e0adec8001e080019948921c802ca58a2c000475000c00bc21ef44004e0801acf0012c8801802c318002e1fde44001803df740096080018d0903f0802008054b3000a90807e0f76ac001602b038003ed39534006004838c00827691e8005008255130007a880720275a402741bda7c008a080078d002238826a080156500a9a480fc547c5c023404cd34000e01ac68005eab021c0098028504003625066000480800a31279d9080520801b590c2d3c803c427e2400020b0dd0002808000354b3ba0800e4eb954009602b478002a081afe300058c80780802c2f01dccc801608051a3024318801a0802429004f3c800619a608001009b028003606ad7c000e081ab6f000e80803c0800277080038f0067a9003625804c00a80f4a9c0190080051b00899482ba,
  0x800049080035f0543a9003c01a040004a080163d003b8c800a0800a3107495880140803095037b1080281727a0005403fb58000208be547000014804e088036b0000b88006080afab0001ac804e2490b000160472ec0072084ea0001a08028bd0993dc802e08164a70000f080de08877070000e481e01c3e5400780800be9008acc832a046fb0013201d1e401c2027138002c08056330011f08010421ef0005c0494a8000414dc9000444148d800240818e1d001520800608082b500a09c801c38b074000808099f100044c801c0eadd4003e080056503a9a880648a9b7000500800095025d50805a0806c2b006f2c804edbd5e000ca5c817c01f408021850433dc80649f3c9c000e08003fd063dc0812605fe6c004208002691005b085a61c6d44001807fb8c002e8f21b800180804cf100eec88024080067f003de0802a023cac0006,
  0x80098f01154480ae1278600060080544900d7a0806e0800653097b1c803c08028c10017fc80a2080048b11eee88030080083f0d9378801c08001cf00aef08006083e50f0001148060080565f00030c801ebbda780008080040701e50880c008002c53ee298803c55ece001e4080266f000c7884207e7728019a0804a7d000c1c80ca08009f74095f08008058c00001c0802f290068b8805c11017000ca0a6934d00000c802009913c0010080e767000dd4802c0aec440076115a8800a20d8e04003608396bf000138800208a8a4001c01ddfc00140859dc0006330508000408034ff000c90800e0800107080011b128ecd00160800959061e78801e035ae40044080e79100334c80a0032f7c00420802dc500d860817408068c5000258800802fee8006019fad80150081da804180801183232b1881947e3c500060081b1550000b0816e034d9c001208043a50519d0801c,
  0x810e1d0035ec804c12072c00620803c6501804082385de670040808008292dcfc0811037fb2000042a8b98001a08005d1009b5c80180800c83285cc480464a8488000210705c0052080013d00bd008156088ba9f00002480e6630fc8002208c304000208837a1000140801c08007cd029ef8805408004bd01596080601059600002080029304f7a4800a0533b800184f6c38001a080034700616c8144087384700013c800608016190cab70802869d5c0006201a6540078080156700469c810e4490f001ce080afbb0002bc813008027d1005dcc82de0806467025bc8821608456b50000a4805208004819931c88072079d94004808000f10140dc805c0804fd900522480282e9b24003003b57400140803103024a7c801e06ad38001c08071ad002f70801a14f58400940817dfd0007d480060239580024080d493000cc0803008001eb007fe08008137270000a,
  0x800fa102826c80200803a1f0047b4802e01f800005a8d1fd402d039de6c01ec052f44001806df2c004a0ab410000c080011b13b938801c024fc0005c1bb9080012044e34004808070f9000d84809008076c300188c8012463c10004cb43738002a09009c00720800151014ac080180800b89009db0802c0870de70000f8800cdd31e0007806c1d0006c1bf2a8003a08038a70690b480120800f9500234080501faaa000180676d003cc0a5178002203cc24000e0800b51025b58806c0800509053de0816c08003fd0070c8804208002592c559c80fe959f6801f00801f1b07186881620800b03058a7c801a0804eaf000cd0802808001a311ce20801402bc28006c51d5200022314064007a08032f30008188004080009d08000a701bde1004208003470c0f54800e0800d2d02bdc0805a08000590800083040655003608971a10000208028d66d10001a,
  0xcf5e54007c08013bb16e0b48036080588d0008a08038080076119d410811e53a69c000e080107b005f38800a0cc66c004208016330d6b00805c0cb258035e0807c0700087c80922c8148007808020b1007cd880fad11dd4004e0802fc30a38d8805c0814e430011308036080f63500029c803a6ecbb0010e7eb06400de0800dab0a18f8809e082d3910002d481de08006fd00ac8080320d9d3c00360804a0f0063d0809a0a4eb6900000c806e031c600064080637f025e48800601ceb400fe314ff0027008000d301975080300800edb03e17080cc08001990204e8803c08024410614808028080771d00075080741995880070023718003c0816ecd0001b08012080a5e300189c803c02ac9c03f008008150275648056081bc730002988004602c40000220d8d400286d90d4008c3e4f04001612cb88002608001af03a9e48054034004000408bfa5500009c8048,
  0x81237f000fe8800a08007d307e21c802008035bf001a2c802a080406d00f7008034253bd8003c080792b0008a0803208001cf0bc57c801c082cf5d0000e480e608018d7000a588372080177b087de4804e0ac537300000882d03b8b88002a15431c00420fd8400040082e6c300054080063ca104004e13243800360801549091a4c8006085fd5f000060800c080003d07cb7880500f5d98001e04f54c000a36ad5800f00622c8002007400801b408006071b5070806e098e1c0028080130700c87c801e089e0150000488032660934002e08040df01924880183243d8009c080f5fb000600803c088ff800121c896c0398058024032208004d5008fd08032049b2c00601ad07400220803be100a9c880060801183007314801205f08800ec0639800036080048b0b657c8136088c92f0000d880b01abc4800220802a010149ac801a0803db5013db08006,
  0x818ae10009188092080f1d50002e480dc1f890c00a2891f7800380803761002e28800606d7240054299944003408008db4b2c4c806e0800301109a50803a0803ae503d6d4825e6f3fc000320814065000e8c80540478640048081111700024480d0080cab500078c81fa080022306d850804e78439c01180800fd1007cd4802601be1800220804f6300081c804e08ef041000048813804d718006228f44400420880afb000020800c080103d0376b8802a3dbff40016080094f012f18800608006bb02079c8026080319907be50802a0801bc5002e7c806408007790034bc811a1346a0047008000bf015ac082f2953c3400060800053080013d1a4271005c613f78000c48988000b205051400020a134800a0080a09d006498812cc87d80003c08000e92478d8801a05122c00063979b80028080fe690014e8802408006dfb08650802a08003a120690480080800bc3001fcc8012,
  0x800e6b01289480441b0cbc002a0800509005b108004080006d984dc8806833f988005894b498012208049d300116c81c608042c500046881b80800fd104a068800a951bc4002c080c15b00181c8072081070f0008d8806a44f79c00900800c9d0397d480de081848d0000a880420806155003a5c80200801e4d00223c802e08123bf0015d8803654efc4000254b6d80036998524005208001990131288014400c40002208003b9006714802c082188900016c80ea0800dfd0319d081fe23df6401de08023ef0ebc0880020800fbb0012c48094080aa8100120c808c0937c40108081fa6900154c826a08064a30010308076080036d112e0c805a080015100ab9080082c24c00022034f14005c08072e300070c805e0242b8001808ae28005a20373c000c9ef3940086147e00006474ff8800483f61c8004a0c31dc004c08017e90057e480bcd52f440286,
  0x821bb3000d18806a08e1aed000024801e5a2658002a9c05040018080011b0367ec802c081005d00055480106f9a2c00180864a2900014480500b2514000a081a5a5000c18803607d13c0066072360000857a01000600811d4f000d308570080281b04e6b0803c321248000a08008bd0024cc80c00806c6500f50480060808cad0002b8800c3ae6c0000208017e1041404801c0c777c006c08000c5187d7c8296080009502440080de0800e9b001a4480160802f6f002748803008004ff0b9da880420816a33000714802a08005a7006ae0804410df18009c11c5a0001c3292c8001e631cec0002080122b0047c8803a08000b5046a348042080e963001110802a854b5c00360c8490000608d84c001e11221800ea7ec81c003208136250022f082681000a99019aa08026082d341000acc8298095956b000024801a0879700018080047f0c91c08052035e5c0078,
  0x227b7801d4080380b063e20807608016d9001f7480c094c62c0084391d4c004808003f10cf81c80f60804a41003b10802c0806d0d0036b8824a0800557022c2c800c08001af0334ec801e3cb7f0003008002dd03e6708008023a80002a080003b08004b1124685002208002b30409688140080013700fc98807c082545f00039081d09015100102026804000a081dd5f000168805c0809311000700803a083d2fb0002948012080b3a5001218808c08005d501265082ca06e734000a1c5e88000c080014b0c51f0801805dd20014a6ce934007208062ad000b88803e0801cb7056dbc8040c690fc0068456e840048080321d00ead480460b3d0001b80802737006f70802e0801885003ad4807208000c104be70801a08059ff00ad8480b23c3528012c080006d11d660801e0803ab7003b6480540802983049af4802a0800305040ae8806c809790003274adb4007e08001a500a45080103632d00044,
  0x8000e53a7228800c08000a3080018d2340e1000a02c154006808199d500038c8016080015d79d5b0800e0801d5d0008bc81d4084e8ad00003480784a986c0012021688001c13848000a417ec78036602d73c021a0800119080042d01a569000e08005113da27c8028080067f2734148030bfb43400120800481034b488014081e61f0000a080188a85d0002e0800c8301f9148018080089b5bdacc8036080004908000590ea91900ba3067bc00620803635005740801008003050059a08054080151723113880620800f31015d24809a248700003608e7535000024810a245c80000a08b081300005480600801efd09a254800208002f9005f98803c0810489000b5080341dc5080096d30704008c08000e5080015126bd850022080092f08009c70018c10056141154004c0801c8d00102c8032080980500ed08809a48ae6c00e0080b5a300089c8240080684500514c80f6081ddd7000118805a08009f70c641c8066891fb8001e02285c005a,
  0x80434f0008dc80fe08001190370588034080538300b6d080081f0a00007c2acc48001e18264c00ce082abdd0002f0803c03c418048a080013d00d14c809e0800853001c1880ea081a7c00120813621000190801e0e26e4001c07f6bc0002080003b08001fd51ba59001814108800d60805dc10023c4801808033ad0124ec80023355e8003a08d8f710000548042080ce2f000510805a0806fcd0002648048080003506410481ce0800ab5c726f082d608002ab091e3c802a03363000120803263000b4c801a089ca800180800bcb01f6e8801808057d100dfa880300206480052080189d11c034800203e050004e04e87400120800a8b001c70803015a5500202080333501eb6483840806745001c7480140806f530002a4800c1b18bc004c08cc24100003c80185a444c006812becc0010b129940038059d9401d8d69ecc000c09a71c0096080016708001af0942490008,
  0x8065a500584482581aeca4021813267c0124080103d039bac8002080013306a268803a08a2f5f0000b480182bd82c0014080de0b000b6c8006560b30001e08023c000a080018d03ab60802a13f6ec00740a0414011e08017bf2b77d880c20bde440180080219701376c805803609c0030080e68f00020480f60abe58006004eb880014080008b08002bd073a0100be080092506302480c6164b6800d89e098800e608000b508000df371ead00282edf1c0086138ca0011e1dfa6c007208002dd63b7008020080031301c340800a0800d8d006cfc80320368a800300804601000ae880489bf528008e07cd64021208002390064d880c60807bf100670c807c07a49c01da4e47a00020080016f08c960801e308fa4004e6dddf8002817cb08003e08059b300312480a2080341302a0b8805a66667c001608003b900529881265dc8c4018c,
  0x82163100087c803c0800a49001bb4814c080037391a4748040094a4630000248026cdb070001cc05e68009e03a01c0022895f98008015bbe800b808056330168a8807e075d8c00440803bad0040dc80de61e1a800f4080058fd61880802c23ef580118080c8e30002e8821c080085dd5774080e60806efb000a1c802a08170410000a0800a024f540020080085300221c80580809fe5006f5480720809401009048805a08392d500077481c8d65eac0032084b9a700005080120808189004e44801e02c890016208007090097ac803c0819fab0000ac80420fa99000720989bc001e0804b6d042ad0800a03adc4004408000430ef7f4801e08012290770d880c608000c105258c80400800c0b00411c80a20313c8006e0802f7508461481ae0a815000120800eef29310c8096080202d0031e0806604884c000e0ec4580016080003d0688bc8044c0c99400c0493f7c00e8,
  0x8000bf01c0e0806c0232c800f00231d805e8080009d1102f8823609b7d3900001480180803cbf006a34801e080010f0800371065f8100120800a67021344802410279400100243b4001208e627f00003080200a2278b00001080e40801b7f03d828803c0800e870289908052080a3870003cc8024080134500102c804a0827a37000310802208001cd01b5c4800e067c700046021aec00060842a150000488002031de4003ac99420004808055ed028d7080081ab340001e0801147007b44809c0c69c40042cecbd800580800977744648817c080e8e5006a60818a091e0c06320801b590753b8802405a1a00072083fb770003448016689d90005a565cd400680800aa900fecc8036084db5b000220804608000530abe3480560ab7105000008802e08001eb03b394800c42c99c00140800745a413dc801c080ab5b000474809608000bf080015d023c5900360800329006f3c801a108bc80064080012503ffc0808a,
  0xc5a654001809161c7000024802008025190104e4802e08000c102488880300e5b180038827678008a0801b8305597c8010157ca4007a08019b101aea080661f6b4c002803fa2c0062080130d41a8c0802a08005c90046fc801c0800e3504e3cc800e1c71f80010080c22f001338808c080238f05c62080181b5630005808002abdbdc80802aa9d1e4006206b9f8002a0a430c00a80802c59000a7c835a080015102ce7083c4088087b0000d881040802333002c80802201e18c00065300d000500813f030006d08024080025f080050b0121d90004193140006e13a89c001008002515ce3ec800e08004931dee688102910a54001052c914000e0a7c98007e08005db163acc80d8ca19ec0018080006714d574800415bebc00260a2c38005e450f840024080215b000bf4800c4c905c007a080a129000278801019fb18000e0801e1700c0648046,
  0x8094e10001e4800603c74000160a88f400180800313197f648026a9c718001208052eb0003d480d60926607000048806e0812adb00050c800a7bdb780032080199306cbbc80fa082946b000300801e08006f1814efc801848798c0074080a349000494802408004a308005cf0089450004080010f08001b1012ccd00140861e8f0001b4810008006830d1e5c800e080030101e09880d608d813100002481a09a0364052209c9e801500785d8002208005b302499c802c53411c000a080a6cd0004f880c0080545f00fd38803808028df00cb9880644b8520000c096a3800060803c29032dcc80362c9490002404c218000e08001390636f4803c0b0714002802118c00da088163b000050801273baac000408029bf02b35c803008038d5002b5c80c007c4dc001e08383c30003788044216560024642037c0280089e14004e06c7c8020a5858c4001e08000f161a1188222,
  0x982d7d00002885344db2e000160808b07008a9c80060800fd13cddb88012084878b0002dc80a403611c002a0801ae30010e880243959e0001c08058d300772880c86ad248000405f3d0000c08096fb007cc88012385d3400668879e800e679a27c003608003d7009910804c080848300bad8801e044ab400c60863431000090801a0802e57008294806a081e8800720800049038de4800608229eb0002888024080007f7d95b0800e9c92fc001808c705d00002c802e01cff8001417eae0004001d5e00098081272500145080221644fc007808064f7020ba480d828689c02ee08064490002d080de0a6344043e9797e8003e0800ae716a7ec80301361b4002a080042d005938806c0fde70004c218448005608006bb9f9ee480de0a2910000640401400060808f690007e8800a36132c00b09a85bc000a08002c5071bb08002,
  0x8000e303e384800c1c720400280880140038080017502579c801c08910bb0000e4801a08009f5afeaf080100d7190000808012b9003d6080a2080128f0041b48084097bac01380803feb00190c8042080014b0f1360800408000a70a2228801208033a1002244800208008830071f08058029880000208007730025b480240508ac005a080032bda5e80814e3da274009c03deb4002c080c9e300047c816cc4461c037e080012500c4808008124670008208005ab1c81bc810208ce0690000188126056a84002a0d4ec80104aafd40001e08011690338a480240801529007fe480765d645000026dd47c00ca080f8270016388032080110500ca3c804208005030d85b08018080694f000da08076080071f272f04800e093a2800f602f7ec001608000671e6480802a090fc0f00005480123235c80042082eafb0000fc801a684a90002e080023301c58480020842ef30000b081d4,
  0x88530700002080d8080b0cb0005508058080370300054082f443df88001412dc3000180800c8903d8808060198bc000281431300090146df000ba7a13b400ea081a8e10022f883360818d730021fc80360800a6f005a308078dcfbc00014080062b7d5cd880180aa176b0000088004030ea0010a08099bf003184802a32bce8003c1c9300001c0843efd0000a8802a5ba69400440a6444003c080adcb000a2480822dae90001a27f32c02b85ac88c001e0800a210163f080ac08016c3002f28805a0803e09000ffc801e24c9d8000c0801c27003210809e3db7dc003cda28dc000c08002830dae348006080cfb3000fc8808e321ad4003e08020a10218c0806ace5cd4000c41dfe4001408012df000e0c80c00807dbd003ff480a60804b770005a081ee74c8e400760806b5f00aea880e415fdb00020080421900085080e2b44e9c011c,
  0x324b003782730e001aa032e64042a0804fdb001428806803f448002408003f5005960805208028d50012cc802a080d873004c3880540800bcb02c7c0800c08012df0024188068264898003c0359200040080100f4bf7e0800c08000a7048fa88012c65d24001808010a50077ac80449ff68c0052080a561000978807e50217c0020d8d84400400818da50000cc80e40f41ac000208025cd00584080186edb90003608001cf490dd480780804307000944800a0834b970007e08198085c8cf0000f08396080036d00bbec8356080224f000c388010080c9b5006e88805608004cd00716c800610c3400012080038f080042d00ec15000608027c50017b0806041c99000040800d85036e58801a11a814004608071e100ac0880200b615800d201e97c00ac0803455002484804208001d3080023901399900260802f2900b0bc80241f24cc003a080045d0282c0804805121000300801475074d308098,
  0x8006fd167900809406292800242d471000020800115080028701cdcd002208000d312c6a8806e13defc007e0801e3d0900b085d6061d7400fa0802a1d085ad0802406c4f80002080045d00514480060806fa300d4188016080007f080008309603d005a080197900ecb881627143e40050084eb400040802239002de4807808041e7029c94800e088bb6d000020800c560c0800040800ab501d400800608003290b9c048092c359b00034370908008c080003b3f21b0803a08006d9003534811a60fd08034a9b64f402e0080002f0e946c80b6080006d0a8ab8801e08006470b03a4802e080024b09f9308014080cdbb0045288060080d8e9000a88801202ec040010080118d034164802c0816d3f000224802a0801c7303c8188022020fc40024080029300705c8008080017b08001b102d905004608008151df8b0801228f79400c006d3d40012080007f08001854116a900b4080002b08000350e9ca1000e03f16c00b808001cf027a5c8002,
  0x809c3500275080f4671e38000250b784005408009050019848102080015b04fc58800a669a1400d20224a0001e24ba240060192ffc001808672405de0801b6b05664880760800445003edc80140828bb900025c80600415cc00100803dbb0011f4801e08008f500fdf880a4bbca80001e35ea3c00360800c7309c7a880a008003d108007eb00523900ba04d994000c0802eeb08ac3c804e0800ef9001170804a408a9c000c081313b0037e4801c01f3bc00b68ecca0001c740a78006e0801ad70014d48058099ad40036080085978b190817004aa5003461d1f3c00aa8d793000d0020730019208027c100288c800e0256d0004c101aa8000e08017e9170b3480b408021350006bc80b4080149f00c95c804208011d70e882881900f412800360807e9b0002648026197bf0006401c03800a81800005633ac88014086f6eb0000508018,
  0x80e3ff00196080960eec9c010008001b101ac34824808031d500209c82f8031fa400421b4950001e0b13b40072434010001a08000fb0172b4800408f129100002480620d3f3000dc472ab800020800fa709130480060801ab10066f8800401f440008009136d7000040801e0830a0d0004b480280801c8d085a04810a04e9e0003c0f1f2800040802f290049e0806208006fd011d14801c0801a2d079614802a0803085005190805c4f23f8001ec241e40046080e675001ad081ce388914006c08067df00cdd480c8080050900ad6c8094d785fc012e08032990004b8837c080001f080011b96bf71001421f6f800301d4578002807bfa80006080a23100186c80cc080623b00066c80260800a31002378803c23cf30004ea6fe04000a0806b950007e080d8b2df7000060803edb028c44808601e18800040800a131121d0802001f4f0000c8b83580084,
  0x698d5400da748b980048084240300020880306c1c4800340800611002df0800c08047dd00aab8800c1f2f60000808073df00025080480804bcb0046c080a602b58402fc043bec05e608818b1000030800608002a173b48c800208025190525e080100d3c80000e09888400300833fbb00010480220db54000860b6a34000c080e7c5003c14803a03139800c2037b8c001608006410044b8805408005990c99308002080240b003214800c0807255000c7c800a0800139027360808a13a754005a04a358002a08007bb00204c808401a13c00240800f5b0295a4802c080467f0019ac81080806a8d019bdc81320800209012f28821608001b100b09c80a208002a50169b88036080e54500013c801c080011902b26c801432db44000a327bb8000c08000430800101107a01005a08001610800313069bc5001808035410022bc812e0295400124085e09300004880a21123a400600804219000744804a,
  0x80841300b52486f60811d110002f880340801a69054ea080080801bf70009b0809008001b71628908010080158f062f7080200800955026f30802a080281f0052048010080bc1d003e94806e0800aab001540803a0eca84000608002ab0117c08006080546b00c15c801e7dd04800aa0a5d8400de0829c45000098806a08001850d7d2480140e1e6c01360a9200006007d940005008003050e6660803a0803ec90004bc801e2d6210002608012790361b4801c0800053080006d375e05003672810006ae211494011402fdcc001406dfb400245d3f14007803651400c6080055700cd10800608337df0001e4801e021668002a2d14b4000a100001d245220800271f44c006007ec6400100800761006114803c08009ad06af748042080029542ae00804e07149c0032abcd00000680fa44015a53cdc00032b0a11c002a117f9800300800d03114e788046,
  0x80005302e088801808056ad029578800a0800c410283ec800c6bbe6c005a081a0ff001f68801e08004a91ad2f48072cf91380060080017b11d8e8804e080abc100a32c807a089732d000028803cd3ae00000c080dfb5001528801e0804a810069ac806a0800f7f1439288002083b52d0000dc801e080408703af48800c0844c35000080800c080595d0254f88090083718700068880840800067067fc0808e08016ed11d324802a021ab0036c080071f002b9880c20ab95c00060366c8014a2bc42401bc08005cb00de5c80300812ea700308c80060803b210053f0802802f820007e079e2400500479fc01daaa62900016080b45b0005dc80780800251006a2c80120801f0f0184b0803208010930062ec80520802c390054d8801e0406140036085639b000120801805a6f0008c68e53800040825379000ed0802a0801bd11af0c4800e0803cf70042a0802e0800407740274800e11138800521eb52c0008,
  0x80156b00a6a880c0084118006001ac9800ac0802c0f0063c0809635fd84001208003b9015bd080022987e4001e080565d00071080841cc4f800240837d630000a081980800bdd0020b080700800f4f0017708488080004708002ef037b4101fe04379c0058080721100078c800c080037100486c80b40808f3f000384802a2328c0003e084cd8900010c800a080c0130043508090023a90001a081da4d000134801008008e102961c803c08000ef0112ec80300803605001044805a091d10000c080384b0018d8801807fe780032080064ddde54c8004032544002008003ad0565f4800c080011b01b60480e8b9172c00240802f09010eb4802a08007370590b8801a65d7b400b8080042d00a8548050080067906cb848042a8ca700018092ab0d00004080d008017b3264c60800c281f280462076adc03a21d6700006e08001c161ec4c801e01df98004c080064d33a1d0800e01ba84001e,
  0x802149014cdc803e080001d0812688166ce73fc001e08065ad001b9080aa0cefec0042080332f005d8881f0902748006c0800ec3060a20817c0809d9700185885fea2df74002a080e6ab00064880087d2598000c178370001e3afb2c001017f6c400361642680068085563f000058800408002092cc61080060a4f15500000c8032080179b0ae4a08042047d5c00060802e57094070801243afd4002228f2780092081b8930002ec80889aa3f4001a080017f072740802a088cfad000044801602f34000ba08005a72d9b64802021516400c4080083f0036cc801e080586d0002b8802a080963500c60c82ca2c35e002e80802db30601b082a0080062f004bf0805008002e300c71080640818ad9000168800c080ddf5000150802a080154107163480a408019ab163ccc801608007ed03cca8800808003474048a8803c08004cf006380800c08001370669b880300800f250048b880040801d41171f008014,
  0x80139303bec8804a07af3c00160c78480036033a14006808020ed00267480ac5bb17401501a08740036080064d0102a880080832549000998803026aa48001c0800b5d023160802c080172701892881540347a00042080009d080022d05091d00980800fbb059ccc804e080922f002cf0800408001fd009708801208a4e810000b48018080026b07530c801a071c0001cc2dcdc80044080036d019ea0807e0823a6700103480961cf708010008006d901a83882c608083ed0009ec84bc0f8f8c00105ad0ec001804a64c0020080927500149c80280801159134fdc8030531a440014116a1c0028080010108003370110c5001e08025e10087c08002080059f00393480120801e49005fa880105ed298000608006fb0254c480120802cdb0007c880260801b6b00265c8070333d5c00300805c4d00099c8054061f1400b00803805030b24800c049ce40082035c580080039f0800b2,
  0x80486b000c54801e4cff38002402eb30000e8a432400040812707000f84801a1860b8003c0801e01002480802413c97800484bc1b800ded4bfcc048c08006c500bc3c841e2221c80014023db0002a08cce9f00004c80222bbcd8000c080011b080019102f9410014080221b007198800c020680000a08160730000fc8030205134000e0807f6d0002f080041486c8009c0807321000db080748148b80028593f580012718014001801be940012080002f0800301099c01007abe1ffc000a029a7803023a931c000a022aa000320800c5f0ad6bc805208107f90038288006062e44001eb1a170001208005c901c04480b0049844004c01a16c00e088f8040100080001308000b350139d0080a0b41c048408075eb00020480540800bc3006d8c803e0276280004083ed1f00018080680806341021350801e080014b00ee1c8046,
  0x1aa78001e083057d00018c8024080819d00381c801808002e70076ec801e321ee8000208001af08003010303a5006c8fff8c00040811abf00024c80120817c5d0000f0800e099eb4000654ae9800540802e1f0455c0806a08082fd000bf480b43c4d1c000212a40000101da660000608008e106fb64805a03d9e00024027b280048021828008c057bf00028078120000637d13c005a0848c0500006080200801115013f608022080041b0a443c801a080263f005f78805205ecd4004808ca54004202d870003c0800fa30192a880440f3eb00358305a0000242cef98005a08082810008ac80540800a9f0f4eb482d6080065b12b790824c08001850258a8801808008cb3cb148800609de0c000208ab8210000c8802a385c6400c008052730134bc807e07c088003c080207d04619080220a7c5ad00000c800e080512302f090800c0821c610010b88022,
  0x800e7d012bb881ac08004fd008d40805a05cd6400160833e1b00006080a208001670f98f4801e0812a63002520803c0b21280008081be15000428800c02b3c000360804e35017f6c81f8c75e740084080017b009adc80ea0807e550009288004565c80000c1448e800440800139011ce080300800af107e6808034c7ba6800661ebc7c0006080fcfb0021c0803c0800c3101c1888012080785300093c80980f1324007c080821f00039c8680153afc001e0ed040001e38d884001607591800020585dc0052080f2ff0007b0801808000e520f70080b40668e8002c0e75c000163c234c00361931b8003607c464003c08075a1006e9480de080152501dc2880549730e00014259508002808057e500aab88002a1c78c000a06bdf00036595e3c00620800779003a60800674c1dc00160a0de8002a9646a40006,
  0x800f47064cbc820a0804135002da88212058c7c0232048900009685bc3c000e0f91d80006bbbf7c001c08054350017c480144c2d0c0010034b9c000e0535f0006c6b9068001836dc78008208016131c395c802602a688007e0800db7003a04801608011690c2d30800c3fa668000202b27c0022080011508005d10152d10038080143b0ef3c0803008059b30153a080ee01e7bc005c08008bf2c83248060d23d0c0186080005329a20080d6c7b1ec05a2066410009608c9c1900004c800a08054410071d080447c4ac8002410d900004c8e73880012080014b080026906de6d001a382f9000280e2d4000b608003a104fb1480160800bc30091388032080403f000fc48016080136d32e81880060800949002d3c801e08001a5010d1080360439ec00440801e0700bb64802e080015d02ca0081fa08004c7ba0884815a08000e9080035f00f8e900e00800b57011e7881c0,
  0x802b970005d08012080017f0173c4809c0801835001b84806616bf4801f836c0a8008c082c26f00016081540801a0302de2880680862f330000f8809a2a86c40012080116f001ef0800805e48000c0599c000018028bb0005401b5980178080079f00982880d8057a08000811964800ea69a624002a0800ed100f8f0816c080011b3aea98804a081a8c300056c800c0800115080068301513d002e10eff0000c031ba80026080184301ad4c803002a58c006a080353b02bd8886080346a8003408001a3208e6080aa17398c000c0325fc001e0aca9ef000008803408004812299b0800660525c000c025cd40008080028707ddd4813608007eb05253082240804dfb001ca88054d6cac0000625069c00340843c6300021c8012248b38004a080006d101f3c805808006cd4ee27480120ea6c001100a74e0003c271028003608014b100331c8010,
  0x4303800560809985002024804c035c64005403dd9400ea0800773054f4880f2080002f08004550a71d502b053fb8c00cc086ac1900014481320fe7a8033675b55c00b4080eaeb00012c801208004550109e080020801727027ed4801e0416e000280826867000a5080081c6cc0001e0801d3f0014e4802a339eb0001e02803c00180c8bac00b4059794003c080013301379c8012083d453000040802808c31af000030801209dddc008c0801ad7004a74802208002a100cab0820c08020ff0ef2e8809ab5751401b80a71a400ba460fc00088bc409000e4082c7710001f88014086a4ed0000408006025064001e080a5770002d8800608069d3012614802808000c108001010182ad010434519400c6080745d00042881365f4264001a022778007208064c900cee48052080006d047b208030080011b080015b08c401008408001af009bb8800e08001d32e3f1c801e02e5200088,
  0x4f3f0000a08699f70000fc802c0851b4b00022480360805c75001378800a0800e3b00852c802608009e34d0f08801201a5fc006a5ba28001040fc4e800060814a4700247c801608184000380813bb3003d1080064f9e7c005a2a1e50004203244c0094080007f08006230226ed001aa6e61000100802c8700069080aa0801cb70032148232080163302029880080464d800120810d530006c4821c0894d230000a4821c028e7c0298084a77f00009c807822ae2c005a03e220000208011630023a480220601c8000c08008710d9f80803c080385f03892880903c6ca8007805eba80014080146b000e90805e2f8a3400421c45b0009c072c18002c080059f05e400808a0802d7100110c81840813a690001a4801408000890425548018081208300018480040711fc00200fd6c400301b8894000c0bd0c4001c0e84ac0006080166d013ea88018,
  0x800dd34a0978800a01b2f4004449eecc000475a77c00382426ec00480800e6b0b65ac81ce08001b108008a50086a9028802d9e801d40aa230005201f9a4002601c660003417ee4800060802cb7002e14803610d580003806a930002e08022bd018c0c803608001fd00c6a8804a4dd40c001e22ca38024603f2d4007808fc1fd00003480cc080811d00c304800a0800151080019901c95100240807ea70049f880600809c65001c9880480800061175ff8803870b12800167e8b8c00901cfb540012d71048006c08049d30366008078117c900014080d721002a08805e1c8ad400320804f4901ccb8807c690d500042080856f0002f4803608009772afde08234139d58000c23c6a0007403432800ae080057703b44c805407d8c4002e080130d017e9880ae0801763087f54820a08003b90b902882881a95f800421a27f40032,
  0x8003b9004e00807240c1dc002008001b71359ac800a10d448002008002f901faa8801e0424e400d2029998010208002090288d480409fe40c025293978000064c8c2400381f8e0c002a035cb003944b60d802b808004fd009d68c00808012730579f8808208049df000e04802604e458005208161b3001c44805c0c3a1fd000004801208000c70e3708801c16710000121a80a4006e0801cf3063a00801e08006df17443c802e0820c8f0008b8806e02771c0010080010f0800617018d45007a09827800481f5e98003c0800f9513f39080360567dc005485c214001c3290c400440280240028088072500005481260800083dd5200802008014710031408088080002b321090802676f97c007802c794000604d368000a084227d0000e48044080075700356c806007e5bc002a0805579000488808a08001bb2500dc803c425fec0072,
  0x267f54005a081d23f001c80809c46e4080026081da190002cc825e0b4440037e8af9ac000c341254001c080028108004fd00a2b5001e168df800300800209271c08800224a28c00940800b1b00d5fc8032080118d006a188126028f7c0058021c9c004e5f6a900062080119b3bb3cc80e803d464008a10d7d8000c5e38f0000e0802d4d000d24803a05e7a0005a08009ad4689fc80144825fc000a5476500066080dac9001344801e08007b5092da8805a5c019c005004555c0184027bf40656085f2810000e0800608001010538f4809623bc48001208d544000a169cb0002430f5580050080766900f568800a0806f8500072c802c032a0400347a3ba4006e08004e11eaac8803c080056512d360802808000df068970800c0848c6d000228802a3f6e1c0014116d7400460865b430000908042080051701881c8036,
  0xa674400964fcc280028c619f801762e55140252080035f0ef16880588a964800360800de5006564808002c06c0034080291102183480060cda2800180800eb12ad698801a08000fb00e4348016084be4d0001c8801a0806fcb00025c804838defc0022264840002c0806ccb0096b88046080c37f0002f4801808042cb00042c80120800293029a18800e0800dd57f20dc808a0800fe94cdae880300806ebf00020880b80800e3b04d86881f80b662801c858ada80050aeff28001c149a90002a0865a9d000174809208003291424688054dcf3300040085f699000210803c08002ab02d678805a3337bc0050080487900e8c480340801c3d002cc4800c08baf40050095980b00002c80fc0806601003c2c82260829c2d000120801e048e6400c2080383300b7e0803c09d67800185fb598004202a96400343f40bc00180801c8b002a9c803608042c5002d90801e,
  0x8017b9001254804208018c700793880ae0afbfc002a96b508000e08017d50013fc80360800985079c0080120706ac001e303fe00016080150b024d4480da080325d00064081c6021f3c01ca08006a1008860804c080019907e768800608000951ef9b480146884e4003c08025cf005e6480dc0812ff500147c803c08001b1080026900fef5007202e578001e080842500107480920fca2800060802303000e74841e080241703906080ae0800dff76242c8014022e14001608000a708002770cee51002a080037729e134804e08000ad08001a503a20100141553380082081c5df0000b4802c08d584000a03af08002c08002a504d9f0803c08010e7315c08806a08012af00ab9c802c08711c100004c8082cd9248006e0803c530006bc80280803a1f000bdc801a08023bf07c20880360801a69195844813608001010102908320080ca090001d08018085b675000040802a0a207c000602c7e0000a086d6c00020803b710014a8802a,
  0x800cf72821d4801e0832071000168800e080100f19c0f4802e080e801000f0080aa0803f0b02551c80c6080123100746080f0199340007e080064700a814806c0801aab01c4a480581eec7c001801f10400060800445705a80800c0800df3116298806c0af5f0000c0c0d98002a08234170005048012024c00006272d42c00d0809a9c02a80807d450006ec807e0856c590000b0810822fcc000b808002233e8290802401f218003c670f5000aa080095f3f3a9c803408003d1044d5482a8080009d069334802281f3c000c602c5a4000c0fcf0c00420801d35062fe8803eab11cc001c08009f74891bc803008004070044dc804a084190007e3c4e64000607cb58001c0504900006080032b080048101014d00140802c93061bdc802a03aef800401574b8001e08046df0029ac810a2b32e801b608646750000f481b408002778200ec807e08320b30007f88066,
  0x6121b0003640c014004e080015b36fdf88020080b0cf004298802e08033a100351c80200878b1700006480340800257012894805a09a950008c08165801cc080177700354084520800b3f002e8483944f353c001a08005270143c0800408005c901252880545f445000142358f8005a08024a102d814801015f9fc00080800d2b004f34802a0820a4f000130807634686c0008080006d04935480040da3dc004208085ff000258800c01a07000246fb9e8001e080565f0036fc8020b202dc0022ca606800240800053080006b0d32c1002008003c7014900809617105c0048080a55b00167c82c402377c00280801d710e936480c6080013d08002f502c2e100360316ec0344080046300350c800c08022250f53a4804608002d75f599881d69b11ac00a208bebf5000038802208019b101251c808c0801faf0db16c800c0ecc5c00640872f8f00003c804e08020c302bf8080600800b030072c08006,
  0x74950004008016e1008d308036433af4001e080085177e2a880140800df300d100c2bc64fae8005609ca99300001c8456080095f002b1080220802b6d0024b48086080031d066220803a08009ef5cc1b480260804625003760802e080340f018ad4803c08000ef042ef4800650a3c0003c9b11f8002608000c508001eb0505e500168ac870009e080264b00499c802208002592d12f0800608001670273cc809c0804633000f6c80920817d2900188880120800a8b004064807294a56000300f23000048029ff00006ab1ffc002e0800f0d0025c881ac08007d3003a90800a031e3c007e082d20b000060800c08002dd060d38805c0801e4d003df0806a0a520f700000c8042080052719b7c884141c69b001c48626a800360eeedc00ae468800003408258a3000348809e01ace4001e0899f310000208004058488004e080a04f00030c8068144b54002408000e3044ad48018080047f00febc8022,
  0x8004d518a2848024080b91b0025bc800208065ad000b48802a15ec1400280800557024474803c02facc0054085cc0500009c8338b364dc002e9ddb98016a0800ed10018c480160802cef000ee8801239c90c000e030248002e0800b9b0030fc801822fb54003808017e90c5c2480be08006f13d527080300837b070001b0800c0807b01002418800e0800097111dac80540801f1b00533c8088080708d012d44800e0452f8003c0800a9700ebd08084080008b01c77880d60dd94c00301000049af236c81ce080006503ef40801801d85000682a8d40004e08092470002e4801201e0800610080001709ff60804408002e70093b8803602c2b400702ff78400622d8938001039ffd8001408002f51b898080360807091000634800a08010bb045c008002024d6c002e24e820000e08001df0473bc808a0c9a30016e08001a304dffc8010080122b004fd4803c0f423c0056,
  0x800bb7018634800c080085d03eecc8090bb98a40022242cd00078086b84500006080140832621000418803c08007790e9300812604cbf4000c038b240010044cdc000e08002b3005860801203ab44009601a390003ca82c48007066e26801be080092f1519048028080014b016ddc803e08002cf006bf0806c0811bc3000848855e08856af0000a48094083ad8d000504801a0b82800046065cc4000644ee78000e080008903632c800a081fdd5000408800687e58c001801e54c002a0800c890016f8809658058400201c3a14000c0c3a84001c08005bf00ef94801208000ad354648809801b7780010b940a8001e1bb04c002a0814c750028c88086082712100023c80820800419007d88804a080425b00892480400801de103f984801415fd1c0042049298007278833c00d224335000c4080005308002390b431902de292dec0034,
  0x8004e1007050801208029a10012e4805a03127800a8358f6803fe29bd0c01b01b77d4009004844c0022c0c258006c0800233012ed0806203a1a4000c0800fef0107fc801c08c0940084080263f0075e480181616040012080138107a400801e08006cd0307bc801a080335f003190801e08c84c0004080524b006084801a0813b6b00050880520a49ac0030058d640024080a6c100a914801e03d47000a4021d480168104f08006a08000b5052fec80e60ad1a4700000880a80283d803dc08044d701ec30808c36e36800280817cb30020588012080001f12045c801a0802849010b50801008003ad016cb0800e069f9400040a52f4003608004d5b2f1a0802408deb8008c08000b3080042703da01009c08003cb08005650072690172080492b0015248348080033d04db8c8024abe67c001e08002410c7470800c081cd6f000498800c23f160003808048cd0007d08012,
  0x13a378005e08000e9021dbc822e25b93003fe081735f0000d48058080e0f9005d0c80260805deb000cb8802e0f5f1c00122945b800200801583126758800a45849c001a2adff00052080abb9000d2c802a080b3930002e880900801297000fd880200807bb3006748805a085b63d000064801808079c90002d4804042f12c003608006a3002bc8801a080438b01fc1c801e08000e3023068805a0dab84005408d2a13000034804e0800ec306d2e080ee0803b4504adcc810a03b8900042081e44f00008c83de08001d30120708432080191500121c80220804087001d58800cb21790002c283a68001c1eace000380801fff000a90806001a110000408005d10a540880140283000024080b1bf0002d88010080de3d0063d8801e080008b075c9c80080d925c002e08016150db9308036084ec470000548002287f8000940801aa70e5068803202488c00464f3758007204d82c002a,
  0x800577028c4482ee034530001808000fb080040f0518a100120e109c0042080157f0394c8802008003a9154258804e15d69400280989dc0074032fd4007208000ef524f80800c0453f8000c08033d3001bb080240801b6b1e7c28800a0806ebf0098c4800e080b31d000ad88042080399502da5480a008002ef9a935c82d20800e7d1a8e7080940815f6b0000d8801a0a16a400720804a6b03899080160b043c0012048ea0000e08004630788cc806c080066559432c800408134d700069c807201ad00018c080059904717882e80808215003708803ec48bb4011808012d113ef84809608033ad049d408036082515f00006c801a0800a3902d4608072080016108001b70149d5001e504b80005a080015d03746c80fa08080db0006a8803896075800340800241067b008020090969900004080060800b65001414801608a294300001880d408005d56d6ae0802408002dd6dd738818408517c900009080c817d800001008002ef0208e0802c,
  0x802e37000d14802608025cf00a730801c18b1d8003c08000651e43e0800e08005cf00b97480520880200134080018ddd0618802e08d48e50000248002080044f0097b88018080064d22fdc88012156e84002e0b12b800420839df30004bc803c2b5fe4003808021c7017b9c801629c0d000440f3cc80034080014b08003b3026be103e0059aa0045c093a17900002880040801e0700dc20800e0bb7fc008208006b90800925002a01000e2bf34c00640824cf10000cc8008243934003008064f7005b34805e087f300006080757700f264803ea66378007804f4480040080143b1769b88012080013307224c8032092c7610000108006080bd350002ec810608000c701fab88012082e871000204801a0804973007700800670f68400520801445004d108078083f695000060800c08f7f07000018815213a2dc005808000535b485c802a080191503e9a0802092dee001ae080033775bb2c81e84029d40184,
  0x80b50d00a3b0801808005c90039c0801e0de90c000c0808d410001a48002088ca800520802da90066b4803c0801b5900b13c802608000f13ab50080060e312c00d6080015b04e0788014097ba00058bc61f0001420000052f697880282941680030163338010801a9e8014c080ace100067080228a44dc0524081673f0004ac80720802c87000e80804c0817bcf0003d880420800fad01b6fc800817714c0010082ea5100048c800e022ec8006408001c90800301042c31000e04105c006c1256ec0220d5a71c001a08006a16c38d88078080489b0006b8805408012fd0033708010081231f0000f0800c40e4380048080c27d0002b8802662a964009402196c007a08001010a15608070080ae6100174080260804fcf006344802a08003b9ad69e0803c7e3e68013008005b30ab8e880561e7aa400b26a0b1800e608271c90005a48580093594004403026c0004,
  0x800aa9009be081320800fb5001d9c80e408006a1002c2c803405931c000c08000c5025cbc808c08004cd0067cc800a08052e5013ae8800808795d70000288084080030003c08d4e1500003880641a2a10003c01fb7800260800737002c2480780801a6b002f6c800408107ab00231c8030080f04700023480440801115000f6481ae0800f1703ec1081860813483000294808c0ce6bc007608004e100b2e080240485e802ac082e07500024081ec08000a74701a88012080103917739c8024045234000e148b2000c408005570149588018046f38003e080061101084c800456b854002c080896300020c801e3fef9000185106200048080122b00dbd08018084d0450000e080065a79b4005e19b648008608019a900302c802a08027a7001718818c061120055e08fcfeb000044821602e4180028080c1730002b8800e089e84002803171c001404786c00280b745c002a,
  0x5b26a4044208002651c3de880380406180046027d8c000e0800061080020b04b401004c08001f30112088006080051705d3b4802c080578901cccc80340800065080010f161305004e5cd600001e889644000e1360b800600554f800608b29b8003a080010d4c305c80a81d81ac02ba080bce10002908090099ac1100001081423685a4007845b9040056082d1ff00019080360823c570007c480301f9d44015641bfa803f60812f77003bb480068ca4400004814608000c772c200072591f84000e0800e7501b82080040800b7b001db880060801ec702a9e48018998c4c0066083e077000090804e82527c00309dc434003e16cd38002409e6871000010801602c1b4000e1659f800287ebbf8004208006a3016d6482945d1ca402240800185080022d01da8d014a5b65b00004080017b02ee18805a0805e2d002c0480bc33f0f400ae,
  0x801df9061868800c083816b00008080902819200052080143b092b4482c6080f911000230803a01b99c001809ba61300000c804408005e76de994816c080332b00e58c80a804500c006c1e1dc4002a08016ed0055b0801a0800257080038b007afd001e083f41b000040800c01e118005e08146b900059480180959ef900000c80b008001f7023114803a024b280008080075552a4688070024a08033608008152b06bc82c6103b800090090760003c08548f90002d8808e085c9cf00003c802c08003a1dc5b848042080470f000f508214080064738233880743971e0000c40ac68001c0a641000ea89b64400120805671000ca880021bb30c0060083bccf0001c4801608a3ec70000788020080040f00830880764fbc6c002626f5f0001e1ecf7c009a080e183000e40804209c744004201fe1800ced7fa64001604c35000380800821043280805201cc8c0020,
  0x806a37000954806808038c9000634806a026f28018c080ac090097b08006d08c84000c0800239080061100dadd003e080040f006b5083700800373005a3081d6082e46b000124800408035a105891480420d9158008c080127d001a20800608314290008d4807010debc02902f24cc00e8022d1c000e9601480006afccc40028080008b1410cc801408046330044fc806608011f5001448802e15915c002a033e2800c06874f800500210280184080013963948080264d3224002287b7f000560221a400700800029264fe4822a080013d013b7082880800eef42d900810608dc540030081244f00018c802a08002b3981540804ec747e4007e08a0b670000a8800e08029030a99b48042bc1748000a094233d00000c8084141fcc0054284cc400920800b2d052c6081b0033d400166a84314005c71cfd4000606d61000340801091011aa88098,
  0x5331400d8081264100037c813c08fdb400f603e0580036084101500009c802c02edd4003604f3880012080483d000604800a0800b6f02724080b60800bc3034c3c8076080294701f8d88162905cc40012080033d7aa7808012080032913e2dc80b64cfa50002808007d30034e08014454388000a080154900c72c832002ff84002412137c004008109e70001bc80060803e2904e5d080326722b4001e080015b02fe3080cc3b44480042085632d00007482520806d7f0002f081c8081ca000065c9c8c003a0800c610046208006707ea4001e0800bfb20914880609cfcd80026080107b00c2b48042083308000a0812ddf000e7c805a080373f004140801808000ef085cb0802a0ebe6c00ce0fb86000a203fa040168d440140042a1f52800ac080035b06cb108018080015b0153008068080001d26653080040800c3100226880420812eed00042c803c,
  0x8058c7015dac801c080058f07e05480bc080d17100019480ba082c419000598804e6567a4000c08086b30023a480d00800fbb00429c800c09df61700000c801a08000e90784d8800a3578ac00362615b800420802f270104dc800206efe0003c13f9a800700800ab5007de880921afc0c0058214b3c004a68cde0032808005fb0039308036d593cc01fa3a241002aa0801cc9000e94803c080728f000e7c800c08003cb010e0c80546ce5d4002c082f9ad00007480a2080175d0774c8801808000e503d448800c080028308006d9009c410028080035f18b550801214d2ac000c91f104004e0818d8b000c1880061de20c006e0802b4b001330804e08271f30003f4810e084bd730002d8803c080001f080002fbd6801004c0816f690001c8817c17b550000c0804db3002828801e22309401420295f80092186a4c005a08013ed09df408054080586d0034d8804e5486fc01a2058c9800fe,
  0x837f4f0001f0801e0da4ec00dc0800061135e4c830208007bb472328827c09c94000423f930400100801d09001d4c8018080013db2955480540803cb5008634800e0800dc7009bf8802e0305040024082659900018c8024080085101c14c800cd11234006208091bd00352080960802273000dac802a0806be10121a0804c615ee800361baa040098080030500e974808a080045d00aec8805808000a30d19e8802a08002dd00defc80980393c40040c6533400f608de54500004880687c5e080082125094001844a24c004808005e7679d34802c4818ec001e08036590032b0800a0f9c6c003e2ec840000a080015d04a22c808001ee8c006a0843e6b000048803cac60e000e4080019995f5c880aa038e9c0046042ca801e00feb0801c867a9b803b635c894002e080bff30004e080300804e950015c08002ba965c00820805125022ab88026,
  0x80402b000df4803c09925c01da066728001c08004690503708018080003d080023926cd010006990804003608001b10b806881160295c4006a0801c550029888014080f2b1001820802808031f706771080180ea5a000020832bc30004ac80101d34540062080cf4d00018880460814f4d00078c803808044fb03e56480060802bf9008390801608140590008dc803002fb5c00d20800aa90029408504080038f0274c8802c0574a00042093cb3100001c80365c18f0006a09492c00240800649435c9c8068876aac005e0800679002358818c08022db00da10815c0c4788003812ed68001827d9d8000616724c005a082eb8000608a147f00007c80be02aab000300be2f00026087514000c61b224003c0fad240012080025101b490800408011394730e8801408143270027808024056b58003a08015410b711480140801237008d94800c901d84002a,
  0x502314005408035d500054c808a025398002a0800d8b00e37c803608093a70001c880420df62c000893c61c0078080006d584dbc80b246a8200020080003d03eba08030824600001c13d628006816b0b800580414d80134025e20055008ade8b0000c0800c080230b0019c88002701e2400520808ba9003a80801a83a98c003608001612160e080a0083898f000060801e16f4dc005a686850004e0800853004224805056a27401ea084a41700036080080800679311410800a080077900605480b403be5c0032096050004e080756b004fe4802a67c3c00076669dbc0132041a3000180805c87005f40801808ee3000082918000022080446f0132fc80181f929c00fe08004c100b750802a05cb0400b20800ae7005e9880c0ab28f803da0807dfb0006a4800c177d3c007608016d326d72080a4062a680162,
  0x800133010248805a08077030019148008023be40016937c68001402d8c000340814d31000798808a080015d0957cc801e0208c800264db774005e08024df0bdc00801208010690399548032041668002a08038470308b4804c0fb4e4002a08000a308006a10173b9001e0d59e4001403a73c000408184c700024c809607716000180ca9b0006608008ef488b2c804e061ae802fc080102100ee30805813f56001260808ad70008c4801e04432800149ae7d0001208016f9000d04801c037adc000c0474cc0062082195f0003e880120800fa101ca44807c01f8fc004808003b900435c803804b9ec011208e36f5000018802c080050906a8e081a4181f4803f40818a4f0000f0822a085963500004c804ec8284000de08016af2385bc8024984d4c004601eff0001228000074a32d4804809ebec001e080db230012c080087503b00016,
  0x39532c003a08000e50800269014989000c154590003e082cf8700009480040bb14c007231c6980030080051501e61880620f4b3400c406b694001a03ff980028356f8800023bdbec00c6080074f7b8c9880540811e990016a08238ae7cb000060805afd01aa6c801a036350016e7e9c94002a372c8001d810000711a4bd081ca0fd4fc0010081a2f3000414807809db6c008608136790000e0804601a844002601c1d80022080079f0104048038038e3c0028080012505742c801e0801bbf007a588048080366b005ec880600800acf001698800c5335e000c822141001420892eab00006c80de0800a134392f081be0801a03002b34808a080004708002230d654100700802d1d0010e0800208f03d100001c800a0a3d58003e08349a300004c80781f9a840006048fd002dc108ae8015a1d681401dc080006155a68c801e0801307024250804c,
  0xf542400140800be1470a2c808208000ad017d9081b864e560003004c880000c4d2cb8001601a424001e080a229000900801a03f70c006a0228d8001812e298002a080006b0bfa54801e6e5938000e080496900185c801003e274015e0802c570242c086c00246400004dd81e8000c081b7db00042080920bf644001c08022ed001b0c802a056e500002080708d0075d4801c0804b3b0010a4802603b8d8002e73d40c0006080003d08e80080125cb3ec000c03dd4c0002080017f0493c0813c0401e8003e0803e5700f974801608002d715e2e0806c2fccb800660d51bc0006080159703c3f0800277e37c00400814e7b000c848008080ae9b001dfc8046303b100078651d200098080041b4933f080120838eb700022c813c08043af041db481220802afb02255085b6068d6c000808011c3001a0c80600801c8b022a84806c,
  0x80044505221881d4080c8a100210080020800c250050a4800663df30005a08001e70dc3ac800a0616980030377d18010a1c33940096080327b00942881441f660000400a7880005a3590dc003217e0e800ee7ce4bc01ee2879b001c80802a970006e08018080028301dc308024028898003a6fcd44002a08003b3018ba080da0800aed14d43482ee09ea105000010808e080eed500038480780809dc30001a48018080535d00165c80380804f8702b87c8076084987d000138801a08014e70056bc8010264e7c006c01f08c00e608090c100694080160238d40012067770001808020fb042e408008080338301bfd080b21ad84c002c0f36ac004603277800509e412802fe08303f50002ac807a3cc0f8005a87c8b4010c1ea9bc01324bd2d800aa080041900393480b41a300c005a06c6f8002208011831aa6fc80fc,
  0x15e56801a408c1f002eac5630c00160f9330001208053e90019ec801a0a72c1d0000088108102268005408030bf000980805a940a24001e0f73d000160802089007644803808381a7000064802a221420003c0804369000868801c08022850db1508036080026567d5bc804408000e50800281027b2d00100844d890000fc800c0240cc0032080398b000820801c080202901ebe880980249c800360b08dc001e08009eb008230805e0b525401b8086b35300002c80f40804f7b00042c801e2235000206080035b09e4948034995064003802bc6c00040801a0505afe4808a0807925000f0081520803bb7007c9482c8080004f08000bf0bca850048080007f08001c90768e500261d3990005e080240b0011ac8074080707901000480188a34ac005e08005150035a0802001c1600004080727f000768804201fc5c0020ce8fac001e08008bf8492a880c60279d4027a0808a1900de488078,
  0x8007dbb51b2080b40800e350218b8801807ca58001a08677ad0001f4804e2a2dc8013008045050094688042363cfc0056080383300df58808a5d3bd400120912bf1000050803c9ff53800160835c8300039c80127f4ce8001e08413db00021c8020080cb71004a8c8006080149f05db2080100802a2f07b9c080ce2b72e400a8080d12d000214813608001cf09352880481c75c8008a080094fc1faf480d408f2621000014805408001a300aaa480a6038bf8043a084bef900029c804650ecf8005008002cf008bb88178083fba70000a880ea080013d3a93ec817408006a100237c800805317c005876bdbc000808011a50563e4804c039eac00560819dab0001b8802a080ed79001bd4800645ff6800ac43f530001408185b100219880d07abd8800c253e30c006669b0a800040700500014248c480060080c697001df880d608001853c338480360801d7b001cb0830c,
  0x7270c800120818587000114800c08000591224fc81860d6170004208005cf00c95480080889027000074800c080023b0256fc80189a20ec002208007094998308078417360000c080e68f000708803e37334c007e0805f3302119080840800a81004d0880040800427117900817009b1a000940803c89000ac8811c080183b053cc0847808030fb001a708108080a3db0062408048a82a9000b003b830008201bf6c0062ce34c800166a089c00020806f9b0135988042076a140048046b04003408002ef1013ac806e11fd80001e1d56ac000a0d91d000260927a11000014817e0800841017238813808001d30101e8803c071d00002c46b268004c08006850119d0804a0a12c400721e0518004e087f6400660807a93010a5081500807e4300119083c43217c80044c25d8000a20800e870018dc801c0806e81012f0c808c0800ce536d9cc8046,
  0x14f988000ecd6d4400463a56300026075c7c001201ca2001d4080337f0008a88108081cb430002d880e20801f9700ccb480320828463000080808e594ffc0072080013d0b1d80803c0b8c380008081610b0021588016077ea4006008403ab0000b48488309a940004024dd400240607d4000208009890043b880100801073032838802408008710552c0807805991000300525f0008a080052900dfd4802c062aec007e08009050892d881c26bbb7400fc3cb56c000c08006fb092134800493ba24004a1b8e1800700805da3026238802408036e3007cb0802608011390fc23c80c003d3c4003c05c8dc00400b031c00361d40000282082640b0001a4800e02672004360800c9d07e4448056080011b03db9880823fbe74002008004e1013ccc801c080c301003d148018ba17ac000c5f163c008c38e1e400fa,
  0xcbd9c00a4080048b005aac80f49100d40038082b7750007f483b80801a1703404481ca080dea10004e881b40800ae5020340801e0977a2700000c800e10bde8003408000b355a280801808005150d99b080c8080017b083e40801c0804be502bcf8812208038e3000854801208002e35fabe08028080085d015bd080aa08013910064dc800c8e2644001c0829b550001a4800c3d02cc005c7f6b6400a808783c000c08010c1001ae4800a106aa000300808af100108080446e8c280016024e1c013808000ad10e054853a0801d99148b18818c081b4d30003f0802c08015bb0125188012aafa64004e080832900ad7880340803ebd000c30804a080a70f00a9dc80dc023724009008009e329c5448036b2366800560228040066228d00005e578a9c0026521488006c2372600012081d0590005d4800608240d90004f0801cc5bcf8006e0800139026e04803a0808a5b0004388078,
  0x6dbe8051408001fdc5b3b08032080052f0030ec802e080015d02973080146aa48800181f5e0800162a1f5c0014080cb3500049c801e080003d442898800a33048c00483f81840014128eac006a035a18005c9074500046081a7d1000654803c080037700bf7c8066080dcb50046e0800c06c19800120804ed700093c803808001b708003df0215cd00520808e63000690800c08002cf043188800635a9b4001808000351a8fbc80440800061534b0c806608a3d3f000088808a080055d00373c80ee0800da30d8af880ec08015410030e081121877c4037213a44802c60903f21000014803a08209a500028880180684d8001408001cf080025900d281002808bf5750000308006229d34004808003010800347005eed00023b98f0001c080dbad004b78806802805800cc080094f006970807c08038210020b880080800269065978802a4f312c002401b1e400540739dc002a080184d000a108082,
  0x13ea9c00100565a4000e0876c8004e08005b301111c80060876d00028080048b2b05608038083590f00035080180801ac9048140805a5fc764002a08004cf0c6638801c04a40000200809acf0067c080908e88600088024db0005039f35000a20a76b4004c8ea9dc00c808036f7001564802a0b74d000660809575001d6c806004d87c0366027f6802c202ebfc001a080f96d00032080220803a5b058fa480c80800acf0076e4801c0c861c00c6bf2db8002a08028ed014bd4801a080021d012d00801e080862f003644802e08059e9000678803008005cb2392388008084224b0002088022080007f080009d086185005a08003b3005100808608005e703f31c802809c96c0018025104003e0806b9f0031b880220800a31006984807a080001d08000890d28c100700800805a784a0803e32f98c001224b9c0005a28ebfc01900800e5900141c80b04f9b64023a,
  0x124d64021e080063d00b528801c08005990dc500802a080d45f0002dc80020507980040082e53d00019880b003cf0802e008009a3017fe881520800089080015d30f49d006a08023e3003f308008080e16d001580802825dbb0004201ea5c0006080010d08002dd015121006247bb94000c06ff4c000a080374f008d30805608018b90bf19481d40802ac5000ca481060838b0f0000f0800e080cff10013fc804608198590011288018080137b003e8880380800841004648802e863904001e0805003010ef0800208002c5010ec4804e0801a7d108d3080480800517010fc0808e080158f0d23e481760801a69049bb880483022a8002a082db57000374800c08260870009bc803a083e21b0000d8804208355e70000cc8036080006b08002931bbc89000808c33a30000288076a685dc05347b59940120092f95500000c800c25182c000c0b26d4001208073e70005a080960a2954005409279db00002480562fa26000de0802f7d00b4448048,
  0x80991700915080f00805c2f0002d080c608117a90014ac82340200ac002408054b3000aa4800c04617c001408201bf000cbc806c024e74006008029d7012a54803a081d7550001c8802a154ac4002c0847a530000c480100a5411f00000c8072080cb1700286880060eb4f400140870e83000044801808082d5001dfc800c08054df0006f4804003fd8c0024080050b0c27cc808a08394d90004e08002aa8d54003a08005db003288803e04478c002a064298015a082fa3b0000e481c4080086904685c83780800665267c5c810008000c508751c807408019b501bea4806608004fd09ed8880d27ca294004c084b7c00483c8fac00622525c800ca3ddc7c000e3983c800b80804801005bf880480a309800840800ac1001530805a055e3c003002457c00865b4390003c417a78001c08130190004e080a26a60d400800806ff50144048070088a9c70000cc8024,
  0x2023c800ea080007108000e5041d9d00128877000018080129702cdf0802c6d52c800160ef0c400200632b4003a020238009808003d7035d38801e08f4c40052290b380036a91904002a0802d1f001f68805c088ae590000d0800a069fcc003208017f3003008801c3917a0003e08f8305000044801c0802ff500b16c802033c2fc001c01cee4001408036ad004b14809a020bc8027e3c5e34021c08184df0000c4801c08001a508001c101f7ad001408044db000514801c080071382227c801802bd64005019d97400a208003b302b888801c22f5c001320804c7f0008f480140803fd301d8dc8088081caf9000f0c803214b8400058087634b000030800803980000280806faf004a108002086ee0700002c808208000c7083c28804408000292e6ee0800408069a30069d8802c069bc0000408001d301fea8802a0803217045c0c80a40282d40252085b9a90002188274,
  0x1bc0c00600803f910180e480380803cd1018bd4800a080118d0010b0800608001751c5a5c807a0801f7b00169080a808044fb030d408022080026900c6b4800608725d70000f0806c0802f7d002e38801808031d500dab880480bf7d8000e08027b901f9fc80c008001195a805c801c08004491294d480660806f0d006a68805a0497dc003c08009eb00747c81b816c5ec010e08003590bc98082701662200108297fb002f806b460003c08002f50188e8807e084a74001e0800f6b39b130803c081216d000678804e05e20c0024081154300351c801a2540200018360b3000160800469024d74800c0923b0b00002480309b9a9c003e02e2d0002e44f85c009608030a300c9a8804a01d924008a78b36003de03e4f4002a18b950000ab9ce5c0078ca3584006cc38fac00020a73b0006608020b1003ed480280870e530000e4844c01e0940022,
  0x43bc6000021e0ae40024209e3c003a083307d00036080663d926c0012080230b05fd9080920eb0ac00180801b9d0017ec80100808bd90006e4806204ec3800460753e400500802fc3000d9c827c21c7dc00de080421f000e38842c0800ac1034c40800a08006df035cac80060ebfe0001a080625f001bbc801c0801ebb002754812e01c31800280801b73002f5881260803e65000f9c801e08002ef07c800806e4c08f400761dc4a80042089f45100006c801a2c1b8000184a6ed000403a9890000608092830001bc8050080006b08001013cd3350096080cec900194880b80a66680002db3514002e04b8e8003e1559fc003adc372801f403acf001900800a810316508284c31bc8001e18e06c000a0275b80026178e5c002808006550038dc810a0c9f58025204498c006a0800e7500d530802c0865cef0001788082,
  0x80020905b55080902a12d00042139bdc01120297a80042080040900bab4801a0800ffb3ce8d0803a08001e76c48fc80140803dc100b17c802a08311cf0000a08052081e26b00018c8044080586d01ce44803410e6b40066080d17d0003008012081afe90002c4806e097a0000b408026830d7d88814202f6dc00243f995400cc3e38a40360b8f4c401e20800b9b006130803008181970000b0807c1caa1800f2117a3400b80498240024822b0400120bf808003c64ffe00080080009708001b102486100a244eeac010008009070046a4802c03cb9c002a080468b0008308004067248002a08000c5126114800e08001a508003f100a74900c602cb9c00d2101a8800ac0802d65094a10818608a0ae900005480ec1947a400ae0803275005110828608003b900dc14818604a5380030239fb8003c081a0a5001500803e0d1efc000a08059d10307508048,
  0x62a7a4004e080015b03dc20806e0800f950017fc801e0801319246418800a2a3d5c000cda5cbc004e0803aa5000b4080900341a000260bc7f401d2080041908005c9006ff1003e08012b505100483600801223011cfc81aaaf88e0002808032f90004b0804a1243fc0006737ad0004e093579d000034804c080c91f00015c802406cd2c003c9377040012080078d6f50588212096d4c0078656c14008205da800018a887f0001208933d300003c801e08000e9048f30802c08000d307f29880040800f071d58908006081b96500045c804a080008b08001cd18043100a6024b4c00ae0808ac10031c8802c08001b7051290801c3c46c801f2080004708001070450cd0366080064d00c018804a7c43ec00340b8dc4000e08f051d000010801e0800463097abc801805292400280800a2117957480140800a99006eec801c08027d10022ec809810e31401320804eaf00134080b8118c500200,
  0x3e31c000603a9500006081da6d001614804208010510fce40802a16a4b400500eed8c015a08033670023588282033edc007a0801e17005ba0806a080010d0f46ec81da0807c81014ce881c20808215000444803814e5dc0088080460301221c801401a1dc001808010fd110ec48048080006b08001b704d47d003c05288c009a080044f2e6500801e03b5a400f60802bcd04ef48806c080ee09000600801408005810033088016080031dd2c24c80620804025010fa8801e872e4c005a073628000c5208a0000c080130d0115288006d3f8a4002a110be800360a3c5400282aa35c00500800139013fcc803608e37c5000020804802521000d224aa540322080243d00100881409cebe802bc03c75000560b350c001e116a6800102f5c68001a089954002a6d1c200016636eac00081832140016026ec8013e,
  0x8035a10005dc803008011271c32b4807e08071d1002208807e0800edb0042cc802a133c98000c08005f303153080680801f75000ac0801608000bf08000d30c015d00148f51740082080002b178ab88066090539b000024836808000e90234448004080159b00b6dc800208005c90058c0800c842468002808001bb01264880d408027ef011150800a08001a308001cf039085001a08009f5009128808e20d2f40060080151100a0a4805c0800071080013d2c4fad009608001f37564a8804001d77800420800cf101197c806e0804f75002dc880d00804fa9000678815e08110e300034482ee0802d490010708156039134000a08033b90514508072080112d03df44801e080067f2a3f90803208200c3000b5c80120800281073ec8802e0803d0300543c800208373510000c880a2080063d0070548142080300101b90080b4053208002c08097330016c080520800de5003d2c800203e5b801f008028bb004ae880140233500016082b98b00021c801802159400500800b1b2dd8dc801c,
  0x8004eb0233b08006080fd19003994803018cc7c0006bbd73800240803a4b057fd080580810d63001f8080900820eb500036081c2310d64004426b4fc002a080917b00040080c601b2ec0004086f75b00009c808608021730021a080e203497400500801b55072694816e03a6600136080017b434d9c80cc038f3400b40800bb70062648038080089b00490c805808001331be1cc8032084f73f0001d08064080044f003e28810408401210001a082800e4720007408018eb001b28801c4c08c0000c08000e3015168800e5d02cc00840802be70244b480721f4860005808000bf4a3d3080127aced4001208001017ac4d880e01d2f58031e86194c00c010e2a40066080d3c90045e080ee08192bb000bc4802a0806c91004350801808000df149e80802051d4c000480800d03050570803c083dedd000548836c87d5e0000a34ab74005408024f709795c8012080008308000a305b6810096,
  0x1b282000781e0ab00020080c5c3000290803c01ac0800240db290011a0800907068084800c02b97c060008000a308000dfa4324d0048080082309182c804c0250d40006080c14500a1d080781a688000320f634400241a66fc00180800fa301b08c8012020780002a01da44000a081ddd1000378803c10a520001208000c101641c8012080156b1d63e880a8080048b819378800e09a02df00001c802a095b180088080a3d50019c880a40885e89000040815a85e06c02647a00f4000808fc461000014803408002f9012234801e16929000060800925001a34805008009a95307f480660800043080010d218609403a080074bda62148228245964032c080051505a9bc804e3587200058671af0004a0802b99000d1c800a026aa800081fd498001c08006c5b937c0801408007550aa0d880040b8e900078080c95f0002a0801402c34800300800ce50137688054,
  0xabcef400248b16dc00aa1000083097e10800c200a580070095dff7000018811a0884a79000114803c0808b09005a9c802c08604090000d4803c1cf334002e08009497c5fc080420bba94061247539800c604308c001a08075d1000ec8802a08025cd006964805408021af002984803608013f907eaf0803c080c8db000548800a085eeb500005480680800fa70e16ec800608011c33319d8806008008db014f3880820800f4d305e74800e023ff8007e080142f0544b4801e0545f00024080267b0238e8800ac92c64003057e634001a0808927003d0080589afe30000608064ab0240e4801a031d500096042dcc01a2080022d0ea2a0801e08161e70000fc828201d3a0015008003cb080050900b041034a06ce3c001c08116dd0001a4806c0813c910000cc80028fde780064100001108001911ac9d1003608563ef0001ec801a17d770005a080431f00292c80400807c49000c0c802c08023d50ab7dc8022,
  0x87180000028763c4001e22754000a2a20cbc006c08029050021348076148ba8004a1819640060066f3400ae0800581004e688082161c7c002001bcdc001001f3ec000c08964c0026080003b08001193c4241000408007c3037518802c049be00028192c300006201ccc005608068450005c8804008053db0002b8808608022310224148018081e8ff000094801008005110b742c8002081741d00011881920800da30100348064210294019a36cea80580080091d0af8488012080013700d794801a080048100e480804e202804004e08362c3000118802a0263bc002e1aaac80018086208f0000a8804463d8a000220807939007c2c8038084425b00044c8034080187100579c80620800c5b11c600803a0bf844000c08001e700c684800e0800287787b88805e080871d001b848078080026b0132fc803e0430d000a803afa0001633ad4c0084,
  0x8004190af328800c065e3000825b4574010a02b228028801d338000a482fac001a08211b1000740803008001a5080120801c039738003008008211ea1e880240f4800000804e790002e236d3c001a08014b7003560805a05635c004c08086750065f4807810008dd005fdc80122f730000241b63a8006008000953b5d5881400800cf100129882ec20d8a0004a081f7870000bc822207f208037c08000350d0e30800e6454fc004608019b1000c1880120800185080035b00bc950066080026500757880140367d0002e987204003208026ad03ccd08070357b7000080801f8502cf608012080055708005e70048ed002e0800d030059a080320803e0500efa48036081909f00043080100803dc90003f08006100002f304b84803e08013ed008dc880460654e401d4afb5f400180800089080010716c08d006064d28c000e68fc08010008d2e800260802e0d000614856e,
  0x80223902f10c800e080078d1057d08036234c4c0006033da8001c0ee44000021204cc0006081470011889418000e60426bc022008013af327a1483d808079c9009d74806e081c50b0015588022b25cfc00e432bcd4003e0808a1900df60804e0283ac001c25fb54001e3a9950001a08031b1009cbc800a080102b022f68804a08009eb7a93cc801e081508010008001a320b758819a027ecc00300805cbd0022f480120806b05000c8080ea083020300004c8010080028700e6dc803208010f1217348800c1b6dd000c63454f400360839c6d00012880580800377011ec880e401cf20018020682002480de8b000160805f77000b7c803c0843b0d00029480ae0805d1900b85080300803f4100e190806c2d6108000e08018d10cd2ec803c0801bf7010714801c43cb9c004806e8bc004e080021d008a608030034f8000500366a0000c,
  0x21404400263b82e00028059eb000320806d0d00065c801008008bd00251480420800125d3132880a41eff400006081d51b00152c80e893168c018608091d900ad88801408024b503181080240800a81492a8880600ec40800960806ddb014894803010ad94003a9c45780012407ae4010e410088000e01d66c00840800ed1045d0480361774a8000c0801ab10044c0801206440c0016080028d0ca350806e916bbc006406f41400eaaf0f080014421b50001c0801a4d018d6881160801091002b34803003182c0406080085f0a8000816e080753b0047c48032080015104e14080580814c2300015080028ec82c00180804a8f039934807e0807af50003e080240800409539788800c08000f109758080c409841d100001881a611b55c00228824980054080541101d0408098081a0f3000cd080120800515004964801e04d890001e08079f301376c8034,
  0x80019900c78c80560591b800060801a2301276480842e4e54004603aed800a21e0f9c003808003b90074cc805a0800b3f0f613080ee09b770f00000c800e0b1fc800280800a5796d668803eabf76c005e08012bf0313b0800e1f7bb400120271f0005408030bf0a0e58828001af580152081022300121c80060800049080025123f6090126c7990400b205548801b8086c56f0000c881a81442e800121a31cc002408019c70015fc80480358a40002ceebe80016080904300c8f4801e02d720001823af9000320801bd702215c8084080150b04919c814802a654000c0800a1301712480301c37f4000e08a820002a08e60b100007480289f051c000808030710a0ef4804c1d2c14001a081186d00016080180800c7300179081080801319009ee080e208006ad003684840a08057e50009c8801c05ac30005c02f7680034086528b0001508042,
  0x80062300b90080765bc044003c4f221c027820989c0462080271901b428801c0800827002670800807cea00052080ee19000c6c802029dcac004c0312e400420800e754c1fa0801e08019b500327c807208000e3955f80803e8ba024006407b8f4001e080006d080042505cd0100aa12668c003a08024670063a8807808247970000a8802008003fd036f888036080137b222c1c802e080078d007440806c08040f90047e880240801e3d00732080740bd268003608219730000a480060801cb5001540801c08005290eede8802c08013933244d0805a05ac7c00100a36d4001a08009a90059c881a20fa5fc017c148a74020e206010034e096565b00000c80140813c3900019c808801dd6c013e31f6800002080027701221480724505f800100800bb9097158802008000b30af388800a08044a1005f04808a08001a308001c100d891000219993c000c5c1d94003a134880007e,
  0x8002f902ae7c803e0803a79000f2080160800241007a34811c65ee14017e080094f01d880808c04b208029842ee680014083e58b00029082520800b8904d6ec80400e3e14004405a62c00340228cc0006090fb4100003080201303d0002a9ca1d4005212ed18003631f764002c08000f108007d3013fb5005a0808d010002c080660800aa905bcf48076084df6b000108802a080e16d0059dc8128080013301462c811ab066f0002e0801639289c14800e037828009c0e39000040080b6b10064808164155bd800b40278500106081e71b0000b4805c0802a4f002eb482f8080263b011b74806c080092bb6d8ac8002034ac000b208002952b8e6480080801ead005264802809e5a40014080c4b7003f6480540800ae7009e2c8034027b04000eca4a88008202c03400d208021e9012300811ac11a9c005418312c000883a22400840800a7501ab648006,
  0x8003df07b3e080580807d4500a9508042080279b0022a4804e08000ad01797080240801ab101282880660d4f1c021c1519a401ec02f8a40002080049d01167880180b2358008409dc1000480800c8906db208028080009505bdd0802a42a83c000808191ad0000ac8084080065b002f54800a0800923009a508054080013700e5f880240209a0001a08001c90449e4806c0803e8100f97c81dacf3da0010c08000650800281026c29003c080dac9000c30800c0800fa336d4e8803c0855927000300800c0802b4b00a3f8800e080249b00284c804c23ebe402180800b9b0027ec829403c17c03640b3bbc00183dfa4c001208006fb03bc408002084054f00031c804c080d1d5008d8480560800df3017ca8802ea592040002084ae8001c08001e7080020b00ee210014718dd8001c93e28000067d9d540036080010111cc58801a2b3f840082088df61000090800808038cf00f940802a0800a4903acac8088,
  0x800283013010804607119c000e0805d5b017f78800408012fd032d008068b6605002a0080b76d001c9081a8080061f007b6080185f385000240800989005aa8843e336504004e2a441000200820bcd000b308042046c1c002808000170d1394801e0558c00014c111280048aef2380052041cc40056728198003c01aa40008a0696d400160a230000540827f110000d8803208008ef00e2c480940930ed1000024806614ee00001a0800d4f00580c80ae02a05000900801bef00b57082d40815c410008b8802a1a732400c803a40c003c0876733000134800a08217df000cd88038080062f002af8806c080215b04379080424dc53c00729f60e80016092ebdb00003c80c61d4a5000b6080eb810024a4825208ce18300004082a64567640028972b34001473979c003408006412a0f9c800e081bea70001e8800422a9100008,
  0x61d28008002b97800600800f0b00e428801c53889000a8080d433005be0807a075c64001208001c939b31880a81ac1b8000408007d301bb108060080009d08000df1173f1001a04d39c007e06e780003a0472bc003c080065b0d65b4805a03d620000e2bcd14000c0800cb902455c801801b12400280d8e34003603aec0014008086990001c0821a01ebf402c40d91dc001a2ab95000100620700012094601700000c802c083b897000094800c08068400240805b250055b480ac04f404021071b86c004e080062f2d59408042020064001a0439b800121cd74c0048081511500277480340d572c0062c474f8001e06985c0096080035b4246408102aa2acc00ca0800f67001338800e5dea640012080281f0f1a48801e1851ec0042028dd800c408000c7031620800e7ca8ac002a,
  0x4e8288000a0801ad504b75c803208041930004308024067b88003c0800f6b05b4f0801605a33c001208001bb1075208084080676f00064880300503e8005c0bb0c0005a13889c00c6080146b0fb900802208b7b4b00002481580801127432e3c81d20804ee9020b68862c0810693002cf0801c3efe3800207d3788004c0802b27031b00800c34ced8004eb2c794000c08004cd08448c800240ecb0001008009c7d3eff0800e3ca0fc00062c8be800120bf27c0048594304005a0800125017980802208002f503abcc801a0801e3d005ac8800408000ef01140080540f1c6800ce0c61cc00b80800b51017484808c05d4640016080010d1b0288801e087b94700003c8014080786d006284804608000c7019578817c0582a002ce08395d700032480500803ed7001d0c805e191c58009613911c01ce024d20004a098b64003c077dd40016,
  0x8030710005f480cc0825f5100006c80300382d4003e3b6a80002a0800223103264804e100002b1d8510801e7d74e40048161314009a08018550081f0802a081aba9000b7c80b40849efb0003fc8044289d5c002a848f7800be3d5b1c00260800e2f1b3f1080a608097d3000ef4806e080103f003a18803c08018c100149081c67ee31c01dc07bc2c010e08011a5003470806c3fadc801f2085320100008c80fc5ec3b4000c0801e95000c4c8024335aa4002208003d70146e8800e58540400160803d2d000c308054141258000e0816169003104802a0808b0700089880ac080003d27d1a080060800a61001b0c80483f9d8c000c08736ff00002480120864577000168803c084922f0000f0812203dd9c005e080093500189081e802d800003a08003b304860c83740b1c4401de08004a9415428814a47f0ac0026081fc150000c88076080086901a364800e0d2100000c,
  0x8344ad00004880f80806a67001018809a080424300d224801a8d766001a408024af0bcd6881da080d32b0002fc806008053ff00701c803609e97b5000008807e0822a870000dc800431ab74002608006170059a8802808090fd0004088006080089b008bbc801a084958f00003880dc08007db002fa0804208b9c6b0000b4801215ca0800480bdee80062080092300398c82e0036dd400420800be112426081da08003b9007bb4833e080a30900047080280281a00008080179b0646d0805a3e8b1c00820816ab90002e88024083d0b5000150801a0294340022274de8005c08003f55c576080a80806c97001c90801608001d33bcb4480080807a93000214800a081e671000600804a5065dc00706710dc001a08418730000c8801e080392f00931c82560800ae701533081147850b8004a16a36c00c40802b990046ec81ac087984100004c811a08000bf08001df0741210022080187103dadc8006080760f002d908024255918008a,
  0x4c5e40182080245f00b7f880a6080085101278c803c9128dc000c36db6c006c04554c00120253e000ec100a48004c0801cf900681080de0802905007b248462cb93d000367a055c00ce08000bf08002690b9009001e080020b0982cc80d80ac2c40012083f2f300005880101c9608000808001a50bea988006d87c4c000c0820ba5000424800408001b108001bb03ad650018c2ffac000e087bd030001308006305e24001608012bf1921988026199144000c08191690022c480dc08007c9087a8c82dc080259d03129c812e080235900b278820e080013904f86c815e59cb30004008004d5017370806c08e3f8003e080e1290009ac804e8f83c000120cb78c00ae080017f08002410a1141003c238cb8000a08d17400180aad76f00000c801e0e4b58001e0ac4dc003c313b3c00b6080564d012908806608041f30077548136080526100105081467f3cc400d6,
  0x773ea4007a43e55001064b660c04fe08d0eb5000048830c032010003014aa5000541a6388001a0bbd3c001c4b5034002c0f7d6c0030084269d0002e480220801aad002100800e14543c0028080066501aed4805001e22400641cd5ec001e0801c45006510802c3e0f18001608004550086948008080f48b000464804e0872daf0001408058080026b183150800221514c0084d5b6bc00420800347004780802a080b65f0003ac801c077a3c00200830db50000648018215a1c002203a8c0002c4396e8003c08000d30800151078df1019c081c6a300013880ce034fe40066653ff0016e080496900bee482700819c810009a480a80803e09001d9c80d2080bfad005aa0804014b3e0000606417c0090080145900147c800e08008bf08c8a8805a0801709005824802e11242800320807d9f0034648058080cdd900345c80260895580076,
  0x13bb04000ed3016802ac044ce002260801f5101017c80060804f3f025ba8807425f8a0001205f9bc005213a538003008001f31752a8807a1108dc005202976000020390d4008a0b4ed370000088046080d12d0036fc8032080cb65000278800c08bfbb10000408010349c2000f008002770468c08044b47fe8001608000490340bc806e03ef300202081c53b00024c84dc082b199000494807008006fb004fec812c94659c0030d2c63c0074080014b60fab4803a076080002408003fb080046900ab7900aa15281c000c0800943001e8c805802913c000608166850001b08008080018508003df00ee01009608047b1007f6480061423a800ba0802d07049b04804608001e7051468803c08063c500bd30801e04a5a40006684a98000e0803491045994806a28fb18000ecb1c4c007e080038f006400802a0b8faa3000004802a17a30800040800371023c108066,
  0x801df50007b8801208100c300172c806a084ff810001208018080268100dd70810a0416ec02f4080021d70c3848220082dcf1000084813a080121f01da8080306683200028db33f00014080015d2a3668801c480f9000a2085046d0001a48018074754009c0868bc002c08001cf08001eb00c1b5001c2fb5cc0026883b28007217f6fc0082080214902be0081980800a75095d90817a080032b1b40a480dac6e9d8007e080055700335c80580803e330019a4801e08002a5007ec0806008018c7003780802005f1400474080326f0006b8811a0815aa50015c4801e080a63d0016e8800c08fe90000a08005e705fbbc802c3debb4001608006072f4798800801e878005e080183b00d734806608000251ced208060080c8f90001e080120802c39006ec4800c0a079400620811cdb0000e080a6083adc500057c833801e6440088080141b00108c803608198d3000138800601e53400061358d0001e,
  0x6b1cc01400802ccf04e77c802a0872a250000c8800408009250bc0a08060080004f080043f0668a1000c1ed2a8009c0e49f0003c10ac5800925fccb400d6080006502c56880488fb3f8004e083062300009c802a0801ea103d9c880480864dff0000d8804e080194900ab54804408004a92fecf4804808027e302e7848036af8c680006066364000a0800e595ddf688032080042d393e9c80300800277080059f012665010e01c418007226135c01e071ab6c050a033ce0016e08008696bd43c8082080075101b180802a080023b039e04804a091c05900003880220800139109044805c0801471000c9480220800d2d06f13880060800577005e748036080038f77fca0802c08018b30014d880a01241b8001808034e101f218805a08001f71b17c480122646c0006c080a3f1001e18801a0801dd70ad744809a080070921a50080020801b41007bd48040bc60dc00066f63f0004e083c9e500005481aaaee2800014,
  0x5e64000280807a9b0003908006045384006e550b9800040800bcf05f1008024080004f95a5e880063537fc000831dcd4009c0804b1f00acac803608000a7017a38800402589000140800a7b184f28801608004d500494480180fdddc001e233970000c08019970010688108080029535f718801e080061f00323481620a5c48001808006d30029588002a5888400280801edd0075cc80aa35ddd001300b4d5006140827df9000268804208000b5080033505143d001608058d3013248805a0803c290020c48026c4871800220205a4003852736c001e080004704f3a88004080011b048000806238521c015c081068d0001cc803c080577d0002e48034080062b19c32c8008080011b00e614804805fffc012a0800301005cd080500800b997b395080a008133d30000f080080800f070031c0804008013f3001740808a5cbe6c003e0806d2700089080e43aa81800460800fb503dd4c83f0,
  0x4d8fa4002614def801f608006236e1fe480143dc964069008001d3027eec800608008a549d188809a3029940006080dc0d006fd880500805cc90108b8804c08018492797b0800608d370300003c80261d5ec8000408000170efa3080142fd6f80028080019902c6b880920800943002dc48018056c44000c03c61c001005da5c0008080006d08001150d07e5001001fbb4000608031270011d08072d210d40054080276b00591c800e0252e80006080009708001070c568d003c083d4b10003bc8024155ee400121842f800886104280014080f4210023208052080015d116994801e081746b0021c080620804a45000a04801802fbdc0006080adf3000440806a08009f7012a8c815e42217000100b40f0005051793000ae23fdf4016e050c0803480800071026c78822e0c9e74003608a39250000e0810c0f34f80012034df4000c08045ef0006548026,
  0x800e8f144c988016081e6910000b4808a02edb8000e67436c00768fb0b001629020ac0026081248b002a208006086064d0000348024277a8c00060b6300000a0e084400200800b1106079480583c6b94001208003b302cb9880020805fbd00026c801c08045f5027fcc808c0208e400040803a31008dfc80447a4e3c00481fbd0c00600805cbf0039dc803c080454100895c80540801d231b9cdc8010396054000e080388f0081c8826808179db00046880980808ef7000b688112a549ec0636080008b021498802604355c00240380b40004080299b03374480e609d9700006080059330ecd4802e080368b02419880080802ea502c6d880301286f8000a05fd8400120809fc70045c080240810cb700079880084b72e8002808049690073f8804445d6700058035e20001a07a3a40012080004f08002810afad900580801ec70f9c18805c0aa9e00046,
  0x4106a400040800851025dac8032080ad5d000628800613b44c00960800fd10ce5408022080217d0012e4804e081d0590004e0801408040eb004a18800a0801091001014805a043950000c08453ef0000d880b00801763000fc8800408002bd50c070801a02b19c00a0081f8ad00099c8068083aae10006dc80100204cc00201112a4006c080bd9b001784803c2dce2c02520e8e980474632a70000408540a700010880c808008f50097888100097788005004664800240825f4500037080be213f5400020803d0d014350804c2bf3c800b0285d180012159964000a0802e37015fc0800608097430011dc800c0366b4000c08018670042b480566d18b800a6080468b01d91c80180801183002bec802c044924000a069cf000140804e910037488010081bd2b0011e8802408003010800527005e21006e080233500697480b20244e0018c080157d003588865a0837e4000e,
  0x212c400b00856663000044804208008530112888012080e8a5000e6c8016080edd9005118807208738cd000054809e0c31a8001e5d83fc00464a181000620709cc02e2082b1530000e880180801271005e2884a476403000122e3dfc000a080029300eb3880720bf49c01aa080013d031680800c63ea4800260801dc500115c8010080014b08003710343bd00440862d2f000074807608019fd049f988018080ac15003678801a08002dd080037700d9950022080275f014e20801e29eefc00080800355012f148010084840100006c80660889f75000078800c08077cf0061b080320801387001454801c38cfac009e080d933002d38801819c71800fc2001d0002ebb34c4000208e8b3d00001080a00801c3306369080020806bdb009b2c830a080ff7f000f48802005249804a20810573001eb481160ac11ff000008804008074dd000648800608023b103de8480020ceb5800280876a690001688008082650d000f08802a,
  0x8018371e8e5880b20724a4000c26cf6400e0475fc4041e080a153002100806e080052f1d0c84802a0800821798010802a7b4dbc0138081bd3f000a24801803ac4c02a00866f9700008c803c080188f02173c808a465970000447fef800244704c0000e080060d5f78d4800c0a23f400a808024d902135c803057c7f4007632ae70002a08000a3160f44806810daa4000a030768004e080089f34284c8006080007103d890804808000c5265980801e05e1dc001e080028701ed98803608004eb1722b483b6553b70003a046ac40020080e3c9000acc81fe28858002ca7ca224006a8d2bf800420221dc001e08001bb086e98804e08003b903180c805408006a10036b4801208002ef671010803231090c003c08016ed176074803007a294000c0802a6d04fdbc805a227798003c080049d00785080280800c9d0d782080840801da50287e88006,
  0x8bd3c00040800355014fc48008437b3c001c0803a670393cc8002080035b014690803c02db18003408013f9000c9080c008002e300a770810a4499a4005a081b27b0001b88814100000b080008ba6aac140480828cc3000e10800c0802359101f28806e08009a3001e74800c0df2d400121000025069380805a1fdef4000c0800cb30dd03c801c17067c003012654c0018060e940032357d88004c0800d1f00a23080680805aa900dd2080640800eed534f78806e1315cc00e4084d65d0003c48016080a32b001e1880180802173004668802408078590009308068cbbcc000ca0800be906ac5c825222b55802769defb4024c085857300006c8098052b4c0012537350002a08016e100124c80360932f000162660c4002c84b824005a08638450002488004035fd000184647000014080501d000338800c0b74400004100003b8e0cc88006081de1300009c801a,
  0x13b9480024175ad000542891e8005a08007cf0c68c480b64a391800780803a27000f2881260801b470feef4807c08019ab00714c80b40809b5900024c80c208015c5012038801e0800841787d2c800c60190c003a02cca0001453f798006a082b847000ad48072085d11900018080d40325b8022e030a7c025e0bd2c0002a080a6d500cc7480ac080052f0b4abc802608014bd009cb880160306b4001402ce940028088d7c0078099ae69000024801208007f70159f080440802135005128802e080038b00ba3c80061bc42000960800d8d0012fc81ee080783d000dd881e0080bef9000188803a08199e5000bc48042080022300c2a0801e4847f4001e031938000e0d69f4003c7b9f34000606f368004608006df0419f4802a083a4630004388008556508002208000e30296dc804808004196a7d9c80ae080745d00a0088054085121d0001808084dc54f8004a,
  0x3b70c001e04a310003c08001f300b20880380800f0d0116c8801e87697400ae06ff7000940800d55131d48801e27ea0c00180800a57276e048090073044001a085b3a500008880ee099f2400b40801dd70fd2cc80ba08b26e500003080864ee2e401d4080201d000b2c81c0080008b01a40c801818837c00ec080085f039f2c804808c99c00640801993115f44805a491e980026b6c38c012402f094002c080472f001364801831c58c007011aa4400360800f47008880803808035dd04f6f08064082237f001248802c0377f0003a08005ab0373748098083f9bb000164804e10e610008e4e501c048608005e700f048819208002dd077ae4802608012b5112d9880c0080094f01cbb8804c1000011080003516da0100140f11f800400816ef1000108800e5c275c00060803fbf0270d080780803f7d003a4080600830be9000280803c8b0ee8001c08002ab00fbd0803c,
  0x32c7c0006180000b152928801813e678001205490c008408059db0035c4802a080397d028e788056083299900006480360800c0b42ce60805a0804a8702b4a4806a076cc801b808036e300a618819e08005ad04d7dc804c05cb5c00183dff44004a2617d000a206717403e2397638009083c298020c02b210005a0802d3b008b3480281d1a5c00206d957c00300249ac000a08088cf0001c880029d766c0018081325b0000c4802a080063d0059b08004080020b080022d00a1e900366080640024080768500b82c802c5f0dc4002e080031d00b8e0808a4f83e40122966238052eda2bd400a21b384800a8080103f1a63a88034080189d07e0908020080242900c010810008000b5524b508006099120d00000c805a038f700018080017b489840800e0800aed008924802a0e161000580802f110037e08012093223f00003c80de080079f9b73c0805a,
  0x8003df043ba4804605f4c00104080721700524880160800dc9002304802408107690004ec803e48e7580006061ed400780800d870012a4806688bf80013e0880b630000ec82467efd88044a0803fe901213480048d0bac002a64d2380006c1b984000c08019fd008a2480021dd1a0006c0a30d8001605e55400500810c7900025c8028080179f00c09c809c08002a1014514803c3a0ee4001202af48000208009d900ad84808402320c0052108a9800429b498400d2080002b080022d19e241010401ce5801b608078e50002cc8088d13dcc00442200e403ac083d9b50001ec800c080115900957c808008626c004633bf280008080088302f19880640802c0f083220803615cc6c0054085a98b00005480180800f0d011c34803808001012cc2c4801608bb000014c4ea7801804259d8008801b19800141441a00016,
  0x8052b1000758801e46f0dc0166081a1310006c0813a107af400160815911000660803808028df00dd90800a05eac4004e1fd2800518acf910000c0adaa0b00000880040802a4f07acd080480806d390005a080120800257333f0c81387fcca400662b20c0001a9368b400040f962400b0033134005a081a7d30001f08016484194004a08004fd25e8308018253300002273bbdc0098607bd4001207dd58003a16d1cc0020ae369400660803bad004168801e08001e702f5fc82760800b99006ec0849c080d8910042d88026080570700380c8010021f54005408001e73815648002080546b02be5080b41da788001008018e50422e880b4b9898000024feb54002a2e81a8008a08001b708002f900b01500280527f4000801f414002a0925e2d000020804c022338001e080100344a2f480360f7fe0001e08194210006fc808c,
  0x8065c500af74800c3279540260080fe5700389c81ba08160730000f0848208019330195a4801208d71b5000038801e0d28e400160999c000ae08efd4001a03cbb0009a0800c7700ed3c8042039d3800066d78740090144f0c0014167804001099b6640012032220000c059448001e08acf1300003c80480f1104000811e1e4003c3f622c00721980100018390be00036080028d63620c81f608005ab005e08801a08017f300260c80640a673402dc2baa9c015c08001334db4948026183a90000a080f7bd000abc803e0806f4d001040801e0513ec003608000b3395858801208071ef00fd54803403957c001407eb9c0042080078b00f0a0800402b51801020803a7900432c808c3c20ec00127ce598005408387d300007080040ac84800722e5684002608004a9028b68805808000c71be9888020,
  0x9817f0001608a825900005480604c77240074088b5c500002c80820800f0d036f48803208016d30222c480540819f39000134802e0801f7b0070b0800651c084006808037f3048554806008000f103a9e480ae0bd7480022080d40500186c803e0811b310002f8804816430800060802b13005a348028098bd6700000c80d23b752800680800cf7121d3881e008008690024388678080468103c0b88004052b0000380561b000066b200c00242c37c4003408020a100de84801e856908000603f12c000e962050001c7cbca800840800293006930800667cd1c002c061124000a080d981001308806608015f700701480060800083080010f181e61004e08008050025ec80240831aa7000174805408032f903ab0c8060083699100008480060802a01002b98802c0d83d0004202a6ac004603d8600014024c9800280828a11000078800c4ce15000441304480076,
  0x8030950492588024d81580000c08007cda0bb78804e029dc400fa173b080144080c1330086708068074d8000043a37b8005001a3f8001e5a427400060a3ef5d00001080240804b25032228800608011830039948018b3c22400120803ab7002608800603b914000c080751f0008d4803a0800713108ed080360864bc100015c802a084b4df00003080e4b2000800b60dd68c00120b1538000c08047b102fea0802e082d91d0003fc81ce082e3a90003d88050080062305bcb882621c3b5400260da4f8044202cd6c00083e02f4000c08077cf0019dc80900800ce5012a7c800a026f88008c08000b308000f101d7810004080205f1500a8803e0805d6d00fc948076080004fbd0f30805a080134f00e24480320800a6108b1a8802a67053400361333b8002e08000ad17a444803001e444004a0254080012026624002a080083f56e130801c08001d300c8288014,
  0x810187004a5c80104146e4001a080026b470a98800408060ad0016208014080c41f00017880160800653015aa4800c08362830000e4800c2a729c001209801db000018801a0d8eec0054080293f00146c84740801db7033ae4804214fb70002e38256c0006080768b0006188048080110b012738801a08004fd0043848004035d9c000603cb10009c080015b916728803c08004e111bb008018080d74500015080060812db7003b7c801a07c970007028e21000060800ec3001104802a08003b32229f0801e080079d04a7cc80a8080235900068482fc2bb25c0028081040b001224802a0803577001788804208000671a796c801e08001af8e2fd8805c294970004c0836305000048802c0800329126440800c025618001eaa033c0010080052f0170ac806c08000c708000f11a5e55000c080a2d100ede4802cdab924000a080467b003ab086c0046ef00008080057708c1e0802a04369c00520817e4f0002b88050,
  0x8297940020024e14003408019cf0065c480080800065080006710faa5006c292604000c08013ed02353c800c1dc87c003c080112d09f4c4800a05a8b800a20801181005fc48042092040004827639002580a3680027c0806367005f88803246a2dc003408007b50c10d4804e080043f080045500fc61009208196d50005548042081d3ab0012e88252133f7c0268231dec0002158500001c226a28001408002e7080030500c261001205addc0006271bd00054080c37f0001e8801008e6ab5000048803808000710a5de880b84fcd580008072fe800a80c2e48004608000a709180c801e080116f1d89e08036d5daac0014080046302406480187560f400700800c110d68e481d60d59d002140800f47005928801407ac000052089dedf00005480060a8ed0004e210c0c0048080ac390006cc806e0674a801de01a2ec00860e078003a2,
  0x806731000338802e088f8c003619f8f0000206916c00a60800a6301de208002080738d001ebc800c13132400e2080032b0747c080441efe780078080100319d7b880de056734015608000e30225e080ee0230dc00ae0800a85001ea88038acd07800040803daf0005d080302976f00074020d0800d602affc002a080006550839880140801de100c7c080d008003fd0b2c2083900808eaf0004808008080621d0002f0802a05a02c00460800c9d00a0b080b40802ea507d26881040801bef00b1208040080029508a1e0800603c75c0012080023b10c59080505b0bb000764996d4001e37372800320800f4706971c801e04e9f80052080045d40fb9c8098094c9400ba080103f11bfc081fc43d688003e08031030033a481120804031026e98804a10643c037c080b39b00092480360614700024080001f1c6d58800c081000100189080020801d23022714807c,
  0x1ea2c0072080160f01500080021196bc0016080271900075080320800455016124801c07cbb40044025f3c007c29fe5c00020d225000600808b910002308054069428001208cbf7d00007c808aae32b001306bcc700636080032b1090d480ce2349e800be080229100783c802a40f2d8003e080469d005a5c802e07f800006c0803fbf000588801a06b4dc005408035c3043ff4805a080095f1c3258801803aee80058080107b1074a88012080052900939c802c03c544002404a93c00060800959023278805a632f8c00420801edd00b9f0800a1b55bc0066029c100056080341b01063c80ba02e37000041c4bc800a4027160002a11d5ec031608069f7000360803608008e904e63c8054080e363003a4480506ba7cc00be08029e900ae90818e027074037c047a6c00080801a210009ec8004080417b02cf948026,
  0x5ce90001c086107300004880ce076a4400ea0808ad1001288802a22d404003608002092454988036080201b00acdc8004080997d00126c80d20800959002d3081462e0ae4037e5dbf6802a644f9bc000a0829a0d0007f8804e080102b007efc801408047ed0011ec80240807e6b00f97c8022080013d08006f100b689006802add8003a080c6f10004ec8012025050002405b1b80012022c740024021d8c001e162ae0001e0805a1700b0dc8018080085f05007c8012cb5c5000840813d33000288800808000df031f88802808000d3034e1880e40c5460002a0bd36c002a0801615012af880120800a931999d48018081714f00105c8012080009d86cdc08098102fd0009c08001670b07e880340802f4503f5d0836c04ac28018208d575b00003481023b0f500262083544001a0811be1000b48805401d930002408009ef4eec0880acda9670003008000670800335092a310006,
  0x5fd0002400801af301608080363831fc002608004090883e88034043860000e0e70bc001616d3e8004402a010002e0800b890cc9e4802c080646701d32c802a28e128000a0daebc000e050368007e9035e4006c08002bd00ff5c8006080025f080035900b9d90024,
]

theorem S0 : RSFrame.seg 52999956000000 52999956998020 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510514514100514514004515515515554115555544554555514155145555555515515554155555155554545555555115555555555515555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999955991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52999956000000 52999957000000 52999956998020 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510514514100514514004515515515554115555544554555514155145555555515515554155555155554545555555115555555555515555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999956 * 1000000 ≤ n → n < 52999957 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999956000000 52999955991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999956 <= b) (hhi : b < 52999957) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999956 52999957 RSData.cov b hb hlo hhi
