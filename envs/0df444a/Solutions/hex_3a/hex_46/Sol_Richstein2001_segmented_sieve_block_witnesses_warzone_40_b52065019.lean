-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065019
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:06.204413+00:00
-- url     : https://prove2.me/submissions/4719d124-c971-4d13-a50d-715582d6884a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065019. Every even n in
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
  0xbd1a400500edcac016c01dea401fa080700f0027208010080003b08000591c3801000608015c100a08c800e01e298004e1ce2bc005a4268380016080302902df548074b532f40064066b34009814dbe4009c080021d04fd1480a610be58001a0304e4001c0dcc740056080008371d76080302f7080004808ac6990000d08064085aa6f0000a883d2970b0c0302080063d003080810006eb8000020800509bd077c80180800c410112dc80d00801d8700171c8006080095956eb60800e08112cf00097c801007d124005a08001510fe2b0801e080867d00aaf4807a065680001c044088002c6fafd0007e080393d022e14807208a550000c0800aa90039b88010d7fc58000e080040f00946c807608000a70473708012080051508006f10035350014080c9410002e48018b699bc00040800649ba3774800c03bc7c0002051650009c038cf815c0,
  0x24ed4c00240831e8f00020c8034a2d5b4004a033e30001c046f38002408065a50049508002434fcc00366ccf8001480802ea306aad080200801e2b0058d08030038030004e08230c00540307cc02400800ce30012d48054080326f02c7dc808a0c9d30017208001af2fa4d48014256604008a0804531004150812c0801951020738813e092a4c00ae4e4480006a1c43340078080157f021474802439bb1400540800923040c8c801e080a6e70017d0800c080047f00c828800c61632000120803d1f00837c806e3d18a0020a873b54021c045f7c003008e02f300001480be0800223158ad8801e08000c705d3548030db08dc007808697c003c0800dd501f32c805c08017b910999c80280800167022d94800211cea8001008052970005e880060802851001b84804a08433bd0000b8801608e164100003c80861d8390024a0807a4b0002948288,
  0x800eef0405cc802614d520000a08002ef04b5648050081b4b700024480120a2f1a100000880060727ac00dc02f67c00920b37e0002208001370b6f7c826008036ad04ff3c81ae1a5b0001500800ab507c620816e080003d1760ac801e10e5e800260807c1900466c800c0ae7dc001e0b499800ae05e0cc00ca1f87680008107fc8004c085814d0001b0809c080434f00c288800e2d1bd4004c080007f09ae0c801401e49c001208001b73ceed881268f97f40256047d6001445b1c280062082d74001c0210fc0068080050301328c80220e425800024a2bbc00a809e72c007c0d9794013edb1c800384080476f001ab8801221b214002c8d242c000c0816dbd000a9c8022bda320003208113cf00016c8010080078d006594800e0800347027a008018080088301e670800608049df04147c80f40800095080017501cb3d0014,
  0x3d0b7c003a08005cb003fc08008b60dd000e8080021d1b3960802c232f2801986a2628016e080028d0393c48006061f100046084571f000174803c052adc01be0322d0005808032d10095408006a4708400aad567a000220801951003894803608035bf0090f080020807091000a7c804604ad60002c8dcbc8000c08001516080b080160800281005a0c808a0800fa301e4b0802c15ac78002e08003a1007fbc804e080017b0151e08492172554000c04a40c025808007d3b106fc800208ef8b5000010803c08019a322d978806008028f7003b6880880800233088b488060c5a738000e0800ae509a70c8012080481d0042e880700800529005328808c0801ec7000c1080123b94dc01428d8a4800060801609018024802a0289c800441e6d6000c011eca0002e4652c400322d81200060a8b3e0001e08160690003ec800a08006df090f308012,
  0x8015910027fc811c0801db7061dec866c09272c002a08061c9002a10800608f2c7100001480720802275001880804207880c000a0800aed1d7f18805408002c50186c0805a6d7e2c000e1bc7700028080949f0055208032a4548c0022080002b0781388006093f84000289b77800f40811c3f000480805608c06bf0000148016084b515000048803c0800cb989c4f0803068ee30001208004d50075b480240824a330000fc8018080f7cf00023480240802d1d0007ec813a0800a67005d5880ea22b05c022c05b56c00783cceac003c21c324006e0bb988000c080b041002e90808208004e1bea3ac8036080033d25e48080380800b150a519080642b144800024cb94c007e0801003018e788078d5186800220800eb70017c4808a5be000014006d880001c0b6298003208017c9004f94800a0800397005a30814014ff90020801df40001a082ce6d0000c4806c,
  0xbf679000120266c4001e1d9070003c0589f800a80803d210074e880248743e0001a2b0b4c003c17a76400406bceec004208034e1022bf080120803ec5004734801e1b55b0002a131c1c001808003a900590480540a87f4b00000c801a0800dab0108d0804e080220f01614480249b098400240841a110000bc804e33d6e8002e080e93b001c1480f60800a31004fe0809e15718c001c54b334004e087fe19000030812e0f670c0516081e84b000fb8800a01a10c00120805fb3000c30802a08012bf00c894802608d3b000760bdedc00540800167085c2c803801d9e400a6328c20015808004a9003c70800408002ef0154388044022ba00030080097700eb4080240802b270605f880f03ba9f8000408556f30002708018224ee0006c08007e11027c8808c080281f00203080280802e1f032460809e04c13c002a0eb4b0005e,
  0x842b8005c09e9f0001e0800df3001f2480122f60b000340808911000648800e080153711df74806a0800a97074a788012080010f2db3f4806c34326c002a152f2800f06b74c8001ecdd00400ec08002090074bc834e08024f5003238803a078c0c00308202e400320804d83006f40861608199a500026480180a37f0b00000c8014080009702306c802e01f6e0000e42cd64004608003fb0bb758805008021130c9f5880120836cbb0006a4800491f05c003608003350f018080501b61a0002a0dd0a40034dc2aa400140b845400520804f2500184880127546ec004408014210023b4807cc18354003808374810002bc80183bdc8c003c080cbb9000284808a0f29f801c80804f6d00c6b881922e6e0405a008038350010f48004080480100405c802608001c90628c0805826fbb000186a67a0001408017a5005218800a792a8c008a,
  0x811e6f0012b4806e01b86800c6044df402b09a953c00185fc04c01100800c6d0847fc80541bca5400100801a230074c48018080004f0bb86c803608004eb09fac88014080042501d930802e3326f400920826b6700095080ea0808189006a9c8100093b94003c081e5470001d480c80800869001ccc809a06678000f21f354c01361d6af0002601c2d40040096adf1000024803e0800265080027700a49900104c8858008a0847a4001e080008901b5b88014039890002e4cdf1c009e08008e12d8348802a494d940118084af050002f482ea08008f94388208030080095f00d100800a30603c0006080183710fe60809e084b6c02642798240060080f8470022c480760800277066150802a081087d00021c802008060110014bc802808051df003b348026385400002208016eb044634805408007e10a9aac8006080021d08006530072790044260680008802ff700054,
  0x80b54b003a64803001b6d402ce15549001a0024d70002e080022d4198bc8002080050912ce908024cf849800280802a8300be08800611435400240802fed00182480500800f6b0304948016080014b0562c880300800b8d05d138819a0801b9d00413c80dc765bc400440815ccd0004348112080a1ad0006c0810a084991500011c80108a7af4009e080016101c0d0803408005930e8d888092080665b00bbe48016081a0050000a880920800e2741b8ac800408193ff000804803e080005308002ef11363100240800eb105e8f8809a0809247000894819a0800503020ec08204080002b058228809a0d57a400440e3b6c001e0869175000040801c336648002008004c70237e880160807e71000c3c80260803929000ad080ee080074b006c84802a080005908000c7043561014c080044f01287883d808024a1000f3880280800a63005388801808148af0004988050176468001603e7fc00060769800048080059f02f61080140800a61001d78800a,
  0x40f500000c01db98006c082505b0003f08080083189b000910812408282d9000b28811008009a30104d880a60bd20400b408001f300e6dc804a0803469000c2080ae08003a9058d1480060379480036020a740034041064004ad531f000284869c0009c741fa8006c080164f0af710809c08022b705a9a882900444f80070080044500b688802a080008917fb148030081120d0003cc80020805b6700394081180372f0004a080015b45ddbc81aa0795c80240128518008e19d67c001431339c00108230a400020346c00066081154500029c800a08012733883208024132a98000608001676cf09c80363bc520000605e91400cc028d4c007408017090009a4815cd7890c02b0030f8400cc08020890035048008053abc003c084f6bb0002b4801001974c0036028cb000809ed6d000400447900062,
  0x80f8630012e8801209e88400ea0247d00066090bf7f00001c801e0800923011168806a01e4ec008c4f568c0190b5f73400845936dc00d4080094f00d9cc80760800bc32249408038c900100052080010d01cee4805c06229401900801eef0910bc81fa08031b1000e2080e8080004905ebf0806e08036af022894801e08005ab6e5a78801c08000ad23e8c08038080261501283080060801ec70830a4805208253db000060804203927c0006080010d018d50807808015290fc7e080c80855b470000b0809c0800abd001b08803c0818a5d000320805e26562c01a469ee2c001408024430018a480104f2dec00120803607009570808c09cc58008e7d38a400a8145f2c01c40809bf9000ab480dc44f1240036080115f039cc080080800a7f3ae730804c08068090005b8806e080070901ca44821c01b60400460800f470021d8808c080035f0d562080ba027ea4003a24afc8003c,
  0x1bf7c000408dfa8300002480b4080001d07fe848162b467f800d4371530018008086b3000250831809394002c40825ea3000188807004b438001e08001a5080055701a7fd0054080206500bd848032118d30001c08017e10020e88012080065b010eb4800e48fcf800286b1258001e1ab3d4003008033f105be0c8050027c1400660805b190031c080420801fbb000dfc80660806073004eb0802ecad91c0018071964004e080001f17e0f8800e08183970008a48046080e5570002a080ae08389f300051c807e08075fb008178846871c3b800420a6dc4700000c802a080011b080026900fd21002c0242380022080179f00ae5481220800527d63b40803658d1740172080089f246db0804408059750004d8801608018df022b0c82a0b9fb14001e08061c7002640801a13f84400127b6508000c0800a7b61ffd0800c08006c5b1ecd8801c0800eb9000f0080320800b3f007ea4801808005d52298348042,
  0x80100302cf64879e0828cf70000608024195858000e7bf5bc001e080020b2dd7c080160800b3f001c2c8074080013900d5d4803008001b700a39c80540813fbd001ab480a60836d750002b8800c0806d61000b40803221ebac001c08cb7400900800d2b00bea4806c061044006c08448070000cc801401f26400240827563000274801208039a10025c080300800371707ce08028062d900002080480700196c8012081855f0001b8801801a138004e080026982363c80940a9f7400080803eff00614c8072090280034e20320c01d808003014b6aa481f8097708500000c80182e2d74005c44d734016617e830001e02af0c0042158a30000e093a0c0024619a84003608002a1013c0080360805dad0250ac801e080161b00227880c609455c000a08000df304a58802c0a31200024080101f006658802a083f67100016480a00197c4004e08001f31689d8800e,
  0x1bfddc000a0804bf1007cb0804408013370028b8800c085430001203abdc0022080008302d5e8800c0883c1d000030805003035000040800a1f072558800208038c50036c4800408178d5000684803208004eb0c70a880b20813b79000444801a080013d2154e081ea095c3d90000248182081d9450012c8802808002332cf7a88014080170f0c52f0803a08006c50032c4803016650c01680800b0307a544801408000d305bdec80220800107068d0081d4465be8018608000e908002b307d6ad00029de8080060080b8c10002a8806c0802033000790807e080946d000644808a1942a000ca08006f102cf3481700595cc00ca081d3800600595380122034364001608000fb0183d88030080026b027c18805c08002e308003050306d100420801e71137f6c80060842f0100004080120835f0500022c804e3cd700006628a3ec002a0fa5e000960800c250f72ac800494d13c00060801d39023a60807e08008ad03da7c8084,
  0x5967c008c0ed7fc0042080107b07df68893cb6426000ba06a82c0030075d1c00060801bc501a84080165b03740050080003593ae7c8016080061f00559880300800df300d278804e08132830001bc806608002e7bde700802013bec0000a0f888c000c6e38ec000808005ab004774802408032170048f4800a0c4b18001809a548000808001334951d880040344a0001408048310006e880580803ec300439880487d3cb8004e08088850068648048080078b28e924800608016331cb240800c4f7118000c08026cb02871080ba212dfc00720802cb7004068800608004b1149f4c8090b5059c0036073560002a1fb7740012d661e8005a0821f530005ac804a0803f7d009ca080101c5e4000900b952000de96c2f400240e6514013a0873d6f00014881960800eb10068c480f00617c401f80c09b4040475fc7c0030,
  0x80099b001ef481988e40a403061c30c0002802055000182669400014a83b980016043fbc000c080819d0032f480300800dc9426abc802643b668000408000a701d160808a08008510048e4808004c424002a080011b01c13880281d18e8002a0805d05001b9c80121e31b000a20955bc00562b028000046ea828001201c5fc0008082041100040480221aa00000960801c2b0031a4801210d1f0008002261003ba0800dab0012ec8010087c3c002c0803a1f01d56c81900800ae5001764809807785400724b0df00298080b4e30037e0804e53dd740014080157f00332c803a6bfc5800600804307001968800e522ab4001003819c006c080033b070e9c803c02459400080800c83001cfc80043f3c9c001a547e50001e42762400ae08004fd178c788004080009708000b5018db1001a0837b890004348004,
  0x639d6801b003cc1803c21993cc000a080a397005790803211eaec001008000e501ffa4803208009d90058e88094126fc000b40801b3b1866a8809c08047230085e080c2a5fa6c0070080026507fbfc8030059a54005c08032ed013bdc80e8daf51400a8063ccc006208c2b3900004080660e09fc002a0808ad70002208048080bbf90090508046080050b00480c80f01d6cc403ec3fcde4006608004b1007a80805a08037ab0065a4802a084be930000688016086da5d000054801a0459e800400801fff08b6f8802404cb3000261758ac0048080172300105480f031900c001201e6d0002a08b81c9000014801e0d2fa0005a080235901a644803c03de8c001c1e74640048c87f6c0068672164000408002510df83c800c080398b0124448002a82798000a0ff6e40078088e241000024805c0820b3d000a7c80ba0638080426,
  0x80cce50031048012116750001cd5c858004a0805b4b00127c8006080cf790002988036080085f69f7048016080016f0800191039901003836173000280e22c0002008000a70b1a00801c08048590009d8804a044504003608047c3002ac8802e080035f007854804a08001bb00e438803c080018d00d82081d897653001ac022a980028083ad990002b880020800c9117cadc8072080150b273ce0806aab947400c6080c03b002c40802c08004250476c88048080c655000ec880604fe728001823711800a60c5b5c00080833e51000044836a08009350027a880746364f000be080029308006a10070ed002a0800241198c00807232da7400720800133080020900cac9000e0800335983b4c800c08015250056b4806408009857cbc248056080017b960af080720278d4018601da2000460800b9303b334800e08026b300ca4880700800bb70035e8805004e95800820800c5f0d6fec803608021f1006318801a081167d0001548046,
  0x8008cb018ea4824a569f5800b61d46ec000408535fd00009c80503bb34c001e228278007808044f9002f6880881ac4a8041043bae800227ed734004e085b5cb000288801208005db15039c80362dba7800083a1018003403fa50002c811948009a76aea400805a62fc001c0a3d1c001a097fe801c0081962b00010882940d44f0006c0805aa30015188036080004f080011b76407d004a665b28002a7d31ec001808075070038fc80180d4ce4001e5849a80028080217300220880f0080020b0c2e0883a80802f7d00d4b8803808117370001b8800a1e5a3c009e081e205000a588024c89a40001008000e32455e0803e06b7d4000c47180c002e16959000261445fc0010771c9c00780802291003aec84c20e9f100038080c2210007a08078080082102af5080480800b8dac4720800a3d719c005c,
  0x8b4cb0017202d51c00300eaf9c0192080701f000a98853a4304040048034f2c00020807fcf000200804e0a306c00245f225c0040080013d08001fd0ee5cd000c080517900ee2c803208002510061a080040808fb30006d8800228240400042c445c001e523590001a08302fb00044c806c08003d10800407005d1d002e3daf88009e665d2c000a09a44a90000188026080261500e36c8066080003b54e800807e0844ac0390080006108000bf031f9d001c080187100759c80d29bf8f80006019a04000e0210e00096091a44010601e348001e45a3bc005409aaf7f00000c804208000711e3fc0803e08182710005e48078923ddc00348e7f34002634e6e0006c0813f070004d8800c080002f2319d08136080a29b00048c80c81ae72c00a00800101080025f05b17d00921e70900006051b7400dc6137ac0030029544004e662f10007a,
  0x11d60c002a78ee380024a4dd5000120801127001884800c08004cf58479c8054084096f0002f48006a2e5e000500800301269e40803608080c9001714800a3ed6c0002cd1d7780004080010f1705e0804808614ad0001b080060803b3900d854802c0db6ac009a0810cd30015d880480800257009a38830008017bf1b9ee881ee1ada0400de0800d0f00ab1080069a8094000ac657f00048616ce00006080350900888c80180800a39063e64801a5931b00052080082703404480f80852ec5000094802a080c365002a088004080067f08d48080c8080e4eb0002b0807609930c001208089c30001e0802005daa0006c106f5800e8081c5a30013f8802a08034910007d480420529e0005489a67800300802b4b005088803e0b87e4003008021950bc074804608002dd0a335080500800bfb004e10808a04897c001c70eabc002c08008339fefb480520800af304372881ac,
  0xcd86a8000c0800053031380802a0800061b0d1d480bc080730d0104148028197f1c00c608002650c6708800e57208c002a0801a5104fa488040080429d007188803c08004d56b4c90800e0804577002cd4805a080189b020ba0808e0800a81188ed4864a087cc390000b080a0067650009c08001cd00c5588014080e63f000730803645a3b4005808000fb080079f01785d011081a6cc0030080e90b00111480240260ec0016080037776d7c0804808021e90017d080260811ce9001414801e080017526bad880040856f650000608096080386f00266480567d0c08004608004ff02b3a4802a0800359028d588002062194004e975a28004602019c00320803413000928805201db4400080807ded0007f4801048d70400ec025acc00780a8cec00546547f400ba046de00150d2a280033649a8b400520822f37000210804408007b5103b6880f6080b3f90001648366081c5e9000ef08022,
  0x8034190039e48012038610000c08000a777c748803008000710656288158080023300d1c885d008023d5000f288070080a6c90002b8803e3e0c3c0018bf4e5c001608014330020d0801e0259a4001e1b9d38008005978800063c42ec00404a2efc006e08002d708003710255710042080075538d2fc80460ea720003c08052c301e018806c08001f7044a90800621147c00500aa5040016080055d01aa1880480800fad070ba8801a080b9d100577480105caa8c004408f34bb00002c8142080011b080030508d34901e675caec002608fca7f00001084f808034d30008c0801205020c001e0802113006e60804629c634000e2e9688000a0801945007584801e026c58000c0800d810ab2d080c80808c3900044080300805ced0042a080780800989002230807004df70006e08164a100018480300804219021c1c801c05805c00300804783047ae4807a589eb8004e0804b490428e4800a,
  0x82ba41000c1481e60804f8103713885ec080044301da3080b008004c1006770801608004ff37fa1c8038081d41300010c804cc7a874000608007cd0d17908012080078d3bc6c4800e07b3d000a8132400001808000b502ffb0802458e41800160896e2f0000e480441a624c005e08005b30743b88024080065500be50806e08018d900e6b48070080f2b1000a5c8044080024101a7ac8030080485900155c8016022b00006612d47c01140800067305ff4811404c07400869eb0b8026808006f73db9d882881f90f800bc559d8000160458340002081cc490008b080600800f290023f08052033b4c007406ce5c003492b314009608005c900f870800e07e6ec002e0800029080008b13549900666dac4c001a08861800400779280008c75f88000acba8f4008c2e6f94009608003d739f850803a0531e401800821b5700009c80740803c110015348160,
  0x44a0c0176080476f021cf881ae08a1bc0018081dd250001748036080b03f002790807808000bf22f0808030080006103a020800e112ea400180803ad500b884807ca7ba040024087b0af00018c8042080016fb7f0f0802c08000b51d84a880180802dc5001a08801c08009d994f6b0806e08b42b1000014800c8322a400420815f2b0027e880460a5ac5900000c80660800d0f25e180800e03fa7c0010028f14008029009c01720802dd30025e08068080003d0800071086351030008358af00005083600800329025c90804c1bcfd8003c04bb4000b408003b3ce8d58800201e29c0066386f38002208020ef0351cc80360801b650af9f8803c08101870002a0803c0802d4d000a988006080187f01d3048048080040704a4fc802048b80c0058091c02f00003c8014029b1c00220488d00018080070906d44080140801f97001208804c4e3600008a091074003c080091d0e369480020811ba5002bf0804e,
  0x80048107b440800414122800a2080035f0078cc803652eac80006080549d007c14807208011c30ee30880cc029a000056b589c404740801cb71d1454803c04a644005e025068000801aba8005802cc58008408076730060908078463980001808027c1000e70802601a52400706f2ba4001e045d3800ae08024cb00699c80060803199009180801e0809f910008948036090b56f00004880020801ea100ac94804622e8b8009008063c100031880aa495e0c0042081cb49000230807c2bb6a800aa08005510064f4801208004b100c6e0801c7ccc9800800de36801d80804bdf0053e8809e0809cd7000cdc800a0801bd900544881460840d6b000434800490afa404d00953e4001805605c00040802327000bac802415d4dc0008080cfd100244c80be080b91d000948802003b878004c080207d0019508008080010d08001a50c8f81000a0805c6f000264800c,
  0x802309092400807a0198ec00ca0810c79000b8880180802485017e9881fa08394670002ec8028d9f20c006204ce4000280800be1035a308014021c0800480801aa7002bd880a62d83040126080007f080014b21a8610014081456f0007788094080067f00d230804e0801d3500558c801403b9fc0016080038f02af60801298010c00ea081bc610000d880380804603000d488040080085f00289880740806db100b810811a0802ae3049784829e01f6e000620801369002f6c800404035c0014080034701876480420bd718005408232bd00080080100806c2b00ae608018080faed00405080122e0434002a70a35803b61c543c00ea20c18800f65b95040108081d81f00077c80360800a9310e6b080580834bad0001e08032275254000a33d3f8003098ffe8003c0810b130001b0805c08001af0e34b880842e6550008808000fb080024100e7c1009008007bb10a8e080440cf058006c,
  0x91e83100003c80204628ec00780801e71003694803c080364f01271c804808010f100ab948018081c7ef0001fc801001b3fc00063b9700001271ad1400841fa0f400a8068dfc00a4393e0c00343104dc007e08030a300511880a2080ef9300095480420803dab005b50800218accc008e0e6f70001a2e282400d208005db0077f8845003ffc801fc7069800020080006502834080e847f7f00068080064d03ed20800a0800f5b00651c80c202912800c60800a85081bb4804009305400963cc570001217928c0050937084007e08000c5019df080060889cc30000d4801e08016d3276a8880541d1160002205cf4c00120800a13002418801808421cf000048804a0826053000214800a130da00006089309d00006c80120800959027d5080440811e91000208814a08007e1055924812608011a7029de8824008021af0007a8801c7fb5100048,
  0x29be180008083b39f000128803c3fe750002e57398400540800f7f01358480241c9cbc00720584a0003c0800683c84888801a0808341003e0c84ec1ccdcc014805ed0400bc0800115855b74803a0800eed05c9a080020803745029c84808410e8ec003a7ddde000ae08005931b020481ca0363b0002801c0e0001e50b494005c0853b4003c0800469080068500461d0012b1cc70000608004bd0b99d4803c05b0c4001008083b90019a4804e0800a57049dd080122378dc000c080993100522c807e0800ec3004d88807e025674018c08ae42b00003c858a08005095c7e50802a01b5bc000c080029304dcbc80100290340050b430dc000c08a9c5d00008c801e08000a308000ef5ce811003a02dbdc007a08001e7032ed88054080015b0284e08006080119b001b94807008084ef0003548042080044503bdf0818808202750000a080180470b0001e0803e11000b448010,
  0x81ca470006c8843602f79c002a0800bfb02ea28806258f69c00180bbeac001808067910009d48024080060d0c17a48004059f340084080024b00fd5c8026081f2790000808054bad4d801fc080010d917ee0804a08ab8c005a08026f5074ea8803008008210022a88046423d14000c080d75700663c8012049170002a021d14001a0805d6d008188801c080625300b19080d808027e303d800822a0803481000cac81360800e8f4b33c0800c08001a5080027700e809004a05ee4c002403f6ec00040800c9500584480301221e4030e0801b230de6b8801e08002930ba86c800a0804c99001788801808017230147188020052cd802c408057770252808022045e64001a08020c3004b08807e126bec0082107d780024080017b037140804e08301db00018c8024080018d0159848050025a3c007808003a901055c810c0f5ff400320800b8d925f7081a4309c080034082395f0001208024,
  0x802e2d0028f880c008000c55647f880202c2088007808a720f00006880ca0f2934001808000a70800577043f75002c044f44002a0826a3d0002d8809c0808b57002cb0801601d5bc011a0812c8f00057080600712500200a133f000be0806bef004dac8044149e3400ac08000c10800373023de500020803a0300ecf08004080091d019a88808606bcbc004808003ad0c613c801c0806155011fac801e080079f028e788024080904300fc9080d801cf80015e083c3cb00014c824408bb70f00008480da10b4d8011404fae000ea0bbbbc000659098000ac0fa938003c08000b308001a30da43100300804969014a3080420f9bac002c080059300c02c80900801393001ed4808e8c80c80018166d5800901ff218003008000fb02a46880440800167501800808e08003f5579504801204ecc0014408002f52c67788044ca391000704e14d000500805f33000d3082141ffb180080,
  0x1e081c00140b8b4c0150080704f00064c800c102304008a08158c3001420802a07450400120803f3d00cbd88036b9671400640401940098313e940042080019101c3408054403e980022a92f6c0002080015b091ff080166ab36c0048ac149c001a905ba000dc0807e790046c88320081bbf900093880ee641a0c0098080026b00abf4803002cfb4007038ed340002167348004c080058102be00801808023dd0024308014034dd80052176904003c6d0c8c01ca08f36e900005880820b7c54003c0800a3d00159c8188276b5c013208000c79ac1f8801608bb5400201d276c004c09bba4000e0a3d78029a41a60402be198038004e06fb440034080050b003a4480120815bff0000f0801e0802fcf09153c805a71e26000780485d000c86710600004054e280018,
  0x801b7f03d1a880ca058bb40114080806500834c818808f54c10000648012122648001008002d7013f0880c2cbb29400061716380004650ee00042080413301a3dc80264b5dd000063261f4001008095ad0006fc805a02d7b0004408000ef0803d880120800641003dcc80040800dab001f748030106a7c002a08003550601688006080624b000654801e08000656cc00080840484c800e6080004f02f3d48246042fa002c4082a26300012881fe373db400e4452d7400c6922838000a295aac00240805d0b00a8e48024080074f00fb04802a093150002a62a8c4004a05af08003604bbbc001608002414ffb90804e47f5d4016e080049321b568800c0806fbf0003c0802c0808ed3003878805e081989500045c80020802bbd01dc68806c08039b3001570800408000c717f11880fc0802e6f0589b080180715e0035445733802160803d0d018d5c815c,
  0x820795000514802227f0f000562a3c44000a080010f0b60d080662771640030080250701af0480500803c1700c38c8034037f44003e329bc0001c080ceb70015488042080d9b50002f4801e01e3d800185eb1c8003208052b1008344808408664750000ac80d6b8cc80009608026ad028f5c80aa06740000b4080030116a8e880163251f4000c0893f4d000114806222c270004608002392a0d8c812208003b907f6c082e808001bb08004a3014831006a10a694002c085e94b00007c8028085b05100006c803008008f5004e2480aa03a94000ca7c97340014080011b00d90480100800049038c34808c0800cf70ee00c80160808461003f60800605178c000637c12800ae094bfc004278a368008608009d9048344800c0806d3f02056c800a08064f7003b10800c0c7ed8006087c13800ea19a28c02a8080038b0df52c800c06dbec006408000f114565c8146,
  0x8047c3000cf48006041260001806dbb00012080020900a9c4800c08003e5080051100f0ad000a080bb43009d2080323635a40012443d88001e0ab89c0046080396b0017708174080386f0188b883da080043f00b08483104e713400660805441004fc8801a385144005408000d3025514801e9935b00046080060d0024fc80360734b8003806ba380018cae68800420c4e0bb00000480420800eb90038908046084c90300003c80322d7b2000184356500012081bf3d000254801608008bf029b208018080025f005d3080540800a9306d638807401eb20001008098f5000180804e0814855001b3c80065ef9c800200800c6d0025a880820804e5f0004ec802016c0dc040802899400467294680212082325100136c8270081c279001a74812476677c004e08001eb0167d080020802653001324803a0803775001368801e2392d4000208083e70047688094c561f0003e,
  0x8005950028f8826a0e8a4c001408002510155d4804608006550f8d30800c08068e1007cf880441c5fd0003a088a28100003c80025569e80006047e7c00060fbf800012080154907f2f4800c497e640018080041b010b34826e08001330226c8814008001370800191014b19007270784c0012358e1000120720ec009008007cd9c977c801e966b900058772c80000605619c006e077ea8007e08121cd0014748082c92538002c194bc0000409f1f8003e080468102017c802e08109e70014a0806c1d4918047a0800a63c47fdc838432d18c002c433634000a01fe60003202e8dc00160800665be4790800c080115f0317288012080002b0908948012083ef2d0001b080144bf1a8008e0803b810034bc802c080c179006e748090085ed1100005c80061e5ff80024192620005408003ad0b4188806c080118d0f99a0801608004490d836c8044,
  0x800dd34c2290801e19fa54003a0a4280011408066c500cd08802009746670000288018069fb8002808000a701e228804a05dd6402040bc5dc004e47836000d8034e5000164ccf5c012e080910300806880e404592000dc080026b00dbd88048080236b01f66880a8028ed801040801ef700884081901462200054924a68005a08038050335ac80740800ffd326554805a0800119a9cc48800a08006ad009f9c801e08017ff016ff880140800ceb0bb210800a0804c2d0027248090cc19d400120803d19001308806006f198005a01c7f4008408021d7007ddc80260804c73014530800401b108004e081a9bf0003fc805a0805cc9001428804a08e11df00001c804608033ad00367880920800a9f027b14801608000a702caa8801220b9bc0002031c60002a229e1400183dcd74001601ae50003201bbd4007208026350948c8807604c0bc0282,
  0x37647c022803e5a400500804ac5003e3c801e92afa0002808026c9000bd08030080026b00d710802a08086e900153c80140800a6f04caec800401d7b4005c080392f0011e4801608001df011e38809216fe9400241a2cc4004c06bb5c00080817c5d00020c80167f951800c8510dd800b40800b89732490805808001151b91e080322305340040af4d3c013e0819e31000f00800808020ef09b3f0807851a000002408001b101df7880c60812235000e8c81d403445401f2080006d03cc2080ba08260d70000a482e20800035080013dd76cd900120800985476f6c8022080d783002700803808267ef000730807608002e3105fb4800c2e647c00b404be4c00124d3400003608001a3012a44801e3c52c8001e08053db00183c800808024b50439cc807c08002a51b870c801404157c001002763c00fc0801c550e1bdc802a08000e3080024b100c81022e2c7ad4004e081948002c,
  0x62e5e802b02c16180032a85a5c0064092f13f00003c80140d7a14000ad43af00018033fc000303fbee000420586d4000c087eb6300003c801208000e316a6a0808c0871c6b000038806608002b3008ffc809a08010b1001b7881227e8f2c056e080127900514880066a5e64000e0802da9004fc0801001a5e000080816235000250802e08004a93d2fcc810a035f2000a808006a30ae370802208000c5080015d05ff7d001a082d79f00096880348d987001520954bc00221c4178001408a920005882d070003622425c001e080041b2b37b8800e08083330023fc802208455630003d880320802b9700075480100800df30046bc80245e551c0008306b6c00060232c0002e96f05400500801e2b001a9c80580800b65007fa480200859ce100029c8010080e369001c5c802a08921e500006082f4080246b00a338809808003050782f8810c080014b3742508252,
  0x3b810002e08017b30015cc8008080df4b004b9480480800241721654800408014b7000bc4820c080147523eafc81e0080033d00cfdc823e41ea58001a08002d71498348004242f1c001e0802903001aa0802a08468fd0002ac804a080233302c31880ac080042d09e520800e0bb30400120800035080003b988b210238077b5000141b13b800520806989006624800c08043a502c124801a080048b1592088054138a7001a401d0a800780805f3b00d0b88024080473901dab08004080bf33000d0880600800355027a38801e0412440062279b1800640800eb904bc608162080032900fb64810e0801e4d000a8080140828729000bf88024080038b010ed0802e0800cb390e5ec806208001a5015e908028c91e600024080f23b000588805a08027e3000f2481be07a3680058080013d080061100f3a9009208018710111dc817e314ef802d8019fd80060ba49b800ae08016d900884c800a0801b7300ac98802c080571f00c92080b4,
  0x9d8a3800241cfd40001e080002b08000957bcfb5000c3fc984000c2e91940056082d6250002088022143b2c0086080191b004148802404e5f000d00e1b1000480853b4f000060800e01b6140048080cd8100094c80520803b11006b108014410278019603c624020008053ab0006a480a85a4b9400a2093c003000028805e0204b40032080b26d000e1880c469a5000018080019100f99081220802ccf02b67c81d20bdfd800502220680036088820500001c80766a15500008080011508001cd059f6100180804291005e9080b2080015b021a2c800807cdbc001e0800e7d04010080461abb840018080c7d500081c808a0817a4f000ab080800813427000410811a0801fe7001c548028024774007e0800cb5569670816e08d8535000054829408013ed00ab6c80240809215008d54800202d7a0001c0877f8005c0f2570007808000df041d80801005f5e00038,
  0x13adbc002a081f10f000358804c0fa530004808008230029408030a45da0005c083ba9b0000c880ae08542ad00009480309ef164000a08003a9005cb880c0080022d0716e880720814b7900144c802a086e8a50001e0800e11264c001808007570854b480280802a9d00462c80847d8ee4001e82d3400012080055100b9c480b0494fa4006477123402ee05506801400b1e380006319ffc000c0c037c00ac37287c00120897aa1000018801408001150b5750808261c4c400623384e800185676f8003c407420007c17db28001a081018100023c814e081d107001848803809ace800220805a1f00894c80782cf79c001e1445e8001a0803599000d048010080975b0030fc800e723178001808001cd0800617008a59008e52dba400f84c037c03a208015491da2f8823a08689fb00014c807c046dc400262066b00004,
  0x1b8384027405e8cc00cc0dbe64003c0805d4100ed3c8066080109d0f3e40800808018c1000a308048a36c60007e0800c737244e4801883bce40054907bf400165353e000440807d9f000d1880160801549053dcc800e080d3c9003910801c08005db17b8d880c82f9a58001008000e901bd088050d6d4580010080728f0001f8807e02f10c002c171494001c08536b70001d482c60804c7f01aa1083ee080823100780c803e082746d00048880400800119795d088038080011b4dcc68806604fba400060800e4b01e970804c01d59800da20ec9400ca080b303008310806e020be40012900e3000283ba540009c3cdab80002170f0c000404e18c0036080028302c07080360806a7500d29c8044080154100143c803a08007133bf95880380e4028001c0c180003e003074001aa081c4a100085c823a080cce90001b8801c04b8400002,
  0xedab000ec08000a701731880548c6330004620d3b4000808c66ad0000748064080d1b1003204804445563c002231f62000500803f0b05b600803c08005cb35fe888010080f425001c98800201a42c0076080f0d900214880d4081350700077080640968ed500001880082e4528001e32fb040016918b70003008010a30b08b0802a269b440002081b29f000188804c20c4c00078080009d08000b502b11100262766bc00cc0800e5d65d7b48184052bfc00200802429000ee4835e3070f8001a080059f0460b4801e08008ef020fa88082037dac0392081012f000710801208010bb1c4ffc800a21d2a8009e2430c400160800949149f7080080801a23004f608028100001308000c17299310032137914005e456210001226cde4006c080cfb30049d480020801bf701aad080120decc40036080011900e3608018962ab0002e9c9aec021c080074f0093cc84ac,
  0x80047f00640c80647ae29c00386cea7c005e080122900ca2081b008001f345f240802c103c780012080067f0053bc819009ad33700000c801e12dd58000604665c00180efae4002a09e38800540802813035370853c02c52801c606f12c000606a9e0001808003a13b3d908026085800d00017c803602e1d8001833ca88006a01fecc00080804061000b8c801e08048550027988006080004f14564c800c3a2c94007801edfc0048414ebc0010065db4003208022730446c0808401a018003a08015250405b480a401df2c000a19c818003c08021d703123080261db3ac008404375c0058194754003608004433ed9008180b97c00008608085fd001e1c802406037c004809accc00ee08011d70135c085a2040c54000a225588003e3363ec002808003df0206c4801a081bacd001d08804c,
  0xc435c00260800e8f3d5998800a03f6fc002436a50c00380b7af400600800f95001054803617b57000880800851008e80800810627000282562600024081a94d000288806c08000ef057c00804e08001f708002ab03951d000c080006d08002810c243d006260c638002808005cb096438800e30aa8c003c080dd23002354806c25a6ec000a104cb8006008017b300e298809c0800dc90015c0803608071db00035480de080ab050097688026049cac0046080fc4f00114080922533c4008837986c02e4080136d34fea486120807f870002e0802408128050002a880041a73f0004a0801271005bfc8064080263b006fb48002170ed0000a0808c8f0001a4801408013ff015bbc808a0964ea30000208016081ca0300012c801e08001cf01e258800e09424400040802a4f015e4c8048890d3c00540b8e3c0018354f3c001a08007cd7cf6a88012080f563000464804c08011ef116cf48014,
  0x82b40c001008412a900039c807e080358d0016f8801808028310441488006080035b41f0dc815c027654002c0801f7b00244c81c8209b7c00cc100124040804250c01980839faf0005a4802a0fd690003a0800565012c6c803e08015d70015a080b2080f4bd0013bc8006215a30002a2084c40054021d440012082641f000750801e662a0c003008016db1eeed4802c85ff4c004c080030500ea2480780805c1d00477c801e0800115012408802a083a71b0004448066080073702df4880240801b55000ff0808408003013947288024080f7ff0038a0806e080013908003e502db0d000a08003adc790b0806e080009d09357480780a079c01320817905001a00803a561a14005a0813a57000a38801408186e50010d080101a7690002410000a7167058806e080aefd0027f481300800dab782a0c841c1700fc01d8149dcc00d80800c91193404805608029a700f338809408001c99faf2080120688bc0054,
  0x805a0d00197881b6080aeb900028480480800c910044fc8028025a1c003608011153b25c0802437543800501dfd5800acb49f00003e0808491009aac82c222a100002a0b543400f008025ab04d34c803008017f30014dc800c08343d900033c80120800d1f139c508068bc05a000060a21ac000cd50b5402fe65c1c000f20a2ae400160ed8d0001a0b6c3c00248a772c001008c22ab00003c8020176e7c00340800347054e4c8006080043f0401a0808408002ef4bb71880a808025cd046ed880320800a13010cac807c2bb9cc008c70c4e4021608a278700009880285180b800560800eb1001b3481209600ec005806fedc017002207c007e080089f01f820815a080041b06705c80260c7ee0005208026c9052c74804a01dca8008a0801f970062248010132f0c000c2f978400140800199031d6c8016b22c48010a,
  0x8001990306b0802252b72c001e08aa500090027990001e0a3644d00000c802a080305b00096080c608002e70b211c80b47fec6c003208016130013288016080028300cd1480260a0262700001080a007a7f00036277fd4006c080090703177c800232dd4800520f4e5400f008000bf01ef0c809e080025f08008290084b9002e1d816400b002bd6c005a5d551804188dfeb8000608007550028bc807808018b31cdc4c805608587330000408024030e080004100001f08000495ec4110018097440000e8474540028151f8c00aa0c4a8000ac0708a8029407f200000e080f60b00352480160393780014080010d2bf7f0804e08b93e100001c801017ad8c00320803551000e50802e080374f001be4804a080673100068080540512d800960803109003d24803609964002ec08082090034f881100807169015cc880640800251767580802a2d0ef4001a,
  0x800295038d4c804e0243080010081c2650000d8804408000d308002650c2cc1002e01f2e400420801e070007e08014a03f1800300d43480064080005902fd3080e603074c0082939e4001560433d401fa01e0a000306f6140000626095c000a0800e8700b2e080560800335218504801c76061400ce08001b100b7a0804c0800a810066a881bc080064d23b71082e808004cd243cc0806e02d40c004815e4ec00220800dab5b0e90800608949a500003c8002034f00001c0b3088001218288c001e130338005c0802149000af08036d200bc003a08001016fc5d080e695bf0c03dc5723940002028b98000c080018508003a101f5d10018084e59f000100802a4b071c00f008012b501a89c81567de8e002460800a930f892c8036065948001e826abc00220e6088002a080037700903c80c608179fb0003d880600a9ff8005c,
  0x80b885000c9081982473e0019a080244d07321c808e15df50003ea8934c00e201f950003c09904801f808011390056e88030b99b680002080854f00d6fc801e790328002e080215b07ad3c808a083467b0001988024080033d926310800e0402c4004806c19c0036040ac80006080044900463c800c08edef500001c80666af9e801da0820ec300041c8124080059505391c82f00817eff000194819c08142b5000114819e0800821049b788032779b54000c01f964003a0804bf100445880061baa7c01043efbb4000ab9aae000380802225006b3080180cc800002e08000a702b9448068107eb4002229b830000201becc005847f2ec001405b42c0096080004908000fb04f329003679b08c00426a676800b82451780188079b2802081294c8009c08010251284f084441463e8003e080289f093e748024,
  0x801345022110801e0558cc0030080026b05e64481ca08024cd04fd8080e48cea9800543fb9b0004c090fb8b000018802c7d7f200064080116f31f06880de1d9bbc0152646d7800c4080003d080009d05bf51009c08016db00ce28804208069b301d40c800e1813a8001c081193f00012080a82ad230005a16ad3c0002081826f0008d880840519b000e296cd8c00bc0e2ccc01f8443e5401fc206afc012c2b73ac0008081640f0001e4804008145cf000324800803221c00161418b800240aaf40002a080003d06a5548030080012508dc3c804a0800a93048cb88114025ff000044beb380110080307d001ac8822c40911000f20807ced0007cc8046080096b024f6080080800905039350803c080c4cf000c08800402bd1000a80800709002b80801a080955f003e0c8018a87004000c080022d01351c800401f3bc000c080283d00486c802a,
  0xa611c0002187190005208130ff0000e4800e080c317000dd0808405cd2800180524a8000a08034010130448152032720016008000833ff420808c085d487000038833008006f1002c3880d208000c7080015d05d67503ac080277701296c80180cfdbc00560800355005b90801c01db6800020809e510095ec80180802273017bcc801208001e7080033b027e01001c0827c2500061880680802e390066c8800402e650002a0800c7303da7c80120800853242058800c08005f30358e0803e187114002e0800fad000f18801e08005932ec824801808089b900035480020800da3024998800a080f74f0002348096c4b04800e00800e75098ed88124080164f049c5081b20267bc01800803dab003ed4806a04a41800060ad19c0054080397d03e61c80262b6d4800be34b42c0188223acc004c08014e701f0a480080a13d400360808cf3006c58801608015cd000c3c8024080017b04a22c80bc03376c002e,
  0x9095801181417c800121afc34008c0835a8b000244804608006551975808278021a30014274da14045208068ef001f188030080013301b72880060801d53000e5c807239fef8001e04c21c000432de7c000208980dd0000d0802e3751a40068083eabb00029c8058327dec004e10000ad02ce98801408017e1001090801626d5dc00028b670000400e5c80009016db20001a081efc100034c80700e9cdc00440800fd3000eb48352080236b095ee0818008054fd000a2081fe353d0c009208009fd02050080069b3164002808075e50002f48068c81e74002804cca4000e0800943d0d4b8802a3b0b04004c0811c71000c6c80843edda400020b72b000308c551000060723d400180f2e64002e14f088009cc9024000800800133045940800c1d4ba8001c080b7d30010b0802a083899300018c8024,
  0x2a41a000120314dc004e4efa20004e08000e5080024b025cd5000608006f1003858800e534914003c0800f0d01d9748034080022312800480fc0fe67c01b8ba7fdc006406ae5400fc081675d000cfc80ce080325900f6b88018025748004c0803e09043350801408067c100570880306b4ff800040620a00006809dfc00900808f590001bc8062080006d08000a70381d100b20805e270004a4810a279bc8001ed16b2400a643797000c61a11bc021808001850800337036a6d00100815a57001d4c800e0800c95005d088030080a2a9001198813c16fc2001ce05dbc401085e6bb4014008c1ec00b205b0b00032080022d007c1c803c13cc240030136fb400acc991d4000c083387b0004d480380800c5b00157c80de5bea8800123ae724002a08002c50061c0800611eb040064080030111d09c80dea5d2f0003604236c0026,
  0x8005114319c4805a0fa350004a080315d001f9c8096080094d01b110805a0e97d4001e062060001e02df7400541706e403220804d4100055880e408005770d58708012080019908001cf0850d500c2080277700d0d880d62104a4014c0801b37000a3c82e20db1c0002e080615700336c80601a5f2c000208dacc90000208094b2b858004a086bb8d00021480181a83ac004c0800aa90024e480180800f6b130f4480320815d57001f888042587b0c003a0802b97005f708056080041b00961c805208005650bbbc0801e08c4cab00003c804e08007610f04f880660806d0d000ce4805c0b96b401860501c8007e1fa59c002208168430002e88012080300d005f648068080098503f04480784bc8a4041e0800329006f788032789b0c0028081139500188480180800b110b7ccc801e83c148001e1f041c004415e1a40022056490005a05187c000e080e5210001008010,
  0x80004f080006b043621004e080017f0eb0a48048080f269000ce4808c08009230042f4804e4d3e400048d6ebb0023e02877c020c080d837000124818a080023b1bb3e8806c08005bf38d8d08054090c9d900001881205ea598001e0800ab500776480560497200018080138b000f10803c0801871005048805a0800e1700b294807808cbe1900001c800c08009f701dc44807208021f5008378800449e1500096272c7c000c08018c1003fe4800e080008908000bf02435100540afe9e500000880240800a93006940804008008dd1bd4408066080c06500057c802408027950379748062152e78000c080843b004150804008001df00ee508096080028101e93c82ca0c3f9003740842f19000278800c0800481008d50801e0803f4100099480120800c1100359080a0219a50001e080f9a9000594805a617700003208020b90007c4801001a04c00022e79080016080020b00aa1c801e6cb4f0001a080050b472dbc80240806e3b006ca48028,
  0x542c0006624e74402d00553fc03c4246d2c0176080055d3489a0802e080f04700014480240800f4703035480200800bcb00f9ac803425e7ec001a0800b990109a080ee08064f7000a5c805a0818c6b000570800e080351d085024800c080028d0095bc805e796f2000180800347044670800c0800b7b10a53880060802dd303573c800801d774000a080116934ba688084080017508002690131a1006693f9840032030d300070198510000e0b6e6400f6180dd8060c0e41d000a0027ed000147f0a7800c40b0640000208045bb028834800a82ba680036080017b0eeb0c801e0e340000243400f8002a149cc4001208001d3015540800c01a7d800060800727011484800208000ef098af8805e0801cc9000aa4804a03726800820800ae70063b48002080285d0044c0809a080e35f003834802c0800d3f0657048066600158005e080033b007d048006,
  0x45809c002e102ee800060800373564654800e0821277000340801229e75c00480802329019b74800608072fd000500804e17afbc00b8080d4ab00078c803008079d5002f1c81bc1e5a9c01080bfcf4002a08075f5007968802c0802b7b0055608028b911500036097a4c001a043250003a0800053080047f05052d001a114fc8003c08021b300d6d080703f2370076e14ba9400c6080a29b00034880142481a0000c08022ed000f98807008008a51c3278806c080089b0a743080b6080049db13bec80540808dc5006f7480049ba54c001a12064000466ad64c000e28b1b800240800841002830804c0804339000af8803243972c00120803c97005470800cbc3fa800121cf184005818872400200806bbd012d248006461048000a02d5c4002045a2f4006c08301a90000d4805a0865da3000088809c32b4e00054344588003c,
  0x19b418017ab776cc0144246be4009a08020c50183d8811c08009c701b1408028080eccf001dd08098080004908000530c1b41000a08153430005c480240800a39ac245c8054080ce7d002004803003f3b40008b9d8a40028080457f00146480540aa79c008c08009a900db6480040800aed001a64801a0802795004700804c939978025a08001af008d94811e741c18016a0802947011cec803c49f96c00f408028bb043c8c80749da38c003a5905c8000c33e910000e080d7a100013480b28a81f0000225e0bc00100800c6d225eac80540444fc007e0801b47008688802c0804087007190803a89ec4401682c802c0210080158300585c802608010a500d780802a0804229042d9c81ea0817d2300016882fc08005651386e080f4080bfb900a878801408033c101c7308082080031d00659480200800b5786e8f4804004a184003808004e1009cf4801c748cbc002008bde40030,
  0x44c1c00a208001c1454a70808a3f050400cc08005cb00737481b608027d1008a48804e0bb11c0002320de800a81ad84800dc08051970116d083f80822b830002e0800408000259cc8e8801808002e700c2b880bc0800e9b07ea9080c608000ad08001b104cf9500060800a990047788064086a00300003080301ef4500026080132d0082b480a801dfd40180b2cd74001c05baf400260a1648d00001080d206be9400240802bfd0008cc80c40800b7b02f634807208001c921d578806008013f31c29d880120f0bdc000c0fa62c004808017330053048152080e38300138881441180c000ae080280d00c7e4802e5ab2c8004217a8f4007208b0e000ae04a4540006080215f001c0880061164e4000c2c7aec001208866390000f080ae0800bb900351c80920309d00028998d60002601add400d652daa800265e8cc4005843628400c2,
  0x80352d05efc480ae0b75d803ee08b45150000b480b4082c34500021c803c1528a400a80813b8900129c80660801bef009150803c080078d00241881e801f318000c0802f05003890802202eb0c003c08072e30157ec800e09d9e80078020248002a0818451000604805e080006d02e698c0d808002ab009498802a06948c009c08001c9016c2c800208030010025a8800a08003c77acb8c805c555cac002a081a5c30003088030056b4800a2bf2694026a4383a0028c08002f508cf58801a080c3d300274c800c4a140c013808097f7005c0c83780816465002d448030080f0bb000b54800a0ee188000c0881d1300003080140806863001be88048029cd80022224ff4002c0802fa5000c5c80d00819a2700245480120803ffd01f1e8802408045050082b08018080012501f5c0807a0828ac50001f480e808008c30023ac802a45a1e80030021dc8002604566400540a5b3c0040,
  0x2e450000c0800dfd2f8558807e0803509035edc805a04604800547031200060081a2450003a080400813caf00036080120800301010a7c800208307f10000588006226ae400b8080224b0080dc829006ae74024653327001ba01d4b40002142c7800420bc49400720819495000e9080120649cc000c093a02f00001c801e158078000a080338302fc94803816e0a400ee34051800060806ac100bb14801e080149902a51080140a3c0ab000008801e458a34001c01d8d400060800d030cb418801a0c1388d000004807c09ba65500000c800c0bab9402160800611003798801e080bf8900048c80502f822c01de01bae00050c8c60001420801e2b0d592480e40808641013014800218eb9000361f3a440004084ced9000084802610b350003c080016f0547b880283fc078000804ac7800ba16591c001e1ae1480042,
  0x8527f300003481960800c0708a600807e081135700018c8042080002b92a180802614561c025e08001f306fe08818c109960016808016eb211c90807008002771234b080300810efb000c308012081032100015c800602c9a000120261b4003e080b005000680801e0596840006700eb800820800b5d5461a480780800599002db4802ccb44fc00d804b58c00a01926fc00f80945c4015084ab74003608209cf0001008150080118131c0a080a02a2520004e08063c501050c805c04966c000a0804a810020b881d60803daf002d7c8076080058108007570029a1001a081a0e7000214801008474ef000174806c083634d0000848012080033d015810811a0801981001df48246080363b03e4f0800808184a9001100804c019818010a2a7e7c00280800f4300474c80a43c6794004c26826c000e01bb080112080015b08002bd05d90d007a4b823000b8a19e8000060800f6b0065948092,
  0xb99df00278080094d007c40807e080013308003b904a34501bc023f54001c080125f0011dc80060821e8d0006d880200831a7500093880c0080015104c598807e080049d012de48028080006508001390cd4dd001a080121d2e3c78813654083400720800841001f3880601c750800300804e95016de8800c080006d176040807808005b3cd5c9080120800a7f00bd84804e080032b02cf10813892c3a00110210280005804aeb0005c080036d00c44880240806f2f013150804608038e101296c804e1f9b7800980eae480336080094f01888c815c0807a6900042480722853b0005a08008dd022e2c801c080066541c3ac8062080334700d34080400803be300054080420802e2d04581c801843cd040054056de4000c080403f059f4c807808011c3003804802c08013ff0ff2a480220800a310504c0805402d198003008007550056b880320247340004a53f5400306035340272080114505046880a69990b40008,
  0x4b458004c08634d3000060806008007130a74608050101180000606ece4000a030660000e08068d700197c8006100007f0da098800a0828f810000b48002080120d27f0a0800608003970093f4805a08031730006a0807003d680000e9dce04007e0800a1f0e2b08808a282d840028080468b000c9c801408050d500202c8042080194901a82880102000005969468801e038d9c002a0196f800b008515f300014880ae0800c2508fbb481a21314d80050080028d020198807008049690050e8806e0a930c0288086c91d00008c80ea255fc803b208010c9149fc4804825b6e4005c0a45b400120533d8001c08008ad8ff8e0803608016190c74c4800e080134909c54880a6083286700024c8006080909d001680800c08009eb0095b8800603588c001e0800dfd15f1e0803215ca2400e8126ccc00140802f83017494802213338000360803847003954805a055c200018,
  0x14e2d00034080a4630038b88002043f4c001c04bfb40020102ac400280801e010898ec80660510300036bbe78c001a080018d02249080b4b49dd80010191928002c0812efb000f70801c080fef50012d8800608310a500087c804a085462b000038800c924700006aa6953c00541402740030080d04f00015c8012081fe1d000f0080b408000a7080025117b309004408007e1002b108040103b9002b201a2a40686080477d005a20802a03cd1c001e080038b087890806a08609e500003c801208030bf081288801a08a6340046b2fc68003c2060a0000808026c30041b0801c08013df01cae8803c08005cfba0ea0802628f2f400220865497000210801a08153d1001084800a173418003c0800029079530806e08de74000c0a1bd8b000014801e08025190d0ca0803c0807e050020a88136080010d080015101091502be080001f08000a3155dc100a2023bec05f4080009dabcbf4800e,
  0x55a3c0058080383300b13c805608006f70080c8800608008db0075bc80540a50bc005a100002b080006741b161004c06da88000e080786100070c802408077d500049c8016095fbb1000018800602bf44007e08002516770d080121e1aac002608001670fd0c080640a2eb8002c08014330033a08150080001f0a870083a00800089066fc08308080f227000c70801c100004fc0b9b8803002de88001e2cbe2400a40800f4f16508c805a493be00036a6dce400520800af301167080080830db5000440804c33a69800080bebe800780800dc70068a880a008016eb0860e8809cd20b7000de1a9604001e0800869002238806608072cb001dac8008083c76300006480120800aab0032f8800c0802b4f0055a0808208003550081248026994db0002805d900004a080018d0173fc803c0b4184011401a9cc001e08014a12b097082640803ad50007588396080d6c300113c807008ccef500003c8026,
  0x4da9cc000e03da8000781c621000280808b130018c0816e081749700030c80d40ae2fc03780577c400940d1d0c00740805d3d00028c806008022a30eccfc813e080118d1fe88082b20802c6900335c8004080222b0957fc804414602c000c0801471004714801008016e502cd54800c08007bb4165a4802a0808c89001ea8801e6750b400a819cddc00b408000670ae81c800e0244d80004080076d00345080060999b3500000c8030080089b01044c802a08004c703c57080060233ac004e080015b08001c115d669017c0949509000010810608018c1083acc803c081350700092480183188c4001e08006d3004c8080240800035080061707cb79017a0bcde400240d3e0c00a40801343071dbc800c0805b9701d5c4801208b198001eae0734000615d7f0006406a99805ee05c1cc002a0803eff002ef880140803f37009f5080300800b15045d10800a08fd64f0000548080082514003c,
  0x2b0b00008084b58d0000e0801e0836037000044803c036274000a0281580134074270006c0a17b8f000008805a020d44000a0d4b50004237b33c01f4087561300002c84860804f750008388060b2c94800b461871000481000007080008b93bde10102080dd0f0056e480060722f0000411a0d800608aeec8001e0800265080065b0078fd0008080160f278344802e080017f0278a08036080c181001c14800204bc50002e08002510758dc802a04dac0004e34cbb4000c080962f001d04800607c680002c080a86d006398804c0815f0b001d70809608012cd00816c80b47397c40246735e1000660e961c044408001a3011c0480440804bb3000d3c80480879a33000044800a080015b052650800603d6440008091a56900004c80240800a210ea46c807e08014d5030e3080580803c43009720801e072444000e0800509114688801c08002690be2308044080021dc9b3688016,
  0x4686c00060dc8c000a40299180012038ddc004e08001a301ddf8810cc103200074b6ed98004e21049c010c057f6c001809cb7c010a09e8400004241248001a8c32dc00520801d710137a0803e0840a7b00023c80b8080248500e97c802408000670800095ae96e5000e099eb0003c08bf1800520a12d4008002116c004008013ff022eb4816a08029bf0005e0800a0801d690a09d4818c1f0f2c020a4274a0041608000ad20b904802408128d500019480220800137072528803e080048101311480ea080540d00cbf8804c1c23c00018080035b00abf08062080518f009514801008001c900c39c801e08003470c8df08048080016f0203a0800e04001c0004080051b8bd8a4807a05aed8003c02b43000300804fa5001a308034082c5bd000258800c554a90002005add0003c080044f0220a8802208110b1000fe48020631d5c0022,
  0x833dbb000098821c0b2000010e12523401800801b2f0453ec80100f5c4c004e080c02f000138801e0800419016554819a080024102b678801603c684001a06cef8005e080538f000354800e08023c5001a80800a03dc2c00980845a430003d4821608006cd0c9a1081ae08056ad003114800608019790464888054080003b04a40080060800fd930b7cc80140801a7d05d944803c0604b40046325488000e081ee1b000d6c82f407fb5c00405ff9040012080541100d920800c5fac7800180802e1f0012d880060801343008b448006080008b08000f10792c1005a0805da9001374800801f184005408018d900145c80e40802d4d0229fc804808143d70003c4801c08004c10800593004e0d0032080187d001360808e080013908001df00c3250014081bf8b000a4c800a080735700a9f8809c09f5d000a208001cd02a954834a01f588031c0803d7b020c4080142a3928001008015f7009a68801e15b0f400360801ba7000ed08042,
  0x803419023cdc80a27f0e600012064b8400aa0804d330016e8800c0ec1b00054091ad8001807cf28005201a9c4001a085e1ef0000a08012b5c49c000c08001c107d97480160c3678009203d3b4006a080021dda0dc081f408586db000098809a080463300057c801808019c7034f1481280809af300220480ba31cf70015028b95000ae08002570349ac810e191f7801ae08009770028d4805a0809635005448800808351e9000788800a3f5d2400300f75e40002aad800002e080d56500042c808cb693e400540f272c008848b6dc000c0f9984008a0800e9550b84880e00859b80364181e60001807b5d000360800377049734819208010790619e0802008017b302d520801625ebf400360801ecb003d3880020945ac000403ac740038038324000c0800acf3504748012291fd0004e55057c007e,
  0x8008697ef4a080a8a630700048080009d029a40801e08008290025e48022067a4000544646e8000656ce8c004e0800a310c7f50802407aa1800420800175032afc80540881f4004a08001cd078328809608081bb0064fc8024080534100144481900802b6f00d7f4807a02c92000b409cfb800ca08058bd00320481880800e57006244805a08000ef01a2a0800a080075100a6748026888640006404a2c80048022b4801320800dcd02fa6c823c10189c00be0251d00008080121d0122008034085ec490001f8800c08002574f9680806e734d04003c02aa64000a080a4e10007c8810e02375400bc080c5d700041c804c080959f00125480020800f4d0014c88012071fcc0018083b7bb00047c802e0825e5f000c48804208099490008dc815e08008331fdba880a608001750ab32483aa019a6802320e3544009614d7c8004e1473cc005608bdd0700008080ee,
  0x800fd9035a6080e049baa000460807a5700c87c840e6f736800cc8a88e0017601c49c01b00800185024b6c80de080349100f33880b208005db2cc7848078080056500d674805c080062fa2dcfc8010417084001a080038b014008802e0803f3b044dcc805a08002a1013998806c62925000140801d530549588036080a0fd000c1480100800fa3023844800e08028c10b3000801c08008a5307848804a08038dd04efbc813208002770e8d50805e08408c700015c82c00800bcb006adc802e080158310ecd8800808001070433d88058080be25001c98802c0801f0f0016a080b208002d7933eac804803ea3c00da0809da5003f6881540807dad0052b082a63448ec001208a5d01000060807460af5800220803ebf01581c806806ec8c00580801645001c5c806e0804ee9020558806c080042d010f0080040803071003918803e08003730800527008105006068969c00340802a730495b480d8267c8402c05910bc00ba0806dc30005b08048,
  0xc27b1d00000480f4044b44027ead79b0000a0800047080014b425965400e080244100968080900802f0906a4e0801008001cd050340804e049464001a08007c9002ef08046080077903dc44802001c9e400341073dc000608a418f0000308042036f0c001e08262c90006f0800e6a127c00400800d2b059cc48048109b3c01b837826c004e080010f08001c108ffd900fa305a5401820800125019ac0802442ed8801de08012b92a602481ec083fa3f00006c801827795c001a0d6c00004e01fe5c0006945f08002a5043440048bfa094002e0805491004cf8801e084c23d00006c801e69a2600020195be0003a078684005a08009ef7e0be8813a1cfc9c00100803599003edc80060caed8009618b54400542f24c4002c081013300566c80240800107015394800a01e8100018080570100c7e0801a28b7c4000608045ad0498a08040,
  0x8237970000ec8106080010f0241f8806808376801080800bb7025a98826808011c311ee1882fc08f240b0000108178081d3890001208032081630700052c80120365180010029178002408a4b0003001b150001e08004e10154748050073b64000c19bb74002e7ee640009808001bb00953080280645c0003206d55c00b2b066e800801092e8002a080163304153c801608628370001c8802002a9f8001c0800cb546b78080b40803e41008fb88030080025f6bf05880260d48540010080049d5802248114180000b19797c80aa1ed930028208008db77f3cc84a408000f101c7148058186f2400600319bc000e08004c108004cd005c19001e080071f390d54803ca7e8bc003406831c000c08075bb000594808a0adf7000480800be925c3e0801a02a6c4000c08eb567000064800a0812739000b4080080812c770004d0802e0801cb7009a4480440801ee3186554809c,
  0x9eb9b100000c8002169720004612ba24002a080020b00858085be080538700678c8096882498000c4f0440001a0800137265e448058080206901a814800e08008530146c080100800425a976a0807e8613cc003007c83c003e082fc950000f8803c512d70002403d2e80018169828008813f1280032084a6c008a093f52f00001080d20817c570025cc81aa0801ddb000f6880a60e390400b632fda0002e082f3ab0001ec803616bf18001a34e04c0028080032b056eec803e080e419003f98809408017bf003090816a2ee7e4022808a54400a20804ed1000e6880e47f4080008e0e8d4c000804fe1c0012088df97000050804627d22400181c3e54001e080006108000e30bf80900425c19e4002a08208210004e08096080229d06ce4c808c0afafc00700810d930007148024080169304743c803c0808eeb00486c808408059b30009e48038,
  0x8093d700178c800a08116030015d8803c5eeff00036089c125000024805a08020890cb4f08042080404301ec3c8492223d880006025bfc018e1100600024064d68004e08005510198bc800a0521b800020858aa500002c802877253c000801a60c004c080043f003504803e080ef6300019080e4216848012c080022d08002f500e811009a08013d500d4648012a200a800f244e56400a61fbfd800020804b6d0088f4801808031db0052ac801c670a940056b8969005700686f00046075a4400120800bc300d4a080429d7904009208013d90023788054020510002ea9194c0018080235900cdd48024080010f3b0ed482a20a1bb8002208005e715153c800208121750003708016080011934271480208326b4009a080050b0412b080a4080a4210003b8804207ed34002e061e780012086e4400420800283bbba80803e8e4dec00d0,
  0x87a00500003c80440802309003d0c8004082145500063c80d8080183501b3fc80900802a83001cec80140803edb009c74801c0800371a23b04811a080004336c3c08014080a11b008f3880062e1e9c001e080b6ef0031d0800a02b35c002a0af5780044b4d2e000720803379076bbc806c083e0c3000334809a095c6c700003080c808006df01d7a0805808005290058b0809811228000120800eed001eac807814761400ca06ad2801f4083dc09000110806008007cf2378508354019fe8001228238c00460807027005118806608008510e7b04804e080146f08e530806854e9e0001c0525d800060800d4f8439fc80361fa5b000660836a610000548042a1aea000500821535000a00806c08006f10027b88066499184000c232d54012c04852400a850c5940058080c70d0008dc80720801a87002fb8801a2206f4019c0634d4003e024da00010080040704ad008092,
  0x3bcac00560800859004a9882020800cf752866c80660800241027408801408004a988c12080120805beb0049e481740805d17016c7c811e08000ef03e058806608a98d70000548012080c655006d38801e0460140032081bfd1000118819c0800da30097b08026d822b4000c088c5f900001c803005ee5c0034081f8c50001d48038145f6c00ba02d9400004285558004a305704033a6a1f7001b0080492b046410801e080069d08a53480020800e8f008b30803c024238002408010913ac990801e06c3dc000a080fe63004c80802c0800eef1b2f1880340809271000840809610559400c20802f27000a3082e6080c919000dd4800e08b253500005880060801271017764801811bc84001208005ad0abf8880ba03255400189e1e3c004c080222503471c8054084617b000084802a061a10044618aad40034081b6400020800c25026ab8801031702800500805a5b000b988052,
  0x32e98008a0802c9f0356c4811a2c9e20009851b47002164fca8400482ebcc400640800035080004952595500320809e8f00ed58801e080060d184f0c804608003a90102c080540800ffb021be8808c08011ab2c3180801c203e68001e059bd4000608000b3052200809c080183b00baa8806208071db00e26480640804a8901413c804435f05c042c0807ded00046c81bc1cee84001cbe3b24000c08002410451a4805c3e1ae4004608009c7001ad080060802717024b1c806c09717c00b0080374500fe148300048dcc00d8080022d08002c5008ecd0046070a7000060833340006080103d1cddd880360f93b400260800355021a00803a0803161026994800c0804bb500d704801208178510013b0805402f4a8005aac6224008c37b8d400600800f5b002954816c080006743be0480360800527496068800c080003b9603c0801275fd5c00380804f810009dc80400800269080028d026f950054,
  0x34f680048139278005003c0c800182c9968001203181400300806e33000244802a100001f5d9340800a08000c108000d3026b5d008c080012503e23c80e80800e7d018ef48086080b477008c38800401c9b00042be58dc0050081013b00179c8042196198004e2ac41c004c080006d08000df8f097d021828d9cc01de668598002037c80801000801e4d03ec88805c326110009c53de0802160803d2d002e3c80700808dd900c23480c65b6fe0004e08085d5006dec800c1a193c000608cde61000060801a01d8c4011814370c003208001f301040880b2029f3400080513ec000c0815b6900127480160803581001b60801a0803497002e54801c0804d59005e8c805c0805213001c8480225d2e9800780800751005268801208005b308400c839608021410117d88188080158f2ca45880121d15b4000c0801369033bec80580800053080007f0a8625000e087e439000020801c,
  0x800653d9c07480200801ea103d184812a08098dd0001e080260809a7f007cb4801603fc78001e08006d9b17ac4800803f1fc005a38eec8003665bdcc002e0801c0900a260803e09afbf100001480dc08008dd1e300c80905e26b4001212ae18017a083005b0004ec800e6aded8001008068bd014f2880180809c7f0008b88164804d00055e080016f08002570490dd00301e47440052189cc000720a1db4003e44a16000360800e75028a5c801217b6300006c0278c0010dbb97c006c33c1a400840863cc100011480b40261fc002c0801b83000d9480400815001000954804e0779e8002a86ac840006080107b001c0881280af0b0f0000088076080089f018bac801e09ae9000bc47e208000c08070ff018700803c080e2c1000188803a023e74009816d5c4001c080009705dd2c808401fb54022e080188502023884260800c8344cafc8042,
  0x72def0001a47faac002a349ce8002a0802bcd00447481d827ee14007e2c27e8007a0e534c01f20800a6f027790800a38d6b4004a01ea18001e87cfd400241195540004080062316fdac80504cab3c007e38c5c000180821c530001f0822c080020b035b38815c2f340001c808006a301d2b0802c1636d80010080110b001e18801a0362cc003a444ed0001a3b7334001808ba3c00065586200042080028104874c801e162a60008a0814f470002b48090080021d573464801c0815ad9000b04801208008ef070fb0803e0806415000c1c80520800a7ba6f5f0817405c83802600806a75000a18803c08010211f5050811808000350800071320761002049dc6000b2504d5c005608004fd6d3610815418000170a4e688410080065b11f39880180800a630029f88028140e080014a0a560001c08003b93233b8802a082d0790005ac8030,
  0x8041cb00b598801211547c0020080188f00872c80580800359007b0c808a019d4000200800557009b00804e08003b907378c801e08016750723b880160d8b9401e288626802d608069e3002564846e0815dfd0031d081020855a590000648004080055701536c803201cc40000a1cca7c000ebaa55000102e335000080815daf000b20804e08050770003d4805eb85be800120803fdd01356c8012080017b017ac0803081f360004804cd10002a01d49c00a20800b1b0036a880247305f0000c0801a2105c71880d408089f5002fb0818008004e1002ff0820a0801efd00e3bc81b6121990025008011c3079ef080021b20d4001c0b7ffc0066082b7e70006a88012080008908003350563c5000c08003b32281bc8006973a4000540974c59000018802a652fec002414a21c002a069588004e08000c5044bec80120800c7300361880ae0800185031fbc809e0c41300070,
  0x635d000ba0800e6b06d59c80ea08000e504c5a8808609c4cc008409c2d4000c02eeec0042080099b0afef886a80801ad5019e28800a08186d90014f48002047e30003cc23048000a01ae2c004208000a701a7c080aa080276b016f948046080c56f0005a081080284d000080803143008ec0802a6c5bfc001e0800a3102baf080040700c8005a98b83c002c08010690f52b4800608119cb001850802408011f5006ed8800a75a98c003c23d63c00540a649d700000c80324385b000ac080052fc33b8880482167f8013e0802b970c8ab4800208603ad0001e8871e092c94001a0811b6f00417880a2080becf001754803a0800e7d041fa0802009cce0006008004096a8aa0800c08011ef00179880720381a4000690c6f8001c49eae0005a0883ebb000084800608260b9000120805031888000040344e800d80802be700b6b88018080332b08e8188018,
  0x80118d001c688060080fd55000258801242af5c00de0b812800d4080014b0800359056ed1003a08001c10800259036bdd00aa080019103c208801e03c44c00169760e000480604b0002c0800ed50033e880161dbd3400320558e800340800683016e0080b6080086915cd1c80040804dcf0328a480f682e9600038102890002203516c003608043a5001380809c08019a91409b880600800257160968806e08014bd04c2ac801808012b3061aec828808052a5006f94813c08016c30b4f6c841c08015c1006b6c8028080075100a6a48008082364d0000a4800a083a7fb0001f8800e4837c4002a08b7080010080047f09af3880a21053cc00b024760c00220858427000030805a6155dc007a5885480040080692f000a6880789cac080002377b84001c15c2ac0066cf3c300044080017b080036d013169001010d4d80042146b4400541f9224007e99c9600018,
  0x9cdc0500001c8048095d6d5000014804e0231b0015a0b8f1400bc0a3c9c016008eb6c00141d1254006a08001a32f3b68802a03522c006086877c00600805383003c84801201afd0000c08003710132488012080908b0009fc802408000ad1db6d480200b96cc001c0808f8d00e4b481dc0acce4033c2326c400f6080631d00fcc8805a080155f08e7fc800c18606400280800e351accdc8002a834b8002808001150b92c8809e08005b300a0dc801608ac687000060804e080066508ec74807a0844261000070834e101e940004043f2c0012537ac8002c01b290000404db38003c2dc5700006b6eaac00f0627f24001e08002cf02bba880500830911000178800408005cf05a7e0805473acb8004e08009718cad5c807a0e4e4800700807f13000318807808d5e8005608002a10683e4834272fdd8000a033a5c001e,
  0x258138002008169cf0001888082044d6c00380803c6b00062c800a08000d30113a080f2080016701091c8076109410004e08021f10013a480180800a5702991c800c0802da108daec8056027ec0007c142c9800e6085f599000034826808189a100038480f820e1d4025202847800340886cab000030803808001010800347062d41001e0803a6701f75c802208068d1000cc0818c18000076d9f9880fc0801b650035d0801408019490081c8804c076a1000323c6244004211f9c800243df540003a030cfc001a09f357f000008800a080dff3000c9c805408003d140dcdc81f408024b500205c80e80800683649e0c80c6080013903df0880320801a93183874800a02c5e00108080058196d1d0806c080127d00d09881885af518026217621400020803437067b2080240800be90374d8803c080006d053020800a16803c00b60f626000282bf6500092a3a6cc01420803ebf0048a88026,
  0x8029ed04495080cc021c08001608247a3000ce4805a08b8bc1000078801208007c90f70ec800608062ad002d18803808003ad0058e880be83be54025a951b3800640800e2101548080620800a8b001cac807c057b6400447032640006080e951000470800a080016705910c80142edb24013c08007134fbcfc803808000e50c6e4482c82d06fc015c2f42ac0062080240b007100800a080c83f0005c4810808004b1421cd4800201fee8002e083e05900003c800208013eb005108807e080279b0020cc8010080094d6934d4833801abdc00660800509556ae0802a0899481000034800a0975b4f0000188062080142f0018c4802202b35000300800371007b90806613bd74000608003a90ae2b8800809a658006624c494000c13b034025e1601180186026b1c027c08340e1000094802e08034010052088062080178d07b0dc800a080109d219b10801818ee20000625c0140036,
  0x80060703e8d080100800623362b508024080160f008b38806ea47ff4006c92c0e4000c0a25dbb000014801c2b43f400cc053e2c001208006d90b344880bc192a10006631298c021a0801eef00513080060800be1002a0c8038047cd4002a05cec000060801fd3006f1c80840804a1d0049348016080f2ef003d808030080019900fd2081700b3e4000c46c4308010a0802c5702b28c80220800c6d002be0800811561000242df6c80028084b3490002b8804801d538022807e8e800323d486c003a0800dfd00a5008032080b2490036ec802a08028610022a8802e825b4c02e403cc7c001e0800269178b38802a08000ef052454800a08017e1007f8080300aa9a00018213330006e0800dbd0680fc80640276e40038080026508003290189c500460800071080008305049100b4080358f013ff8812c0809bb10006308284036b48006c046910007211c0a4001e,
  0x488f0001c080002b074d788006158604001e05a51000362546f400540860dbd0000e480a862640c0002080031d030cb880a03f88f80236080519700407c80280803b0300534c805008037df01434480160800d8b003480803008001a501ce6080c00715200026081b167000274803c16d5ac007c080058f0c0624802a051c90010208006170140f480080815f910010f48018513854001e0800a1303e45083d80817f830004a08042080485900b6a481122b831800426f5b8c00320800d851dab908042b730a400580801ae300186c800e9c3c800016081982b0002dc8038080064111784480be0814107000528805c0802969004b1080060808df50005ec800408e3e1b00006c8024080017f44cfac80fe045cc800d00828a11000618807a444704012a080008302ab7080660828ccd00039c801408013d9000b5c825821624402ec19f014002608001bb008f08800c3b15500030,
  0x8000df010140800c080399102bbd8801e080109d07e6e480440800509c3a114800c0801183001c34802266d878002609d61c000684d6f0003408006a30f5118807a597bcc001e0802987002e48800c081dae30001008012043c04006c08000e302902c816c0800c890328bc8012099af80528081779d000378804408382810000508028080060d01cb60802ab600c4008008052e5000884800a080028d006d38800e05aacc003c080637f0103cc8010033dec00080817cdb0013e4805a032b00002a08006fd0025948022080446f005538801208081a700d98c803e08002f9006b988060083a0790002f88324080041b01a9c080180801645000bb0804008001d308005e70105310012080229d00b874801802fb8c00540244740074342584000608059ff02d46080480427d00028083bd1f0000c0802a020e4400860e05a00052080c697000294808ab24ec800980801ce10020f881d42b98d00390,
  0x3439e8000a093ffc004208011c500b8b08062080139f0623e480720801f0100597880122d463c001e0800907164d3880540806c2b000940804e080040f00a57c807e12e4c8009a0803f590071dc8012080065bbc90d0801e0804ce7000564800c01c89c00480801697000e34805408c038300008483f6525c78030008000e514e30881ce3822fc00268516f0009008012b900fa70806c080f2ed0001288006045e14007811a704001606a3b0001208029d501deec801e080f373000450803e08d30a3000014801e10000972639c8800a5394cc004a080074b01dff080600800cfb00131080360803f9100196c80060ab6f8008e081708f00075c804402b5d4019803c8e401420800a7b30f480801808000490a8bd0803608242b30001748074080d687000ae4841808003d7006b4c8060117864001a1687b8002e080006b7d2134803005f82c001a085304500024881cc080a1e30083108108,
  0x13ce3c005403e0dc00240802ff9025fbc80bc0325040072082daf700005880ba605dac00900266cc000a08006550ca6b081100276b001080f96e0000a07fd04007808005770a96ec805c0c614c00a20818c010002e080d8090d1e3000010858c1d3b08003601f38c001208010e7001338800c0803d37003d5080380809401002c008028080071f001fb08048080014b0212a0805c080020b04a2d880a6b4addc000214c2d800900b9e480028080d48001a684e6c001c080028100a5cc8006055fb0002602a2bc00340807393015a8c80123a71d8000c046bc00024080006704b258c1e808000b503638881060800059080016f0ce9dd4018099cbcd000024804e0b8d70001418cc2800420801e0b0010fc82ee0b076801f81bb9c8000a081b0d70001bc805a08a8a63000030800208387f10003c4819608001150448e0800c175a580020,
  0x493b80022080489b000ef4804a08004c71817e0800a080d32b002b8c81624d38380060019c38009c040b90000e081f66d000134800601fc7800300800641011c6880303f29d800540819189000100804c029568005c1508900006b62a0c003c0803b2300040c801808002c503c13480ca027af8003c08002410077d0804208002511833b4803c0afe9c0054040e6c0068080f72d000cd48010080008b08002590361ed002606d390009c08ceb80054081b9050008b08070080bbed000750801a0c9cac023e648ba003960803055002fc480080800a570093bc802a8fbf90001e361d8c00582e2174000c12842400120642a80008299738000c08041cb001cc0800c0802e3900062881b408005650204c082be080018d151404804a29f290001e0800bf501ca7480d20aa9f0004c08005e70036d8801e26e1ac000c08175330003e48030,
  0xcb3ac00a80800c2503db6c800e0801639157aa880120805a9d0048a48042039130008208002770075b4800e0801e4f000fd0803008000a70b29d080460800ad9ad5494812071d89403cc1ce7ec02fc0696c400dc08640d900006c804208002f5333a3880360ce934008a02179800140801db300197080165ad20c0012656dc000240678a8001401b4d0002408105cd003a1880120804121000c5c802a08079b7002c308072080366d000acc808e080062f0044708008c5d580008e0800905001f2c8050083d88500010480547497f4007208002c501bd88801e0fa8ec002a080017f05cc38803a04506c007e0800277c5f20880543b37f0000e02d1640160083d6970000cc8008080ac9300172c80c40800859008ea4802008029e3005f14800a081549300043880685f105800b808006d300a9088174080002f0f6ea0839808006ad082c30819c08c9e800380803dbb00aa388048,
  0x1418240012029dd0042031ed1000460b7d7400060c59b8001e04a22c000e087057d0001c080460800061080047f0548dd000608000b50155b8801408000ad3a57008070156f60026c3ef348012a080009508000bf04ff7500622f0ef0016cd0f698000c08013870105c0800602e5cc002c080030105ae4480607b6fc4016808a90d900006480541ed52c0012080b051001d80802e08001a5010ac48036080a6cd001ea8800c02cd60000687f56400360801733013518808a081bf7900081c800c027e6400182793fc00c808d5ec00700801a2d00b1e480300800683005acc80b01b2c9c003a3f6888009e51163400a2044d3802e0cbf1a802a808003f500afd880220802615022374801e0805045008f88803e0f0b5c00f6086ff6700019081ba8b908c002001a2c40018080031d015de4801008002ef09390c807e080003508006fb04fdd10066,
  0x32b2400360810c81000128800ad0512c00260210e8000408000b5053eb0802c46dc0800480446380036070564001c080007f03c09c80c60802eb1004d5880e00215c800240806d3100311080a009e9d0002cbc7cc8005a06b1a40012198b80003a080009701d4fc80020803e29004bb880600800a85008008801009b35030000188012084f6df0000cc802419c854019e08017bf001c80849a01fd2400120a6ddcf000008802401be20000608001d3008aac800c079574001001d214001808368330002f4803807b964003483fe14007801e99c004802567400060801d3f00c5b8801e080048b17ac2480b60806f7d000460805208023030d09a48002bcb798003c413240013e1be5dc026808012b5000d748038080015d28fb5c8088080465d0030fc8138cda40c001208001f76424e0805c04b3f8002a3e29c40060,
  0x80071304b504801e9704b8000e157234001c04c28400020888d5f000040807608000714ed98c800858a38400a00801021172bfc803208002b347d9a0806608009a900314c82d0080006d0800115020d15007828b734001208004eb006820807001f2c0000e08057b5001bac803c2a719c0018080076d002194805e08000df035040807404c858000c080469d0058c0805803d230003c3f4f380024747030006005e470001e029bbc00140801acf0303f481240800d1f22664481c858830c000608000ad021ca8801408bde00030214240004608005e742d20c801a080191b10840080280802d9d008b50802c082b9a500018880428ccf3c006a0807271007200801ec1260c001a08000bf018d3080d23cfb2c002211e1280030080064d324408809c0800b030175b0803615d9bc029a08003e510893082640820ee7000258800e190fac0018b2b55c003c,
  0x25791000aa080015100f7c4856a0800af1006c98803c0702b000de080058f005aec80066418180100080029500d7e88012c235a400245a5c0400324a6d6800220801ab900941480660827f25000df8800e08718750000ec806608001b7072740804e0801d7b003b2c802808465f7000114806608e20fd000078804e08003d70431948006085631d000120801808055a9001ad08048200b200224080f1ed001048800a1b0fcc001e4e96a8000203343c006c0800d3d0082cc802e08027b300567080122372dc01d44d9b4400720801b050142e0806c08001a308003fb035fb90038086e01b00014880a008002bd0858a880b008007db17999882bc046440001408257bd0000e8820e02100c00261c55f000240809fe5000188804208000475aed1c804e0d6fb8000a08041ab000984800209a5100004417e280014080770500e980803c080275501a93880360a3204000c01b56c0058,
  0x8014a100b2088078bce2a800440b585001840800115015018804a0da9a4005408122c900022481e4080586f00a524807e5147e801463e93d4002e0800f59092b80801e1f6c740264148dc400b40800e0903e91c803844dba400462eef4800200801543015dd880180803dcf0081b88060080062f0041c8805408af4b700004080120800c6d0b0594801234dd9800d271d7ac007c24168c00f623e0b0000c080b2a9000ee8801e08000831176fc803e09b3f71000020812c080286700e018804eb4d8c403c00840b8500058480700800ec31e386480380801697094dcc80be049b600008226e50005a16973c00280802aeb01b72c8014080283d003c1c80d20808ba9001780805408002f900a3b8800a5f091c001208109990005a081b834729000520800e350043ec809e080031320d910801804ade000b8765a50002a102f0c00184f22dc001e,
  0x8006df1710f4830a0b8e780440080a5a300c0f8801c081debd000120810e5bc7c40048080534b00b07c80020800059058910803008001cf0b6d5080820b0004001e080007f046b90804a0801b410566ec801008010c102bc14800e08006cd00344080360805c4b000ee48046303eb80104080cbd700944080640859c05000108802c0800eb7004360809c0f1fd80016092d96700003c80120800a610627a880b408af65b00003080320781c400702b89b40068089efd70000ec80120809203004bf881a20801237007e5481a67f6fd800be093336100000c82ea080109d17334881ce10ebcc003608001b7009910802808010790018c0806c45f6d8001408009a901184080d008003a11a0220803c08000535f2b48801408059f3020f808034080015b08002ef00ec890002080149904bd5480640824fd300108c8008040324000c31d12c000608004c118a628802252319400ea08070bb013200801801d2b00038080049d153520813c,
  0x802abb0089b8814008022850120f8804208023a7007a74800a4dbbf0000608019cf01e5dc80540801d9902805c80320c0fc8007c0800ab5071040800630c66c003c08001750f9f84809c2fc754001e080009708000e30a48f9007a080f7f1000bb4804c0f8db4011cb7698c001605b9380026a7d61c002e080c7000a404dab8004c0252f000980800463003b608438c61150017a08081050079fc800408090310001d480924da3d0008e08048970050dc800e080194503660880ee0800edb0031a480241cbd14000e08069c1001268801c0803ec30463208054a14a0800ba01fb6c01982b4064000c2ea5a4004409812e500001c80485a1f54001212ddc0000c08960a900002880160800b9b00284480382876bc0016947be0006808f7885000010803a0812565000d74809808000f105fb1c80121c3fd800885cc89800f6080383500d3d48050,
  0xb9781c002c830ef4003008e0c41000014801608018770274c880120804219002cc4802a0bf640000c6abee807740b2a40008a5d663c000c0800e1d0288b4802608014450961188066100a0c0030080085f02f38c80120802d3b0091a8801e067c7c00040b89bc003c081fb9100015c801a080f3fb0000f8803408000df08003ad02ec21009e080263b00a1e4801808002f94f205c80849cfc1400880801b3103c3fc806c084a39500006c8002080008b08000e3641cc10052080327508fe1480200bd63b7000004802e080018d08001bb021c010050072e2000a2dc2d0c00ba0804e37002728815a1956e400ce6c5c780126080122329c77c80420801a23081e4880341a046000381889b000fc0800209009038818608003d1004a24821a037b48000c1e67200012080086924954c8024af85040078083baf70000e480b08ab86c001c0807577004a7c800c4bf5dc00e00828a5700054480d6,
  0x3c012003c608006bb051dec822e080027705986881be35863c001808001a3477b0c806a08087cb000288802608013570018dc801e08003adb42f90807808002c5005480812a06d8e4000c0800757017f94801e0dba68001a082dad30004b4802a0804d81032b908004d7416800300832e81000288801e099f2400800800ad9a385a4805a0800cf100e5d8804e0c3f0400f06d6f7c001804ae1c007608182c50001e0801808002570178b0805420c38800385a5d0800c6b8758400f606026002260804c6103c504809008000b3338e748236080310900281882aa180000d3a6c2c802a080004f1064a080060808a490005f4800220cdd0000a0801d7b008994807206a128001a0256ac005808068ff0045e4803e2a6ef80004cd533000920800989003c648054080243d000964806c0801c730059b48012080015b2f6818801e080153d114a04801e0802351002d50808a14c54c00a0,
  0x34fa70021804fd00002208000c104b174802408014a10106748014054e74005a08005ab0f21b880240800371047c90801e0800a3d0033bc806008005990290a4803a08000a707c860800e08009fd008b3c8058080882100855c8078935d3c000e080240b000748807c045ed0002a0e53bc002602b870002e08029ed01716c8014080080f1d5ae4804288e39800e42c6ea000401632600062beb91406a2098e4800060803635002eac800a9bd738003c08006a13a2a8080180802615013ad080fc08001cd1304e880a4112b70002214df24001e08002510106b0804a0745fc001208127bb000118802802e9c800840800bb9013c8080980805e3900dcd0801002c1f0000808381430002e080105cf1000044b1e58800060c098d9000004800c0836fc10005b4805e0802519036a0880120802b9700249c8042080478300fdb0801e2b0d64004a59a3a00160,
  0xaf3f7c00460803509002d1880060808ba3009dbc800c080484700564c802011adf4001c0800bc33c49a4800c0808edb000ef4806e50a338000a0801e49000b1c80620807f190054a080100820ab50000c0803c08011ef0c3d0881141553a0005608003f117848c8004083982100018c80360800eb10a8780801a080247f08cfa4807e1a5810000a251d54000e080483d02bf6080223cfb94016268c3e8007a06100c04c011808c00622070a0003c040fe80052080105107a364826a08002ab014850803e08005090ac88c80820800d3f00b130800e08005d50092748018085b76f00011c804c7b1d340038080019185ad7c802a0809b1d000b3880ee08012b5001e3c80020d72d80010085759b000048801408001850bb66080360802dd3001ab4801001ac7c00140888b4300004c80340800fa7007134805a080015108001a30456f10032080101f0155cc803a01e2e800ba080c77f00075c85d808012b90062848052,
  0x80368b0006608020c981a0000408022210006d8801a080039708005d1005975002a0558d000ac0801d950754c8810a09e41c01063ae5b800b401a2b0002a08026d500525c8102086286f0000488020080004f08000f10619d90012a9c63c00102ea9c4001e0800871005bc8806808095bd00fab880825593ec00e6020c68001c5f0a000116080015b0e90248108080142f28bc2c815c080004708000f1a0eed502ac08004259a6f2481aa08005a70037a0817a0836d3900004480165bcd40004a13fcdc007c08007db01a4548006080eb3f000768805a03b46c001404761400405a89ac000c08086c3006f54803c04ac04001208007cd018468804247253c002644dd1800120802f0908e5bc803a0805d41018390804ab2fbdc031c0804e5f0148bc80e60ae891700000880ac08000355742c08062080030500c6f4802ecc79e000240800065080026902bf9900b408006c52a96308002086269f000224800c,
  0x800a8b229204800a0840f610000488066080062b00a62c80260800e570a15708016d20fb400300802af1001b54800208000d3b72960805a853acc001208002330067788018037e98007e08001eb07a674801808226f1000404800a080006d056f5880a808000713f10388044080072701730080703544e000e6080036d03c2e4822074526c008a08059750009008200082107300010080b20807b3b00fb1c804211a1c80032095ddc004007b15c0030b80fec0020080370705176c800c087634010808093b500030481ae08009770123f0816202daa40008351254000c0821e8900031c802808016af00d59c80660263e8002402bd40008c08017e1015f68801608056e7000cb480b60327b0000608027550048948052080295d0133e0807a080927500a07c8046926820027e724324017e105ca80038080f53500228880640801d230cf7b080cc04f9c801b2080b25b0018d4800a,
  0x1f487000d2080095f004f4c80dc0805ae50173f48080080298308c7f4809c08a934500001c807e0c1de0009023eac0019605652c04c808082810002dc802c72f62c004003f66c0008021cdc00365a8db000cc0800cb900198880900973a8005804a718002c15e950005e0801ff3002fc480540a051e900000c80320837c1f0005a8808a08e30db0000148076023838004208002cf00d3ec8092080b1b900190080464de554001206afb0002002995000e4b01da800420803c5b00370c809405f22c0012080048b011148802a080026500a3ec801a02a9b001260802ff90006ec80b4080027700e134815c083010f00024482320800ac10056a0804266188400f00800acfc6374481640801163000d6c8010084630300003c80360239e8006e083e7af0000bc8202080371b000768800c504150002a080068300480c80120ec7480126080266f0017f48068,
  0x4f054002a2d1f40003401c5780026080103d01fc3480d60c9a2000180809a8b00117080844b2d7801ec2027d0047002095000187bb3c000460306fc0020082a6ef00025c8078027884004c080bacb00693c80500803f37006b6c801208004490432288034d06ec00066085cc4b0000cc812008004d500920481022b2150004a2b08ac004801a00c002404199c00400b95440056236108003c0801c4b000e608034080539f01624880b00829729000388806a08064430037a480aaa68c7003d25940a4029e080378d0007b080247823580002080003d080006b0f1f7d004001a13c00ae080064d06fdc880f6080236b0047ac800804409c0058031c2c005a0a2cd8000e08000ef08001190130dd00240800a2103b8948022078360002c0aee68007058edc8006e080026b006e3c803a0801e2b0df758803c080296f0510608098,
  0x19f38005a080276d004b0c802a0841dd7000240806e0819cd300010c805408925f100004c8016080528100c7b0802c5df83800c49970500030080156b12d9b08392020c44001608085d5014400800602f88c002a08047dd0011a0802a2ab06401340800025080014b16ef1d00660dc808035208000f108001f301e08500180809151011e5c8056081756d0002d88004618f30000c07f2d8006c2915a0000c7ce6d800203054b800061688a4002e080575f0007208032019fac001808008ad008bac80100800ac151f264807208026ef001218812825a8d80490748d8800380803a03010d08800c0659f000160489b4005008953c01fe2dca8802e20815343001b94801c15555c001a5f8e98001e041644002e16e54000140885a450000288004086130003c0e6e6800063bdb34000c0802c390101ac80800a59c40030,
  0x447294003c080041b080060d00549d001e080028112955880080800a7f6f16d8801002ecc80006216e3400500800455ac43ec80940802ea500075c800e0822c43000088802e0cfb9400d8080002b0bcf1c80363c333001d67e9d04039c08046c7001eec800608007130313c080a00812ab7000600803c3c22f80176081d56700163c81fe08004b10ae7a0808e08196ed00054c802602ace800820802a6d0610a480147c34d4000a0573a8002608079f7001414800a04b70800080f8ed8001608038b70004ec808c0800af1009cf48034080045d0135e480420800d3f079e18801a0800b1100145c801c0bb3a4001ac2ab98019e080096b0561dc805808005d10263f4806e74a770035a0c5f5400ba08010a5002d88808808003ad01132880480b101800020808d0100f1dc8004080325d00333c8032ceecd8000c0800049080033508ec61003a080154300302480240802a7301b3fc801445af3c003a,
  0x882bbf0000d0854c23e2b8001c083385f000060800e0800cb3049aec801e0220b8003c0800065033dd0800a2cf97c004e0800d1318e520802a0d22ac00260803c85000640802808045770134708066cd3e3c00480803029001b0c80620801aa7048c70807008000535cce508006080564d001a7c80300800119080025101095d0018082b5ef000444800c080a27d0023948008080353300a0fc80281acd0c00300c66240012081c7350000a880b401a850000e08a056500002c8094225c54003608198fd0000c080440632c8002e4052ac002a0800a750082c880440800bc3060f808006041bc4002e03c7f801448be3f00038433820005808077f3000210802a4568ac002a0f20b800126ccc6c007208019c70009c08024080139f23de588008080040f0052e8800a019cd400240800dbd5af4a4802c032194003402970c00aa0800e5d0ff578808408004bd0210b0803a,
  0x1e0c60007e08033cb0011c4803208054d100080080d80801b2f0697d080040808fb900f7988030199ff800608180b800240801da70a0920806808007bb009cd0803c08001e71f6b38802e777714006008050d500936c80800804a6b0034cc80280323f4002c0807357002084806c081f4ad0002bc80300801b250016848034080080f08db94801208002f906e1308078089a60000609ffcc00cc0800e570593ac820c0f88ac01181034940282080f72d0029d08252266dcc00540815e47000e04806c08063e9000a1480a2080002fad0d78802603c064004e08004a9004ae080241d32b8001e0800053064d2c803a08005d5002988802a08011d7055824800e0d90180028080013708003c701af2900140801bd704ff00803c506af8002a9063ac001608042e301c99880323902cc00e808068ed000dbc80c80834ee300041c808208006a301a9408068080570b0003b0806608226810000dc806c047efc034e,
  0x8000c501aa548126080230b000d5080600800d0318cbd08012077154008c993fc4067e080016708b9e88300019be8002248522c007808001911072d4800c0801619029b8c803608073c9000240802008000710b9f0080306da4a0007c053fb800020fe8540004106d4c0056c97190001008000d303def0800c83653800068b6e3c002c0805d7900b3cc801c080582d003b4c802608019330dc450800a11142c00480800f7f1bbe448012080c7c1000678801a10897c006a099c0000540819d050003a880d20826c0b0001bc801208000a3028710800c080097135dee8801a08005c915c854800a08175e10004b080440827abd0000e881e633308c004614cf700162080075750a24c823c09ef5c010ed207580354080e2d30027508028c2340000020812db500023c803a216558005a01b2040038d300c4002e49d0e8000e080015d00ac648046,
  0x800abd001494800e5d61e8001e07f9dc00600800c5b355dd4800608000d306e3c0804e5d28540042a845e000ee080010717ce5c82d20800e7100cbe0803a08005570097bc803821be6c00281b0a74001478fe0c0018080485b004fe4803a08004d5059a608008063c500006082e3cd00069480a008092410005ac808026795c000c083d69300011c8010037b540014081b65500044c802808845b300003c800e019958004299c334005208020ab0007b0803008002dd04d0d0802a0613ec034408007b502345c83ac0800cbb03f63c80d4096a3c007208002930066b0803008011151e9e30805a0243a4003408072a3000c84800604ae98000c0801bd90b7e70800201df8c0078083f68500004c80226c7c68000c08001cf1b15c0802603bb540004c5a3fc005c03a25c003008000fb080010108a9f5001227bb90005208000b3037d1c802408109d50009fc8084,
  0x89021b0000208118080999100021080440800dc70edb4880168852dc0056080132d0036508016080004308001150f7a950030d746cc006e02a0e80064081806b000ba0802c080059f2406b8801c100000d0800047221eb10012080079f022bfc80a2a23f780102d12014011007e89c00460f115801526654d401960536b8000808ce16d000088800c1cc6c0000a038a9c00aa09edc800b20fe4e4034e5c206800960802e3f00063c8042322038002c08069df000530802208002e700b6348044ace87400361ac5a8001e08062a500043c80780a5874004205778800040830bd5000060805008002bd546bc0801c0802fc30067f8815645b8bc002c080067f47c47c8018c53e6c00060804429009158806608003a102579c80120808acd0016e880400800acf026dd8801a0817afd00011c809a12ea9000d2081462900213c805c223b2c00e40327140034,
  0x4a38d400360800fb50a939880420800a1301ef9c808a08a57c300006080f202a1dc0004080289f02fa0c801e0802225004d88800e0717ec005862c334002a0801b3b025ba880020802ac5001b8c809006826c00fa080123127750084107bd2e001268d400c020408033c104556c805208055c9006c4880480804d65003a3880020f1994005e08027b301dfb8800608004435082e480080862ad10000c480640800b7b0a4ba48060030aa4002a08001cd092d608176069cdc001802f5fc004c47a24c00080800bfb001d0c80243c6d0400343ad2d4002a7d2a28002a080121f0899948078094549b00000c803656494800b008009c7024e0885440207c00006080063d080064d0031d5005a08000e50800511013c810084c0ffa800ea08006fbd18e24819a0818a430005308010080103d0374108020080128f17191080160534cc001431c28c002e08001252111a080020e384c001e,
  0x72fdc01f608000531b5e50809234952c00647c6f8c011a08016eb1b5610810e08001d308004cf00f1bd03140832ef70003d4802268500800ec0807dfb000eb0801c690f480018080141b0276a8801e22a9c4007a081bd9d0004188028085848002c1459900006287d04007e0563d8000c2a7610001e622f7c000c01c5c400400810c810001148066080780700069080aa1ea424024c2f354c01da0809e27000a1084d497395800221a69dc00300800223006a2c802a01d070002408003350fc2e880180f64680024871c50003e0cfa6c00042c541c002407c59c002c08069f700f0ac802802e3d40014080038b01321c807e0800d550071488082094c8c00e008002a5038e1c800408001c902f46c801e086699d0000308006d0a7fc00badbf150002c2acd1801480800e2f02efc8807408006072a40c0802e,
  0x8036e9054070800c08020c30020d8808216011c00186d9914002c117b8400e2c6187800aa07022c010608000f100f618800c08001a5569a9080300805cd70077108054ae7e18002449e4e0002c080788b000b98801c33d9500006080669501587c80060804bf10013c8802c08039a100062080100800067176e8080d2080248504659c810ec744c000da0801945026eac8442080f76300013880780994c80020081d2fd0001788006605cd4001e080082933275080180804a81004520802e08023d5000744808029ffec0096036c58005408014bd00a3f080ba0800b0300148482bc0800407007f8c80200800c11010dec807616e8b8000e0e8934003407797c0054080057718c90c801a79026800c4286b3000180801669001080800e5df914002408008c30c806c802e0813ae30003c0804439d6280046080042500ca2c80540800af30071c4816a0805383020750808a,
  0x1f2f0000c08018df007848801e080300d01680c8030080076112b61c802a0f5fe80030080085300eb68800848af5800b2080051506eb5c80a408008e10598cc800a080430f0024d8800608001af017c0480500802c870023fc809a0800119011ec8801e080009d0aeb3480261b62500208049d40011c6dabd800be8f78c4007227cee8011431698002a6080013908008c300faed001a080317f000700808e457af400f0080011b01dcf480320817e430003208066b45bdc001208001c900a69080460800ec30034448008080023b31429c8018080011908001371332f5003409ac54500000c8120082d00100044480500800c2533f154802a0801183170c98806c01cc90006a640e6c00f21525e800ee080a175001704805c0d505c021c405e0c03a208005a70460288004080cb63003d2080082a72b000340e1d380060080156510948880300800061086b38805608035ef02314480762f2cb00050,
  0x802ec10084fc804804bf54000e080089f0ec1b880060869e5300010c80300886be700007480c0034ce400580801ee30d75d4836e0800ef903c320800a212ba4006c080a74d000414856a080194509fae08056026b9c00280802dc7000d5c800802c80c005e020208005020e23800a008036cd01bb88803203035c000c01a1740006080c911000b9080480800f290032208006087fc4000a64aac000900c5be00020240760000a02793c00560800a21003f20802808019a901fd1080e407225800142860a0000a0bce8c000e1aa1f000609851f00108080018d00e36080a231178c03880804c1500063c8368087e24005e65a300000e178fb4007008007ed027aec800e08000d3029318806008003550077d8801e0800bc300652c801202caf80078080c4eb000568803c08083ff0017e0800a09807c002008009a92366bc808e,
  0xd30dc8026216770c004208000ad3335108294080e83100025880140815f29000140804e19a7c400481d1e74001201f7f0001008007eb0c0690809237b0a4001608030d703978080382df890006a03c45c00060801d5300ed3080c22bf6dc00300deacc015019967c010608130ff003a20804ea3dc7c001e0800b9900b118805c08108d90005f0803c4b9e4800543732d00022971d24012e083f53b00023080ca24d5b400de09d20003b40fd30800bc01f5e0002a19ca2c00820800a8b00235880140802da9001160803c0740780016080aaef0002f48014080380500833c802eceede801b806ca480126080061f15006481a20808d9b003a6880420aee1c00020806943000eb08046082a0d300012c802a080025108005150181b10024029058002008018070959488066080011507d9fc801c080311900120c80b60800a3d0029c8800a,
  0x8037ab0044e88002471dc400120810a8300307080180488c00024148598001c081df1b00024080240802a25004e78802c0d9d6000f607f66c001208002bd007f9080520235a400260804e95000c20801008002ef012600800e080c5db000de480420801b37000a6082940809bb700108882d00dc8c8009c08005150066a0802e0f7fbc00020800d1f0fdd008028c63ed0000608233b300009c800c08134bf001be4803c06c78c00306eb0d400900813ed3000a2c80143a970c00d80800955033c748052911748010408089db00109081b01513d0007006d6b0006c08011630803e8801e7072bc006204562800762e7154008c045974001685d38800b422db200032bdac0400a20800685014a8881ce088f1c00e202dac80020386578019c0920a0001a58da0400763bc640005c09448510000288018,
  0x802d8903e29c80460808bd9007698806c2028f00038083d9f100008080c408ae99700007880080f46b8002e2971d4005603b7e00040193e600008080009708000c707a6b1000a0802a8900615c8026080029300e470805a8f4e2c00120bb868009a1baac4008a44acf000120801edd00474c824602c6a002282d03f00224030278016608000710ad5a480a4107234014201d850006808f71b3000020800c08000251fbd788030080215b001718800c81c770005a080399b00d26480407344b4004208000c108002c5018d090020101248001e1ad26c0030cb9bac008e080029543fe60805075c1400064080084105dc4880060b0ba40098080903100026c80e8080095973bc6c84c2083972b000078813801c2d8006208003972280948048043de4000c0b1974004c082d6430003fc80a80801ab90026dc81e606d54800380800223046e888028,
  0x5382000200800281005d20801e080155f001054802a08021e90050b0800a080a8370002648050165b9c004807989400aeb8e3b0002a0939d23000014810809156c900004c801008006532a7434814c3b594c00280233640062080055d01928080220801b37005ea480180801d210059ac801e08011d709fed080180836a5d0002a083fc03b028027e026b2400a208000170a97d880de0803379010c6c8040080113900417c802a08000a7080011533f6a900180b9d18001e080571f00eb2c80320802ec10007b8813c08000536e55f080f8d152200052080001d09603c802a0800c312da9c880260d8004001802fcb4003001a83c002e080dd39000210801808018d703e34080120801181119d9c8062051268000c081d3690008c08076d82d0c00360801e25019a8880420803d910006e480383c39d4003a0800607003d80807e08096a700042c80b0b1880404ec78629c0270080b4c1001774800c,
  0x800c2f0047708024080c133001098800c03ce1000140487d80070082ba8056c05a7300012080540d03526c80960800059199d008022080ddc5001e24802ad44d68001827b0b80048080011b0506b880260805a3b00befc802a0801af303efa8801e080009503a35480040548c400a808311f300032480620810c3d00091080d006c0f00024080d17d0002e881aa080052f0b834480860a8f6800040800355125d60800e03013c0012080004709fa60805453bfb8006c0803109023b60801e080076102005c80280800bfb040d34801a0819c1f00016080243df9a80006080004917db6c80824cd8f8002c4fd45000280d3020014a0b7e7c000e08e1f000820832a6100078c80aa080052903765880b802d828039e081d72b00027480de081de150016d080640815349000528803e1c6ef400c6079ae0013608004bd00378c80489f627c0030080236b005e748012,
  0x8025b100b868802c089230007838822000340db0d8000e0804fcf003434807e080795700d52080040801633006c78807e0801997006c0c80a40832b2500014c803c0803a130007cc803a0736c8002a08604d50000e4804e080149900a098802a53d87c0006036df8006e083b43b00006480340803d2d011124800c4db31400b408004cf01b444801e0b96580018401ec800720802c8700908480c60800dc93b8c38822a0804c6101ccfc8456028678007216450c006a0815d69000300802c6df648019c08013d500c03080f808039af02a680803613471c003008148310009c480160802a8306b95880061267740032080a993000188804608000df01aed4800c0800a6f004f74806e0802b4b0178b880220811aaf001074808a16e840000c080006b065a488030081b58006c08019ed221190801216b27c005c022f9c008a082022b000800801601ea14005009b4740052,
  0x58f68000c8089590300011081260800b5d07c09483647bfcb4015e080052f0c45e0805e08058ff00231c80260808333000cb8802a556a1400040eea64021e0800b3f02008080180fb6f0000a0c3e640036082c0d50003f0805008004fd15917080060a12c4006a08010933c6db0801408001bb5f69c8801c06561000180ee44000f0080002f3c13e080124dc7cc0050080041b015c5c800401b90c005a08c241f000060803c0f5b98003c080cd9300045080bc087e8930000e88076a4c1e400320801a7b1425f880180800ec30057c8802208110c30001148006084a8b10002b880080ff688004608001cf00afec815e05a2f00376080004f0800065115465001e080223900262880aa083db9d0000f480a2080036d00cfd0810208030fb00fd5482640803b890046dc800a0800b5d00a9b0804e046a7c00206709e400041928c4006e08008150051b0802e1058c4001828ff44001e,
  0x2ba2003720816d3f0002fc80a6080019908003f5010c510032080022d014df48040080041b00f624807414a11c00900801df900ea2c81b00800a7f00a7148006096fc800280800133080025f044ef90036083e9710000548012082475d000408800c0838507000120801a0803bad000c94800c02e96c00106da964000e082177500137880ac08002230cca80806c0800c89218c5880421bee5c004245ab60006c1329a8002001bfb80006080073702231c8040080017502b5e4807e13650000de080038f029b5c83fc03291c02d84c516c0028080028317f9948122080147511ee288018080496d027f088030673588003a08000970e00c4801e08002e758d7488026080349700124c80600801837079fe48022030f18001e080092311eb9c80380a37a4000608000b508001e703994100b2215ba4000e080035f026ec0803c080667d0003f8806a080274d00bd84802c08356d700010c802e08001b1046ec0817408001f704a178806c,
  0x803ff10250508032022c64003c080684500133c806a0800f47002520800e0826eab000304801e9ef8e80052080035900c6fc8002080748900976080ba0803517004d24808e0800f4d001b30802a08019c70009e480120800755005d48803c124da00260080139d016a2080660802b40058d280f4000c080009708000df0da03500200806f83000acc801c35b0ec00720809d5b008b5080e608113cf00316480ae0817a7d002188828e080062f0c1b1480160b790000367be96400060806a2b0016c8804e080074f0155ac80923956d8006a1b64740024083af2d0006cc80320aee98005202f55c018202a6e00028080103900303081f408002f900744880ca058f5c010403d694003c08004251324648066c826780046080036d08004cf00a9a5006caf628400020800aab001760802e08004c708006fb003bad00020801dd701504080280dbc90005408000493158b8801801af5800480ead080014,
  0x80413b00acd4800615154800360812f1700032480020224480040041f880090352188005008001e703fc588082080011b08003d100c99d038008081a70023bc801c022e6c00f04738d4003c080018d06c204801a08273f10005b0801e08010730077bc82ac080bbf700484c817a080031d280bb880ca0819f43000b1c80120800025076a7080200801633002c308046080254302b4ac80a808000bf08001372729dd00140800c8301a2ac801cb178cc0042080045d0f711080420d014c0012245fe8008c0be9f0002a08ad7c007864747c003c08408d300008c8058031cec007e0800b2d006fa8802c9b51b001120802b9909ac5c801428100c00160800be1a236d880423b23ec005a078780014008009d93c0500803408d08f1000018804e05571c006e052c60002a086296900004c86220800b7b00eb38803211328400060800ce3016958801e1916cc002e02e3800018,
  0xbafbc023a0801e8f0417b882be0800e710162dc80580803023090c84802a080041b01f00880080803c4300099880100594d800600800049041c2880ae368a24000c0800da300747c80262598b8000a0807075004a6480140804f3f027d24802e0923d0038c1ca678000a083184004e1eab18004808001df071418804403c190000a277554017a0801147002028800c0800e27390d50802c039fb8001808017090014f8816008003f102c2688002083f965000284801ecb5808006037fee801e60800bb7959f14812a0803b59008bc8806c02c1f0005a3c4d1c004e0808c89000840800608007c34368248008c803b4001e08035dd00d2b8803a08001cd05bfa480a402e634006a0801c4b0bac48802c08008f53bcd8082c4080018506d32880700e5ba80038080010111df2880c041f7c80034a668c0008608002ef0800335024b75001e050278003402da50004e,
  0x81bb3b000c84804408003f1414e5c804e2b70c000b8060690002002c4b000242bce88004e0834cfd00064c804608073ab0008a083c03f4ce0000e081eb3900029c800604db78000c08010f1001ae0806608009851aa424800a295f80001a0c401c00ae0627d0006a080eec00c20eb1a80006080393d001534801608142bb0010e0801e08008830077c48002087facf00002080340800a8500208880600800373016968835008025e1069da881e4080003b08007bb03d7d10012392fc4008608015b5027320800a02f1e4009008039bf00849c804808000111e08ac80e608011a70034d0812401fd580044030200012608050ef00febc80c6082c611000158800c08001a517e13080600805fcf000550803a01c914006e081362100040080280809f610005708018080564d00048080de34c2240014080015b080066501284500887a82e4005a08000f1012b8880f06b9388006c0800fb30038a0804a,
  0x8002bd0950ec82d4080d27900014480e008002e30b095c802e0c9eb8005a2da0bc000608c350b0000788084080041b0064e0802408199190002e8802c080adff002d808006089f2f300005c80340800a9300b70c800e08007cd4a4bf0801e2a2f6c00060812641003818802a01f4e4003c31a9a4001c08012b90125ac80120800dd300108081fa0801723009a84803002cddc00a804dabc002204db380042045d44000c080d3fd00867c804e08001f33629a08110080acaf00044080e808006b900615081f8080068308007c900288103c2497e4c003c035624000a024db0002009e804b000010800c0800329039938803a080425500158480140513f40052080061f007de8802c3ed88000400801c09001800802601ed0c0034099614700000c80a80800869b1b37c803e086613d000080804608025ab00ac1480060801115009078802015a8380028414fd80200161a5800a6083701b0006248054,
  0x814281003a5c800c08009ef0103d4801e0801421242fb8806206d2f4017a0802d890005c080225d1d64005a08003ad080049d005e690042020a9c001408001370a9c9c80220fc6d8001e13c14c0066c42330013e08001c100c4d4803c08152c9000abc804408001a3038c5c8070080015d1a459480023c3350004608011630063548062085bb470002e08024030148001008000c503f43880da08f564b00004480821b330001fa03a51c025282556802b8080041b9624c880103032b8006e08041bd04e8d4803c432a0c001008004fd0da0ac800c0510b40096084446b0002a0803808000c108000c70506b1002a08001f301070c800401e23400320800a63007c30801c6ad1d8002a080035f00465c801208399bf0000c0804408001f701d7688022080d04b00017481208c874c00c80646fc00fa22e2700206688454003a08afbd9000030804208004a900969c80624859c8031e,
  0x80fe2f00075c803808001b104931c80044403340014085de1500002c80720801d410008188010052ae800d206cbac015e3b2828000c234ec00012085d06d0000ac801e03d7e000a608069890018548042080102b01aa90802c7f7c080036db3de40070080001f5ba0048096080010f28c440803208b70f1000014800a0803161050988837219950c02420802135049520804008012b30a22a080060800751052d64803e107338003a080023901e6cc81083678b4001808018130045cc801a7e70300042080038b063a24802a438aa8002e0806d5d0005ac801a01abb8005e01dd540098cf95a40022b7571800da0800a9307fd84808201a16000660811aef0000e480aa62e28001d20819eeb0015cc840408280070001e481440801997080464806c02757400040800b23060f9c800e1313f000960a9f64003676f3a80070af25880006,
  0x800e2110f2cc82d60347b80444080049d01e780806e226a14004814b55c00120230f000a853bbe0004008143c30008a080200802dd300c6a08064693198000e1ff6dc00160800313911c7080627d63840066080085303ee408034080ca390029888006080020900e0dc80540835d3700017480020e692000be06b4b4013a081aa5b000110815008012bf2a2930843208008e101715c8124c6168c00360800de50037088072080135714cd84803e0593f800780801f4b02d5c88090082de1b0005188004d77000000c080015b07465880aa12b9fc000a546780002608069c5001f2480523c3b1000180803e2f00c360804420a3b8001e0800f59000e6c800c04bf34005e6575b8006808283800960801e2507ff34801c703dac0054bb3434007423bb1c008202a300013e0800ffd0037ec81aa080690d01bed081d411b3f802d6,
  0x802f45005274801a0802a4f009920801e0800061080028317f71500041a5f44003608002575826f08060195ed0005401d05800480800059080028d044779000e275cfc0030031c34001e0e0680001e0800d1f003cec8042080121d1a10408034080008b0605b880b4081cf690000f08032080775901573480fa0812b350004388014323930005e08001cd1028dc80140803b210019c480220804d8303bdd8820c08209dd000650800a04fd04009270c5b800b80802ce3000eb884e816bfb801e403189000120484a4002608006ad63368081c8080a3fd0044f081260a7bb400223ceca000200807a1b00062080468710d4001a0802c9300e4208022678dbc00080801087000d6c801c08003b957d8fc801e0800c2590e688801e180a74001e022560003008000470615c0805c0800cf706eb1880b8096e535000018803808000e308002e704b7a900900800527024028801ea59a3c00785b4ca40094,
  0x40d07c002402955c0038080afab0002ec8082080227f02bab880080df718006c1e3b6000640810d3f001428803c02a120004e08092d7000ad4803e0801dc50147f880120815c73000fec800402076c00480cbba4001209f3e8b0000188020164ae8001208012470092748030080281300058c81241795a404c405e2940258080f787000f1c801c12906c00e60801b6b009a60808202bfd4001214c4780048173dd80008076b6800101f55e8004208085eb003d2c803e08020c50007e8802a08014e3009b5c8028086cc7f00002480180800af301a3f48014080460900630480460804207000f9080ce08008ad057d2480460b2b4800300803cf100a038804483e82000340805b490005e880120803a310087b48008080022372cc74804c05877c00300804541004df480020c5b8803dc0803fcd0005d0860e1602bc000a042060001e0800167072b348048,
  0x5c2fa0009a08078d9000c248002bc9fc8006c1a86d0011a080092b035504801c1724f4002a08018b9001e30800e09ec7400346c663c002a070ae8003ea31284001275734800340715b000188ccac0009c039ca8005490e5e0000c0800dd345db48803202ab5c002a080041b00e110812008000473e3ff0813013ef90046a069cc4022603ed9000e40800281007c088030021e58000c08015f71e8670809c08005ab0056e8807a106d14000408009a3002394802408001c9103524802012d724000c2467e40046085551f0000308008080029500c6e0801624b19c00140807b1d0196dc803a08015910b66288098036cc80006080790100035c8004019bb400080800517008404801e0802ce9000538809c08015cd001670881008024d9024ad0801608002650b6d6c809c0805f5d004d948032080880300d778802230441c0030,
  0x1c5ec0012a57a50004801c0600010080080f149c408012278784000668bb3000261ffffc001208030df001220804008001eb00fae0807e0800bcb14337c80500800bb9035e6c80488c137c00d00800115d032fc813a6bdee0001807cf90006408004b1068b9880022412c4007c25a00400681ccf84015408067c10002f4831a439e400318434cf0002408004690098f880040801e4907af4080740800b9300a9d88028135d08001e405e34008689d1c0001c0802c17000738801e3040740026080033507c100800404255800260801fe1029a5c8030158a74006408381b50003848026080076d00300880160804a390023648096080037305a1e0803c080156b16c7b8801463fec00012080223900f91c80d6080017f00b49080da0c038c007007f05c00480804c5700bcc48306080015115174083f8649b7000101394d00008,
  0x8e0285000030804408043b5034f7880a210c9dc00c442dc2c00121bba7800180f1728009e08000b5080012504aefd002808077ad001be4806807118c006a080001d326928802a09090d90000548056080d0a30019a881ae08076690040448200087f2d1000064850e080037108003cb004f8100080800a990fd3d0807008000e92d54f0803212f70c00040881a4900014480149fcdf4001e080ab010003408022422c9400380800a2100eef4800a02a4980002080030163e854801808001b702690c808a09a9f000640b69580032098b940058080b1bf006d7480d208001cd08003b901ac710008080854f00a2a080dc08002c503d6688096083209300075c8002080069d002eb8803c03d7c000460804ed100030c801201c350019408011692a2248800a0802fed07d1e4802614787800300804645009578802e08006f1016a64839c082fe510000cc82b408009256a99c4800456be3c00322f104000425a9b8c0054,
  0x455368000c0440e0004e100c6c004208004eb03a040800a2b2ef4005a080013994b018802c0804b49010be0802a0d16fc000a0804e0b01ec4880ec050aa0001c0f382804f25cbdac022a0800107016c7080221e0f6c000c17cb8c0014a8f81400d609d2c000420801b4f005f9480124a2f3800e414f910000239311c000c081883b00172c801e080e35f0002488012080547100164c80a80800b6f0054748058083966d0000548020046d5c0172024bd00002088bb2f000034801c102da4000e08082df00a8c8801e020734007e080004f08000711cb1a103404247a000e408000a308008830206e900e00800db70381688004080010d0be8f0809608023350019bc8014083cc9500007c80c034f97c004e01b9a0003c0b34f8000a069954003208010e7347350800668938c00ea212890006a08012b93e4714807408039bb0003d48022,
  0x33850003609ebdc006c0800ae500d30480220475c800300ccd980002294a9c0004081c0c90000cc80320800a8b27efa880fc080008902de60803a0381840048080048103744c815e05852004800805cf900c2e0838e08040bd01b984807e08131b30007c8800229d0740016080035b73abf8802a0863f55000054803c09f30c00720e4a38001408000c52d9ac0802808003734ab170802a0800191088554804e08001fd01f380800c08003d70f0168802c080ab07007010801808012b911ae6080280801d871544d0801a080095900730480220802e7f0004c8800e2b954c002408030cb04267c8016080063d0028c8800206a45c00580808d7100b1e48062a5be30009a08000e9b01ad4804857f1ec02d60806be101536080da077a8c04c008056b1003d74804e04e630003e05200c00b2085fc110000308038087225700008080220a2f3cd00000c80b0101ce4002830da1c004a,
  0x80035901a9dc809e0801e4d0445a880180804fb70006f8801e5c2c1c000a25e7f8005a0a2f0c008c08001b161e5e4804602460000ba08001c100caec804a08002ef051718801c0801ba705a3c0802002d880007603e2ec036e0a35dad000008800c038fe000161866e400563a09b80268d4da6802240800c4100a3d0816e23725c00069f68f8000608005f347c944808208005d1003048800c08067ab0020a0802a02f124000e080169f0311b08022080101f00114c803e08025cd004270801202826400340800a85d80abc80320bb180005e039f54001808018ad008cac80200805179001de4802e16a8c804fa080205f0051bc8058080029507365c815e08007cd1ee8d8831e0800a39009ac4803401ce240012d2b130002c080024107ec88803c080004f08001af469901001c091566d000018802a084ea2d00006c800602b09800681465880046c31494000e,
  0x52ff3c00e4083b98d000064821413c674012208191110002e0850a08004c758d21c80240450ac001e0247d8001e045b0c0010b897ac001a369e08004067f608001e080159b076ca4802c08010af03160480220801723015a20800608010f3000f0c8002081732d000f50802808003052b2f0080482806b000140801253399d288016247044002c26669c0082080026b68e74080900800557016aa08134080050901d3a88004080035f8ecd10809c08003557e4fc881387cdf88005c0800185023e708022080191b0009e480240ec0640038080049d00d28c803a081663f00012082ac08015bb02af18861408026d5000ca0801684b3040012080b9f9000150800e0802ddf000e8c802a0808bd5001b20804208023e300f064801e08003fd21b1a080280829f71000a5080020801d9500079c804e01e9b00094154788000e1ddb74007605e7400014027128003c0d3d600046,
  0x800223ca8c7481de080873500ef1081ec082b0e10004f880080804045018f38800c08009ad0029f08058080002b4a8620804a0807967000afc8076080029308a96080bc0947c1d00002880c0080153d001a7880480800107080010d01d6d9007c6b14e0014035c7a0002208001cd309a8c8236080033d02d8b08006081008d00091c80100802fab060edc80500800829003b9c808a080b2fd002590800c0800823003fe8800408001af04dd9080360800ec3047a6c800644d468000808006550ca94880165494d400260800ed50047b080480b476000b40800b99011f68808a08003df006334826a08001393461b081fc08023dd01192880de02e02c004e2deb80003819c550007e0806241001fcc802a0800f4f0022c0801008002cf05bb60801e01c43400501a7f2c00040800d8d0cb87480f003e82c0008080004f0ce50480aeb3fb9000760275dc007a08013c300955080044b829800180802a1d0010f880da107b240048,
  0x8002ab00cb88805407b5a0001a0338bc0054082cafd00014c80dc09500cd00000c810a08004b1067348801e17f144000cce4c1c002210c9e0012ccd306803aa080401b0212e4812a455e20002c1107c8003608012df004dfc800c0801951001054803cd86904008a08016250f84b8801831914800a0081104d0003d88032080202d01c66480580801ecb00189c808434113c00660833f5b00012080b00cbc00004008bf8000780802f110027f080cc6ad148003808006cd0bc078803099b2e8002e08002e70b532c810e242670006e080014b04b97c80060805c0b00e5a8802208088f300350480a208076b7000b4080500824e0b0004608256080dc9900131481a0080ec400d0080096b00654c80080451b400640bb8b4002608b2d0004008005ab01557080960f04a400020802c1702f1408024164428000408003550b11b080a40c425800ae,
  0x436b000440801a2f017e28831e08012d135a0348022080794b000228801208002236e601c807a076d30000a8a351c02a259f1080036080a4cb006e74801c2e6b84000c0295d400200801a0303830c8006a7d190005808009350c48c0802a0800061088e3c8012ac00c8002a0af26c002a06a5600014081fbe500134880a28d95d4001811ac1400220808d5f0006c0804e5e680c006c0815a5b000d44802a0800167c1432880c6028ac400060828309000a20801489b928003a9df8fc003040d544002a18cd50005a080316d0026dc804e01eb4001760855a110000c481c21ad050002e0223bc002009b68c016614908800680800e7105ee3880f008128110004b88028080e2d30003a880120800d8709e2d4801208002e70178e0803e7fff04010c07b4bc009e08162d10001108028b39b800018761cd00024,
  0x8001910102a8807a0802ce90a0744802808d596b00003c80ae039d08001e0aaeb5100000c800801ee2c005808030b9000bf4800e080d3fd000290803a08003df019d048024080327b041034802408000ad0164c48024080041b0735b4803e5a90b8002a083f4c700019c804205acd000340505f80014080137b029bc0801e07cdfc00a82384440052080c739000cf081820800053240ebc8036ba992000ba08119990041bc823a0801a890173988010061d5804702388b800900838011000458801e080033701c4fc80400892d4001a08001850121b8807c48f810001e08005fb005a0c805475f78c001208019932136a88048399618002408023590de510806008004fd02c0708014080ddab004c48805e40a72400480801bd706497480ae080026900a74080784a829000140800eb904ac988012082e32d0006c4801e24c148004808013d90b16b88004028110001e09de0c0042,
  0x32b30051c01fbc8010208066950188bc80b235505000060801d8710e1d4801418985c01fca82a54001208000a70574e080181c1c7000180802f2700414080500a82e0000a030114001a0800cb32b709880463f468c00442bba54009c08021e502c23c804c6623ac008a09b8e0000c8070d800260800de5002654801c0db114000c03cb1c000608003fd042ba08038083150008808008410050a08062bf1eb400640c038402ae8a3cb8001c08c70000380800059037f908090080ba650003b081a2086750b00003c80f80d084c00a608024dd005c1081b80fab80016c,
]

theorem S0 : RSFrame.seg 52065019000000 52065019997900 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500514414014114500514000514114400514510014410504104000414110014514114514000514414114514514514400414510510514504155151514515555515454115550514555551455555550510514504515454515454514410555514514510555554555555515455554514514505555555514555115554511455555455551555555555554555455555555555455555555555555555555555455515551555455554555554555515555555555555555555555555555555555555555455555555555555555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065018991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52065019000000 52065020000000 52065019997900 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500514414014114500514000514114400514510014410504104000414110014514114514000514414114514514514400414510510514504155151514515555515454115550514555551455555550510514504515454515454514410555514514510555554555555515455554514514505555555514555115554511455555455551555555555554555455555555555455555555555555555555555455515551555455554555554555515555555555555555555555555555555555555555455555555555555555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065019 * 1000000 ≤ n → n < 52065020 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065019000000 52065018991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065019 <= b) (hhi : b < 52065020) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065019 52065020 RSData.cov b hb hlo hhi
