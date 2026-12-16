-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065221
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:18.473769+00:00
-- url     : https://prove2.me/submissions/77a2809b-2796-4aa4-847b-0e2b51fc930a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065221. Every even n in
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
  0x1403140018021b8c000cd8e26c001e08000651e5c3080eecc5d3c000608422530002b880140802d71001e40801e08016af0aaa1c80280a331400300800b15361374802a378000009247b54400300f4e44006ada2bd8000608003fb014c1c8018080532300ec64800e0800a7b003a1080068f1a3c007208005770084a0831608033830076a483c6082f4e3000a68800e059a7c004c05f364009c01f20c00140c353c003008006553005ec8024cd5454001208035bd000db880b20801f99000ce48008a33a24000c0a9b64002a08004094af468800608001cd00fc0480640fcf84004808272930001a4803eab210800520805d6d00267c801a08ea57b000050803a13131c006808420d30003448042b3348800160800aed02bfd48002480998003a6fdbb400447a15b40066080007114d070801c37852800380801d7500c5989628,
  0x2714b80068121a18009c08001a3350e90822e08d8a9100004480609904c403e4080acf7002e6c8028d090d4001e0735c0000e080064d00ba1c80180801813199acc811e080ff9d004b48809c0804cf30004808012049d6400301e120c00de080184d000fc080060c9174003c0b60dc00185e065c004e0800469010d10807a4c0f4c004e0804c790017208034040c3800420800f3103d8cc8020080305900094c801c080059f272e7480020802b990386f880340800665011910800608001a50cfe94802a1ddf30005a41580c003208004bd05d9088040cf667800543c55b0003c0800f6b009ac8808c08023270006a0804214f494006a0803f3b01bcd880e60800709005e4c80760804115000ab0850626dc6401fc08009f54dfc7c8012068088000808025430aac38800abc0c3400e60a00be100000880341756b0009e1f9264000408017cb0050ac805c,
  0x802cb701a6b8804e08001850e8f2c800208090fd003c5880724c145c001e05792800180800f4f1b3a18803a05aa8c00ea08003290242d0815e08a91b700001c80b865e91401d605a928006a080354101f974812c386ab400ae08031f70025b0802006af900036080305b003dac80228b2660001860e1300026080690100233c800a03cc300068026f8000720c5924002808025bd009a4481ce0800223080039700f871000208001b72605e480a80802a6d000794801c04395c01e008f1e401920198c0002008002a559e60080301631e000c608ceb4001609805800200802add0122f880120800c3100670c80e80808d01001a9481dc0746fc0048081e5cf0011e48154080010f5384dc804e080010145e35880361e05f400141994440042039730004808002b300a7808040080148d006c0080060806d4f000a1480aa0b216000780801b2319cfd0807c,
  0x8e8fe8002e080013309b46c808609fb300088080018d0381c080c25990cc000c43e98c000a03a890002a0800fa7002574804413f54c01125f8bf0024e0801b4102902480d8137414027a0803229006870827e08003470583ac8016080049302d4c880063ef4cc005408010f10020c4806c08006d95573c480020800a8b007b08800408005991afd90803208001af4c3e1480180803a63021a6c8064080002f080014b07ebf50012081e6110002d0800e08d65530000348150728b34000a05eec0003006c960001850c3d000300a63b0003208074a7015284800c028b5c001c0800d3f001284810e08001070ddb80807801d970034a76a21c009c08027e300595c823e081c23b00145880620800dab00b504802a1ddb90001e338834001c0561e4001808001c90114e480301bc9e400b406a8fc007aa641d0020e080015d02475c80541e6f6c00d2,
  0x826eed000cc480040801105044ed4801e0807e290003a8807819495800020802737000e748012082cfe30001008010080030127702080300800869017b80800678441c00028fcf50001c0917c7f000018805a27b19c00320800c7300e5a0804804f5b0000a0247d40032080014b08001c9030729000a0826e69000384805008006d902b5d48034023664000c0805d190004a480420f63600018122490001e080692f013404803806b42c001806b2e4009cc0907c0028080074539501c802a0826eab00049884a4080028300609084bc0827d8b000108803e01a00c00300800fd902d1b48016080f8f90037b08036030984004a6ac31000121178bc001808030c708d82c8046043590001a38c94400040264fc001e3d5fd800320804e17001d5c8012183010002e01fc14001a252dc0005e08008bd0eeefc80420800a7b15f30080180801877003c90808c,
  0x8116bf000b2880740808fef0062f080cc0a23580046040a0401740ab48c00960806c290039a8800e4a9a7c006a08000df02f9b8802a08001c908003a1033ef500d40801faf00122c8012080dac90044d880100800bcf509a18801e08080c90141b4806e03b350000a080043f01b804811c439da40300081de4b0000dc8208a4c004000c18b40c003c14034c002a0802b3d02a1b08012036744001241a9d8000e0a04bc0054a69ae4004210b5c0001003e7600008918850002a4342fc0046080ebab004a10802a4901dc005a080125f0039788014080043f016000800a0800a2180c274805689be40007003dfe0002008a267d00002081660800053080011907220500b6080096b00bfd88384080025904756083a84cee9001743bd2d8001603c90c0084404604001808014bd04c9bc800c08a161b00003c8032080681700435880040803c850071408032,
  0x7f494009808008e9001d7482ee08002a104df80804008001396ce400801a3b52040036332260004e08003550b540c802a0800053030cd080ba080332b0010f4802801d6640012ac204801260807e79006f248024080006d029064809c0802c93004f2c83960801159017cd080ce0800e091db48c800a080df4b0064208002080020b078244801e20a26000040f5b0800606e0c58000e080010d0347bc80780801645068c8c8094080059300374481f4023c14016002cdfc0018080005302d4d480360d21200060080132d03bb20802a820b540008a481b4001608269f90002d08036b4abb400500802a9d0470e480062028080078046ac8017408003f14bd06085162d02fc000a0424e000140800e6b01e3f8805408013c326701080280803aeb04fbc0800c395e680048080031354ff488012080009508000a306f1bd0086084fdfb0000588004080032900dce08054080011508001eb0406390060,
  0x828e130001dc805a2f2598003453e9e000a854f9f0000c080006b080011b5af079000e080655f017bdc803a07ba08001a0675a400100826aa30009548026081caa50000b880160a7c7c00b008000b50d8874802a0801acf04e5388048075f68001217d2e401ba0807f3d00e70082900805b79000820803001e980001071dc600074080119b01af6880a80806e77007a9880700801a7b00250880140803cf100262080d0080271902d480802cc0aec8001612a2cc0006080015b00fa50801808012fd020ac0806008004099e430080fe2a81c402c208016e500168080684deed0003a218364002403c054002008304ab000064805a080002f08001fd04f10100040df308001a0828f0300058c805e2f8f68017008063d9006868813c08029d5007410816a049f8400a0d2d7dc00da08012530069b8809008005170c9208804804eb18003a08000bf080094d013195006009b9dc003c,
  0x80ad530018808070080003507fce083740841b910002488010638028001401a150003a082966f00006c801208001cd045b28803c080021d1cff20805c054a48003c6a567000100802881000570864405bf88004208014b10158b4802224ffc000447ad89800220800de501cd1c80302a9f0c001201b5d00044081171300026880ac38b350000c0801d87098ef88026080138b059c2c80520376f8009c08003fd021db081ee08018b924b2b4804e02ffa8000a080359b002a6c8014083558d00006480120c5708003438d330000e32bec4003a0801c3d000a80804208017d50015848230177b9c04f0212b8c011a081f7e9000288801208003730a2ad480080800565017584802808039e50008ac800e57650800043eaae0000e02cda4005808000fb080060d01a70d00320813a170036b0800a0ff21c000801bca40006080f6df000b808010080ddcb0014a08152,
  0x800b03030544803c0cb27c001011d75c001408013df004f6c8064625cd4007808002d704911c84f2055d7000301e49b0025208090430001ec808a08082c7000438803c08070270003c08054080063d0a4dd880267b9434004e1c2550002202e47c007404270c0012080030507592080fc08ef377000028803c2dc6700046142134002c447bec005426261c00180cc7cf90000048012080259f05c5d08004081b1490001388008080011904500880121d70f4001e1fb3c8008408029ab005b30800608718b700009480728fa9a0002808003b3009f3083020f4e1402ec1d946c0086080b6d7001238805a080388f000ca480be1d6658008cbf50a000b8552e10000e02477c001c080fa6d00137480188f946c005039efec001204cbb8000c081600900229080300807e7d0007f080580801e4d0576c0801e0800047080010117271d0002,
  0x1a3e400486ab5e4003a31327801b202b34c038a0800097d5e7408060284c0001c6044f64001e080018d06985880140ad0b00024967ca80058080016708001af01ce190006067cd40020080064d87ed44800a080591b0235c8808c4c86a000be08035a10014648014080047f007684802832885400b40840a2300003c800823c3d40004080571303066c805008144850034c4817206bfb800140826941000080801c0802eeb00052880f008001a5014d4880cc08222a7000150856015e410003a080011b00d4c4806e28bac000180456d0003c0800ed1002ea8804236a28c004815c82c002897089c000c03e5ec001208bdfb30000788036104784018c0b9a3c0002c7a3f0004208009350193cc8036149000003a080848b004e84803c1005cc002a08031ed02bbc0804e6501e4003c84cbdc004e0470d00032,
  0x8008210d9b64810008006df62dc9c808c0803929043c0481180804b1300621c8006268d1000200317b00042080055100b35c80064b8d8000b8080008b03a530809602235c00200806e9300166c805e05c898004e0807a0f0006fc807e08058d300033080421dbb8400720803d330337688114080028d03984082ca084a6d100023480de8c48d0004e0807057018b1c801401c4fc0090080017f291104801c58ce2400140b2f84006c518f140034080198102268c8002cfe378003c08025e103d4b08060024f7000460800ffb003a44833e08022bd00fc68800c0800e4b001270805a0816619000244804031620c0026080080f126770801208001df080094f0083a50030080276d0748ac8072204d28012c0800d8d1613b081600803a270256508042b2947c000c020c04004408001c901246c80a008043e700c06c806c0800313523f74805008037ab026fb4801608001e74032d8801808005ab008148800e,
  0x75d65c007e0e66b800a20800599014ebc8114028f7400de25c9200014082cf090005c8801203137c003408002e31d543480500801de100ee34801c01e954008c03adec003408002dd028a6480aa0808ec700118080307f27a0003408000c12b153880542db19000e05c59100174080636700345880cc2479f002e2080098f56d7e48052519d6800fe0329b40018abfecc00ac0814b5b0015fc803602f92800860815d9300031c8058080da770042cc80d42030840010080040712adc4800c025f440068080038b045f8c802206b8f800380800955002c08804e02459c00640f84cc00240c56dc002a08131dd0016f880300800119015138803e08000d30a373c84680da8dc00180800335012fec807008058c7009c6c8012080017f27475880304fa9e800362578d4001808077590012cc806e3865a000fc035b880102,
  0x80b1050004ec80fe279b5000580568e0002008024fb0d65e0807e829a9c009010102c001208001b101aba080160930cc001e08005d5786df88014080009d080069d023cf1021c08018d900a5988006055eec001805bfe40040c193d4000208003470051b8807008045610077b8804e6d266c00320800e17438d48801c08006853bec80805a0818bd500138c8200200000554b5e4810208232c700009880d80a4ac803f60820eb50007f4800a080032900463880200806b2d0002a8803a0800b111d787c80060801ec100b9588012021bdc009c8ff9dc006802f5f4001c0801ec7000a8c8012080448f0003f08006080215f000cfc803c22bdbc00f06eb0ec013a064e680006823d440010091375f00003c805a080062b006e28806e081387d00010480120807cf70009f882268eb38401760800493880e2080a808d7279000050810806b78000220800083610284802ad18a580072,
  0x2ba18002a08001a500c1fc800a557fd000180808143001aa0800808875000420f715400ba4f5ed8019004f33801643b335002448a3d38000c8a08d000960800101080058f0138850032080175d2681c080302f7920007c08012b50ed97880c6083a8490002dc80600800ec30225b4821ebbc420004808016e500781080160801ecb041964803066aaac00020800761004e40807c08004d5354a988024080d6e1001200800808002515f52b0801e08017b90378948006031148001ed04d0400100800e7508c2d4817608005db9c15e081d2081a101000bdc8062084396f00009881a2080362300da3482600802eeb0005a4802212f5d0000807396000543d233800281e973800c6080ceed0003548026021a7000164b1f5c006231e520000a02001c003c08000c50800443056875002c08017090778cc80760800a7b00a4d080620800a7f004a74816c080007f0432fc8114,
  0x3abf3c001a17317000180198a0003a0807bb3008304803608013ed0c6300803c082961500079881260801e2500123c803e08001a308001b7078141039c08008ef3a4528800408000658d8b80802a0800c5f7fb174804a0801ead003748804205972c005e0800f290055988056c8d6ec00b80c4e540068184ba400a20802e19019c5881ce0221e40034080035b05e47c80da122c90000675aa74000a080103f1ae8f0800c2b22580078080a4d10002588086080319f0004ac802208001df00a1e88072082d96d0000fc81f444091402d0071a1c016e130d90004001e930000608000d302b524802a0800425212eb0805a0800053031c2c803c08043a9000b7c803c08013930465b4801e03c690000c43f7e8000290add40040080465d010ac4801ab60ae0000408003a1461f2880780800a750cad888024080040f155e2080f00b1000016408b1e9b000028810808013870323688018,
  0x80157d013e7c8082080006715b280802c0869cc7000158801e0803e630022cc80c00805777000604802a25f2e8003c023c20009c256dc800781b2428039c08002a10820c08048a41490014a2231b400060804de1002e90800a02277c003008014450f0dbc80025d0e0800220803ac004a08871df000040800a03fd1400a20815f0b000168808a87ed240128080922f002d1c815a08002a5250cb0801808046d501e7e0803c08d97ad0000488008925ee800760804d290406148018c7c44c001e23bec00108042e10000205ca94001e079c7000400802fab00063080120a56fc03d4360544008a08046390007d08066078ea4008e32eff8000e080ed3d000164801e080050b09479082c808004550927c0800c119e3800021965ac00f4080a5f700045c803e080026902e040801e08454a900044c8072071aa0000a01b0b400e4,
  0x800a7f05728881c4080030502213080a001f470003802780000040800c9d019b78801e0dc32c00560d997000182e3fa0002e12ce1c001a1c9130010e0801b9d15083c80b2080094d0096908062511d8c02c403cd4c0142974a0001ac0801c9906363880180800d1357cc5880583facc8005a081d0b7000564805c03158c006a0c1428003c0954a3f000030802c8e5e08001c0800199081d8080fc88b8580038086098023a080169301571c801e080b4c1002d98804208080cb002d5c80040800139af992c800e9a8c400070ae1920001e02cf640008080668b00410c802408245ff00019480be083162500015082be084dce300029480de0800049150c788042507a14009235a8b00042082448100010481a806aa3401f2507978003c0800443008dc080c60802527000d5c80a25f6cd000260800ac1001b94801c0d3b0c0074,
  0x8000c102bc08800c13e510005a48b4cc004a08003710800617007ce9001e08038a700a66c803404626c0014080d55900042480ea0800cf70225b8831e08002599307fc803a0800049145a28803c0800b93002940801202d3540020080026900cf44803608000e5292eb0817a08189410001b480de03a9c001500393a00004080003d295368804a084738900004c800a0bdbd0005a285d8c00901032e4003c080316100510c803c0800bdd001f4480080802605072de480580db7d4001e06d9b0004208003970058ec809208231010004d882985a3ee80008080115f000fb8804c9feb500014080ed37000628800a079ac4002a100000b3e4ae080300809de7001740800c0800241080028100e71900b60d052c02c4157f84008a0800115052720805e2c016c0138080821f002e8c8042228f30005a0800071042dec802c080002f08001b10f7515009a080793f000e708056049a6c002e08006d900c9188078,
  0x801dd7005388805c08020b10408d08022080044304d514801e04cc50002660aa44006608024f500ee78805e08096310003e480360f7a70003e0289dc003c87ce74018c08026530048bc829e0f56b800b608002a10086fc801c450b64006e0801fff000758800a073b54006c0ea9b4006e0804955006f20801ea6312c0016080023b007d28800e0829f6500064c8004046d04001a080b0510011608132092919100001483ac084e23f00003c80302a1d64001e03d0c800240285c000680803e41010070804c08000e3015378804e1022ac02880800c410ef22c803e0800b235ae6b0802a080210d00460c8018138154008434c1b4006447f2d4000808024d700124480100803f4102193c8090043bb400062b4b8000d20806bef016b6c80149679ac009c0806d2500aec4815608051f5000470803a01a8ec013a08004cf00e3d881bc080e7170009708004,
  0xa8f2f001a4a8617800400209e8007808004250b0a7880120801b4102262c80aa08006f70137c0802e07f1f400060737e800f0080050900bcb88006087479500003c804e4dbfb0004208001150744cc80c601efc00020080031300f080802208001a5084eac802a0803f5f0026e880480800805074da8808008005f300ec6880361892ec00880800821c4f02c82884ac91c0074077b4c0018080a83b0005cc80b8081125d00014480f8080186713b0dc801c08013ed005694835408000ef05175c81ca080314300d76080ae0800bf500c8e4803a08000250beb90802a080630d0019ec803c0801d4100a404807808170630001bc80062b9cf8001a01d294006008209470002bc8018081485b00025c803c0801c5500254c806009d5837000014801e08002330266b08082081c54f001a7c80260805b2b00ac60800a08009eb55571480480800b23025bfc808c152fd4008e08008e92ca1f8820602371c006404520400c6,
  0x2afa0001808063e9000c10804e041dac001601c5780050080010f00ecd88030280e3806400806f7d00b1a8801408204bf000140804808e34190000708058080004708000831e6181002696630400360c0d88004c5e4c70002a08124b1001194800e0593c0003008087bb0002208046024d8c002408018b308c13c800c34317c001208009fd0174f08032080b0cf000e8c808827ffb400e01a31a40174087f1b900015480b20800a9f0225f08054022938000208108a7001e7480240801159014a6480220877519000048802408004190b7b10801203a62c00360804253002640803c08005e709dd8880420800029115914814608002931a739884a47f0b500006080a129001a8c80160800ac100a0c88030080009d046d888018080058f0431b88048292668001808001f3346cf8801e09c95400740807af5000e0c8018d7f6ec000a38880001320814ced0002ac804e080833f0003008008,
  0x8000fb15a068805a080065b008214808c08298f700017c800a0218b8009608008bf08d234801201b6a8006008001990800617017e39002c818a50003c164eb8000403d470008a083d00300003c8036495e10001270db14001e96a77000aabd69ac00a006ef340024081ac0f0000e4807a0800259107de080b208096a700023480f208010870a007880b8085f8e500004882d809c8c801660800971004d9480020805cbf00bc18802a080647500232c801e090b5b3000038800604e034028e02497000fa080109312ad1c8036080266501209080200800481004ab08034a612f8005c080008b080016718ef31002e0831e0d00012c819e080bb43000df880300eaca8001e0801a0300a56c8074080141b003a9c800408005db090b7c80748f0384003c0802329000f3480040aade0500000c800c080006702994c80121c43b800bc080094f12bbf080c6080011908001370e155500ca0adf70002a0e5e5400ce,
  0xc21300004808072d9001650809c08000c5d39668840e5ad98c01860800b2d090db084800860a4b0000f0800e0906bc002e0803865000f78806237a7640004080092b5de22c800c080aa8300105c80b008032cb004b148028080ac37000294800210000a320ce00803c08099fb00713880120ca2c4003426844c0020080052f2072b4801208033a105cba88030c12488008408246970002908066080016f02cecc8030080c3490004848010080102500858c814608045310090c88018531238000a0808d85001ac48068081324100012480460801835001f08807895f388005608016eb01198c80240bac3ab000004830c0800c41002aec842c080189b000acc803c175634000610b460001007a3400024232c380036c315b40006080001708000951e7801000c259938005a0801e3d002ff480622afcb0001c032a48000c08002f900636080a8d6a610002a06a464003222b20800a0,
  0x80e755000118801208187ed0000f4800a080021d160920806e01a9d400661b87f8000a08004d5010be4805410001df00f5948068d4506400060800e4b002020801002d780004a64c0ac0036025d8000040800b0302b8a880146f1070001e0800aab04840c8024080d17d0073e4806608001a51ec800805e0805ba300cad4801a0801369055cd08036081ff8d00007c802810000b3015444801a0801181168be080400805d6501c920800e0be439b0000048024080230b0fda248144079fb4049c0800c6d02403c803e034d0002da080112d3dc2b480446b7b74006608037750048588028abb6e8001412a48000e405a35800901b1628003a6631a400120a1a00000c08000170d0bd8800213a0d4002808037df004cbc800608003f10b710880200800ed1007738805a0801df5005834802208001392f7a5080080813c390025c080420806ddb00479c803608017e900f8f0800c0261f8001c,
  0x8050c9000438800c0800449065100801e0822cff00009c801206a0e000120cc5940072128f5800020800e75001244802808024850335ac803248eba0005e08c4d2100006c802408001e7096fcc8072080ff4d000fa88024080c635003150802408000e908002510602e9002a2d894c00120801aab03c0f0800c0800737287d188050081224d00092880e20ec79c01c20800d2d00ccf0804208027b90dadb4803c28094400960805afb0096d8818c2078d0024c080136d01c15882044cf35000c864888001440801ce1054c88800c3ab6a0001614100c0014081b9e300022c80060800089408880803408013491ad94880087a88880028080371b05db58805c02c60000280809749000c30802a08002b30b436c8014094104d00002c801002f7e4001a0800409104b6080e20800e591822d4803e08022db07cde080480ad5f000be080d64300078c8324398b5c05520802d4300c37880a20803a270087248026,
  0x803e23002090802808003b30ea2a081323706bc04320801051088698802402ccd0005002641000480806d7f0037a08090080032b0289c080880802eb100645080204021f0005801a0400008080009d02917080880809c230007e0806e6a2f1c001008002b3005d8480200800d850020fc801652e9a8006e08030fb00f79c80d826c014000a1214e800140817d970012708030080215b00d5d0801608076b500029480540c0b4c000e04306000480347b0007603d26c003e5459980022080028304baec80bc067c7c0034035094011608002b300e288824407f4d0009606adf400a80800aed00666c80081fe34c00066ae298004e08008ad0205dc827c084856b00022c825e08343f70000b881140800017080006b0ec54100a008024f5001680800c01e468005c08033350057508010080010f1ab170800208005cb03216480061ade80002a080017b04ee6c800a,
  0x8003370078288360125698018c0808cc500037080281721400054080003d03d1e880740f5c30002277cc4c000e074e30002201ddb4001e080031310af7080080dfac000340a6f0800780800d037146a880920820bf10002fc80c408002dd205524804a08003d70df38880b4080223100314081423fc4ec013404de9400e20804df900a6b0806e0801b37000d7c801ccb8b0c000608076db00b970802a0800f4702cfc480180804e4f0145d4801a08001b100935880fc218d4000ac0d15f8044c2c9db00022080066516f32c80368342a0009e16bdf4000a0368d00012097610d00000c801e035c10003608021af001b248050081555700200c806c05a2e40084413b34006008017d50040dc828e2e548800a021145800240800065080042505d121002447db8800ea0800b5100dcd4802034fc9c000a0818d1f0020d080140366c8000c,
  0x47580005c922468002e08000713e010c805a08006ad2eace8c03c0803fbf00ce40800808005174ef670800a080128f29ffac800608657d100003080140801273016898802e10b9cc001801fb0c005404afdc0006080265905aa388018080015b050d78802c186e2000b289b58401080811baf00180c851023eac400320410c8007835a818000412cf3000502b20b00022089dc250000248056160ca0001e08d9ac002e08001bb04c8d88030543018001a39a43c003c08004fd1f66f480360c6dd0000c0891dab00002880400800107080023b00d6c9005608057070081ec80400239f4000608000c70666c0804408021a10345b88034080028300627081ca32a73c008408014b101331c8018080245f0030ec801208024d7024fa0803408694990000d880b0080ac7f00449880a005e1280036080a561000954802c08312710001ac805a04012000a21758a4005a,
  0x3740c000c080a021002a44804e291c98005408020ed0568c0803008002c5016c60808e1c66bc000c0800595002de4801408b99a5000044801808730db00002c80167f2768000805f94800060809f8900020c81e4649a3401f40806817014ad480400801ab9016a4c810405efcc006404a76c00301c6704005408043330003b4802402466c00c608009ad381630801a1709d4004c0e23ec00bc0def6402dcc9dc04000a08151130010e080300800a630035408038361b5000640801ca301a02880120a9c3b100000c807a8220b0004208047350133948016117b4000f0080259d004f2083080800d2b00c290810808001b70da740801c2251c800123da154003c35e1c400720ad5080104064880014a61d734002a080062b0113d8802208005b300321c80362b63c80002080045554251c800a080015104da90806c0369d8003c,
  0x4524c4000c0802f510017cc809c06deac002a174f68004c085396b0001b080ea08034e100234c81be0800cb91aa3a080be080157d004644832406db6c03e09ed8540040080018520dfcc803207d55800340808f45006f90801e0801e07147594800c169bcc00560801ead001cf0800a08181d50003cc8020080b6570058fc8036020750001e08967400541219f40048223684000c0807db70017b4802e080d661006c1880061195ec00b03014d40004125e8c0006080cad9000168801214fd6c002408010790010bc8018080038b00de3c801e081ca03000090803603b70c00d408004d50c949c818a08003c700bda8816e081551b00018c80781f2dd40486080083f00d41082066d7fa4000a1572f0000e08b7a3700005c800408c110900009c80a40ed25c004208897ad000040801608102170016bc803c0339b40002032338002a1acc9c0054,
  0x1118e800145507e0004e1db2bc021a0803ed70022508032634594001e1d6290004c8e8858000e031b4c00400800a1f0dc74c8038ac2ae400280729cc000608006419ddb50807404a4e800ac0807ebb0002108032080467b001fe4801008023ef05d2ac801e4eb9d0003609141c00500829c990000f48012b97580001e06bfe40070130df4001e0800a3d0d6ae8807a080067f0097b481a2080280301a0d080381b668003580804eb50018f0801e3c4f8c00c2080055d0075b081f691a49c003208001eb01b1c080282319f0010225701c0110080b8cd004d6c80be379470001e906474003c08005a702727c8002081dd9b000298800c080081509700080360801ec500139480180803b3900043c804242d36000be080016f03840c801e01e0180002080383300d46c800c0dc3b4004603cd80000208004ff1d6b6c80a8,
  0xbb7e4006a08712b1000150801408001fd06b5888270020b78007e0e75240268080159b104c1c82d00802f4d00074480507462c400121bf3b80022080155f007cbc800c5a8d84004e080026b019620800c8af5b80044098240003a08002cf01cd7c8080080025907159c80fc08000e308001070917bd0142082ce010007b0801a081ebf500031480160800b7b01ce30803008001af23805080020612ec001802520402ec08000ef01289480a80800cbb02eeb4808601b0e8001808356f9000238801e08169fd00120480100803b530650ac801408053950007348042270830000c0801d4112d7388064a0371000980800059030d60808808000c71e1590800e0cac340004028fec004a0801f4b00ffe880a608004258b733482e46179cc0280459dbc003e03d798001e0f779c0046080013330da40804e47910c0002080002908386080301400c0003c0a57d80040,
  0x6109080152021acc01e6080cdc1000928802a0815647002bfc803a080006165cd00804203c534001e0800047080006b20e141009e94d87c0010b8fc8c002424591c001a11db1800040807e47001ce080360f957c00200800745005f3c80120801085041570800a01a27400360803aa90028b08012080093500d854804e0374d0002408009c7052d8880540a5ae0003e086e3400460d4c88002ab26e6c0062081e0790001408022080011b38e70480620800223010c5880a80666e80478080110500685881440578100188080269f0ac4e0809a081295b00372c801a08063c1005cf880460800ae5014d0c80120802e9701690881441521c00032080006708000ef0aac85002a0800a57010cd8805e4a1054000e080e279000bb0802e0c360c003e0801c27007fa880520800851009a5c80320806d93000c50801c9f3a08003c08000ef127aa080121e33fc000e7074e0007e,
  0x8031a9030f30800c080049d01894880083bf068003c024c50000a08025f700c714807e2adec000e69287b4019e08438e3000098802e0801d410b7fb48312080028300ba18801e082674900012c80140803f670013c48028480ef4002a0207300020080c3d30017308012021344000a7cebb800300800593010f6880e6080017f273364828c0996a530000248078157284002a0800239080065500b911001808306e9000300809008000c501db20803c080be8d00037880623ea29c001e532168000c08132650003d0800a0869cd90000fc802a065988003802708800768c196c001a080059f094c58804e08010fd1b716c803a08060530009d880ae25656c004e0471f0000202722400180a474400460867f7b0000308056021a3c01d4c03bfc014a08003df007888803c08e79002822129fc005808010c10033fc8066023f7000184cdb800024,
  0x80021d591d8c802004508c00240801b650008d4802a080050b014e908076080040f0051cc8050080d09f00808480c0080268f0014cc80704a2b84002c21a5f40022080016f0ecf88805a0800565004824806603fb28004401e10000ac205578011401f680021c08002ef04b078810e0800b8d04e96c811a0800c250ae01880322252bc004608011fb00faf8803802ee580036080228700392c80d8080d48900791c803c08a3f310000c480060801a1705b68880b20809fc1005f04800851d09c00580800de50e7ec480960800397010d288216354ccc00080fa33400961025c000c0aa96c0000c083d49900036880060800107080021d0482250016100003d1411b080080807dbf008020801eb6be1c0082080025701d6a0814408023630fb148825408004192b3f908016074f4c002608c56950000288012080150b003fc480ae080413f002228802a0806fb50010fc806008005511fb22480360493e80004,
  0x729af80020144a88003008006f11ecdd8804c0800e9b10bf9080e00620b0000c080166f01eb188022080085f1eb7cc801408001191a8c64800408ebcc00c082116c00021eb26000644e62e8025a080630d005af481bc0800eb90147c4802a080008b02bfe8832408029050018d080360805aa1015c04802a080017f00a730800447b7580062698d1c004c181f5c007e080013d0156f0805ac65acc000608010870eb410801208003df3ef28c800c06aa04003c5abc3400660516f000060800fad00351c804a0820767001150800c03f7a8004c6608a0003202fd14000a09efe8000e09d90c003a3ee93800662690ac00e00c09bc047e0b5a70001e080004f04ac1c807a08229e1000820804e0800233014dbc804608098870005b881dc0805b67000340802408081430002a8802a08010e701036480b2daebc000180801d4b017d308012,
  0x7a17400ba04175800a008003290524b880fc0801eef0f3720801e03741c0026080055700cc88803a08042530020f4800c110db4002a08314a10004988006080a0390005f48236080014b016c4080a808090af008cb080c408fae8f000018805a080092300633c804208048ef0003f080180801e01012a80805c08030ef01484880a2144e2400820800355080580809c023f58009206313400120800161012d0083f0080179500cda080222e8b1c003c05f25c007e173ec80018081af7b0000d88036080089f045b04801864e3b400560800409003d7080160900d3900003c8026080245f034b68803616e6c4003408fb9f3000054809208064f90183808012080907300073c8004c5325c001e3cba4800560823c2d0000f4819608008690036c0836e08014751f35f480420800751002aa08154184f3801b00800d6901e7f8803c080014b00f5a0801e080021d31c82480860800709002758807e080114709c3ec803a,
  0x8005cb02279080460801cc900828c80200ffb8c002a0839aaf0004f0805406d7480018084ae01000098801c080017f01d100804e080008901e63c817408002d700d6ec80263f6e90005a0802bcd0016fc803408019fd024b94803008007f700411c800e0801669070a3880100bc568004a08006b900296c80d80800107080025101c97d03c608023d51126d8808aadb4b40048081afed000094806c01bb5400ee080009d080018d111ed1005a020f94000e01e380011432a898006603aedc000a8a78a800480802d07002868809608000a701a72480c60801e4d03fbd080960806689004f4480a802a6fc00080800e710046cc802408022ed00253c8028d2d5cc00240e9b7400780801ee30038f4805a080004308003351ed3e100fc08006491bfd68814079e87800700799f8007e08675050000b4800e08000a74cfb5080640800c9505daf880e00812f35002678802483f7a00058b11dd00078086234d0000c0807a,
  0x2b02ec00520250c8001208002f90062c4800208024b50246b080409740d000ba083ffef000054801a08f048025247b73c024c0806e9f0029d4809429249401980edf3c0050096cf4008862100c00260801e17183ae8801002cb680006080539f00726c801808192a70004a480202eb72400168a8a30003202708c010c0800a21001f2c80b6080807700dee880289a1e9800060cc744000e080013902ae50801608068d70018b48074080b0e900017c80fc0ce98400a6080008b035c5880927797ac00d06c3d14004e08014cb0115088036080fa25000264826c774dc4004c0b5af400440809c3500401c800a0803095005e80800c08003df09535880680802ff500537880f4085a39500009080b6081123f00067c825010e06c01380801c7305100c809202d5f000340804f19006dc880148a0f8000120524cc005810cb84003e,
  0xba90ac002e080035b09e160800e180b0c00180acdfc00667da4d8001c0cc3900042084f3a50000548044212b2400ca0859c5f0002708044273f98000c057250001e04993c003608019a900e73880b8080017b2d79c8801a68466400460800d03010488804a9da6e4001c5d159c0018080471701211480ae0800ad9008820804202ac3c0146080353b001a90817206ff5400860905b27000020807c08008db0032b8855e0854e0300006c806249c6b80022080291100144c80300817f8300018c8006080019901c6f880380800175080017b0128f900720801981010e04803c080fa5b001a3c8048024af4001608013270016b080b69c334c0024092dc4000a08019cf02e7e8811627cfac01a40a028c003401c1c400080e774c008808000a3198fcc80300a7aff300000c8014072f2c000641e92800240815dff0000b08024420ab80156,
  0x80049305007c81620802d1f00213085a208136ab00193c80400972e8500000c8032089fb9500009880725f52d4000c0d055c001608017c90093c080d20803e57001e9c80de18eee0002c080518f01e698800c080011908003fd04c311000a0800107462774803c081846f000ce4803c10dc7c00020803121001e88804e080d4e3000dfc80660800827004d008042081886b000d948054045f64008208012af04cdd0808c0a3e9800b26bc6dc046401fb2c0256080002f07c3e0801eb631b4002a080549d00d1d0808c0802ccf0b6df880be080246700081c80a842f5dc0026a44160002a085e34300002c8012080a4ad002eb8800c08041f90091d0802814ae40002a1a2b0c00860f8da0002208015290035c480560a29607000010800cb6ad2800040c6330003c0800c7710d298800808091db011848801c03f5700032080077901fa2c83700804d59002bd48546116ac000a842dcb0001a,
  0x833d450007bc804a08052a500f8788094a82970002608bb1f500001480be0800083080062b01f609009e3c362c0280080e16d00024c80d2080075101bee880020804601005474804007d16c0008023354000c1f61a40018569be4001008020c50902648080035834001e14df50002a0802303001c7c802208002e3055698800e08174970028ac807e082c9090001608016080006d08000c102916d00b60800923016c288604080078d005d008002085e609000074801208117ad0001d88082080007111c6c480120c0210000c08002bd01af58800808104a10006688046052a9402001b553c00a80802f0900e77c805a080610f000898800408003d170b21080420845b4d00003c8020081019f0007fc80ac88e504002601acf800f0312398000c080032b0053908022b1ab54002a0801543000ac88030a0c3980036084533700006c805a027c78004e08455bd00003c801809fd740038094d5400f4,
  0x52d00001c0800647081be8804808001fd0abd388002080bfe1004ab480b20800469029a90801276a0f4005a080107302aa98803e0801b5907054480161219b000ba0800aab5875d4803c0800ffd1756d48006030df8003208008510159bc800408061ff000324805a01dc58001402a9b000100801d7d01b810801a79da74003c085c56f00017c803c27b9ec00a20819e670022e882d60ce06c00a20800e095ac968800408020ab0294308006095de400500804625001e648028080157f00a8fc80500581240082080022300b13083cc08004c1086a188228080059f003e88801ad4b69c0012345d700006081e9c001803b30c0010080016108001c11113fd002c08013190015d480700803f3d008e4480127994e8010e083d9b500005480960807361010e30831204a124001401f204006008000ad07f9048066080b08d00027880242836d0002a0825ea300008c800c3376dc001c,
  0x8009250041f0800a080079ddbccfc8002089c049000038801005f0b8000c10000170800025221821000c0802a8b000d08805608006bb00cf7c802a080b5d5000c08801e08046df0007e4803a08000a7040e7880324032a4002208003a1008310801a0800301005a948042025888001e084415300016c80061fe55000180a92800046045a1401525790d0023216ddb404400800fb309ada4809c080224b0316f4802208008330021f080d8026c4000360803e65000444802605def8000a13af4c00620800b11002c9080227657a400d43e201c001061d6040008080006b06a664c006080391d001a98804008017270009a8805a083f26300032480ceb04878009a08696d900009c8002080004f0de080813608022e502de4c801202d9f0000c087190f000078800c0801855044c40819a0810f730001ac8424602cf403c2080062b033340801035ade0002c080006708000e3031d690018023198000c,
  0x1df38008e0804e2b006f0c800c08012af40050c80a407064c00720804d9b024c38813e11c704003a08009fd0526f8802a080076101593c804a3fb300002e0809c9700056480660414a800020837f4500020c80100800161119acc808a0800277087120805a080be2500045c805c0987d8900001485f829b58401e2080052702b480800a0198fc0036163b00000e080031308d6a48034037dac001e080015100ce40802056f200001e040a14002436182c0004040e9c0038022d240052073aa0003607f14c006823e30c005e1f03f800024ef604001008006d301ff2c8018ac3a7c000e080b39b004c5880180806e45019ee8801605e53c002c081473100168480184054040048080058100abbc8022080021d013a40801403b0a800be36f8c404be0800139068a208442080064d5912c480de0801807000ba0801e259e6c001a,
  0x800833007b20801608009ef0016d48008082d4bb00044c804602749800121196f4007407f3240036081dcb7000c208006188a3400063e5c8800acb54df00038080003508003df08f801008426f9a800ac0804f8100fa2081d60bdc1401ce02a0c8034eca7204021c083fa4000a08012b30013b080121a1d7400060805b1f002040806208015b5003f94802e0825d110002a080060800acf042b0480140801a4d1ea2c4801c08001c100a43480620800f5900401080040805209002208801e08017cb00186c805049fccc003c03233c00600800371031114801c081251d00051c804a09e8cad00000881180801c8d000ee88236080059f010c64802288bb58007a941af40684080681101616c801205c19800460808eff00030c801408006fd13045c801c123ef400720800071071bc8800c148320001e2088cc000e026f38002808004a9004f98800206232c001e,
  0x95486003b408024dd0d27a8813e080285b007b1c80a24798e8000a081626b0001a480661b0168002425d5b000240800eb102dd388012081908b00026480300780b4000805f6e4002208003b9024cf0800202898400b2174f48002a02f994003c021c9c00080801ba70234bc804608283d500012080020804c01000674802e08004cd00f3c080140800d3d0d89c880580806703010c688020060ab8021c503c5004548dd5a800420801b411d9c4c801e122538001e052df4003c0f531c00a80392dc01b00806085015f9c810808000df15e4b480ce0800fd300d738801c2dc54000141c179800120650a4000402717400125a655800569dce74000a088995f00004880380f2998003c100ba0001027ee80002c0801a7d001dc880a83a593800343f60300024082388b00016880a2086c2830001d48062,
  0x31337800e40804cfd039fb0804850000028fd1b2c04001de80000e034a24004c080122b1818e4800e7e733000220800955002574802a04153800420800191294b04802a0830b170009c08014080015b01cda880d00802f7d045a3880200805cf90002d8811e080c17300315c8132080193322717880d80800dff36ac688062080026b01a354838808060d9005b5c813e030318000c0800059080035f0b0e8100b40800185080044501cb4900200802da1007888805e080133702369480140802897031304802e082a1450009188044053330004808034190006808078069cb000300811ba5002b9080426353cc0016080b7cb000780802608001f700ac34800401ea5c003e0327b000880800029080005310ad61000e080a30100e5dc808a080075538dcd080420b366c001808102bf0027048012080ccd100084880341dc97000240810aff00040880d4080033501f54080640800cf70f5e3880442a1270006601a57c00e80791f4037a,
  0xc313c005a2c77a8001603609c002a08001f70111a8803803d5f80034028f5000080801ea114f0c0809c03d8e800280810675005598802408001a302823081200803995008010818c0800f0d00358882100800c11092bc8838001c1a8002208018eb00131480060800c5b0021a8800e0800cc707dbc48046077b80000c08002e70086b8800808008519bb598802401ae900088080006d7a4f0082304c84a0001e0ba19c000a02b0b0006e0649b4006408b997b00002480fe08035410065f080a0080064d91a79080ae03cad4002008142330005a4809c01cebc000a08000a3257088801e343c44009eadcb70000c316a780034164eb000920802351001e44800a08039a100df3880480800a7b002c8880ae136dc40006080aed10001e0850c0803d190008a882744a2860001e1f97940008080574d00055c800608006d908007e1003749005e01edec007a,
  0x82351b0000ac80d0100001159130c8062080042768f20080ca080006508000e907b96d00201c8ae400c603bf600016080025f1a6fac809e08029e3000de8800a080130703cb048044046b8c00d24c08b80160c443e80050051fb8010e0b163400f40802f0b00cd2c8170080332f0191e48064080009501f08c80420accc800423ef6f400081d0f84008402bc24011206fdc802700542e8002a080580d03207c8006c7b8e8000e10558c0042080201b0aab18801e0801da703f2b4803602b0a0005eb276ac007248ac8000c82c387000e208006f1022f4481a608007db2b62e0803003d880003c2cad18003c0196d0005210eb04011a0e07d8013208063ef00177c80aa084842500010081e008057b5000bc08090c197200030080050b01edc08040117e4001526d9e4c001c087d3d100003c802c1493140018,
  0x8efb33000028803c0e76800004080061706d548804443e910002a0ffae400c6038e3001ba0800821022d7c807201cc38005c08010c9014f00811a340b2c00645d9e9400d202982000d808051a70019b080600800e17002010818e4fcf8401aa046b8000340227b8004a4f83d4001008045af0006cc802c8074b4006a08000b3cce958808c027a60002a0240140010145fec00721d4f18002a08105bb0028bc814a0801567000c6080620846eb900014c806034684c00ae0806997003b00826805355003ba080058100fb648150080374f000954801e080043f9b8da0801a075be4006008011ef00ad848054879bcc002e4b0258001803eef800120804fbb00dd4c8008080b2b7005fb48022371340000608001b101836c806e0873f610000c8802a0803cf100e9a48084548d440036042a30010008073f30011708116,
  0x8005f30585a8801e0c83dc0042080215b044b9880020800cf700139c80340262a400200813f6900038c81e43fd404000e0800d2d00cea8804e3e042c0096080017525175081a40801ab90b4fc8837e08001f31810c4805808009fd06b22c805a0800ae70180a8801208162a90001a4804a08a34590000d0804e0898965000034801e3b72a8001c0808c530069008096081294700030c80480805c1d000c9c803008e5e40048c87c6c002a080008b181200804e04a61c000c0fb63400bc02624c00d86f974c002a0805eb7011530804808c763f00004081024ed84c00640800d69004bb4805c080113900851c80580824d8700012c807a342c3802aa08004b10081cc82c00891d7100001c81420800f951b60c0803c44d4c8006e02993c007008001f70fabb4803c13a88c003c08010a300b64c8066038d90001e080067f00363c80129897300062124544002222f4880038,
  0x8a363800a2080057702646480280802a6b05e3ec80e6080ef95000328816e080c24d00026c81f80876dc01c0027ffc005a64c7e8001208001cd0a1c34802608004c758911880b808003e504b828800c080040f19ce00804a088a9c00704a676c00200800527003434801c08013d50141cc801808013872c39948054080c85300117c80240801f9d001d0480140491d400606eff14005802546402360800e5d004f9080b8080210d04ab8080480801a230096f08134bf381800cac0c4d402e20405f0010e11d3b4004a080fc37001e80801e0e344400160801cb5001008800874c1c8004608002a1044ae480ce09a773f0000208004074088002008130c10004e880240781900012a707bc00ea0cc5c800100800b6f0120188146080161b0023ec804c080127d066b34808008078d3000ea4809a08003731b3ae0806e0ed994001e0802659018188807e20ef340022,
  0x8dd38002a07cc74002008051c100038c80a022fb9c01d432dd8c02820802f75066bb882a80e5be80046080146f34e89480141f04fc0072801a70004252d2ac00c40800ab50304bc81100802e57000ebc804e08045e3004fd88046080692f00120c801208f2183000018801a0800607006c7480180800a3900f734808499df5400300d6c9400420252b80018085f6dd0001288028081e3a90000a880140dae40002215597c0008082b3750000dc8040ab816c0036080028333a8008002080020914f21c8066080010792d73081d40584f8015402ec20027615efdc003023096400ba08023b1031da0803c3d1088015008003f1056bf8814c0231d001f208051a10328fc80220800c9d005da88024080000b080000db4000100260b2d240006080160f14d808801c0801ab116ddf08008080041902a6208034080011b0a783880020800b6f00a3c4803c0220640012,
  0x17a01c00fa0845d31000090803e08cbeb10000148036080d4950016488012080044324e81c802a3ea010003608003710043dc80aeb200a8018c0cf2f004620c3e9c001c080e1d100162c808c082d64300045480167c5150002c9bea0800127b649c003a08007eb0918c080320470cc00280b205c00120800f3102ee18800e08036070045ac800a14d8580042d9257c0024080042506c774801a5248d8026a022414018006cb3c0024080049300f2b4804c0593dc00120807a050013e0800608001cf059b748036041e98002a080089b00303c803c01f3d40326080df550007d082740439f800680ef578000c08000e931e3808006082505b0001f4803c8987e4000a0800df300e718802a05a6e400120800bfb47e230804a080222b01e70c804c0733d4001208003b3080044f00fc610002080321500319c8066080ea5f003ef080100803c1100d410800c,
  0x20f170001697cbfc001e080067900b4a88230047098004c24de90000e085ae1100013c8010080477100351c803e0bcb88001e0950ec00280bcafc0012080402b0399d8802408040670004e080140806ff100033880820806c3501608c80360803f0d000558813a0e30ec0372081b8bf000b50828e08e4eed000034804c0819f15001c44803c0449c4001a41f0f00004080026b263b388042080021d00a8fc803c0801273030a5c804e3771f00068080959b005c6080420803ed70044cc8022080028d080041b01999901ce148ac4000804249c00103b93ac002013df440030328114005a13e428004808002a500cff8803408070f9005340801e0b28e400f60800223030c188258c1fa28016202ebcc004408001eb00975480120801343003718800c08002831124208052028e8400380803f5f01e37c81000802cb700345c81140800151086f4c805a0656d00026,
  0x800c11015c8482346b142c02c016a7940016080005907c12880300801a7b01e498813a08002e701a58480a2081dd61000130802231569c003208054e90153c8806087aee8038a0808209007c24801c0844887000054803c0801fb51278e480562b269800180800e3b00d808806a10acdc003001d28c000c08030a900ae3c801e087a0d7000060808a65a74400020805fd5001898807c05883000c2035c0c00280b5b54009c081c7b10001d4801408080f500028c8034080010f1c6f74803c8094540002510f8800882db68800ec027910017a08007375de7a483e408010b1045fa480042a40d40006afc140000c086e449000078809601b1d400300803a6d0003e480720800ed12da098807a028da40004080427d0026648020357b54000a0803c0d028668801e0f2454002a0800f4d00208880120800b5701271480360805d1700091880600a9d58008c,
  0x803059004f1081080804483001600806a08000a30be80c80140dda2c000a0800a63003ed0804e080137b2fbefc80480800ae5440214808a02457001a00800949095c50803a0800283148b3c801208004cd01aa18801e080290501b3b4801e3557a0001408001cf12ab38801e080ced70003d4802201fa880078256c98001a08000ad08002ab02c1dd004e080668000c080047f014960802a080944b0017548076080001d08003f512c9610030080049d01ee40800c080824f0016f8803e0db17c008401df44004c02261401740491dc01b608002f93531a8854e0653d400100816f13000f848008182954001208051f50020f88012081d8390004ac802408011e704eacc805e08000b508000c1015a2100cc080586f002748807e08007ed00a0a4803217dfe8000c085cced000050800408024d900f4c880aabb50040060080015108002dd01663500040ed0fc008a3bdfd8003c3a092000c806fe30001c080064d025b48801e,
  0x81f9ed00088480280698ac005c0812a6300012486dc3de4a401746e760c000218cbb0003a0800db738eadc8044047ef4007208064150002f0804e057f4401300fed54004eb3b9080002080034708dee4801c09d4b1700000c804e08620db0001e0802a096e01f000024801e0800059142650805608009eb006b84802a0804e7900ee70803008019db00995080180e570000240272080084287210010c0800905001b48843e0800071080026b0eb8cd00e60dbef0003001f030001e7e0ca400240803dc900398c80060800ceb26b82080541c5998019c1d3580000c096108004e3aa37c00300800029074e2c803204b54800fc0520d0000407edc8011408389630001e0802008020ef0170608012080370700049c8034115494002a08012b50039c08050080175d0032608078080771d001ed080a8ba3b20004c41b6680104080e5930023c08318,
  0x5c75400540801b05000b34809c05e674001e081aa530000a8800204bd34002808007f70049d480de080458f0114a880080800469010fb880ca080016f01ad0c803e080b37700014880100802f110062e8801808005e7036018808c080018500ab20801c0801999002cb8807e0f2a3c00500804c550236fc809a0801a4d007e48803c0802dc700966080c00802bf30257a0831201e3fc02a602d6f000740800dd50c0278803c08001b14d0150801208c9e8f00007c80b40802fc3002dec80600807b2b00c02c80220ee50001040809467004b08806c029fe00004080017f474858801e908a0c0044080006d0800607023e55000a0808495000240803c0801c130c74b880740838d0700052080420800283080065b00755d0018056e34004c09f99c003808003d16fe794800c08003a182ee1480340856f4b0002c4818e080dae7000298805237fcd4008008009d90187dc80660807db70003f8800632edbc00047c470c00360808e7f003a68803e,
  0x5c51c00360960f80030080007108001671a210900f622fb7c001608002e757657080143255c8003a080091d100c748072080d48d003c908008080081502a940804601a0f400140810be50011e480280659dc006c73d04c001ea28ce800660800b1b074bbc8066038f7000060819331001e6c804a08157990000d0801c0801145048918808a03b7e4000cce636400365565600018080001d08000a70b18110024080328d0287b8807e2b6e840036080047f0ed840808a08144ad0006fc80060801afb087c60802408008218ce608803c0f9de000f8080016f00f830800a8faef4008c34831406d20802cb3010a20800c13f718000405d90000860800f0725255481c836201400040804aed006654801e0800e4b183ea0800c151ff8002089f108004c1498b0003c0801d21000d388078080020b009fa88018080003b3a9fc880120800259019014800e080080f05fe488022,
  0x1bd440092082874500034080a60278ac000e0803e0f001c28800a080017f3c9234803e8de168001810eae80058080b6a50078a881d608011ab0139cc818408006cd1c25dc828e080055d01927880080800ef9001618807e08001cf05902c8022098ad80012080011902ac9c806602c6b803085589c80006158e7c004c08058a90005dc801808d12c00fe08001c901158880420804eb50003c48102b31670000a0802681000984808a08056e7000bb8802a080045d0209ac800804fa9c00780802ea5003a84802888eb7c00620e1da001540802b55004098802002ee28005a054c2c000c08095e9000d5480ac085557f00005483aa6ca300008807725003982a00400016051edc002a7721400060037680003808213fd0004f0803628a2cc00220800bb70034e080480680700050b1cd10004c02758800260824b8d000ea4800c,
  0x8003290095c4800202ade8002a02c05400180808bf700040c80102107bc008603ef98009c0a1647b00001080400805411011c70805a02648400201b3334000c0810ac000a0802c0900699080420234e40018098992500000c8056537490004c6ee8d8004281d40400865c2ef800180aab40b000008800408312b90003f08062182cfc002a03eee8002808007270a4b08800808415430001b8805403f13000420800527003124801c027f3c001e0802fb3004b18804208002bd128c4c808c080260b0177ec804c3c7f44022e08031ff001698852208006a104a004813208000970b5740800202065c005408399bf0001ac803a08022850016e0803808005ad10c310805e0800035080007f14ea0501c4080050b060d6480422f4428000a030264004a38ec400006080094d0089e480040ed8f4004a080183705d1e8800c1a0180000c0809e270009b88082,
  0x5a3c24001e031ad0001a0823c6b000494804808823a5000154801e99bab000043dc6c8000e0881b0300007480060377c0001e01a0ec00420803d7b001180802a08054a900a18c80640800679176dfc804e0800be91254a880180236e800320bf69c010c0800097017f7c80a2080d069000288804e08655ed0000cc80f8080139f0105f481802bccb4053a149f18000c5d02c000ae08002b306d47480becd669800320802f090022dc8040080005903ae0c8002020000002408635a7000028802208020b100d164804e032cb800060803a5b030d5c800c1e8994000e08014330141c8800a080080f008514803808027950ac594802a0307c000700800655008460804e080043f05304c80781234ec0198bc96ac00e609175d500002880d017ddf8055a0800e5d02609c801009d5d8700000c80320800053316480807c24ab4800d82fbc98006c080022d235e008012,
  0x807d9f003e64809e08004d5014d4080280802f05002f708050067e10004c051858002a0fc2c4008609827800220802ccb008a3c80064b109800380334280004080b17f000ed0803232defc01540524c400c2081a8c3000800802e09003c001204548000146e82f8001e0800dc7017e0c81020802653000668847808e5d8900001880540a2d8000563cf5fc006409885c00060804337001e00800c0802fdb0007c8802a47cc04001832d59400200ef77c001232030000060810edd00037480b4080774b001d8c807608061790011a0807a0284140088080011508002d702dec5000e088eba1000080805404920800600800065026678805a2a42f4001206a3c00082020cac0084032e8c03500ac8f4000a10e48000320664fc01660800ef903c8708216ba0a5c0260081520300207480a009dbcc003c,
  0x806d9901f0f4803c097edc00220ec0e800262a756400340715ec0030080b40d00228c80140ee6840256080017f0f834082dc819588000208012c10c90ac80126dbb6000880805a110009f080e60806dcf00843481f6080c1490020588144ab0ab000080800dbd05f200801c08005e7010f688012040464000203d720001893cc500042320d5c003006bfa4002a072bc8003a094085500000c800c0800d3f401ba4812e08009ef0024d080660474ac0082080769f004680801810cfb00002074c5c002a0803841000e088088080bacb0020e880320813cbb00124c80360800f0b038a58808e08000b315a1dc801acf2e48006408003df01770081e00800f29006cc0830227219400580800977007524837408e1d27000044804e0dc5c800120800301019e34802e0800dcd016728801a080045509f86c800a0801d69050dc0804a77345c00dccadd6c003c,
  0x800cb501fe808552080035f327ac4827c03965c000a0494d0001e0aab2c00180801541004fbc805a08000a3080022308dc9100120394bc000805260c00160800a85002550803008001af1486b08026080008b08000d30684bd00a00407dc001a1234d000368199d400360800047080010f2454990028083a5ef00004880300801b05000e888044073de00028080038f0359108002092bae30000148058080e4490020dc806001bda4001a0800043051d88800408002ab0089a08006080172304374c80485e14b400624162c000045bfbd800ea089e4bb00005480420ebb60003005b200000c224bf8005408003d1aa46c0818008001c93addc080740fcec800ac080003d120c00810201ab5c00a20805617001d8882ac081556f0030608006080dd5300012c80081644d4000c0802a9d0015a480540800abd1fbd1c8042080062b0082008036073c9c00300801d8702863c807602eab80032,
  0x24bf0003c0641d8003607a27c001029cf4c00a40808d79000784800a08033eb000f3082d808000c53550c0804e0807991000a84802a0800b7b923bf0809a08024170efa0c81e00c1bfc000e2a58c00024c9d9780042346f0c000408021c70097bc81da0805855000588800c0389a00012080075103dc74802c04ab0c004c0978b4001a100004f530288847e0805fcf0003cc801a0d04f80034038dc0003e08056ff024064813c1b1944003c0800dd500d32c8018080010100e0dc802408070c70004ec8026080949f0002f0800408009058f54e8801a0d3e5c00060d42b8027006aaf800de0236cc00848462bc002814550c002a532e000036c704dc002c08002333b377c80e2080047f15913880427221b400126bc7f000383bf020001008034a50015c080260800a631f6f7c801c03951c006e0803f3d01bda081b0,
  0x99033c00360fd008000808026d50129f8800c080a2b3004f00847408082930004a8806a034e0c0024114e4c001e0800e9506d440801a3977cc00360215600022346434003608002f5005fd080304609b0002a08003b90c7e54802418caec000c023e740036080068502fd908006080d0bd00012c805011803c00706e77d4000659de58002a080083377d51c8084080aaef001104802408d175f00002480a20667b000c20c8e64013e9e5d50003021dbd000300801843002f90802201c4c4013408054610017fc811a29e45000940f8e08004e080665b01380c80020296080208100001708001a309f85900b408001a508001b10165310002082253b00011c8016027120002c083aa4b0002d8800a0810a71000d8c80721565700330080062b168cf081b0080215b0726f0800c0f0d08003208000fb08002650f1ea50006070478002408540350000808018,
  0x2bdb98001a08017f3009eb4802a081fe47000460801e0805ffb00e45c8058ad30c4000e080c93d000178804e08007bb23c22480b208008154b5778804201a22c001a080377f00a0a080460808d4100198c80020800df30307708076219864003e0afd823000008801648297c006e08c10a9000020806a98a42c0050181ec4005205689801e80801e01006fb881c60acb7c900000c81e808019330624ec80a8080a289003b9c80046b8c8c0038080668900114482e208662350000708150080013308001a5036711004607481400440803659051afc8010025ac4001e08000ef080016f198cc100240800a990eb518801202928c001e0800f310020b88020080295d002a68800681b834002801b4a400485fe67400140cfebc00c40d644c001e050400004201e09c0018080cb030020f480720800ffd00256881a008042970105288018210c3802c4080875900857080a008001e7088590804e,
  0x8006fbd0c4d08008080222100b2c080040ee12800540845fbb0002108020080490d00b9508036069f9400420766600004080061f41c98880180800059080024b1859b90048082939f00007880080801e6d097078803408000a303dc20803c08001198dc3188072143d24006e081c62d000c28803c231f10001c043638003e05caac00040802dc700af5c80e01360cc01ba080160f003600851081006001f208148d3001ac4809607d670000c08023b10037c88020032608003008001df0e1de8801805cd5800060812ee700085c800404ed440026080184900fc68803003ae580028078258005c0801c4f1b1760802408000590bdc58804208019fd232afc807203173000160233ac00a8080543501b5048072820290001e11832c015201fbd000460af53c002008007f700202c81746b8ed403580801c0903e81480508e8c4401ea080085d0263b88138,
  0x16c0680024080024b868dd0806e36032c007608156610001c880440852a000a0037aa000680807ea700737080460b3d0c001ec755580030080124104c4888006374694000e0810b79001f00803ada253c000c083fac001e080014b28d0288006042c6c0006080187d00e3a08006053cdc001ea1a1f8007a0e7574006c25925c007008019930042e4802094c7ec00f007891c0324080ec1b000254802e0501a8005a06bc7c01d60f74f8004c085b0670000f080843aabc800e421eee000480800607504e108038081fe590008e0806a0813b2f00123c801204a3e8008c02a410006a627b640104080862100f9d48040639f540074080883d0018348016082239f0001e0801e282abc004405bd14004208045f7001898803c08006ad005f2081f008010f1061f808026026f2405c256571000f0,
  0x277ae000580218d0003e08381070000dc80283ffcb40036031cc8007e080affd0007bc800e08004c10078e080100802593013380800c0800259271d8880260800cb31a9104802808016b500cd8c8080351a64003608014331524a0815a08011ef16df7c843a080069d103c18801ca45800002a0800edb00ea24801204e618000220a6d4001808320390003748064195fe4005608001332f2ba0813e08102df004e2c80100800059574b9c807e08000299df968813e080748900219c81ec13c4dc0036080058106a728800608227a70006cc80440826e8100040c800c041bf4004e08097490019408018096850001c080010d1c6c6880121ef7a400b6080389900f118803c0835a73000050803a08001fd3058d4801a1b2c9800540422800042080079f017ce480d0132204008497f7f4003208c65004926c2cd400c60801f850182c0825e080970d00019c80400823bd500015c8006,
  0x80149f0022d48002080008b080015d03e289001210003d100577c800a096030011c2cdda801ce0801f011467948018080f4090006d480348b8ef40018080d0ff00683480360800f6b0022988006080a6df000504802c294cdc004808002cf005bcc800a080061f058d40800c08030a3039b58801408024a100148080760800883014a3c8012122f1000420813bbf003204803c01af1c007e080d50d001ba8816a08002b30277dc81ce0800e6b574d088004080973900f900828405a03800249e33f00016063bdc000e083ce5d0001788022080008b0435fc802a0809f770004b080c608005ad33ff0c8164085eac01c80804f7b03c88480580299ac007208021d712bb98805a080099b519894803e08025cf010ad880a6021da40008dc2c2c00040805dad01b0cc80a80ff6cc000236c530002808002330066608050049780008210fb54012208ab3490000b8820a2869e4001c05aaa40026,
  0x2db2100010d48590002408002bd00aa28805c080033b01b9b08028080cc41000840800208147bf0030dc819008c4c0300005481da01b79800d80836cbb000288801a4e5ffc00640800119759414800c064b0c007408021b50449b4800c0f314c004e9a7458006a08005bf1cf2cc804e0800fa1049c98810e08018c1003f9c82580290c401f21add08001408098e30017c0803c080159b079c48808a0805cdd0002d480465133d8001a3bc314003c08159c100061c800a0372780044031d20000a0bbfd40032080db91002618801e0800eef5aafcc8006080374500502080481a99b0007c075c4800600802329004d588180020f88002603919400240b06d400240322b40036080064106c230804c08217210001c880800801b4101f23883b404a51001f2955f340018080e0e3000554801c08004436b448c80a20803cb5001f80803c08005d5007a88807e,
  0x8f6e2700001882ba080130d004c84833a08027530ebc5080860812413002464801e6ab778000c08d7f0003a341de4001a08042d3000dd880229f3cb4000c080184d003f3c8012031a58005cc8d5b00058080ed95001da0809808016930a4110801c0805abb00e4788098081173b000268800a084c29b0001ec8008b5ee5c00881000025080002f18609d0074080944f003ac4800a081c451001458807e0803ab70687cc80140d576400540771bc00d0080a7c9000234800608019cf00402080b03af900000a08032ad0130d4801403b15c00426f43c000a810c0f000e836b8200350080006708000ad07c181000a4997f4000e08070910012d08034080e7050028f8808c01aa1000820bc094006c080254f04263c801e0804879000d68811a08001fd1eb04c81bc0800b5d0015248074080277f0013cc80c608639a300006881f61d870400260f742000580800d2d003b10804a29c9fc0036,
  0x21f9f0007e0809f23001a94808c080353b002d2c81c00800e1d0105848290081fbfb00020c81561cb290010813e38000185bae3000ae08331c3000784804c093f7a500002480480808587001a04803e081e9ef001430802a0e705c007608001a315c2d080620896d81000104801e08015370046f0801c03bfe800660800b6f58cd3480aa0abe78003a72ea3c007e0991e5b000018800608005570202ec808a080c881005a1880501d624800280801c09003d9880720800a210046a481b8080763f00a10c84540801d351be25c810852929c014a080a9870018a880260804e4f000cac803c3fe8040006080309508f6f88070038bf80080080927500026880060836d4f00029c80045f48f4004a8c8dc0002e08003b3136d0480380931e400220806109002f70801408002ab07c478802e5f340c001a0629a8001c0800b2d065c40803ea7a4f4010c1858d401d60801997002e0080c4,
  0x8001fd24df748032082f0e1000a28802a4f639c003001abe4001e0802b6d00110880464aea34004405647c000c0996ec00fc080035f11ac1480b408005ab08bdd480e408010c1001d9c806c08029ab0217248022080122b003798806ca7d4b0000e07d60c002805735400600800d79211ca481380800b7b03fccc80e471b3bc001808010730014ac809092759400326bd1880048121e98002a08021410856e4805a080184d03e56081ba0804133003f5483240800df302769c80f234274000f40803cf70037088104b546500018080486d012220805a080345508b07c805a26f7b8003604fc1c003a08009e31ef8e8801e080025100b4b48008080044502bb04800a0840e4f0000d8800608001f7098004805608007d326df40815c0821d55000ad8802a0802c2f00dda4802a08028f701ace080120800eb900eaec80dc0b54dc001208015bb000de0801821bbb0002008584450001108040,
  0x3ebc98000c121920000c081b4af0000d880080804021007198803472e2b0005c06e368001c080bef3000ea080d84f1970001864a3400020034280001016f62000ae04332c0006080246b0036d88012080048b1dafcc8042080b4dd0054908018ca8360001a0837ce5000194802204aaa8000c080163d0013b080480800e27009000804e14e86c015808094c300077c800a0f59a0053c04380800100804a8700ca08805a08020511717a4808a080003508002d729f341007805e5f0000e06cd3c001c1fbb34001e08002a52ca240803c069078002c0807a0f00025080f40800377060a98816e0804ffd001044801a082f507000668801202fa04004c080016f0f93fc802652a570003a080158f01764c80020804c61002308802e08acd8d000024810408005bf00ea14806a80a6c000240800833002148828401c670018408d89e300001881ec17e7700132,
  0x80125f00a1688034b7bc10005a262e3c002605e5b00004701b98002608001c1d89574801208122e70002a8800a08ae20b00003c810813a87400680fbf440442080004f080018d174001002a8093640014080039704054c800a0800cc700267080320808f99000fdc8244100009525e324815e0804c0f032de8800408000291251c0803203a66c006a1959d8002c0819cc9000310803a09b44a100000c806e0483e0003c0717f800421000007c20c0c804c0970ec002408004eb66c36c80020802fed029f00808208034a501ac9480061e8cd000204df17000340801ecb00cd3880aa0805e0701738c80f0080052f906ae4806a0800b6f04794080e00800449004b808094080ca4b000618849408e7bdd0000708060a5adf002e8080337900062080060786bc000c2313ec0016087c4db0000308060080045d07c2308002029dc400220841fdb0003a880304d7ca8002016557800b8,
  0x8627350000bc80960847e630001a8809aa291ec01b208033cb0008f0862801a520003837e1900024080062b7b4d78802a08008ef2b41dc80701af1cc00184aaa44007408155fb002a4c80280800083106adc80365ed6a00006071814001a080006708002951c5b6100840813537000458801cbb90e0000e080163d0013b480060805dad006dd88048041d68001c01ee10000e0272b400240c1084004035850c0042071e08008a01ae2c0164044774019008028c10a338c8006080010f03ad40800808004190a14d0802808353e70001208278080591b000f50800a02961c00181bbdfc0032080028322de88801c084d203000150803008003fb1a33d0806e04f75401ce69701800dc08000b5568080802a361a7c0096080105123e20080300803419044a60808a0802ed3012c3c802c087255f0000ac805407591c00dc0800167080026501a6ad001ad614a00024,
  0x80184301b0fc800e080023b06d568800c0804a39001db0807c080006508000fb082639002c025780001608000ef230424806808062d7003014800408049e702816480980fa51400962450e0008401dde8000c080815f005e00802204883400200800bdd35d4b4801865452c005808002830800313008c1d001a03c30800460801ce1074214802008057d1001a2c806c080bf4d00674c810050f72400263ae0e8008a1d5c54001e0bc1880016080029308004c1006595002a0802ee70027a880b0038ab8078c4eb890003008023350075d0800a08003f56320f48036139ef0000e02291c007c088344001a080020900afd8800408009ef130800800603f8940006080006b0800551033c19003002b938003e022fcc005a08131e70012f88024084e0cb000050805e0823417000084808608058d3000ab880ea06254c0016080045d0a3e4880600800f47142b488018083ac630000d8801208004490514ec8020,
  0xd451040038254234001208046c901be6080ca01be04002c0e6aac00188aba2c007c34806c00de080044f008b5080122c45c400022cd2680018417568000408002cf24d7d0808a4a766c011a080009d080046303cd09043408002879aad40806010d90002ac066e78001e081ea6f0002b4805a080e1c10042f881ce080109d05d6ec8046083ceb10002d080180b25600006080025956c4e4800c024f6c00503d5fd4000a05a58800020802507003cc4807c279204005c080468b004754801802332c001008016cf2138c48018041a9c00061703b8004e16d9f4002404655401800a85f4002c080d73f0004b4800c080a85f00cc64804c080015b00a35c801814b77c00381a494c00041517dc0006080028d03c52880f03df42800860805a7f0102948154080095f06698484f20849fab0000f081e03a15b00036,
  0x80023346d72480a406f5b400240801afb005d6480a8080267b02845c801c1064f4003624df5000380b2ca00064083552100007880cc7b15000102080179b12e33481a071b3dc0034080078bace6e480180801229003d14800e080040908006cd005d590004080006508001250549010026080690d001694803c080074b0036ec809408004c100471c803220479005ce0992c40080080259700259c802a076dc000720aad1400e808024d901a34c809e08006d9003b30800a08004a91e699c8060080673700033c801497bfa40012080ddfb000430803c33eff800461e5d6c0026081b9c50000a080340363d800320800c2f027adc801e0802b99000c8881ba0952c9500000c8042a2ed60002a080a985005c0480780bfdb4003c01d8d404340808dad00220c815602dd70027410e1f8000e78d75c000c0800a2100a18c80040803e1d0008f4801e0805aa301cd7080683080200016,
  0x80006108000ef04cfe1000c0804c2101e558800c08037030016508042060fcc001e080036d077d3080fc08036ad00d308803c01cb00004203899400a208001bb126a38805c07ce800012081e5750017d482ac0804b6d006c8c802e08012b500bce88014131780003a0800eb1002eec8018057054006c080230b0007bc804408115e70002cc805208025130a7d7880320800a6f7596448004080061101acdc8204080ae590041648072627a80015208006fb02f14c80281a0dcc00ec08244d3000dcc80240800de5007c64810008095b700030c804a0801b470108e881840809787000450833c0809e2d000ac8807808009053322c88054082a487000840800e1672340006067a78004e0818d6900014c800608005b308009ef002a51002a0802911024c5c804608016131491f0800c08020ef0096a8802408000530470708042080c0d3000ad4803c0802983002d84842209bbba30000108012080094d02ed74801c0f2d8400180800407418e0c800808006830059748040,
  0x14ccf80036039dac000a080221b000cd88060080654b000408801871a9d8010e080bf87004e54801e080051b0182108066797c1c0032080032b0a0b808018080332f01517080340801d5d02c9e8800e141ee4000a08070bb0140888080081a4f1000ff8806c083b4770006e0818a1842e404a62d868000100800097992460803c080011b080016704dc890026080c6410012ec80ac0800d85027ccc8018080f18d0010bc8090080011903d404805a0800175080035f00b1c100060802ba90531cc80360233b80020089570b000028804629ce4400480800641308c0480a808000c70abedc80182578ec00320800577081688801e0802dc500629c8072085228f0000388090217a48001620f61c006204abb800de08044bd01384c8024105fa4005e40c8180144522db001d0080149f0736f08024149458002a03d70c01b0080044f02aa3c81740cb19400b4d116dc00be080085f055d588024,
  0x3c95b80014080f6dd00044080300823545001220801c08061e1000468805c027010004e0800db70da6b48048080144d00da0c805402ebd40028080010d014c4c804e37b57000480809e270031e0800e098f06700001c83ca110250014c082668f00011880ac080009703210080381ccf100192020a440004084ec1f00015c803009d3440008c81be4002a08000c501fba0800a02a1a400020800e5d007ef880fa9f023400c802684c001c080cd3f007b3c8078088ef81000024808a02dd980050080017b0101a8801c0805e690079508024080025119a3288012b7e0dc000208014b702588080220830ad300015c801a0fd9e80222080187700f51480ae08128dd000358807857a76800ae0800ad900e0a48360394424003a07db68004808000ad3e4678810a08012fd022f7c82f8d70b44000c0800c9d06cf8480020806a93000bc8801c02a300001801b450002c,
  0x5bbd08004408345d10000e080a66ecafc001408045f7003a64800c0801bc50017d4801601ea680050412d18005a0bb51cb00000480780f5d6400340801e2f00e784803c08089950042b48008080022d20bd148010081fedf000a4480ea0812d730036008012080002b1650e4805401c794001808006110024fc802ad6a790000e0800139701bb4801e0802737064a3880220800a97034f1480184d1b1c000c0804d9b002ba4807e080330703aa70802a37c26c0042b30028003808027e30040a880e2080cc8b00279c804808000bf079974809c08003c706efac817408178a300029482d00803c5b002b5c81a419cc7400900800529004a64800841a214002a0800a6f00d4d8805408027a705240080040800577005868801a0800fd30034f480ba027fd0003c080022d4ea25880040801bef0af77080e0db1fd0007e080040f0ac2d4800c080386f01aaa48084022c94000c083c96100005c80361ffe700004,
  0x80026b0bead08048080091d00bca0803001b6000060080009d08001b707a041002a55bedc002608013d5013520804808007e100cfd08064ab1f08001835c9b80036080017b02de348014080035902ad9481e608031f7000da8850808003975b2078808c063cd000c6081c5dd00008c800a01a8b000900804e05002370801208011f5130d04801a0800425004b688004080bc410010b080426dd0f4002a084aa6100007880320800d0f012bec801208507fb000070802a823a0c000a33aba800cc0bf3d0005404d0e800a219ca1c009e08001800340800c5f0070808030080276d0013e0802a080045d27fccc800e08002a10144708028b8b060012247a46c01f8061d24021cdacfbc03dea06628009a08003f10b51f480480808edb009abc804e5c4ca8002408667f3000090808628ca5c000a080074b3a28d0804208002ef02e3bc800c5087dc003008aa8030000248006,
  0x83f11900027c820608032150089f0808208002bd04ba748042080263b002f28802003bd08000427cb4000380800f670063b0801604f0d4014a08001150800175055771000808000350bc200806c74c0f8003c0805d550021b0802a52718c003649b71000fa08006ad00359480aa1b75c800a60817e5b00218482608682f4003cb4f5bc003408004cf08007090051cd018674b710000e0a4e3c010001b51c002c1cae34004c080300d0012fc8032080c9cb000140803c05b1a8005408000ad10cba080b8dbb61000203f2b90001204459c000c5b5f2c001cb905bc000652ba50007209af7fd00000c814a08010b101d7a880b608013ed001f7c820a08178801ce0809fdf00056c82f808000490376ec803002d54c006205a89800040815d2b0000c080144128b80058080478301393880060804d29016884800e4d6540001209e83ff0000148016,
  0x45775c008ab53340009c061868000a0d8264003017a74400380fc5a40010080033508004cd004d650008080f8ff00028480ba08128e3001000800a1e2e5c00721f6b1800500810c4f00015880100800fad071fb880740eff20001008000590800337052441028a1cfd2c0016080489b001800802608021b50ed314801c01f86c0036d5fe70024c0808fe100034881a408000611012b0804803d3e0024634869c00300800a812f3acc801a080014b12b78080540801ec100c89880c01a8ac8001e08039bb00189480300543a4000a07b7f80030080092b002c8880122450ac007208010a5003b40803210f88c000603b750004839a940001e0c76dc01660800dd507f21880ea081f7590011ac80263a8ec800780800a31171f38801e062c8c0028dc2c9c003e0800d2100692080883b1cf000de08ca97300003c810e01fc98028e,
  0xb1cb800ca0804b59018e348014919c7c000a0801a17000d988036095e2ab00000c801e085aa000140a65d6f0000088078058f1800180ff0080040b998980080030278009a0800e7d0fe52c8162081c22500012080e04be0e0006408ece2700004880fc20bc20005a162e94011c0802345007d7480880826f0f0001ec80ea0800ae50075f080200b69900120b0ec1001603169b000e40a7e9800500800175011638806008d85a5000068801c02c730001e080556f00042c803802f21c000a08002ef20f070801a0e8a24000608001fd080023b00efb1000424a2d8000808051cb002d3880240acd9000480c56c0007208002690130e4803c052bbc006a234c90007a0812aaf000cac80122c4d1800586cf168001a081c3730000ac806008010af0047a48534078d3c0028084554b00005480740803dcf0017ec8046085725f000048816a,
  0x800679002d18803208907d30000c480dc0801777034974807808009f750dbdc8086075830018021ef50000a08002cf080060700ca75008a080078b5820788068304cb8003608b6ec100004c809a080ed3700019881e014563802ba057bfc0244080017f78d1c480180807079002f7c803808017b9057904801269789800160803419023c1c801e080244304cef0800c080102b075f788032080076d82a8b4800c08247810000a480ee08003a91fa16081d4080016700bce8803603a4dc004407b094000602e358001e08294c700007480280a25f4003e1c94900004308628000e24fa8400420cb378005433c3a000a0080577700daa08096080594d00999c802c03920c00ac05b70401b23a50a000de096301300001482e215e8a0005a08002ab015394802802ed04002a08ccd33000078800809fe68000a22bccc00420800095080029301ae21007e067c8c0026,
  0x822dc50000a08054977d98004e4979cc008e081b2530000c0804a0800b99002aec801604a10000e4080010701a9e88002080060702a1848018b42e1c00ba299ff0006408003010053e8800c173670008c1fdc3801f61c8b0400b45ded9c0008101564004c081d8bd0008f4801a080be5b0022488010bc0958005c08033c1051f1080584466a000146445d80048080b9e7000d18804c080c691000f908138257a6000620e58ec001808043cf000614806637e86000060800043061904800c0807dfb0094f483a207cf780012080028d0eda6c801c080011b00d104800608006550346508024080058153c2f880d209ed54002608002c501fca880b84285c8020637472c029201c5a8004808002b3005898806e04aa7400720800eb118d20880060800c0b001c34800408022f7000bac80141058fc006a083f76d0001688008aab4d80010,
  0x80078d00649880780800277034218809608662770000e480920fced800700801c450c4c98800e071434004201a1080004080074b0490808018081fb5f0000908072080eec026a0801de104549880120801d210015e480140802033004154801e13a270001e53631400040cd94400080800dd30410b480180805197001334804003e9dc001408032b306211c801808001fd41c66c80ba080069d00e3c080dc08007c9497fb8824808092f300753880340802e3302097082d60804031032ba480080817c6b001dfc804c0804a0f03a9d4803224e04800060801999135b14811803aa34003208006551a4398801e01d63c0058290cc4016206a1b800260801997000f6480040451740014080016f080041b02a8cd00180ff38c001e108fe000720d4704008a084a3e30002a881ba081a11f0008c4801a080155f0a630080400803b7b002b8084b2052e440010080088300fb7c8062080d3210006f8800c,
  0x80166913f4848058c253a4000208000a70307288054365120004c080038b0139988026917384004c45582c00080e94dc004805521400420800d2d0062c0801e08007db017584801e0800bdd02e3d880540953a0f00002080a808032ed002810800c214118002808008691e3ac880080253b8000a080f017001434806008005cb003a14804208006cd36f48080d20800af1256a7c8024080004f036f2480260ac5c802160fb2f404c2023cf802261433f4001404b0dc00360801d5d0036f8803c06e240003c03fcf8001c08000c505cbb0800601ca04004a07ef5000520804dc900086480060800e7d3618c08030431a60000237904c005a081b2db0000c8801c2855100056080020900bd7c807801def4002e080035b0062e8800c08003015adda0800c080512300c58880c89d69d8005e082904d0006e482b42f53b4014e0804f63014c288198,
  0x5cea4c00560800fb5019558800602a8bc00820857b4b00019880f003f19800060800bfb0d55ac800c01c7f4001e29b30800060802b3d0050c4801401c93c002a0800db70014f0800c0800355065e588048881518005409e2c000a60452c4005408001df034ee48128023aa404fe0800af3009e8082640806403009578803608df91900001c80d86e11c400220855ced000198807208101ab0000fc803c0836b39000324809208da795000058800a083559f0002ac8006080fb2f000468803c02e5c0001a0800d855de6fc80360e4d600004201fd8002408003551755f0801e458d84004e08005513c7c9880380875781000088814250c724003c1ec06c005caaf164000a080a12f009840803895251001180800035065e20821e0d843c04c601b31800023f638c004608005c901081880120985789000024804e0a516800900800ad905b5488056,
  0x1710cc000e3e5af0004c08205bd00127880363db69c0020083c1c900053c8012173668001008019490527e8803685950c000e668720001208115eb001324807008001f706438c8060081122700150c803e080004908000e3044de1004608030710040ec81020f67b001b88f26a00280081282d0039608084080010108e008825a0800dc700736c8030080007107321c806408000e9020634802008026dd092d8c803a08019b10190c8807208004c12ed2ec809608014e701cd28803208006c501e0c4802e0cf558003618fe04000808002f90dc9e4805a080134f000db8802421fa40005a080878f003e9c802a08008830d496883f0055aa8001e08b6dbb00001c800408050d5000e94802a0802f270041408030094aa0000609140f10000248042243ed0009e01afe4000a08000df010080804808001b1013710802c0800107982a9880646b1210004808004eb060540812c08cc44500007880084431280022,
  0x84f48700021080663ca8840062088c6000520800c07137b4480e62910d0005a080143b0022c480dc401a3c035408003011f0e9c800c080062b07aeec804e046608000217e5d4001e080792b00c518804604a61c001e0878a5700006080509b804001d2080760f00837c845e0cfa600006081b4970002fc80240801e0b0054c4803a08419e9000138801e0846d0900015c800201a6080030162db8001608070cf000294803208080d7006e7880220801147000f54801a08018fd1ed7f0807833950000780869673000050801634f5cc00960801c730575e88006083c58f000084800272bc0800306028d8004202b88c002ecdfc08004e0801003023d9c802a0808f710040388108080276b009a6882303477f8061e41030c002a61c2f80052080281f00069c80ae0801085025f6880480fff78000c17373000020800a750099f48018bdcf4c0088,
  0x81824d00020c80460800883001a5881bc0805beb0041d0806e01ca240006504788001e09886c001e0800b892a8650801808052150007a08042848d2c000628b6b000a008008e909c69082ba081005100014c80880806037001cec80367b01200006082bb2b00009c807408018eb0029bc805a232c28006a0800191021b4c807808025cd00bcac800e080ba530032f8807c0806193005ee0802008011ab0021208048aa8e50008e087f540096080032900559881c208016391fa994800e03b2280018080132d001d18804208030fd000db48022475d7000080801d4b0017208054076b28002257e46c00ba080aa3b000300813a0f5ca4007c080f227002a2481380802b8d06b9ac81220d51a0007208009f717542c81360808f4b001e30835608092410001dc809601a398001081ae1800566f772c001008000974a8b8480200802e01042d34800a081cc030001c8800202549c0022,
  0x8014b1006a18801e080ede5001fcc801e0802fdd0581b0802202b254001806969c008c026b1c00dc22f62c0114080016108001cf01350d0008c658fc010001a97c035c01d144002e0d5ea000603c9f6000320800617004ccc80c69fd6100022a9c314001a082775b000308807c080005308001eb0df081007a080eeab0000f480720802159001ca880f40276c0009895f870009c3d14b800ca08050030007748014080006b0800269047675005a08025e10019b881480800e8f3c90d8801e0f86c4001808007456f27fc801203d5a8001e086233f0000248020080010d080013703535d0148080e1c100018c84880319f4005208000c7080051104bb59001a08042cb0009ec8004028df4000622ac40002a10000431f53848012082e3cd000078801876129800320802ee708452c801010d22c0020080089f66fb14c0246d544c0106080363b001e00801e08002c52642c48152dc2ce00096,
  0x824f2f000618808608001b10196fc801e965d8000103517e0003008159c1000600802008008410071c08030067060001646cf440014dc2cec000409468f900000c80d208096c10003608006c04fa400200af174004e5ff8e8002a0927a1100001c800c9f4dd4002e08002a1006db08002b2ac54007608231d90003c080a4080dc9d00294880120df20400420818b530000b08034080e135000d98800c08006a1010fb08014080dcd50001e8804e080b4bf006cd4801c0800f435b736480060800a9309bf58808a08000c1080022d09b46d01b8489d94003a09f510000c08011a500532880120d875c087c0801ca500122480020800de5004258803615a57400460801ff30071a0803c0800cb50039488006080c8570097d4801e08001153029a08014080015d080017502e4f9002824f258002cadc1b0001603a8cc0020080f8d10006bc806c0800bcf002e7c802a080064d00f308809605a4040012,
  0x96864900000c80840876bf7000024801806d884000608012c1256668802408000ef0ca9e08018080031308004a3011311000608a580300003c804a1eec3000e40800959049cd88510080047f217d38829a08d512b00002c804c080bd6b0051cc801429f05400220ef250001e9b52fc001807197c00d20800761589fe0803601e2c400782fd63c008a6db4b0002c07fad800289e6d180036067d340038d0e94c002e080016711ed1080148d6788005808001510800655011809008c07d8a0007e080706300a31c8012847f400042b018bc004002576400a8080047f0242ac8018103a04003242ba6801bc0800a6f00e36080d660f65400260298880058080034700d3f8801808121f7003fd88006cebb54002408083ff0029648024080005308004e10447b5018012b52c05cc223444002243cad0004e01a43c0072080289706fed08024,
  0x759fc00560805c770004a8800c08004e122e200805836eb5000200800e3502cab086a80827c050004c0832404e718000c706a20000a080031d045aec800847984c0046317af0003608001c106d6a48006b6515800028515240058080230903489c80020801241005c8080160800f17027324807e0800107011fe880ae080067f386964802008010bb01fa248064087084006c0c5f64011608001cd1067b080705c4b70004eb86d3400080ef74c009c0809815002be48196080018d1f3b0083e008009353d6f40800608024cb004e04802e08591890002e8801204e9b400060283080042032a540050634d1400be080467b00cdf8803c38e590015e10059400120801a7b03559080b49ae4180006080514903314c807e20d74001e617c744000c080017fc064ac803a0d996800660800b1b00fd44801e057360000808014d5037a508052,
  0x74d0c001208003ad011c58800808005f370eba8801808272b90008f88022074dcc005008024410009ac8040080b1d3000354804e08a9a80048080006d08001f70b6569025a080161b00196c80780983a5700001c80360824097000d78800c05f96000460800ab502c4fc80301e19ec000c0ab57c00e009dffc0006297d9000125781ac000411fde4001a084afe100017080100803c4f025d10801e0801b9d03a6bc808c080d4e1001bdc802e080037302b02082c0080dfc3006160830a080ade700741c8060080006b08001a32bb3250032080035f15372880107423080012d14d8c003c0926ac02c40801edd002904802028739c00340807183015b7c8012080005905c3b88002cbeb8c00be086485b0000a880140801fbb037b1080ba080205102923480220801d4b0764888042080177719d0348002168170001cce45280020115708004208003710b1ac4801e3e0cc8004616a52c0054,
  0x850a70006205c4bc006a022f68001409c03d9000010807e0bab6c00ac08000a35375c4838ac802680060038e3800260800edb686cb48006065530000c01f3d8000c080310903a540800c0801e7100d1f8801808247ff0000f880780ffad8000608342910000ec8024080031303b18c803602f0680054080a4210004a0809c204208000408035dd0110a0805a0801d7d0020dc802408099cb00071482123476c0003c080088347a698817224e1fc0044020234001608026cb07359080322affec002808fed7f0000248008caf48c00240801ee30347bc801e08401c50002d88034080008b511f808012081b0b90002f4803e08003d7004420819e01ed640088066e04003001a1540032080059f08006d3004ed1005a0800eb90015ac801e13d56000a008002f5016b6085b4080215b0016888006083fb7700018480a004e4ec002408001c908002cf02871d003c08006c561a1848018,
  0x558b74000a08004a90046c8800c0800dd3004200807815e1f0000603df7400200800b3f00166c800a0800125199830804801dca0001208295670005648066080582d00a350807e09cfe400060810cff001d28806e053b7c0126b66b0003840c3e0801aa0815f9b0031ac805e080bb69006bb8800c1ce3f0000c08009a30038588006022a1c000c04d72400721380f0002408000530bbe18806e080163300233c807092094c00f808bb3df000014828e157fa000f608005a70056a4801208007570027d080060b5834002e08005d108b03880540805bb1001c80806c080fc59000eb88012080631d000294800e0800cb3002348800a05cf7c001808796c004239c5a000800801517188d2080d88efb5000227e924c002408390d90005ac802a0801931006db080300800445004b30808408173f30017e88120677238017408084110007808066191c940102,
  0xfcee000280801af3000ff080a20a5f00f00000c804eaa0910002c0cf4d80024068e70001808b323700002080240801105485f0880540800b5104d690802e08001bb091adc80300306cc05183af18c00063a88680006082237f0000f4804067d88c005a08da6ad000018804208025970011dc802401ac34007a080a74d003c8880460806c3500cb4c801e1101f0003e08cec71000044803012db74000a08006d3009000803c080021d019f38802008004c70102c8801e09b7340046080098565118080f60801051023ab4814c08c354003c135b9c007083a98401040800a390341e48060081963900017c802808005fb50553c80c20800427097ac885ee080c97d0093648016d66800005a094eed700000c802c305f2c00160818bd50016f8800c08001b705313080020800c11042b9c8018ad891c0004080009d025434809203aa900082080471700a4f480c008002a508898c8050,
  0x81ae310000e8800c081814300010080280807fc3010dd08288080061f016c2081409707600190020400017c0800fa714abc8800621c364000408068390002ac800222bf70002e88325400180def84001e0802c5700088880185789b800d4021f70003a0a9be400b6080061100fb90801203a2ec00400824f9b00066c8044080a4f30010cc802a08064270131b080e2080346300ebbc800e2000f002222c9b6c05ec081e0e90003548042086dc9d0000f0801e087a8c0018094adc003005bdf400020800fa31696608046095799d000024802408049b501c41c80da080039700b008802a080016108001fd0869fd004e298388009c055f30001c080024b057978803c0800be1001740801a0811b37000164800c04351c005208001a30bbc50803c0816705001218806c08000ad3e5800805a08098050003fc802aa5a6f800060805d0500609c800608d253300006081680801c27197f108038,
  0xd7372400ea080017f08001b105da51008c08003fb14dec8816808007f7001d9881e40381c00102083dec100003c804e0801a3f0614a080420945cc00ae080089b10134084320804e8b0201548014831b8c000c551224002e0800049074040805c080082101a828803a5caa44004a81b080002448c178000c18dde00078235490001608373330000fc80569939c801f20708ac00ac2478cc01b00809355005f34807415029c00643f504c01764c7860015c0f05780022063dec0126080006102fe98803877a48800c408001c1080023b02a12100da08340e100043c803c0801f7b06b85480360800805001e68801254ad6c003a08004cf002eb08042080146b0e8adc802408006d30030fc80129c7ec0001e08009ad17bb0c80020807853006b8080760807e43016674848e10e78800060846e8b00035c8004080271900252c80180800c110029dc800602a1080008,
  0x80161529b8848008080b069008024817a0801d21003110832408002a5080035f027cf90004080098f0afbc080c00801795048e40800c041f8800063c95340018155034001e0801ef7007f50804808060650006608108080043f815e50807e0b3184009008f6a99000024802c0898bc9000044801c0281f4004a01ac3000060aad340018088674100009480042158ec007e0800c61002d9080260821a910000bc805a08028810456708042069284000ca01194014e0812dd50000d880ae0803d3f002e14800c25892400f208690000c006b68000e208001b100a10481e00800a2101980c812204a67801201dc528012c05b1e0001e23c6ec004208003f1013be08010080055d245f4080120800977cb1594807805f034007adc2d28003a0802bbd00282c802008013070583cc8028d907c400a408001d300d9048030080db23000404802e08004fd00b55080d801b780001e,
  0x53aa680054080031d083dc0801802ee30007401b8d80070080086900412880d4077da0001c45c5b8000808121c1001b6880468f0c4c0048b1bebc0108669f3c001408025cd000ddc80f008af12f0000bc80420321e0004e156ac4002207eb40020601fe14003a080006d080008b43f74100240fbe98000e0801a69038d2c80103ed6fc00260805c75025630802a0806a930013ac80cc072b8403a60800709002fe8806c709fe00026092a44000a858600010408072170047c880c0081452b0001b8805e038a3c001a04eae8002208024b50006b48006d38ee800202bcb88002a596224000a091009f000030800808ee80001c07dd4800900803f37007f3880b00810c3d00066880160809a13004134801a098d38002208000ef06b06480083193f4005e02314800b4020c7002a2081102d0003bc804c,
  0x808ac70006a4800401f5b4008a5dbb68001208000e31523f4804e0807151003168858209ac17f00000c824608035c30009d8802c085e10001c0810ec5003378800808001e7035548804011bd580038557c38001808107fb000b98800a0734dc0006080011904b618805c0806bef01df90804c0807a05000a3881c80e6fe8003808022f710c04880180573e80018ab780800360802fdd001d6c800608000e50800257066e81004212c284001210e838010204ca2c001e08037d503d0b8808a0800c0700217c8052080008908002b30410a100180855d29000030822a080102500d1e481f8397dd4002aca2ce8000a0800b511100c480143a711c00363fd190007278d2a400460800dfd006000806c0800b232692388048031ff800e40801541002a30806e0800d2100cc74805808002bd0e2a94803859a70c003c6367cc0120045994028608099c700039080b008004cd0031708064,
  0xae4d0006c0802abb0121d8800c0806e15002fc085aa080043f00b0c480922381a800040802c6900a7408062080eb61000104800c047e84007001e00c002608002810144c8802e0800a3107ae74810e0645c001b00801253013ce0809802e7500006185f44002208005090b6e208080109820001804e0b000543bcde8000438118000502b1d20002e34bd5c000c082a1e500021c804e0803991000570800608108cd00093c8140080032919366c83c608b4eb30000288340d391e800202602b80036085e2ad00005c80060b67800004089da8002a080010108002a50622150068080a3ff009c74800404010400063311400050bfc9e0009a080edd900015c805cc4e33400040cd3ec00140838f4d000074804001a85c004208000bf08001af2173810078028c50002608065b9000fc4806c0800b6f0aa8fc80120803925005458800abf80bc0020,
  0x80a7b90001b08030080062f0800709003391008c080a1750060b8806c025ae000105d1200006e0272d4003608002e3005b8880281bacc8000e1b4c1c001c7e6d8c000e080059301f7688058080013902a1f880120801d3f0017ac801e272298006608014b700114c800608067450237f0809c080048b0078a88144334dd000385b65a001300800c9520fe808132051e3404c20801a03014a1880260238fc0030080298700649c807c080095500510c80300800a9f7f1ebc806e0800067080020902703900480a11f93000008800c7d72f0001c0807c37000f48803008002f92e0c98802a0846823000354808c91e7dc00060811a4f0002008078083f62300017080060c95e40028d21a9400aa0801b59011d2080122223ac0046080115f12ba30802601c91c00340804393005004800c021654002c1911c4003698f1e0002a080353300d04c8006244640003c090cf09000028800c,
  0x80134f011828801e08155f3002ddc806410c05c001208071c3009f30803c10915801263e936400ce08006bb1644d0809a080085d0c64d482a60800757048d508008080743f000440801e08009d900b854800c03c6f4003c08003e507970c80820805035013650827013c230001408001390135e880240800607049de08022564ad4012c0800a3901ac7c802c08bbe0500002c801608001eb00a5008012076eb400020803cd1001888803606dacc001e9ca67001a465cd8800ae082697d000c64814e08000bf01b63080ec031a48000608010af12f8d48022080016703ffa8806e119e7c010e0810a030011f081ec2950b800528b6b24001e1bf588003211b1d401d45ce34c00163ebda0002489b0380042081d2430004448018080240b0037d480661c84c80054080101f237e7080420219e40048082a34700033c81343c76ac004e0cc9b800f4,
  0x802cb3005520819203d67400b008000971b2524809a1004e801d40805e0700048081d408001014b64c881700d1408001e0811abf00013c80520800dd50ca878800ed50424006c0f6494001608000533558d8801a023e9c00840811c3f000634804c056bec00660802e33003b8880140800a3d0234b080126e8484008817c8ec006e787ea000120800ddb123fbc802e08346030007208056223c6c009a08005cb048b4081be16ea0c00640800709002d54808608040df0005b080c02ff5d0005e55b5c4013e080545f001a8880b0044e2801541ba3b002400801d7509d65080c866c020001c0813a690001388008081638b001298801e0800f251cc30c80281c3e3c0020080044f0415c480600c6b94300000480b40823b2d000e8c805e029e9801640801df501ea60813c080161308854880b00375c800be08008590038f480cc2b36a4006208001f7080021d00ab71006c,
  0xc1f0800980ab0b804f641dda4003c08010af185fc4801e3222d800b610d14c001c049aac000e3fed080096080068502af34805a02ebc8010e043dd4000608001f77a1e80800c0804eb502bfb8800c080011908004a3027111001c85ef7800780661f800140e350000300551e0000a080005308007d304b5dd001e08232c90000f08044080bd6b000188802e04398c00540801ab9009a5c801808023350e724c807a767c600088080067f00a2308030080b65f001cb08330080112d004950803c0805c1d00b35884d6aa8f0400d0080091d003d2c803e05f090001e0237a4000a0843c000500800095047b60801c0803f3d0081d88096993504000e08002a50584e08018346a5000a20802bbd05fe4c804e081682b0001d08016080071f05a5dc800c080a5a300071480240801273000d44801a0804d3302dad080600b71100034080007f143ce880f2081217300021480b2,
  0x808f3f000640801208036b90189ec8010080092b01017c804408004a302b07c803a0800185080025904a881003e080743900061c8016080032b01627880445a8ef0002808000bf08001df061201001403584800160800985246b0481680800c8900699c80f80805cdd00470c802808cc64001e043560004e0b3f4c004408c20c00524bc288002a58958400021137400046110f4c00600800a31a0646480cc081dcc3000084801808009c700492c806e08278570004f08004236f2800440801de100fdc0800a05274c019e0803497060d50813e13b6e4013208000c1020190820a0288fc002c080215f0d594c8006119c480018080ade700041880960800c9d0022f4801e080007108002d70fe481002808011811cba50804e2153c40074080777100040c801e3279500018080082300d6c080a223f2cc008a2908a8006a01d88c00c20800aed004e10800a08003ad01b0b480ce08006f10038208064,
  0x8029bf0a5528803008093190004088018b43648004221ecf40018080079d09479480020801b4f00bad08022080015b27549c802008000c108001a501561d002a03d268013c1f11600038c79b700076080828101158c808c35b99c00300809fe500017c81ea290fb800980891df900003880c408d6c000e60800b15001fac800608a4b800ba080957500148c80822e1670008a080132d000c0c8006080052f54327080180803d2d004e608006080353b0147fc80aa0254c0002e080042d00909c802c0800241021b6c80c40800a93058764803c0cdf1400300800a1301389c80720a519801a008003551118f8828020bfc80002080292300085c801208702000cc50efe800820eac0c0014080b9a7006a9c8468080015b045254801e28f370000cac1f08002810cc98003cd162b000020c68d400280800409016734801e02a5a0001e28d2440092,
  0x80472900d66480d60802629005358819a080a24300115c807e08039bf01ef688120c530d801f208000f1023dd4810e067c780210066ec8002208004d500fe1c804e4893d8004e08005510048848048039c2400cc080008908002ab0a07ad002c080d1c300455c800c05a0dc0012080034726d16080340806209000438803008089b90085f8800c08001d37f2600801e836d3c00320800bb70082a080400849a69000060807808063ef00aa7080604605f000620b86240064d08774001a081077d00071080180eaf40004c080010702d58880360a53b5500000c80421409280108036e28003208469930000a4806648e88800400853c650002288122080d54900027481d208136850000f0845808029a1025e20818608003a111116c801c080038f0064148062089147d0000388042a1eb4c003c3e164400180809af700236c802208011ef028f3880800802735012ae88034080004f0574808092023eb40052,
  0xa4e918001005c11800b00783e8002a08005cb4613cc803008002a51c7cbc80041cc7f4000608007510438f080a802676000660800053085aac80a20816333001650801a1ad32c004008889b50000e480b09b6a5c001ece4680000c047b58001802e588001c08018ad00810080620812bd10003ac807008002770e2bcc803e06526000e207fb0c0026b546f0052e111274006a080039701d2e080082e7230000c080118d004678801c082519f0011408014031ca8004009130800560cc854002a0376b800ac64344000b0080e2d9001ca08066197404003608018130374188012080110b05ea6c800c08adb5500001c803003f2a4005a88595800841c6450000a02649c005608000490d68d0807204244c000a080058f010c6880300812ddf000b88807a1abeec00040800d8d00498c803808020890537d4803c,
  0x18ffd00076080ddbf00105c808a979050001208000e301491c801e0836dab000090803c16cd88008c2a97a00006080058118483480b425968400060801f4900082081de0413f4000c082458900021c8002042d58004608005d501875c802408009a31faf64801a08029ed09b300801201ee4401d80800acf00216c8134080132d000db48502080013901074080180802d890035d08036045bc4001434e9440030080014b080020b094305004610f950001208000431d249480489f99e4006e0800053080064d047181001e080079d007814805208007cf011e2080141d2a3800283cd3c8002a080089f00f2dc8032080042500e410812a14be9c00e40943a4004e0808edb000c78809809bac8005a080788b002ecc8046083547300007880020800ffb0142f4804208000294cf240808e087581500003c805cabaec40286c91c200450b4e04000aa1f6bc4000c080085101bb3c80ae,
  0x800c0b00813c802a08003f5003b88808408002810211808056080421f0003f480ea080872b00070082d66f632c0060086ec6900002c801c191f4c006c080134f03276c801825b38400080804c4b002104801c080016f0e121c804a0800551cc351880104b3a98000e19207c00941ce66c008c080b119005ad4831e0800071080010d0fd84100f0080036d07012080e80807075000b10801208b1f0500003c803008048a10025d4801e0850711000030805a0800061078f5480780801d75025aac8006137be00090081db07000a80802a0800709002274804813188c002a0909cc300001880240800827784b008008084ef000180804f6d002140800c0835a290000f880040800905198960803803aaf0001e08001e70cd7cc8078082328d0011fc801e080ebfd001bc8801ea0e92c00460800f2915c60080120800b1100267c8024080149f001ddc801808003a90c5a3c80200800b47001d6c80d008002ab05220c828ac358f002ec0800ac134744880a4,
  0x316340054080d5650004fc80120478100018080012517fe00805e98a7440018382344000c0800065a98a14801e0803d97000e408044037858053e08016eb003864803c56532c007415da740034034824001a163940004c0815cd7001038800877fed80006da674400189584bc0028bd1ddc0030040efc002611a02002800801433001320807203caec004811364c002c11edfc00240828d6500011c8040080010110e054816801fe24007e08008bf001980802c0800b6500a748801602ad8c00020baa28009c0800a212cbcc080240820eb70001d880c40800191083c70801ea7ab3400200802e1f000c74803408054130031a480240807c8b00021c803208009231814608066080479902212480d83a018c021602958801de080047f0611ac80d412bfa40034080334704c0ec8006084a99b0001e080fc0809d3100a3c88006,
  0x8046250005f0803c080033bbc2898805408008273fdab0802e08001f3040d94800819f54c005e0810b8b0032e8804238d1a4016a08000fb08001a5033a9101024feb8c02221a56b804a237cddc004408066970004f4800a043248000208008a50252c4803a0801951038370802c07cfb8000a31fcbc0012080011b0d6740803037b2a00014d089380064737a90006e080c293005c8c80720eb6d00076080335f0007448002080013308001f7044cc100521bd2cc0038036cf400040803bcb00048c80fe08005b36c7b08811e029b2c000846267c004608394f70002108050032110005818858001b2040834050a08000b502c318805e08001f303b55c805407b594002a0800199064ef080725eb51c003608019cf074a00803c9b314800060814c390005c4805c01fb9400660808b130001a8802a5b2b44003a081949f002310801404e4780006,
  0x80129705d7c0801620736c00360801c8d07bbb8800e081070f00160c830c09ab03700001c84aa080469d00aca0801601b29400922ef6300022545c1c00248e065c001408002e30058ac80700800b57004674803e0801c45000ac080460800779052cbc804a080033d069520804607467c002a080195b0d14c080260804ab101e7c4805403fff4004e144bf0002a0d27b400160802b6d000d5080060698ac00a2a1b0e0001405d0380094080df09005cd0800e0d1b0c001c01d70c001e03d50000e436e95801ce2c898c00380685fc008e08187b70000f080c208089570006c480a042371404fe10000c7393c90801a7c81b4002a08005d51212688040080011b0dd6b880d208083b10002ac80783733ec0008184f54000c084519300037c8004080979300b19c800c08001cd0111fc800e080275301ab7080300801c27001250802e01e87c0002,
  0x80908b00b0d0800e080038b0f7b9480183e1a9c00120800c5f006fe080344dfb38050c080655f003220804c0800115046de8801e7cd9f400360800db701b5a08044080844f001618811e8dc5dc019e08000b5080017b0643e1006601c4dc000e9d5c98000c080074b023320801e1f55cc000a023af0008c0800755009178802295c7e4006008000a701a96480022214500034100002b5ec69880320809829007ba4807e087ed8003a080f193000804802c1e4acc006c080022d0445fc80660371c80006088b7c01c80800d8100243480060432b000a206be0c040e08001c93ae0d080900800f250298d08024b2f5e8005e03027c004e08015cd00f3f0800802a3a00070080037124e7c080309f2220006c1e6d08014c08025010019f0807008029110217b0809c052ab8004a0d6ffc001635dbe80012080103f00414c801208400bb0000f08008,
  0xc6d49c0012081b133001630800c026518001267ac8c02744a9d9c00320805d310004788036105e6c0012080d8fb000118804608003ad115c74801230ded8002c086e900028047d0001dc080102b088f888180107d08014a07db6400466e81580098080061707aac8801e25712c00a004f41c0018080006d05d1a48006080069d04cbc0803c08000ef076c988012857f04003808000b50ae7b4806a0af62000180e8c500050022ed001061b92ac031e21b028001a715ec400040801f91000774802a0cd848001e25056c00449cc06401a408012b51299448150082f5d30000f48204bef99c000a080259f09dad0803008000df05f490809208021af04caec800acafde8007408005b3009470803c0801a6b07050880340801367001cb081d60eee04006a14caf000067250040024a2e1e40036,
  0xa5c68023a080a715000404837208000c1b30d8080cc8798c8001c0810fd9000e7080f23a2224000a046188003008071e1000558800c4650c000360801d63015774801a09f8600088080001d0e8ad0803e0800f4f6507dc81840804fd90003fc804808001b734266c803c30a434001a0803a1f02fb9080700803dbb00a9b0800c080371b000498809601a034009e08005d115bf308082080dd87002d3c805c080026904a854808e137448001404085000360e62ac00723cc7a00016080be7500a31482222c6cd000540802065137c2880180aa328007a0801ff300196480305744e401b47a553c043801fe6c00420806b930017e8800202f76400300812f710028648052080130d0142208060039ae0007a2dd00c00164a3ac000208b9400001e3e020c00361276a8001e0800bb72e152480243d111c009404d754008c,
  0x1e004800b40801525002f70805617b1cc00340803f9100f29480c0d35e34002a083daad0000488150080562f002238804e08993cd00006c8362cc7d68004008021af0bc6588002080243d06730480040800259011334800e08007bb633500800a080038b00aaf4806608061b5003de0806e08001df00ee0c8040030f9c00260c7eb8002803b41800422d633c003e090f380082080299b0006cc809e08006530459388070208b1801161c6a1402140293c40002db8ef0002e1e6a8c000ea82bd80084228c7000180804159000400802a080028700a1cc80e801dcc40050080035b0800445010395017e0800175080040f00a2c10294b995080024080017f140cd0812ccf6e580090136e18004a08725350000748054080011b08002330100250046080a89700c4b08014468ad8000c0611900004298cc8002c08e9585000010804e08043f900060480344fb684010a,
  0x8004690035ac800c5fb23c00080811ca50002e480340802e0d013374803e081dc8d0001a082c20801021005ba4805a091938000c0800059080006b0cbcd100480810a710006c080ea02ae1c007e080007108000e5406e3100260800be1015e6c80480813ef10006d4801208026c3000d3080fc8e1ee8031e0801d530336748210034f94001c37b30c000608016cf00f5e8809208057c5004a9c801802665400362c81f80016080035b041d8480080801e1700079c80460805989000c9080200261100040036090000e084c97500022c80220a7f70009608027af008724804e08000a71a9898801408df4000821e201c00f808023f3000d54805e0ecf70012ea5c124007e1022c800220802c9f035f64802c02e62400100802bbd001aac80a408730f1000044804808005fb63ccd4804011fb8c00380e7f2c005419b254027a1ccf080018080485b0003d880061721dc0072,
  0x346f400160800301042030801808000c71d2620805008004c754fc8080a208318050000dc802801babc0002080cee30004a8801c080049d32c670802a093712500000c800c080051707f764803243d5600004087c93f000138801a080090506bcbc8036080008302123880160801b550015cc808a0802c0f0757f8801e080402b00465c80900800a610035f480060d6950002a0829b3d0000b480181bf96c00240800e350013748044080246702381c80fc0806e3b01c64c85200801615000ad48006716b98006608002a500d23c80080800e2f20dea4802413472c001c080c1db00273c806e08001f3014ec0803a0849d4b00003c8078080867d009f9c80300828d5d00015c803601c590015e07cf3c02406ada1400063197a800280b2338003ca8fa8000082a0a10002a08078bf01020480180640e4000a08000b301d778800c0804b31010a408014080011937d45880b8100005911d918800612e0940078,
  0x80003516d730803c091de8003008008530027a880200807baf000578801c03fa800048080511102c3d0800c0807ce50001f8802a080032915362480bc01b6bc004208092c50070b8802a0dc30c00360806faf0006c880ea821794023a566980033006fee000cc3045c8034808055ed000878800a020034000c080b0cf00335480983e1b44000a080002f08005e70a70b900140fa52000662a566c00400385bc00181c077c001205d0c0008c080028330b03880040800f075e72e080128865cc000c11bb0c0012257dc00012080202700e13c80300986ef90000248078080232900066c80560800347067120803c08000ad03d3a8809404c3800006080011b080066500f6b5004809d13400260800371005eb880345f93d00012c3ceac000e026db000460801d230472ec803e0b6e6d700000880883000003b1a5f8c15208153490000ec85ac0800abd49609c81b0,
  0x6fd8ec038a077588008208003b900b784803c0800167065694801e080052f0c15c0802001ef800058023cd000540963180068080004703b938800408000d3023a908050080202d0d7c9080ac406638001a080010708003e50374ed04a42b900c001e0800e87019a20801608004bd00990c8012080010f08008e900e0d1001808000e31a80e08030080077314064080180800d550042f0801808004fd6a10a08068579cd00010080035f111330804895eb60003008058d500be808024080106900451880140395900076080326f003b1c8030080388f000d5c801e0442c8001e041ba400484d601c003c08329e10004d48024080022d137544802a0bba58005a030bc400bc08003fb16eed482160800f1752f9f0801208007cd006b44801c38dbc4000c0830811000474800e08145390010c0806416540800301023780096084b1370000cc80060828189000120801ebd747c0006080023b518c588024,
  0x80154901e198809801b7e8007e0800dc9004aec80c60795700016087fdef00003c8002081ac5f00026080240238b8004c0a7280001a04270c009a23eba8001e4e4164002450a834003c08000a702001c806209f0e8f0000088004080013908001cf0909f1003808003e50a1620807e6dd0fc008808002951a23a480320804a7d00041080ee080253d0199a4828489dd6c000a08009c70133c88030080016107c30883ce0d160c016c02ee6c000208036e906df60800a080003d0800175a146cd0012080014b080042503d4b900240824731000360800e080109306346c807008004a901890c80140803871002abc81300806e7500c2348030080110b001254800803dbbc00582a0dd4004a7bb348000a08033ad00fe7c80501e7eec003c0cd18ad00000480460332d0009e0249dc00840805e39001c6c8016080048100fcc0802439ffa8001201da6c00020803af30057d080180801ec10030e0814a,
  0x1900a000b4080b8a500a5c8801208006110c78ec800a0803dab01ea808006080621700324c800e7d1328000c080016104dbc0800a1344e4001e080010f0ad7f0801808001e704f44080120809a7f008a24806e02d4c0001651cccc006e1955f80010134b3800083f0ff8008808032ad001f0880800899be90000e880160801525006834800608000a705f640806e080377f00b02c80400806cb3001fec808c080251907a764809408025cd00141c801a0804fd90125508016080244309c84c803003e2bc002c08000e502ce24805a080af9f00027882d60402ac00e22a364801e85b181801a40800e2f0827f0822c080becf000a6880660805461012624801805ac84000e080050b0051a08016039b340096c00fa8009e281da4000a08043f9001cc8803297f394005e061ea80008080be79000c08805808053e9005388802c08002ef005800802e08130d90020c48066080019108002a500a0c90048,
  0x86ee8015408000471626008066080230902d7ec8026081497b00011880ea26cc5c00060800119014b1880d6c918fc004a0f31a8001e0800281017e9c800608002dd03ba80801e08038330013fc809608fd5800100800551ce97a8800256e17400280800bfb01985480020803d3300176080420800e9517ca6480782c630c007805cb84002808002bd00b9dc80d2080013708001c90219a900fe029e6c037008017c9000edc807808247c00fe0d7a80011e085070100006c80b008180110001f4812a1fe9f001620801387014ff4805c807ff400182d80a4001008040db00dfa4803008e5cc3000024800808001fd07d17c801e08007eb01d3088012a3e20c004002b59c000608100010042a88032669c1c002208258950000c081400803e2f0130408010080330700dce0800c080153d008b3880020808df700019c8030651a9403f602a9e800182996d8046006fa0800d4,
  0x35d90001808003ad09db0080600a9740005a67938c00621774b8006008003b317d0c880227b2c640066080033d00dea880aa081efc10001cc816003315c014c89538404364788600006080031d4a47bc801e091188000e08ce64500002c80281cc914004808016b50f75248042081399f000348801402d550008a427504026408001c10e3314804808156f50018a480120823c570000a080040800d6903529880420801a8700b07c80da0801dd7004520804c080263508fc88806e0802a8303bf5c801e0801945001f3080040800ce306397880240a5ae0002c08250b1000338805e08001b71ea824811404a7fc014402e29c0096081328f0021f080ba0800e7505261484c8080025902325c8008080059300bedc80d608045110043508008080cbdd000220804e6ec29c003c38ee4c001e08005bf0095b080300801051035f5080161033bc002003757400480801bf705389c8006,
  0x801c730529b080500811ba90002508024021778000a08001150487ec801e09c018000c0801345164ac08002035f44001c0cbc3401140849d6b0002348104036d3403060846bdf00017884800800191080019903093900b297f4ac004808076b5019fd48012080166f0266d0802015e0b0000a0800dbd0653648018080133701362c805601d5000058815a30004408003130058e880460800013339834c02ad9e7c8001e08000e508002810ec46d0006026b200014038278006a0305c40030080576100053480385c8e34000c3354dc00d20801db300fa788300231bd800280260880018a9e6a800140805ffb000430802808000fb0fcea080140f9d88004608a4a2b00002480740804b6500031c8090080615700c824806408000b5057a2c801e0839a870002a0804808035c30073b0804e0803e2900b30480123b4b10001e08004491be6948008b2157c004c0566ac007e,
  0x427298002e08032e90017ac825a079328003402caf0001a097e54f000014802208001a3080024101e0d9000e01fbf401da08072cb000268804c02ca9000360802c3508526c804e10d8f8001e11e98c00e6089bfcb0000a08034080b1b900037880b00801849001558804859a12800d20b2f3400481752040034080114739d6bc80325474a800180800ddb216fe8804608001c109b43c807408004490eb7cc8028080246b00105c801e16723800566c39640130080d82b000234808c0804483000d24870208017090a07f080161947cc001408018d70196cc801c1eba6c0036080e08f000b888012080042d3fb394800e0a2969f000008804c08000e5113fa0801402cd08000a1fa3c400200807673002dc48034731bec000e08002f900cbe0809008003470088c0801e0800c610cb09c8028080210d0173ac801a080243d0e02008054080035901de78810c08003df2fdb40800802a4700010,
  0x7894d000229d32fc000808023b105aa3c809425c8fc006e084e035000178831c08a5a0036e08004a303422c800608053fb000da8800c08000df2eb3a080160801807015d148006053dd800020801c550052e4801813a804005e08c44800d201b234002c080251300198480240801bc5000ecc805208000710ef5b0808013fbd0003c02252800540b04d00046065244010a5fb5b000460800755702a5c80240815f230001448050568cdc0010081a02d00191480cc080092b0058a482fc081a14700019480100807c81000c3c804e0815b47000150800208004cd08300c822e0800d0300f110805a083e7ad0001ac804608047a5001470804e08013070428c481ca080023b0069208064029c58000e8d2e0c001002a1a4004808002e71dfb14801e7d36100278080836f01142080460451bc004402a92c000a08fc2800140801b59017cf08082325f1402a2,
  0x19f3001449aaf080052080c3d30049d48072080007108001613d90e1001208017f30a614c805c03787400640800bdd0c641480620890edb000098802a080036d22e394802e0803f0b001428802a080455501104c800608167ef000318806e5b0a6c00720817d29000778802a0808eaf00155c809a083b6cb000660800c90c8880096080086902207480e4080134f0315e4806608001070172c8802a080247f0a9fd48074080ff6500412c81c65bcbc0018c0801a17007ea8800242c5fc000ac9d0b0003eb04bfc001608197e1000c18859c18c8b000304bf530005208012d102d9248008329bf400287bacec003208036e30083f8802e946fd4000e08009eb195c1080522547fc00080b73231000004801608001190b7570802a15ba0c0002053dc80090080100f0674d8803c915da0007e20a6a4001008000a30b35ec816a04285001ba40aea40008a3c0cc007e,
  0x33e50001811e120001e080010d046edc80d00800f0b01f314808a09a0b0003005bad00006626dfc003c0805e0d01559480180800f47059904803e080a2230069a0801c021018002a080346d053bec80783075b4001e08011450ad688802c061f90005a0801127003e2480040dd58c00060800053080022310c0c9001e0ad484001a0d1b2800160800bf5812814815e04633006a691343400f827fe44003acbcdc000a80800095509310802c0800cb3161b28803a02c0c4003c06a98c002001de4c000a08000b308000c7328429002a08015cd01fa948006085f98004a4612cc00240c10340036080023b052af08090235bb0000a080028d014afc802a0308b80014081609f00028080480802b4f00197080421e79940034080011b08001df0e2c5d000ea373a800281fe498001e080060d01b14480f6080fa0d0000f0806e02b1ec0432,
  0x1f36c00c02539f40006961810000419e348000e931d84002e08039a7020bb0800e080010d045334800c0800a99001a2c803a445308002008118fd002ff8802208000c108b404802608027a7000bf8801c080024b007bc0805ac9bbd4006e0cf2b002daa5855c03f00800f07015abc8056080030500ff10800a08045ad01bec480060800ec3004290803608039bf00044480d211e740003c0800e7d0010388078263bc8001ea11f9c00262c63b0009608164f5000d4c8006062b780046126fe40072080004704fb188066080d177000f84805608002ab014d7080280965a0000808001750114b080220820f5f00011480024250a80036080240b009a648040080329f0160a48002088cfbf000038800a0800425015c9c80420800d8d16b480804e08037d5061a3480e00807f3100b45c81fe081b76100008881d402a080053a080201d016064802e75447000900815d00020,
  0x82ccb1000a5c80364fd070001a068c9c00b8080b7ef00032480740780ec001601cea8005408043e101b2708014080262900420881862d855400b20803a87004248824e683df404a4086e2cd00008c8034360a440012548e68003c081707b0004b0804e085d34000208366790002308004080609d0267a8800608140770010a4800e08002772f05a0800631a0ec001c081be7b0001d4802a32755800201976d800420800a1f24d55c80243297ac00d603885000383cf920003a25d0c4000c080af6d00c294804a02cd40000a082b0f1000054800605976000122617d40008165bfc004608037450691e080c008002ef7d45a080560ec8840024081ad13001f6c802e080031d068970852a020ca4018408001f32617a48036080023900b71880420802fdb0040ec8012080093501a6a0801e86579400720827feb0001808132080125304898481d0,
  0x309980058080006d08000e90de19900540800071080047f0a2c01008a0803cb5005214801e7d00100006080aa150025a48050087eddb0000ac800c0800af3057cec834818ba1400ee080035902028080740c8068001c08000a308000e50350a1007e0424ec011a42dfb00122162434024678aa60004c07105800323e972c0042034ba0006a08021d70304bc808c22eaac0028983244003605a8b80026080ce7d0011248016080ac3700c240802c08021f101fb8880281cd4d80048080020b03acc8802a080881b002a84807808006fb024924802471b65c003808066eb014da480d8081b425000f6480900b7a2401ae08618d9000120833c1d293804bc083a13b00057080080850a2f0000e0801c080063d1f222880440800dd5036c20800608001c90385ac8054080510b00854c80364c5280000a071b1400069f9d2000505566c0002a08003cb01d164801e6ac390003a,
  0x8097b7001904804c08013d500378c80ae080ae8b00022880300b86f80026080580f00097480120805ea5000338802e0811a5f000e348018080008b02af548018081dfd70001bc800654d6b000180804cf3001260802a080c91700063c802609800000100622e0003213d79402c29719e8008a08005c900bf9480425bd0a00024073c98001408003b3db5a5080f40800fb50764e880b418a7a00156366bf4004801ac4c0030094127d00003c802008d5fc00a80800c07001cfc801807b1cc002208000b3268b008020086a6b500014080286987f000680216e0000687cddc0046052ff8006e28837c00a008008510e982c81700802f0b00abec812c2c6944035e69160800e6058e1c00160813b2f000300822402ae68001203683c000a080bff3001980804a0b7b5c0096086b38f000040803a0802063000834804a0800223038b788030,
  0x4d36000ca0d08cc00d4080b6db005e1c803c08009ef5e24248010080a129004104801e57eeb0005608057a90002ec800a080012501bc3080780ae2a00060be82a00080116ba003c408137d50008b880aa080ab0b0029fc801608016e50327d8802c08001190ea140803408000651ae3988030032dd8000c080002b30af20c06e03235c00a045135c01800692ac00140805d95001804807611d990008c0a3e62500000881b608000fb2da85c80660801bbf0189e081b40802b97002268800c09e8e0005c42fed800061f349c001015486c006808014d5002e84800408002c5014f7c801a080c7ff005630811803d5c0007e4bc474004208000971cc8c0801803dad0003008001c110e510807e08005d50764ac8056080003d1e9b68804c0c99f0003218e6ec00ac083749f0001bc83aa0285a000f08ae300018004220000c466a698000e,
  0x801eef00e73880120280540016220098001a08008db00869c82260fc0a803f2aa47cc01661048c800140961c0000401dd480006bdcd440060080683f003414802408002410644c4805c05a674000608008410554e0805e0801d5d001b3c80260785c800be70d244005c02af4c007e08007bb0adf38811a0dfc640022617610001808000c50e580080480800be9195e108026080129700c4c4807c0f453c00020898a83000038813e03f78400d808027d100101c802808008bd007efc86320802a5f0380d8806a080330700119480121bbc7000241c4dd80018040db800843419d0000203904c006c02bbec00220d35f00038085add300014080283de870003c8a6498003e3eb48c004608013af001ad080300a14f000724e25a4000608006f721c5a0803084a5c0000c0a16580044,
  0x80018502b4dc801e0818f61000228800c080062b052110802408000710797e88008059e28004262063c00d801f93c002808003b301ec6c804808018b30551dc801a08345bf000290805442db08003a08017630227f48012080027708003df0093f10074080c0b5000268801208009f5001d1480e803a02c00aa08002c508d88081de2f5d7c00d208100fd00012080d2087143100011480080f094c003a0800a99083598803809bbcdd00000881aa08003df97129c839c6b8ccc019e0ac240000408075b500e9888044cec7500004080080f0034c88054080082100a980801e080035504f83c800cb27604002a08004690ed0188050102628001c080002bb61c00800e36026c00640800277008154810a080015b0165f8822008000d3059208800e080010f00ead4807c080010705160c80024b9710003a0f5b140012080085307807880a40818ceb0012b080360800d6900311c802816ca040054081fe85000ef48002,
  0x80815300cc4c80660e3b400094080018526428880440804d8d00f0d0805a0cbae5900000480160800137080017b01bf3100021b20fc003a668118002c08013450190608096080183509fd4c803682d4680016a720ec004a0817905001a48805e6837fc026408406c0032080189d0078a084bc08006bb0068a880160820add0014f4805a080175d001008801a0800a310064dc8048150ab4003408002d706159c822208001d308004bd00ade9001206768c00360813f3f0027488026080254301ef648030080ea1900064c800c019e4c0070082ec09000174806c080016f080038b01181500020868b8005a06410c002a0a1d40001808001c9017350802a08004257c699c812a0800d3f17c3b880981ef1180036251f9c006abd1b180030088117b0000d88050080263b0072288010080007f025728801a090174300001481b612bbe8069008012b50014d8803c89b22000160800fbb002c4c80120800d2d03f0908036,
  0x870e19000080814e08ede1700002480240197f4000e38e580000c08002230079b8801e085a565000154802a0804771001fe880300800bdd2d2f0880480800989005218813608017ff09e184809253f6f800ba0800f67000fd48376568e48001408034d3004f10805225cd340002080028300ce08802e0f15cc0110438be4001208425fb0000c880fa167d6c00da0808b93005de080640e5f98003608013bb000f9c802008028db00183480a808f673100005c801005559c0002080cdfd0076e880823014ac006209bae7f00001080ac0802807005f28806603d3bc0014080a7fb00065c809408001cf03d3ec8014ce76c4005a08007d30024e0801c08031a900fa988132080139100246c825808006f12a840c837e726b580066080128f002904802c1a5724006002c77c007608000e90c439880ec02ab9000780803c710008008060021d400022080396b03830480120414480026,
  0x80028d07458c806008006c50078b4800e896b7800d821996800120800dfd001a2480060806c830094b8804c08000c510da60806845ec3000180312a00006bc9e34002e0490980050063e9800120437fc00222c6fd0000c080043f008fb880380395a800f00805e450003e88028082dde500034880c88371d80094c3cb4000eccba92802160801e49002af481ec0802f09067bc48036bae4e8005ad9db6400100ec4b4003208006fb14f3c0803402743800240579f000320822cc10007248448030ef4004e08006650108008042080aef5000bdc80200807879010d7480160815a0f00039080086c4d00000423029800ce08035dd0085ac80220a7f28004408003df1bcaf0803c0854919000098803403cab000b00800d69044a7081060800f0d0299ac80d82a933c00368a316800560203e400222fa138005c,
  0x80260f00467481e2080006b080010f3e7b09009a0827db1000084817c048374030c0800dd30010e4813808001610265fc813e0800cf70c9cc88016080061f6e2ddc8012080007f72ac0880020a1f3b500001480701029cc0012080033b09d08080906009600006080317f000ce4806c081cbfd00009c8006080045d10a1908024080015108001c90417a9007808066eb01768880140800335005d70805810b7e001400802e790010a080065424940036084b0df000068800a35b374002008075f50001f4833c08012b300dbd481a83284ac01820298a80024080138704030080600f9740009a810ce4003008012df0405b4802a08282770000d8805409eb5000b4080326b01e798818c0800d85007b90801e,
]

theorem S0 : RSFrame.seg 52065221000000 52065221997802 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104500010144140055014155450004505514105514541451114504154401114111045414555515410115144004514111104154105154414514104540055510104450444515115155515005154515545154444154105145155155150414015510551144545144555545155114455140455004545555510145514114154515105144514145115515155145545154555115115555551005514551145514004114111544555145505105115555545554511145501545154555544555055154115415114545555451154505050554505145545515145154545555545115154155555555155151115505540545555145154445554545145545555555554155515555545554155555555555555555555555555555555555555555555555555555554555555555515555515554555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065220991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52065221000000 52065222000000 52065221997802 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104500010144140055014155450004505514105514541451114504154401114111045414555515410115144004514111104154105154414514104540055510104450444515115155515005154515545154444154105145155155150414015510551144545144555545155114455140455004545555510145514114154515105144514145115515155145545154555115115555551005514551145514004114111544555145505105115555545554511145501545154555544555055154115415114545555451154505050554505145545515145154545555545115154155555555155151115505540545555145154445554545145545555555554155515555545554155555555555555555555555555555555555555555555555555555554555555555515555515554555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065221 * 1000000 ≤ n → n < 52065222 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065221000000 52065220991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065221 <= b) (hhi : b < 52065222) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065221 52065222 RSData.cov b hb hlo hhi
