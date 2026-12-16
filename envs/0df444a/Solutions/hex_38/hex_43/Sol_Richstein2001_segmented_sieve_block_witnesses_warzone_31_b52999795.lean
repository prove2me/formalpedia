-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999795
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:10.565402+00:00
-- url     : https://prove2.me/submissions/31f8ab52-ff47-4258-9dfb-941e6a244ae2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999795. Every even n in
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
  0x80cf7d0040a0800608fbb27000044807e23fac800720ca46c006a080001d0e1960802008006fd003e60801608011f500426c8068080794b00ccf4804c080158303434480241007ac00080880dc0024080077301f1748054836a7c00060801e3d0010e880280804e0b000af880b008041cb000b688094084758700036080144902e8002a080aceb000dfc802a081d7550001f080460805aa10002dc846a080028d00d6d0813e083bb5100058c8372080e4e90006b0805836e8e0000c63a06800021245a4002e081707b001428801e080079f040614805a08003050066a8802cc0c6e0001009150000180758100030ce76900008080119b00d2a08064081dc0b000348803608004270811bc800e082e25b0001f08048080002508001e73a2c81002208001f701389c80060802b4f000a5080206b3dd0009684df24007e158cd800240800cf13a4780807608006a30634a4800274c5f000ee08008056a90a4959e,
  0x195b44002408002a123a86c804e0929529000038803054b0780058042c780176ca80f4004e5317400052036624002026c354001208053ab006b98803021b7b8004811ed98004c080006d259530829a08004456b913c8090099535300000c83b007144c001e790dc00066080187f006fc480422aad50004e05422400246053cc007668ece00078080121d051c90803008000250800827093d51002a0805245003d448024082c5d900024c80360809b9f0002288002080269f01a68480360505a8009a0807dbd00671480ba9d2270007408098a70075c88024080109300af008084083d3810000e88030084c6930002f8801c080160903f4e0806e0e3e1c000401e5f40026085a5ef00005080541fa8a80004080003d08001b1159d81040a1c4eb400e80372b40222080028d0e0718800cbba7c00002080f96100027480126b97c8007808378a90005488024,
  0x11d9a8001808029d7000c18802008040b10022d88034103d4000085bb49000160800e8700bb5c80ec163f34061810764400840800ef901336c80300800ed1001b64801808002d70b4ac4803a080059f006f90801e080017f01098c801260639000060800eb1579ad480740800ce30b8b14803a0800565cfb238802a080152900e6dc804e080b33f004b1880ba0de6e400080c22b4000a089757900006080600802d4d0beb60801a38b6240040082f5630000e4802a01d44800180802e7f00169880260e9c5c017e0800025077220805401d47800cc0814a1d0002a08038080043f87cd10807284e6ec010c0800083115b0c84620823a65000db080420890feb0000248020080cef500251c805e080080523bf50810ea1f9ac00380809bcf002bac805a0870dfb000050801e0801a4d007f6c801e0801471074b58800c02ff600030080009d08003a9054741000a3ab204001826f76c00cc080363700813c8014,
  0x126eec03be081723d0000f080b4291cd801f2080010d01d55c81e00800f6b05eee4802a081f2710006908014080103900a438802a080152b00270480240830b21000364800608002bd08006bb0054a100400802fe700fea08050080059350cb008024080421f001e08806468a39000060808461014dfc801e08012bf03dba880720803e3300315c803846d0840018646924007204034000285a01b000481c74600080038660008e08000e90800133015aa50026080653f025d4880480ae71800fc82a4700168035c6006840800e710039f8801802f0c8003a080317f0009cc804887a674001e023aa80026150ca400102be2ac000e07df200066084239d0001848006053908000a023c1c01100625640016304cf80006080009701ba448020036f14003a082963b000ca8802a080a02100edfc803208620dd0000b0804c685d8800544df3d0000c,
  0x140ec80002158ef40010080017518252c80086f496c006408005ab07b48c8006081cec7000ae0810208048e500051c803008000710345e480f208013bb00963880120874cc300010480a8080089f006614801e0801877001d9880ae1b4d3c00a624abc00122049bac02d6045df0041a548654001c0815c79001c448014080133701accc803a080017b08003370208c9005a4d7f240032080080f0167b0800a080003b08000c109ea0d00181e726c000897b04c0016080029501c350803c080d25900031880780800281007d88803008099ad00d5a880aa080316100761c80780800655025154801e0dde880066082b7770007cc8018080c48700016c80a008b086d000024802a6bc4480012082f77f00054c801e0802ec3047d78800c08016c311bf2080c80801f0d00253080c6024bb400280801d3f0010bc802033700c000c0210ec000a02d798004808014e3013908806c097aa0009c124db8000e,
  0x801cf90aecc080e6082017700085480062e9c88000a03450c002c761714007e1fcb80018609af73d00001c846e24c508017a02e61c016c08003d10874a4809e0801867000a70804608012471d56448042080004f2c0280800c0808ce3001ab8800e08029c300059c8012af97a8000a8a9f3c0014080067997e0a4801087b31c00240801b250044948012286020005a0248f4003e080155f04585080582ac18000060325ec001e080a22300439880181293a8007a18380c002e08001cd6762188032b5b31400ea08006170e96808046af0bb40050080080504511c801e020528001208017ff001dbc802a08007130178a080640800dcd001488806e087b5170000448072024c080060080275f04aea8833402025004320802ce9009b1c803eaea8d0001203c0ec004208033cb069bf8810c5af270002a03b694003808003710178cc8052,
  0x87b18500003880ca08000e5b630dc801408578ab00015480226c250800421ef5dc0090526be4017c07e22c03840a5f9400580800a49db9fe4803cc0a7340026080220f06cf708004087838f00004880720800bb914700c807e15aed8007407ec20001e08000e902704c80280803139015f548012080275505b2308018a932c0004823db70003633d0bc003208037c90012e080463953f4000c0801cb5003534801e197d000086080e8790005ec802411c90c039608001df080029301378100ba153b84003a0800125023e98804e08016ed0f1e3c805408103c000e08006df02f2e8804c080050b1c27e08006080033d035b74805428281c0024080d6c300021c80960800469034f08803c080095f6e820080a80cced000ae0801615000ef4802a08007092fc7008014319528000a080006b029fac802c08058df000e0c801608001a308002a1053341001e0852f390000b4800229f20000a0,
  0x8027e3008a54807801eb340006080d4a50032b880060801505000dd480d2551a18002a02f49c003009bd0c00e6080025f0141b880820805449000b7c806808047870018ac82ee2d842802ec080045502a96081fe87aeb4004e077cb800261d7cc400460806b5f01557080020800d1f00260c80180800337009d9c802813997400080a47bc00121973c8003a0804d41006ffc807e4368d80006080021d08007d300774d00180821cfd0000fc8006cca3800018682890001e08082b10003248026087ddfb000038804608e77c00020805ebb00203880460800371027b04800801f454003a080b26d003f4880361875e4003c0b097c00300801d99010884803c09b0d0900000c8032080188f133348801610374c00320a7ca800dc08068bd01cbc0808649f9dc0024052d54001e08006d3042a70804e25133c005a0845283000160807845445002f4,
  0x2787840026080060d018260802461f2e800880741780006080020b04bce4801e02f940006e07b3f4000408035bf028cec801e65c9a000541d4fa8001e0804a7d0129fc805a08003c70572b880b408002ab0058e080fc08004bd029658810242db8401a4080b7a90033fc82846ceee40066dabfe8003c090a17d0000108010123270001e2e8204008a0801d9f0016e0800608000f103c09c800e0800fd1000f08804608040b1003ccc803216c228004608006d901cca4801a080017b08001b70308f900580800a3d34f038800c0ef400005a080207d0009e4802608001a349db0080b4c698f8006610d1bc0504b5c43c01cc447d8c00140820c210005ec8034c7e08400c608065b9002370800c08001510153d88014300bb000540800ce5217e68801e081aeb500078480780d70d400041fe7ec001e08091270003d8808620502400460826e4f0007e08006,
  0x4665c004e08007e106108080800800959007b80804c21d2a8004e028644000c0338dc0014080244d12539c802208014e7005718801e020c64001a0abc58001c08000293cde60800808001e70075d080040830e8300073881a4080095506d440808c0aa9c8016c080003d080009d04e81100de0800d030047f480cc0843c2d000114810a40a3a8000408012370832e080540812f8f00064880a408004cf02b850804c058758006602871c001e0800aed01db5080440812b230001e880240ff2000024080007f08001190cc719000c2f126000c008003a90b8820801246bb3c001c08000f1028f14801e06da88001e0802ff9013a4c802a1df1d80132023544003801f46c045c0800dfd00143c828e08135e90014308046cdf5fc00f008002ef77ec4480440802351096fa48048069574000407dc34000c080285b07a88c80720804a6b000948801a0807f1301214c808410eddc0070,
  0x8064c70007e0800e080028105d514803a08002590078f082062e6e4c016c080026b18fb34805c0810765002294801c080358f007e3c80060800af19aef90802010b3500018360e00002e0b8fec000e0803b110099688058032838003c215b2002762c538c005608008c3001c88800413a640008a080112d02178c804e080044f006d50803c08001eb024318806608002410129e480149233e4003a0800059293490806808e8e000300805dd300be00804008001e7080094d0079810018075f9000020c5c9c003008016d3043f54802e3271b0012811b340003606041c00a80802203007b7c82f42d57dc041a100004728b3b880280365e800900803c97018a988024324450000e51b114006c080f02f00193c8016080f5d1000bd0802608016cf000f8c8046128a180030410e68006e3c954400a606be500054039f7800240978c00012,
  0x8047bf003eb0802808008331119c08038056110004c0802e850161888008080091d0022e8804608000e50a8414801a080089b203108801805e468002e08023330021b4809c08011c301757480a85ad6a40110080914f000194800a080019900b8e08044945a88003a080c365000564809e080020b080038f0072f9001808017e1000e78813c080008904fbc0828e3e1204005a08077ad00045080f619c7ac001403143c003c080076d135304802808001a300fc9c80060800eef048e58806c080025100975082a824722000b40802a5506d138802e08001fd096dbc81580bdd9c00640803a4b0021e480120fd200000808006d900257080240a0ea6b0000088024080008b08001c906c5210022080166d00129c800828630400520979f800780812193004458802c0264e001f06eb740003c10294800720802b4f009864806e080061f0444b880f60a15ac006a08011e701876880e60801877000f64823408005cb0cb984809a,
  0x8012fd184f70806608020ed0185cc801c3826ec00020801a03009478803c080125f0013f08016080518f0070ec8086d7054806040802221000ab0804808006794bac80800e4613cc0010450114002a26853001f40807075006998804e08743e900017c800a08010a301c548801e0802063000f3c804e0801a8907b180801aaa446400648177dc004403ab1400e88f30ac000e01e9d000600416b0001c13e7f800020537a4004608003a9140778800e0801f510013b4800a01cc08000c0801b2506cfc0805403a398004a092016900002c810008038e102bc7480a8080019101f14c8030080041b0165e4800e0b7cf8027c1106c0040632ba7c000c080501b0046bc80060803c290149d08074081bc77000218807689f25c004e047d60000c03eec800141e952000766dc02c0044080024100a42c805201f6f8001208034450008f4804a,
  0x803d79052038805608006830b8e14848003712c021c2d413c004608011ef0107e8806c022e60009003a0800008080025f03a39080287522e0000c4552f80060080082797ee5880601906c800420803c4f000a8c80260a1facd00000880bac3cb24006c080229f001d44801c080082900210c800e0c04880004080023b3d37d0804a0805beb00078480165465d0000608d85e700003c806cd9e9e4000c0800053074874800c0409bc00780994b3d00000c803ed49b10003c080a8550007888040080017f08001f706fd990042080534b000c54804e0864487000048805602dcd400700800b5d01020c80d208012b902875880b6088658b00010c81b648283000d6080999b003a14815c04808402820801505005bf880922b45e4013e664e9800040ca6e0008008010c100212080280800043043350800c08003f1023ce88020ba5ca800a608047c300b8ec803c0800fd317eb0c8032,
  0x80146b004ae4825e080823300023080a00c495001800800641039b108032080204d0ed9d48022080112d0166c8806808000ada49468801e6860cc0058991d1c018ec3b5f000ac080268f001338804e08075910010bc80065f5290005408176d50013f880365ea97c00020b2ac800246eda70003008ec3f30000108042039884001802a6c40040080039701311c80de084ff9f0000c080d2080155f000d8c806c02e29c02900800e5d01819c811a288bb00082081b79f00030c802608109d50000e08028080063d0041d080202b4b7000c60e6e7c0096080244106b728800c08007790a21c0806608178c900064c802e080085d008478803e08017b91a3ca4803a83e4b8009603ac5c005c06d754007008004eb08aabc804401e08c001687a0b0001e08000e52e05b480a20dc8900006081ea9d000474800e082e1770005688004081104d000180802a0818c2300074480a2,
  0x80026908005db0075e9004636a6ec003c080046308009ad0033b5001e080173304b888805c112420005408000471f7ee880040806085000750806e0800295007f2480280800b9300270c80a4080013302d64c801e0805cbd00074080ee29a1bc00080812211002da4802806b604000c08000df1e918c8018084529900006c80680806b390009dc800c0800419411f0480c0080f6df0030dc800cae9d240012991468001c080042502832080c80800557008a708078080007f080038b0303e1042c0815d57000a88802408187f7000a40807601ebc4038008293b700018480e80818b1d00012c804a080059506f3508010080b687002c108018678a2000e0b61fe0008223c91c003c53ae640024082e4cb0006e480120801087004b1880300801e710007f8800e3ac7d400820805189028e4880360a5fe4000201d998000c080023b1a61508010080386500093080140801147004a48803604cd2c002a559228006c0801a6b086b908192,
  0x71fa4000a1dbff8000cd42650002a08006fb085014802a0563280018488ad80020080a8b50028288090080049d07367880886c5778005008005a7004628807c02253001160803299000fac808201fda00066688aac006c59e824007a08046250085d881bc08703b70000d083ee08098150009b480080800259137c8c8006081e080006080035501b764802e08004ff0195f080780800d3f056f4081225f62ac00f0080064718707c810208000c701f808802a0874dbb0000dc80160806efb003cd8805674e3940018026884005808005ab00c6848012080163300cc4880020801565000d3480cab604f0003c0801b411a15e8804ea1f61c00180967a4001208006b900ec8880840803e81004aa0802c0801cc905f1f8800a08094130023c480ba08017b929490080f008002871957e0838448a488009c284a60018610000b3053dcc805a8552a0002c0805fc50020188018,
  0x847f5f000200807812f830001c025668006c06900001400800bcb328e80808a0814bf100037c8004d38f54006c08003f50ee50c815203e33800520afb54002a083c6eb000210803e8da3b400b2020f1000ec0801867000998816208018e500716c839a0c4bc000cc226338003c098370006657d17c003eb9d2f8003c51205000340801eef003e288038082c03f000938805208007450358ec801e0808f1d002088805a01da3c007408083ed0055cc80160801da700951080ae08010f3002c648050088509f000034805a704e40006405b5d8005004596800420800067bbecac80041786d4006e0800ffb001ab0810e993e44006a01ab80012ecdba1c026408063170056b4827008074ab002b3c802e08004090191a0801a25aa44001e08005810b7e308082086eef300003c8072056c58005408002ef0638a081140d08a8000e,
  0x8000b3030240804408036bb013eb8807632c814005a18d87800c60800107080015d02205d0006069480018202b4e4007208064c1017d0880b8856ed8002a080307906677480c0bfc70c00500802db3007f0c8010082b0cd00017480680800de5030bb4814808001f70583a4812c08221ef0014dc826408004250e07e4801a080055d222ca080ba0809301011d5c805a080019100b5d880361e518c011e08147070001b0804a080052967b36480600833733000164803a0812c1d0004988002080637f00af6c805408036ad005bdc802e083cd8100024080d86bd4b0000202edfc002a080008b02ce28805408057b50026f080280810337000cc08014080325d01f9488006d88c6c0024955a9c006c4ff99400fc9d3dd4010c08229c700009c801804d8bc004e083258d0000f08086080509300484c814802da4402904e35bc001808091d900055c803a0e4b10005008000b5013ab08046080aeb900bb4480c2,
  0x800f1707b0c88064080191b1b1da08006080002b08001af0908950020080016100c80c8006280828004c08002f9069b10800675e52c000e90f0c802200814e610006a8803232866405ce080b1dd0049f880aa08006c500481480100800f59000fb480080829b810000ac80b808066f501221c800625522800380fb368002855ca280038d3b1e800a801bc6800420800ddb0010648010080c3e90001a4807a0243d0007008001990092708008080df130024808048083f5cb0004f0800a15a95c000808105430006c4801e080281b0379f0802e08250a5000bc4801e024b8801b808007c90454888034080127d030a20800808003e58c723080185812a0004256da6c01c6080020b08005d100c9f1015206002c0058c170c4006e08004eb68152080d60802ac5013404832c25d7ec00cc5e759c00728139a00010080025f565200800208064c7016d3c802808000fb080025705175d00087a041c002e,
  0x19407402b6b95b780170080873500263882b808008f9015188800c0801d1b095b00807203c4cc000a080065b2f2398803c0802beb04d31080120802e9303774c800c08009eb04d3f4806c7dfe2c002020e204003601ab70000c0800a3100273880282587f80066080bd9500024c818c13e8dc007272d6e0008c030e1800c40800239282000841617efc4002407077400400801feb002934808c362b84003a080047f0fb2808020080017503c740807608013ff0af6ec804e54b6b8012c080043f023be0802a080015124987c800c080673700231c8056291d78006c0800a635b6e1080360819f250009ac803a0944d00206080002905e504813808029830dc334811a03ffe0030c08403ab000038807e0cf0dc0036c804e0004cce28780078423a68003ea93c2401302c8b540012260f8800560b6344002808001b128fd7c801a,
  0x3903c001808003a90973448014080401b00e374802808003730712a48030587e74006c08001eb080078b00d1dd000e081653d002f608016088cc0b0000548030080166d2febfc8012083edd10002d08008080050321c760801033cf00000e0804f63005b6c80be08002cf025728802008008230e2388801e08075a10023b4802808006f10a1e148030d7f01c00321cff88060410c050005a080063d002ab4802c080089f0e314c800c1514fc000603bba000040800f0d008ce8804e066264001a0800d4f01323880900858547000088804e0853b550000dc80340801bbf134bbc815002c42401680802ea5003a4480e00800377558874804654a068001e08009f55dda1c8056080268102d70080242834680010d22d780054085d7a30001b08042021e94007208001a5088b48800e0814cd100028480ca165198001441d9d0000c3f4c280232d4184c004a0801565003d60806408a3b5f0000188002,
  0x805a95011b4c802a080599f01164880220801db3008cf480ba080001f18c360c05a01cb2400260858b0d000160803608018df00ff2c804673c398000c0810489000db0807e07a97c005408016a900942c803c08025f9060654801a08e300000a08001250578dc8008080d6850009048022043de8009278f2fc02142b014c009e0800a671321108066080792b00292c803a943830005601ff1c0004080363b023b8c80540800e3b00c744800c0800cb9134694804e08280ab000240804214b4f4001a0802ac50250b8802479e140002a0bf2dc00e4024f7c001e0800fd9102f98803408001eb2d5d0080301d02e0006e65dc2c002a3b2930000a0800293007bb4801208004b100bbf880720804faf00035480183ecab40086080010d3a0d9883360803d7305d9d4812cd32a5401e00c8d640100080d93900012c802a0817d0d000240804e08004195e7bbc80d40811b13001ce48010,
  0x1c1f08002a50422c0082a69b90000801d6c000360848b6900025c804e4b0e3800d008d11650000188192400e0c00360ffd6800240800d4f5904c08020023800001208021950c68cc800c0815f970004f480604e2a5c00541a1e440024035f740064321564000e42b2f000603dfff00078188480002e06e0c402e80839abb000084811008035d5000ab482be0801ec7002e5880700801ba70400c8801408000e501add0806a703adc0068080005908000a3042165000a0802a01003528802c3edb20005409da61d000008800c08097cd0006208018080a3310025108150080486d00499081447a468800520801faf000b04804852d8bc0006070db8005a11c4e40054394fec00120801ddb100248802c059bd001001029300036081b18d00192c80420800a93037c8081760800257080046900972503e21ad2100006037b6c002c,
  0x8012971da380801601fb9c001419d7a4001c08026dd03eb5c805a080862f000b408078922e30001408139f10000c8801c02541000721917b4000207c64802bc0f2d90031a2a48ac002208a678002a080169f000da4801e080c59f00262880c25bc59400360800acfb12ff881180800ce5009dc8811612da2c001208011390d62588022080085100249c80e627c2d8013808002a1008d98802e08001bb0338c4806236ad68004808006c500723880589776e8000c08000610800119890b21003c080015d187518800e18f1cc0040711f3c002a28f66800360297e400e603ce800144715e68010608021e500b96482a20a84d29000008800a05e17c004e08016070031088062092284004e20c70800281839780006081cfdf0001d480a80801949187134801a08046a90007488034024db00126080058f01025481aa08001df0800313008d910044,
  0x8020fb0f14a88388080130d002cb8801808011d70d1658801202493c00146c4c240004ac5bdc00260800f4d006d18801e086316f000214800608a3e01000020800a057c540054b0b73400e431af4c0026080712100ac10800a08e3ec0002d6fe98005a06124c037017208c001e0802755038298803603758400c24701c8006689fecc000a0817fdd00016880029a3304001e0801093001bb880420801237002ee480a202909000302667b0001610bb3400d201d2e00368903830001c080156702ce98803001fe180014042d9000220b415c001a08016550111b8801008000df04c18880961c03d4008a08234b9000558808c0910d9700002083b2061a64010a8d662800580815065001a288092080103d0021bc802803894c0038082866700047c801c080004f080011b593485007408004eb0044a4802402517400f6,
  0x1f4e2000f008021d708b8c0806008005b3c94e00826a083c7c00260800aed0443e0803008017e928b580812c50b618002a0821f3b00017c80580806f0d0016a4838a080c203008010810408030ef00314880960468a40006a2cbf0004617ca3c002011942c003c048974001208061ff001ec8801608066070009e4800c04179c0014080419301986480e48be5e4002e080ac610007c8801e02ac8400684c1b04002a0818ead000638812603b744000c1e61e40046020d78007a01e28c0078024d640030114dc4004659170800c805502800de081135700016c801e416e3000160f0aa4001e067c980006080b1b9002d3c80a86b595c021608047b10375c083a815f9300042d4298c0014080893900074c80461e66d800122ad9a4003208002690137308030086a0490000508084086109300008880c0,
  0x28b93c0138158bec0152080028d015f4082280800a3907b0d0800a01e75c005a0801247019458805a0801b8300086480260863689000118803008000d303f80880780800709014ee88010666978001e0800f43000f248006086a1590000f08012059cdc000c080ed79000294802a080003d0545a080440877580084931c9001b008bdc1f00007080100b4c300026080a3c7001f3480a2d8c5c0016813f510038803c660002c09a838002209ebf0300000c8024080f2810007ec803e0800133020f8080220818d9d000bc4800608001cd008430802c0800f53001898800a080001d0800685112555001804812c0014080357d005e7c802a7564a8002802a738000208008bd003f1480460d7aa800f8082090f001018801c089182900003080c808002f5080037700568100d2080260b039a6480cc0821487000944800a0d1910002a08958130000848006080115907f53080a21fb6540032081a497000b9880c4,
  0x8018a7005f84802a080fdf3004268801e0debfc00221d9e9800360868ec008c18a874005e12a0f8001a0800185026fcc80780801ead06a42480bac55b10003a08014d5003c548024c9e57400420fa89000b4126c78008c690a10001c08004c70048d8807408067370002f0801e0d53ec003c08005f30ec3848024080440b001c64801eac431800180480c8009c2f6b30031211aecc021001bb54021c0363f4002a084a9450000a080cc0b6a87d0000088028080021d00c1c8801e65f51400300806cf5013d7c800644c97000020802d4d00328c802209dfe5d000018802408f340000c7ab8d8001e080704f000804800c08022db01797c80360845b80018087ce3500004880243c5a3001be08010e71ee66c814a080176318f16080c41ab3c8009e080616f00cc34806608005d50093d080a8922900000a0bfeec000c,
  0x824997000970804608002ab164b8c802c0b045c007e1a609000dc08014e704f87880d206eb8c0042080026b0110d0805c0e60f802580820ee70002388142081e60d0001bc8090080690b004dac80a208052c9000d208030daae4000c8113630032239ea54001408021c700224c800a08006531acd90800c08001d3013908802608000df0190b480542c0014001204f300001c08005ad69e268806c08cd1ad000030800609317bb00000c80503cc2cc00a808009f50272e4804e0809c110068d8800a8989ec0066028f08001408008a56f3a3080300803aa502585080220442ec0006ce2b60000e080e7df000274807829bf0c00181bc81400ca2cb9b00180080071f9dc95081bc080001708000a79243a9002008020c501074885bc08eb600020080334700b860801805d790003649ddf4000c0803d2100382c8016472f80006007f2c00006080169701e78c802c,
  0x191f7c00784ac78400260805b9700139080dc085f0b10000d88182045e540126080b501000148812c09a9bbb0000108502080132d0214bc8096163c80003e0ca7101000004801e08018370937a8802e080003b0940a480141340a4000631d168001c0801de1000c00802a0804643000b64802609ffe000520800ddb07b8dc806c0858c09000084800808064f90030ac803a08002d7bf3fa0806608001b100dee48008027a0c00042ce824004e080969d0097e080721d0c4c00d2099ee80006539ae4006608e98000060800e2100159c80b60800cb3007aa8802a2bdd4400702e16dc00b003ef440034555e34005008007c33f0c1c80ee08000650e439081400c5d500144080016109b2e881e60d604c01ce080250100232080300800bf5049ac0800a08000c10800335017125001e0807fc3006630802a080041b003f6c80120809e5100016880540800167075c90803c0fb3580014,
  0x3aff40001808030d7008470802a08004930e3a9480fa080016709a8a880320a8b9c04ae6ef6880146948e5c005813b2f4000c2d6b34009e536e28000c08001df4d56a080280828a11000450801208006490045b4801208001cd009b288020080300d005ff8808208001b706e844800208020e7007400807e19a44c006489646c0044082888f0000ac803c081143d001d0c8070080009d03bd6c818e066740010008001bb14de4080180800d0300171080200a6270002a080081500ad8c800a08472f10002e882d0573f1800da06f34c029e0a3bd80030102a68001a029b4c0004080783d000324800e08003c7019b20808a0800f6b03d34c80821b3ac8003e06d214016e0800295007930804614d99c00180800139071a6c80140801d99037cc4801e0800a7f10a570801c0800dc9012c78801406b210011a0803b1b00a6c480100804e3d0012b480422869080006,
  0x89a6c02ee0803d2d060810804808023ef005d60816a0802e0d00dd9c80220802719000d38800e8816ec00e4080bafd000334803c1ebdec003a27de48007808025cd073d58800608001390bc694807208000670a6cf8801807ae9800240977a000a40c687800600c50c8014408002ef16d3b0834e5ff6ec00c00d4774000ab6472000088034700016080015d17dc0c80142ec64c0034080299b0069e480507f171c00a008e11c042e0800ae50ce9d880940800a5702cd30806c08051a30005e88006085bcc003022641c001e137790009e080141b078ba48030082cd5500010c802a03b740001ca4ae88001817fd78000c08000f1b5f14080423f357c00bc0810d890001fc80060842b510000b8806408001914a9cd0800e08000bf080048101405d002e9ce658001801d3e8032008114c10000e8801008035a10013f8800808020ef004c28800c,
  0x80025703eb68801a77a37400280802b330009cc8020080009d03163c801e08000e308c70880128c49bc000aa87710001a4ae394000408008bf0b67cc805cd3ccdc008a080050303fed881bc091e5f5000010831e08000fb017aac80660dfac8003408013570617a080060218f4000c19f74c003c080c99700063c802676fe58000a04dcc4002a330e1000620823840040080083f00414c81500800167016a94803e08000e5050110803401a77800120800f6b410e44804433845c001815d75c002e18a0b00200b14cf0006408000a70fd6f88084080013309fa80808c08005fbc217e880240800b9b004a608090080108702c200810c3be878009e086d1c00e408002ab019cac8034057e7c004e0800755003ba0809c01be88022a0820eb50004b481f00800c730aea1480360d7508000ed01464004208003470241488006150b3c0088,
  0x80241700495c80f208033a106dc58802a0801c1901619c801c19479c0168080bd4f00780c806608021b5000e7081b69f24cc00085246bc004eb595680016080031307c2cc801e04dc1000020801e49000d4c80fa0800b4700289882000805df1008b2882980b473801d008914b30000988028080043f95ae288050085a00d0000888024024550001608029a7091e9c80260810c1f0003c8801008c8ea5000018805a09823ff00000c801a080076d408530801e08075fb0016e4805a080d99f0019a0808208000b5654a14800e0800f7f06b140807202f2dc00160800b57015f9080140a872800940275a002220800853005e8c8170428dac008208000e501d9b88120548c88011c0801f0d000f40802e08001d304b99c802044934400420800f0b0026e0804002c76003b6080136700136480060804adb000c9880165fe4340054108ad4004411de6c001c08cd8400120785700054,
  0x80efdb0001d48024a7e8fc007408005cb0090748016082925d000330805a080062f004854805c081073f000b9c801c15ae6c00260800c89002bc080340922680062080011b012b9c800a080002b936c00803cafec1800144bc76000180481d0001c02f628000cb7e8e0000e1508840096080064d093608802408002f50455f080a8080082704d00080c65ba5cc008a08001910105a0803c08000d301dcc888340802d07077c8080060805c77002054802e189f48001ea143fc000c0800161082a7c8042065dc0000e08000f10397cc80760827239000e8880020800923014d6480160818f3b0000d88006080017f0267b4806e6ec12000520800a7fdaa684804808002d700c354803c080051103b7fc8006080038b0b2f988002089d1c0058080bd8f001374803608016f91048c8801253cae4000802e96400280805117000a14800c08183d9001bfc8002080025f56a278807608184670002c48030,
  0x806c67019ea8803c080154900eaf0800608374350001d4801a0882e170000d0801c080059300b0e88044a1e2d000908464f0006c080438d019bc8806606545c001208096fb00686880e21602fc005608002bd0096b8800408002690122d0800e01f15c001004f22400900800be112b8d4805a0800011181b0080ba0800a7508d5ac81940fea1400a61ca17801b00800097080013901d53901ca0801b83008ac48214080023b028c4481ee08202bb0000e0807c0889171000048801469250000240802287012758803a080ddc50017f480020cfdc00060080015d1b8c80800c18a318003008190fd0003e88016bf3db4003c0b48c40026c8660800160803fe900a41c80120c9888001e08d3a1b00003c803e01cff002681572c001be08363b900009480181aa55c00241a7224009a6c68e8002a03168c0014048cc400460baf90026ade13440258,
  0x23eec402086969e401820809a75002bd8809c08023c90110c08022031584005a080006508000b309be990002087426f000104804604ae9800140b33300160081313b002e5080300800f3169da70803202c36c004608000d3080044901d101039808021e5001090807c29e908001208013f310446c808a0800373025da080080578b000160800059028a64801e08008dd006d38800e080035f0045d4805e080c23f000210801a08048f7000674806c0824a4300028c80e408002ef0ff7e482085fd264004a0800dff033ae8802808010f303790880a8080134f0013c881a60818f1100034c80181e005c0072080e5930009c880340800515025fb08018080067901c140800e0367ac001e20bbb8001c0ac530000e049fdc001001b9540012222ab000600806c8f017e5080ec135998001c080096b00b280841008012b30129208040082f3ab000060832c08002a12225a88072328bd4003c19d8940022,
  0x7321e80016034f8c00740800a9f00998c80102125d403140800b1501dec481b6080010f02d64081da1a4a4c00287c8fb4001404df24003a6c7560001e0892fbf000024801208004c121174080c8706cf000220800dc700462c8024080036d0f48e480c008041bd027c24803e080049d007c188054081d47300010080b8024e1000de22fa7c001e0800e9505d5b88006080022308003df006c8500084a447c0054038ecc001608cc95b0000188014080006504bf8080101251600014080166f077df881de081458b000c24814606a330006408001993b6268803008001a317f118803e2937d400400803e5702f004800c080d83700047481220800f0d002170801608008f5027a44816e080004708002f908e81904100801181008258802208010694cf4ac801457658c004206ad18003408000e5020c10800872d220002a0800d130b7c64801808254410000c48058081682b0020f48042080002f8a7f38800e,
  0x801591005e70801617e7c4009e04f8e800ae080152919469c82280bd28c006a108df8015c0fd950001808009a3002ca0802a087b92300005480260804ded004340801008000492519a080060807f63000264802c0800aa90bd31480400801c810012b4803e0d76c0008808051d3002fd0806e080046900a6cc81600374dc00b4080783500078c80200804d6500095c83660642e0002208022670ba5dc803201dbb8000a0802a7300d74c805c080078d00aa8c80040800f0d2ff574807e1598e8002c5274b0011425b09801020edc9400ca080049d02c5b080e4142ea800e00804eb5017cd880d05b91b8000c0800377011e5080b60a835c001c51f1ec00e645b560007008000ad0ad10080120802987000fcc805a0803af3000588803036b988003e3a544c001675a7a000c204bb14003408002c50069b480ae08262450002e880140804dcf0006d08114,
  0x3753c0000e0a2c64006008001df19feec801808081a700088c804c0731f4002008544b700007c801c08008a5002db4802a08f1609000030801a0800aab001ec48010941ba400180980ca700002480546b9ba400420816789002a60801e080003b2d6294806008030a3000714800808015d714cd4480823206700038964820008208000c5080047f02057500688be97c0016150d20010a7a5a4400b408034c9000794800408008290fddc4806e01a240002e08001fd080074b008d5501ca10e830053e081758500102c8002533030000a02b11c00060804bad00bfd0807209b184003801ca54000a039f4800ae0a023c003ebbe850003019a930007008046cf00f27080540e49d8001a08105bb00013c801803c01c013c08254b100053480e608018b900116080f6097c23d0000148096080e6f30002a8805817c4a8019a0da17c0016080d37b0014288044,
  0x29e62c0054c0f3fc000e080393d00b1e080043bfd780026080125300b554801e0570d0000c2795a80058080289f005028800cca5510001a0801b2303788c801e2898400010080085d1312e08008080448f03d7f0800c08048cd00d448802e080101f0075e4807a055b9800160801ce1002ab4805a0dce48005a0800e6b00437480b00801997003214800c08a4c1100002c803084eaa400b286e128001e08437170002f484ec08101bd0000fc840808026cb000b04805c08f9bb300002c8028081e79300009c80500802947001094800608005b30120808016089398f00003c80360f20e800300801b6b19e97880380b5b0bd0000088048080002f0800043138f09002a30c59c000c080358100bda480780350b40040069bc4002a080134907b4f880080802047000c2880640801bbf00dc80802008051f501874080de0ab7b4008a080012500c71081720a15a4064a08013c306060880a248d004003a,
  0x80e40100029c80040800c41023b448018047d540020080064716333c8004080292100720c8096081666d000150800c0804c790125e880360879099000024800801dfa4000c0d1534001c08019fd1798a480c808006fd00d16c800c144b24004208000d30800101087141002a082266d000d04832a54e64800160801231101c7c8678649e84001408005930036c4800a08016e109a740805c0803aeb028658802e32cc0400680816abf00056c800a08002d7027f78803c0805c7701b9f08044080044581d1988018bf5ee80012020344001e081ec910004e8803c085ef1b000040800608005150075dc80220f0c9000240352380014080b6d700ac00800c08004c102a328801604af1c00484191fc00140818f35000a2480180802ddf007d7480340800d0f0019148014c4f70c0012048a60000ad0647c001e080013d011eb080f00803bd10014d0822808000e50203a0802a0800e9b0236dc875607a3a0001e,
  0x80210d0e32f8809c69ef7000c008029e90051908020085fd0000c0802b310009688054082b7b70005b080040800a6732245880263686fc00c0084664023801f4dc0390066924005a099b58004808011c5007ea8804a080a74d004bc48022080554f001bf080380fe800002a0f3674004e0800259080037701409100160800347008a0c805c080025101672c800a084b9ad000048803889547800600804c0d010aa8805a54655c005401e724000c081b4a500053c80360fd6b800e20800d87005424805a109b900020dbf550000c08009f70207e8801e8ea914004602163000140831841000178805e0ca46400180800eef00177c80080983947000014800c01cdbc008a08000f113f6a080a84d1cb007de0706740006106f6800202773d80040100001334ea0880180843c5d0001f8800e08020c31472cc805a38d0b8003c02aef0002a,
  0x800c7792f634803c0928cd700000c802a08006b9019e00803c095218f0000188012082b5910005948002080081505ab20801811f8d0002808007f74cc4a0802407dce800b40809fb30001b0802608037490628e4801c081d8570005dc801e7c191000a8120960007e081c369000c24804401e34401866042b000841485f8001e080035b0054bc8006080112d27614080c0076c4000280800e5701a190803008001010856b0806808004452cec40801e0806ffd0015ac8046238a8800240804ad500375080cc4de1b800060868b330000b480f02b302c001e08048b9025cb0804a3e4aac00461980f0004e03132c000c080179b00447c804e13890001880802593063d708288ac702000be08001a300bbec80062b8258003c0805cf90002a080181855500030408f30002c09eac80072086a31300003480040800815038094801e0b14b00060084dced0002708234,
  0x7033c001602e4700024714978001a0c64351000004800416dacc002c030544015006c58c000a08018490d2180802a07fa1c004e080101f02bd10800602aa740090080022d08005ab00f5f50060088d58d00005480a8080051501077c80200808233003ab4803008030df0021a481c0080043f638cc480800b06d400040802fdd016974800803355400b23e935802187652d8027602ec9c015012d9b4003c08000ef02ecac8048087d1d3000044801608005a70034688056870b5400520804273000b88800609152400540800e7500122480488326a400240808747000654801e080078b0dde5080bc0801525005458803408088ed010590807208090af012744800eaf043000c0080ece9000230800a0800e1d002e2c80cc0800ad90054b4807208002e702b74080060805f4700264c80360441180042087b42d00002480620dd000047a080b3cb001a0c821c08026830009dc8004,
  0x837900000608003970dec9c80140801639000b2c80162bd82000060bf4cc001a080201b016f60814e0801d230444fc80500803cdf001eac800a080032b1a781080140801229174518800603130c0006080dc99005410801204d86c009c0f7f7c0012ac6630003008002c5110530805275107401560611a00080054d6000ee08077f3000ce483423141c000320697b400120c07a80102081be11000d0c80040e96dc01a426a65400e025b154002401f62400360808eff0013d0806008014e701253080064cb83c004608903a1000078805008007ed0b30d8803c08003fb96c080c00a01e384003016e8ac001a0a23f6d00000880882f8488000c92e17000020800f596660dc809408065930097d481320822225001020804209bb7402300222c40402080d7270003e880fa08b86c00320809575000320803c0581d80096,
  0x8015c506eec8801a18ab1c002e641b68001a257f7400220800f9554aad080120801ad70b5adc805a0807f5b000d3880f808002ef066ff8808e08084f101116c80260df660006c080796700041881b401f26006680802615029dd0800408036cd016bd880180800c110af03880021c2c64006c0814e490000ac8012518858002a0811fab0009d4800a8e7af000140805c4d0056f8804c080205104f11081280b01a000100801813015540808412de48004e080002b06a20c803608376610001b080084b20200070080031d14cc40803c394ed8000e258a54005417b1bc002e042d080002cdb98c00360800d130155788010a5976800c80805e49018a88803c93dcd0003a08017410012cc8086a80530008a0800f47002c7480fa08000830270d8816a0d5f8c03be022e480306bc15940014073ebc003c19d56c00120800d4f003c888034,
  0x80116901d13c80268172b8002e080095f00600c8024080fc29001b6c80e6080146b0040d882bc08013432953b080f21e9e24003c0804f090057ac8006080115f00530880540800b3f01e40080d8534a900034080c013000ac8802a080123707d97c800c070e24005408000ef08005c9012ccd0006091dabb00001880380b385800e408005bf0d8bb080ea2a550c0132080006508004cf098439000a080130d003894804208726ad0000c080a80441f0006c022c6800361f0254008a264978002a7e34ec00bc08000c5080017b2254cd0546060d40001c03c43800540802149001020800e08041ef00043c806a08000950d1c708050582a30001c850d58008408066310029d080120ad6940008080134f206d2c800a0800dfd0b0298801208023d500144c80241097ac003c081e7510006b48060080013d0ae6b4801408047a5000d0c803407ffec000c080076d027d8c800608005a70c56708008084d600004,
  0x801345000e3c800a08178a30001388020081997b000de88034081545d000f908012080187701200c80360800599018fc08038080b92f003e30814a080179f0029cc86364d9db0005257918c0014080011900d31c8012887f20000a044bec003008df3c001e080039700ad1080504b4930001e0804fff00374c800a055740001e0800067073b9c80180808ba300b724804e08014bd21d8d8800c080275f00072080120818f9b00029480cc435e94001e13c9380024080277f000960800e0804d5100fa4c82105257cc00fa18e67000ce51f23c000408052c9022c74806008000bf0c1a048048587ab40032122398002208e3bc00260808ac100026880a808175270014c88142080bff30054548084620acc02d8d8b2fc00ee019e60003ca04ad80012080065303840c802c482f2c001c080fe030002948032080170f043a30803c080004749ed28800401b0900006,
  0x82364002a060f8800be1712dc00300800985d04034805c080284900061c800608003e540b3e8806408040a90021c08116080125305040480100831a570006b480180251f4005028b1ac005a09084e1000010822c057bb804a60802e93010904802808022a304593c8006080214f015630808002abf0000429bbd8006c080139f1196d08020080368f002ab0800a0919d400421d1c4800020d5b24000a0816105000d2080180800a9767fe9080080986a61000020801e08019ed008aa4803417748c001a0748d80036080903700227c81180800a210475bc827e0805d0500895080300bf5900108876880002408008bd6702c8805a0934f400480802051008dbc801c08f97df00003c80de0800fd909d2008030080007f0d8ae080fe35f1440006091fd4f00002880820800425009894801e08002595213b8c0960800059091adc802a080020983ee4880f208027af00313c81da0800883051ec0805a,
  0x44058044408003d70230a080301c8e40002024c700001808005c90062508030c93410000c0807a11001378802e2f88fc001806482400ce080159b00f23080760811a250001ec800e08098f500054880588e96080116595ad400a2c9e2580186d7323c014446d4ec003a08000658dd500809c17614800ec05e5d0008a0801d23001de4803009baedd000014807c080049d09492c80120800959009660800c0361680042080004908005930387fd006e0800c11002a58804e0805a01007f6482d40801b5911e2b4806c080006508000b55457cd00020800049080009d0b84f9001c080022351711080b608000670327f482e2750da00058093e7000aa080f2db0037c4802e9d650000440802dc50008a880fa11cb74003c08064db014e44820008000430f15ec80a6080008308001c9113dc10020080101f06e180806c1022780066296b7c0016b99df0001429ae38006a021c3c005c,
  0x80044f08004a900ed210012080059908a014806a080651101045880740800373004640807208004d505dddc814208001c10091c883b608005bf04e124802a23c108001e16fab400a0080183b00e4cc804e08007ed02c1008002080953900edec804208650e3000128805208097b7007e5480020800259006f50801205fdd4004e080568f00a2508028454a400036092ea4002639122800220f588c00301424dc00320801433182300829e0801945005634806208000f1178900853a08078790028ac8028080042702031c80180ffbdc000806fdc4000c798fdc00280800d4f002b8c80083063bc005824e904003608000890349c880480811d830001f8802c0802ba9001780800c080076d2874b8805808044ad000678800e0804e9b001c6c801008000c19b7bf4800e12e1e0002a02a2fc00589f663c00785d3f0c00800805071007e2c800c0801ea1004d24804208002c52cee50806408002e701aad880f0,
  0xa4338021c596180004c028878001e91c7ac00740802fcf004d6c801e0800883037a78805e02a2f4006208007bb174bc880c403528003120803a0301b5ac80fe89f72000460815d130002dc801a0800301353e608190326280003002d120003c0819c1300019880080bd038004808001b101145880a219b5e40064080adc30002048044088728700004c8064080319f0020ac805a08023830cdd8880260817207000a648034080bac10005f4821e60a9e800300550180204080782b0018a080dc1de4b801800801c331e11e8835c150bb0006408338750000488030080011908001f304bbb900329ada9400040801ee3003b94804e1800003bdc000805a080546b00b394801208000a30800355039379001801fc68003c080026539228080140aea1cd00000880047542f00020080041b58f61080120800b03001c3c80240463dc00640903d5900005480b435d18c0014080c23f0030c48096,
  0xdfaf4008608013f3004168805a0c7b74004c056a24028408044a50015ac805a08009d9052f908046193a1c000e054d88004e40e76400760be5c000143b6a0800160806cb3000f3c8078080539500047480b6780e300048020600002e19d91c005008007559800e4804808037d50520cc83ca0ea8a000b491e8b8002a0262d4001a0282d00004a540080014080997d0005c08006080041927bf8c80be03004800120e1f6c0036086a2490000a8808091c828009a081708f00258c802606bf18002a2df944001009773401520800971004b1082320e40fc014c4296dc000c0a28fc007c78771c005c264f44000c080e3d10042ac800c4d323400881ac0ac002cb4eaac013c08056d5015b9480a48e5e74001c333fe4003c08060230006fc8098080006108002f908a83d00ae,
  0x42b470019605e77c00a2243d200006081e1210007a480180800a49012d14807eda55180018811b78005698e5140018981dc4007e08002690af9a0802a08004bd04660480ae0800f17339ef080820806f3d009e9484040800abd001d5c802a0801b9100b03080400325b0005a0800ac10046ec800e0838aa7000040800c0802da9029d28800a57dd04003808009ad0ac10c80a20270a000be080010f01eabc825e08000bf02a588801a08020ef020bcc8006096f28000c206810000a0804d5900ba0c802624d790002a080e29d0005ec809c0924ec00be3be8a8000c031290001ebf681400a4036cac019608000c508001eb02dd21008611bfcc03b208007c900d6b0801e085659700003c806c08022e500320480500faa84001e0801ae3079840803606f08c00240801105001a6c801608020c50196e0806e91616c003001aadc000a1800007080006d9c2df10006,
  0xd966c004883faf40016080843b00cdf880061141d4010a074ca80054080016f047690805a08002bd0209b4802a0803c17015b088054164140000408001bb0800425030c49005a080d70900066c801448dd9c00469ddc100066029b44001e08020770f09d8803608001b7055d64831e080566b002520853008000e508001df0238c1001e0800259a9606480040800737004d04804e080010d6fa26080a80800b6f002df0803e6e147c001c08be8400780800955007134803608003fb053d0080140531f800400806557003198802c998200002e080092b00249c801402fc3c009c08070ab0066f4807208026ef0eeee080540800ad907359880a0080b0cf0001c88030080df37005b6882de0804a7d00641c804c080889100f834802c68661400640800455003c0c801208002a501098080320803ae50010c4802a0809931001598800614c954002209b8f80030100a8800a80800241021f48803608006a100e4b482c6,
  0xef9d00152092d8c100002c80c608003130490c0806c080e0d5000508803c081acef000430806a08006530d56b4817a126ac8029a080280300b9f4807a02b700001e051f7c001c08027730289bc801408078d90030a4804208016090132a0801c063708002a2b4cac001809b2d40438080c5db0019d4802408303f5000084802cd41ca4001e0802c810a69d8802e080130d1245fc800e0800b5d003820800c15fec8004e0da54c00065f4020000a0d64940006834780000e0334cc0006080cc230002a88054081c3ed0001708148083e5b5000060804809fb10008c39a258003c080085303830080901938a000ba08007eb019aa482620800cfb00208880080db928004608000e917f09480d250cdd80032080863f0006ac805a076330021a0dbccc016a70cca80142022674002c167914001e027ad0000a693a8c0014,
  0x3b7b20007e390ecc018a5661f002c00bc770021c19c8e801ce177f8c0016087156d0000308006193224001403d8a4009c08110830030ec801c0802f5701623c80300800e7d00a9ec805a0870e9100007880200845239000188802ab080ac0036c6d538002e0801675004854809e0801fe7018c80801616bfe400560813580300083249d0001888082080b687005c64805c08001f301525c80ca02cdd800960798cc00300804bad038d9c804e08032c9000e70802a08024050335f4803e14a920000a082763d0001d48066080476f03c180803008001251b91e08020080015b0112a08010080033701cd40803e0802597009ea4803a6a4910007803b2e00090020640001208be75f000054803e08012c10012a080820891585000024809010000290a58f481760804c33015dd0802408008bf2299488018088004100003880a601a22c002a6fe4d800b64d11cc008e,
  0x80c8950002a8810609f622f00000c8080080399500060481d80800a21470d5480d40801c090215e4807216d030000a080036d00aa1c8048080003508004250553d5014a080010f039af8801202c4b4000601b4c8004a0803d430003ec807c1cb144001444b3cc004608030c70027188138080139f0294d88050080046908ab988006080007f050fb48090080133702575c8060084789d000154806c2495e400a008163810005f48326022708004c9c1e900050025f3000e802e380043e300b34007808036310590dc80060801639001a28800608006c5004ac480208a59ec00105adcec000e36b98000de080058f00740c80220800f6b013680800e0804483001d2c80340c6474005001cea4004e0801c55000a4080300808c8f00afa08012082153f0000f4802448403c006c083fcd90003bc8030080477d01b65c803a2ff71800484deba800080800985036428801808001bb10bde8800c,
  0x80145900978c80240800a1f00711c80062fb728003c1bfe4000201b4480004e0800137023f8c80a208030790021e080a80804b43002210801608015672bd82c806e0bdb180030080074b003db881180800503132a6880303c9018005409d8300012c6ad04000c08000431820ac8008ad0174004e368d3800065aebcc004c032b2c025a05b7b001740805a1300077880d644826c00a208045f5049278800208001250518d481fc2d0fb400900800ae700270c80ce5b4e6001f2a71454000a0800da3354c188002080036d006a7c80660e9a58000c1b61000040025980007e080074f269ba4800e0a8bac9000008802e04eb340012034c6800240800b9900222080600419a0008a10749c019280ae880122080259d00124c8024da11dc0004039714005a08016f70323a081aa081069f000924816a080138700cdb88030,
  0x96a989000028810e088889b00008c808a458ae8005208008530292d4801806027c0050076d24000a87d470004e5c52e4000c0801c13000c0c8054087a303000144801a08210f10005608210080156505288080e4080383301ba5880780804a570018388234080156b0010a08004053358001805e9f8000608048b90362dc803c2f27dc000608008f50031c8801e05e4dc003013d604007808009c72519f480240ef79c007801f49401bc0836e8f00027c80b01c2e5400d60801a2100f810810e0800a6f056ab4805c0860f5f000124804e1d5d60001608002b3080036d00a705007e08005a7148bd880140800b11003a70802808000b3080024101fa41003208008f9002a9480e8084616f0001bc80f2034a980010080009d08003fd02c8f9000c0806b0f0009f080bc0829ed5000488806c08059d10003e0806408010b105c928801a0802b3300266c86c00214340016080091d068478801a2d7c24000408002870061748018,
  0x622c800c60881d5100006c801a0800cc7003cb8804c3cbd6000180808acb000ab08074082c009000668804e0841a53000194806a080114524559880360800e3507629c800c080161912bb8c801e080006527b028801808083690002288030be10880006080201d00075c8054084598f00033c80260805f5d0016a8804008016d301201880540364e000de080280d0062348084064fa402d0080435701238480200819a1b0006ac8006047b300012080c6130059e481060d4d00004e0800083080011908eeb541fe080083345808880f608009710045e4802c0856fa5000044804202e120000619666c0046080164500b658805a08011c301fb6c80ae11ce3800500a5c087000008801e1db2c4001210eec8027cb37b00020e08003fd3de864801a02bbb000280de4e0005a29142c003208d06800181d7c58006a080386f00558c804408007512b326481300bcd9c00920306080228,
  0xdc1940007e0800dab0ee194800e01e538001208063170027ec80540817795001d6c80040800d7900156c80a4080867d011ffc806403822c01682150c4003e0800241318428807e08018c7229a84801808f8fc004208054d1016c888016080675b01e6e48062b694280072ae37cc007e08008cb002eb880c008002b300a6d8824c5a9ce00058080029504ee1080f60801051004734801812815400a208001013c825080020803a3103467c806a0800517005748801e08001850e718c80562aea50009603989c00180a7b6c0004080001769b37c80060ef3a000249694c800d238931c00c60807fc90032e880aa0803b230003ec809402583c0084080425500045c839ea2ae58008402b660008408057a9006da8807e08205ed0001ac828208082b50010b8800c08008f5647ec0800c0802afb017b2880cc0e2af0002e08002950a1064803c5e4d2400306a1cf40012,
  0x80077305c284800a130fc8011655d23c0208024234004808000ef080013302b89d002aa02b28005404cf20012c08059b30002b8800e0801ba7010e5c8006048520001608004a30c0fe48050080bd4f00754480340800be10ec46c802086c354004228cf5800460856cf300012c83b608008c301211082aa096945d000024801408558e500002c801c0804b2503fbc48002080b0b1002798805a5f2664003008033eb0028b48016127f08001a0bccec00bea1a078001a42d7bc0010080038b589e54800e082c3c90005d8808a0801025220e7c80340800a3d4a4054800e0f6c4000fa10c254000c05355c0002081485d000710800c07e628002e03d914006e08246550003208298080026566ef7082ee6b1dec027608024cd026028806e187744001801b7e4003608000d3860170800a0812adf00075c80780801c4b038604803e0800425003eb0804008003550457b08018,
  0x92e14002a080848b00f49880202e4f0800460e394c000e0805abb00ec50822c08036ad000678846e0d4004002008004ff5af8d4800c080098f00269c8012080023908fc0080520802d1f00590480085510cc005831e39c001a067988003605bd54001601b990031a01def4005e080d1d700066080183b16f0007e080240b01203c80180800e7d64c80c800804d83c000409b04c002c08007c90a1e348052080004f053430800208068bd00149c807e50263000f60805e1b00f4fc847406904c004606fed00036081885f000a2c8018082329f0005c4804e0802cb30138a880505afb680012081673f000b5c805aca7c200048080071f15257080162b7f1c0044103c54000c02f1940064080a5a90002ac800c080144d38e2cc801807af7c0002337750005a080166f08e0e4809608007ed0688d080040e3c58000e1b9c140018,
  0x8f690700002480c208007db1203b080060807759000ae4801853e3cc00040c2bec00960805c7d000480801a08064ab001474800408028db000684803241f8a0002426a0f8005a080276b000dcc800c080a247006be4805e0803ec90016b0801808024af02d420800205fb7c004e08005273869c080848767480094080042543563080b6080026900cb5c801e08001c100bd388090080015d0a3eb8806408000890800175095581006208000c532ad64802e08037f30015608020051c200036080062b0b05e4804e0812739000128806c0a30c0033c02d698023a04123c011e080220f130c388044160cf0000c0812f170000f88058c493c8001259903400080802c3900a9b4800c08079b7015dc48028036dbc00120661080018293fb8005008b658004c0e5f200054055698014a087d95f00009c8102080018501446080b6080e1bf007b0480be0800d0100b988807a08149f30004f4804c,
  0x80472f00110880041cd9d0005a08128a5000174801808003fd06b6c48014080314b009e6c80c408008510c3a5c8126b97db0003e0801a17004b8c8022288d500026175a74002408513df00005c8006025c900022080015b0a533c801808019311ab08c802a080135d03070880540800281008dc0803c0a3ed801920407f402a019ebac009e36deb8006c08003d700b050803c084718004808003730757d8819c529a10005a08949ed000024803e0800cfb54aa20805e196704001411746c00cc091301500003480840c5a495000004816e08007c90b6a80802867f6b00032080dde700033480360800481008c208028083ee37000090800e01d39c008808001b1078d8c801ea759f8009e0800dff002cb480460800b6f01a8e0808c08001bb01370880c607312c011210000534b84788060080002b1321f8803019f0f8008608005b316e7f4820808028610551648372080166f02119881c2,
  0x5959800142b8850001019b390000e080033501b67c810e0f2d6800520804c73002bec804a541ca0002208025f7001d7c8186080015100dd1080a8080046300ce40801418f998002a585b0c001e4e0718005a10c24401b419a454035424e0dc01620807c49002a0080069a1334005403af140024058b240002064d0000a801eeb0004e0800827009f34808e07618800800800095955fe880ba0801a2d13efbc804e387328001226fda4002808775130001a480487a181c000c1c851c013e08774a3000030805c080032900ee888022080026506e04c80020809fdf001310802a100009514245c805a75e8b80084077840002277a1ec001a6b3188009c082044900019080180701e000302dce00024027fe8000babbdd7c02b204f418002e0805399002364805408009eb1587e48056,
  0x2ecc54005e080183b0013f880200800907003ef88082080006dc9336c803627dae800360a1184001e081342d00045080aa12a06c00840987489000014802802b50c000c260e8c00480800f5300471c8006080312106dbf0801808007bb43020080c2080bb910002b48048200e7c00167d52c0002618fb1400ac080528100044480201540f400421d58f800f40315f001ee08009f7067a9c80ca0bd600022a11332c04142648e400ca08136db0000f08020c791f0006408005cb50ddc8802008152ff0000b880220342fc000648df680036a872fc0018080975b0001d480140800ad9c40a5c80160803df3004908800e17a9340028254124002008a062b00008c810c04be94000c08008dd00e40c805408001c9b62974805a138090002608015970037f4806453391c002a0800acf004ae880aa040edc00ea04ad200004,
  0xdb778006a08012bf0151bc802a08037a90019e0801eb93b44001a08021a1000e50802a080ab8900260c80480c5efc00342a0894003608000b56ae4f8805041dbc8000608377e70001c48040cfffb4005a7a6b08012e2f6ad402b008013c30165cc800e08029ed05254085a60257a4007e3c9aa8001c0810187003240801aa0f804005a08005ab0a6238800402ba10000603f48c00427710c0002c08c34f9000038800a081f23500084c80720804b7703fc90800208fe74100001c804608000fb16a6a0801808c3b930000308048039c6000140d80b80084045f70000a9744cc0024080006108001cf02ebcd00ba036360007e973c2c00e00419d4005e0555a80020092ab8000a01ac34008c080022d00bedc80547f19a400580802fdb01220481a0080acab0001dc85462a8f38007c0802ac50217e080023bf93c003c,
  0x457e9c00120d6500002a9ac13400182135640054080023300aaf48006080283f000918800c0802615001d1080d41b45f800160806f8f01452c805608008f507e1d080d612699c0060080134301cfd481bc08001e700969c80300311c4001408005cb005c2c8010cfbc34003e08002b34c407880de02079400060800053197de080b808027ef009750805c590bd800d008091f9006dc88078b0b2780410027988001c0801b7f025e90800207c73c006010df84004808009559b639c805408014e70d3754809a08048ef01ea208056101d1c00040857b6f0001ec802c08051a10005a4801e0aa5d8005a0a2994006033dbbc000a190110005408000c727acc88002083a19500013c801e10bab80022191d54005a08bd70006e08025e100a8c480186eda7c00a0080892d0068348012080005932cd008018081e0290005d0800e08006c517e06480f6,
  0x80017508001a500ea3d00540620f400aa669640005a0800737069db480949257ac00020823a310002608082080030101a2ec806208019a912144880127edacc0022082a5230002108002049b5c009a0800647003fd8802c08093b3003920802e08037d504b234807e3f66180014d9fbe0000a0a7399b00000c804a02ff68003c04c480001608027550228e480ea080187d087180801402cb4800124046fc003c088dba100007480480805d05003c1c804c0801f1b00bbbc80c2080061f00e7b0809c080033b007828817a024844016ec50578002e0800fad06c714801e08000e51dac90802c3df558001c080015b2d20a0802608005ad0053fc802aabfec0017a089831b0001048252414a1802400802d65001a688016870984007808195e90018b480260800ad9015040801c08182c9000af88002038dc4001633f8b800a80807cd50032288036160c2c0014023d1c0028,
  0x9432c005a08668e900007882be1ebf9400420e2c68004a2be674008a082b1e3000190801e080015d0407cc80fa08000671093208026a4552c008e0800b930165a88036080b9d1000eac8024080044919c92c80320e70e000180800ab5051dd080302d85d0006c04c10800280802135000d9880306082f80036085008f0000fc80201c1eb40132525aa807b661a4dc009a261fa80050080a9c10076d8811e0802ba300483c800e05c4a000160800d2b174774800e0802ba900275880102b0728000c1ddf60004e08004c701c41c80506f07ac000c080a5d900190c800a12fac8001e2540ac001408272c000608001b1715768804c5b5b100042029c34001406da9c001c7031dc006008006f70b8ecc80080801b7318484c803a25b6d800083f99f8001605dd2c001401d3e402e68fd768034e,
  0x8fcf83000010800a12e28c00080897e0b0000dc807c08045bb00f78c808a568bc0001e0800c0700294c8062082cea5000140805a0800bdd00dd54804e3c9e5000e808097150001e0825a0802f7d008614800c0822cc1000304805e4210980038081a7af000ad8805e08e2de300006c80020810380070080021d0248e8817a26e9a4004408b02a30000748028031d040006080074500d23080b443108800720800fa30026f4807a045b5000c011d1300244080035f17c8f8800602313c0038093d1c009a080098f031c98812e08000430800359165fbd01f82cd1f4006c080738d000214800c08dc2c003a080010d00dfc8803c0800e21007d10800c579fd800080ff5a8002e065dcc0036080032b03762080440800397005258800a080006d08648480a80803ea105e4c48014081d64002a080101f148d6881f613d2440218021a3c01aa080399500af18801c3d28700012,
  0x8019b104b84c804808002a522e78c80020800397940f40802a080a4cb00047c801e091e681000010802e08000df036f9c802a132c00000805b31000043dd23800360801c8b009f0c804a67e208002e0f4d04004a0801a7d04419880280e0a1800388adf480006080135d00279480240800cb33b063c803a0800035080015d1e0f310050080f4af000490809c6944a80094080058f0f98108134022a3803ea08000e9225004811a080011508002dd053b01029210560c001a01d848005e029e740048080422f0033b480060800dff196ef08008028f4000060808639000f1c80100801cb51d298c801808066070110648186083100900088880180831e53000318803c0802807000930807408004453bf788804608021b50011f4801a56d9e800160803b59002dcc8032464078005a8099b4025018c654001805c7e400480fb34c023008004cf1950148154080025f117c54807a082b64b000d18803c,
  0x802f41000a988078080070921880880023c580400420800209213a90806614692c001017ba1c000e091f480012080032b18400c80404265dc00ce080014b025328803a06e5bc0024080018508001d30f97bd000e1b21b0005244e92c00a805c0c400e008014b101b3c4807ea832e000240413c808aa08024f700a0a480060800f7f26d3a8803858406800220801a170139748024080040708004630060e5000603f5700020083841f0001f0800ad76394000830affc001cce9094009608072170020e8807405c2000004087ec3d0000a8800e46a624002e8d4f80006003f3c0001e0912b40024086a4390000b48020080139307d9a4800c1aa33400285a54e4004a01af0000240abb629000008800438b590000e91a41400481b909400969b9d88017821fc78079e080183b0eb8848050062e6c001c,
  0x81070b0008c48068bcd62c0006080044900585880be081ffc10003e48020081f8590002bc801e0800871003160800c080038b011e5880c606a4b4000a1e6798001e01da2400500807b370034e48040080074f00243c806c080032b051f8480380530cc00d21e5ae000ac080139302500881a40813427000f00810872f7b0007e0e1bf40486be29a800381a2bb800060462440040082dc1900036c806e2bdb10001819d56000a208001af1361cc801803e11c000a0804133007998800808008c31ad878802a0802bf3025e4480120a72f0000a0805d670006e480806ad4d4000a0804a03004c68803e43a284002808136c90020f48066048750006217293c017408008bd01196c80d8080649f000b54812c0718040298080ed07001b8481f808025f9000cfc81140801a050008dc80420372300096021e1c004e0837cab0000a8801408e066b000020807c,
  0xf83dc00f808032cf01a054823e08fbc802a2080ebb10003f48042180000708000714fca510028081f5230009c080781c8150004e0809ab7006024801210000a31fec30801e0800e1d26c334801208001af08002f5017f11000e080f6cb0000f4803a08000df0bc16080981e98b0004608165b500314481280398a400660804903001bf880188282a80060090df5d00002880ae08027550f14e4809059f5fc00f4913824004e180002912f8b882d208012af0032a48058080221b005d0c8096080091d01cea8800c08004eb0a68c0812e0802a4f05573c8040080230b03c7a481ec3f93b40054350c4c0038068e84001c0805fcf0104f480205cd4c4006c08000bf045d04804808007c346fc94800a08002ef127500803001d3a000327edf3c007e02c140000a21b37c00063bc220007a080b65f0002b4809cba6de401867e0b78036a92a99c00081659a4009a04a25000ae,
  0x870d6500004c80281421dc001417a34c004e080002f08000657362090070cbd85800d84b6888014c0800cfb0046108094cb9d78000808004cdb75ed880400ba858015c115f8002f00916983000020803c08006d902d748821a3c837c008049b1f40022636090000606dd4c002a080001d11be308044083556f0003b8800608024bb000b84800a17d19800fe023c2c0024ce4f04003a08107690003f080206607f0004e08007cd0127c4803a080063d0148208284858bc8004608118270000fc82040803e6500056480440367fc001006609c0054080031d08004ff005365007e0e1678010215933c0122195970007e26ed44001e0800f590017f8805210386c009e0825f80042037954003a08023e3005ca080260db394002a08000650235c0801608014e3005afc80360801d9f005418800602e9ec00380451640034,
  0x80015d014b2c8048210fcc0030360984002cbe5d3c007608007b50028f88026385aa40028080013300d3a4800e1c38e0005a080107319ccfc807818ae7c02585cd6d40154080b1f5006f0c804403f284003c27cea40076da626800500800f2500165880dc02a8a001ec08011050021d881140800a3100222081fa421c3400fa08006530b9d78802c01f4600010080306700c600801a5bda74000a40db98000e08223f900012480a60f69f0000808001e7024c4080721427440058559d940020190864001e08088930143f080c40807e790151c882dc03b01002300806fa3009dd0805ea3ddfc001a0802b55091be080040800b150202c880620805bd5000fc481aa080259300178080406f2d0000060800eb905b5e4802c07a93c002460685400541fed9c002e080122b0079b0802c0836667000058805a29f074000c,
  0x804289002f888038080263b0020688052080004f032fdc803208003552be440800408003ad1c32188042080d53700012c80f81426dc01c80800f53068104807c0804d950003b482b2080119b1850b881be02f53400120802ff90036588064031d1000384c280000ba080d3930003ec80228b1fb80002182504004075d704001208024cd0fd9e08024080001d07bdf8804803ed7800b408049370005a08026080007f06334c8022084468700051080a2080079d17becc80a40c835400a2c48b0004d210de44001a0800293006b08800a080125f001374800c0802c8704df04805671dc50004c08003050051a8808c0802c93012e20833c052f28002e08008e101bd74803608316a3000060801a080006b16976c800402a9b4004e05e9980002538484001c0806857006dec805a082d27500007880980818f9b000248806a0800577058e0c80020801591001810805e0d18ec00080bccbc001c,
  0x8009a9001da8806008022210017088018291cc8007008001cd08002dd016b49024208022310069ec80c4080020b01c2cc80362e71f00018cff3c0000808002ef02ae90802a47a1640028080045d374a6c803c0800b1500ab24802405eaf40050089f25700002c802e080bd710003f081020800ab5002e748008067534000c077974007e086b4800100800233be98d88108823608015808003b301c2e8802408009a301570082be914344037e10bd88003c0800dcd00c4d080608f4850004e080019902159c802e083c3f50000a88030080004308001c909352900d2c76be4008a08000f18a0fc0801408024a1039e188016082a0250002348042081a6810000a880900a6db8000c080146f32c370803c08028df006558800e14d1cc003c08465c700007c800408079c90027b4800617f4f00024081a4e30001f880060b9f64003210000c117d1a881d4080010f28c5b0800615a9e40010080051b07c6148066,
  0x22058400ce87e638000430000037f48c0801808008dd0704d0801a0740bc005408a94950000ac80642f276400e4080013308004fd00e575003208019db0058c0805a080015108003cb00d73d0022095e08002c0800517114730807208009f706454c802a2b5c08003c0801acf052640813614f03401be598aa802520c0f040118080114500c96c81ca080ab1900025080661399fc0018080179f0237ec803608000c72d5cd8802808004e100376880620259f40004186d440090080009d01e51c804a90f9c8000a19562400080801319090524800a08006c5010680801208000e517912480543c6bc40014124c1c004c09a29c005408021d7000d14800821ff34001608022f70041708060080071f04cf5080360801b3b01341c8624080b49d00108c803008009550091448038044b3c007208047b1005cd880120803491005ce48018081399700118480780834f8d00022480061621780030,
  0x8027b9010d4c800c08009c700540c8012080368f0087f08018d79d000060b38bc000200803c89002e008010080005902a660803e03d87400524992c001100cf0a000180ca55000162dede40050cefcd4010e10452802620801105012c3c845e075848003608026cb001a9c802e0805617000540809008007bb14e620805c08768e9000088807c081c919001c508048230fa000481acc70001e08001c90db12c8002080af5d00347080301f5250003408006230037f880360663e40038080206304808c806408004190180b48030179934001a1493b0001e4463140004080016108005c900c9e500b60b91a0001209565c004c02a09c008402ced4003208000a3080010d825899003a080036dd639d482b808078bf00258c84560800409012be8801208016192883e4806e082d139000298802ac1946c00120b5f300006054b540064080021d00f51c803c,
  0x831d1b0000cc8024080107900e88c8132126c300114086237b00025880da0803f0b002824801808041770010e48058a766c403aa084006d000380823e5528f4004208690ef000180802072cf40004608000f1080011500f475000c0811a3d00185480800800a21064a8c805aa351d8003c08002cf06ea508040084bad90001b080442ebad800122f33fc006c047b4c002a8a4d7800540806c73006530804621549c003205378000e408121b10029c8802ed23b7c00025331f800a8081c4950018e8809a0b595c000808013931b470c802267d580005408017c9007608801803b028004408000590b77a0812411d10802a8081c40f00021882e0080076d00280881760802ccf0012a480060800d2d018ef0802e08021f104de44805408109670001d4800c1082f40048080065546d9dc80240fa6bc001412d88c006608023d5043e68806c021b30003408003b3007f08801e,
  0x802b99018ef8862a0ace6402a0080010117f404803c080028d006f1c80120811933000a88801c19c080003c0802e330105188012080244302451c802a0800071026f7080268b1354006a0e0c70000808116dd000260802e0800b29003b1c80180800265064a4c80740806a87005bb480a67555e000060800e7500d23c800c080811d00090c800608002ef01a1f080482495a0000c080089f00c5e8801e0803445005a848012260958003c08002b30800347028d7100180800679097bc0801e080e545003144807e0800d79018c188018080006b513018801408012df00d2b0800a2bec5400420800a3d03bbc8819a0800139011a1c836022f46c003a08006f12acb70806e244f9400d807901c012c0d6e7c00340811d53000654804e1f9458001a08001b10ca064812c0800755063604804208002e74642b8807008011ab05cd18800c02a9c0003c14d46800089c99580064045c30001e080100f03cd8c803c,
  0x8093550002f48026080c6eb0060208046242bbc001208011630062708002080767300a394802808006bb003d5c80c80805705000b8c80840813c1b00011c81de0801367018e2880e6080091d006404800a057678000c15639000540800685219b28802a0dc974002a08027b305394080320805e690030c4801c08020ff001194800c0800241008ab4801e08066610219908354a70a78002c09e5f0001808000df03c62080a844cf500190080010f015450805c0801843014a6880300800043080008b5b5bf9009401a430001a08049370068cc83de080036d657080813c080bfe10007088008080c1090002688042080156b0014cc8010080020900bd24802a08000fb080020b049501000c01eeb800240804be50010e08018080017b01a01080260802c59089e84801c0800b935a459c802a080062f00664880b6083a23d00014c80880800aa90015cc806ecc1b4000284d355000b6029d2c00dc0261b40044505dd4004008025f701410c806e,
  0x8001e71e95ec801e08165ef000dc080be081276300012c80840c9e7c009e37be0000040801e0708c718807801d928006c08045130009f0847402a0d8017a31068c016816f4f40030088ca400140e515c001e086e12b000040802401fc88006a08078d300c9cc80626057a0002a08044bf000604805208097c3002478804808012790aa178808c36a040004202b99400d608005c91bbdf0801e081b3d900027c800e08004bd007df880a2099070f000014800a01f860004408000430ae2c880de080051500c274816c0805b0f0003cc801a17cc300012080116f0176bc805a085a95300012880f008237290009588204bd1d3004200801c4f0018b08058bb3ce000380ebc70005a08071cb0190048060039274000408049e5000c248012080f11b0002708048080b893004d4080240803d91061008801e2c14ec000c08006b90be89c803c496b9c007e172d100042,
  0x69a5400540864c630000f480d22a1f90007e08099ad0001c48078042ab40360194b2403340962dc010e0804bf7000ea0811433874800368f7624000808001c1032b7c80040807f130027cc80080801de115d9f480780286dc003a080587b0034808044080110b090ce8802e0828c130001ec800801c664007e09c730001e080121d006c4480104fafdc003c0806ee30028a4801e134b80007e080206300666c803607b7980096080db3b001c8c80500805cc3015764800a08001b10a4b08800e07d96c075a08298c30007f8801e9b6784000208077cf0012f8803c081415500125080060cc7e40048170f84000455abbc0026023fc0001c047928004ad011d4005a0805567000ac080ea47a97c00900773fc00068b6e40001608008c300353480020844569000130803c0806e15001348802808196ab0005e8800c0806f7900cbd0801a,
  0x53e70021608019cf06cb0c80220e97c0000208058df030bcc81f208008a565b1a882ec08027af00258081400808041005000801608105f5000cb4809c080040929d1bc802c3e3b94000a08018b30043b080303146100026a26e14004c5a834c0006080bbed0001e0804804455000a8080003d080006b2d87010050520120004e081233700010c800a0800a970b50b0801e07754400180822f370001bc8020d4d134002408007cd1f66ac819c0ade8c06f6cc7de800b4080009d0695d08092ab2aac00042029a4000e08003ad00a058800c08011a1016c108076a4738400025a9a60000c081dc9b000218806a320214002c08006d300548c8066080702700f0708022080201b000c3c802c02534c001c08001a308073c80300800c9d054dd4800e081476500098080160200c4005412f984002c100d54001005a234001a118700001c251c880056,
  0xc53f0001c0800397115668808408002ef020fd08062080038b07ffb4843c08003df015ce4803e10a7b8000a063a8c000808004ff00437c804208025f901d3908018082a33100008080343ab1980012085fe63000084805008002ef05156c803c0800d01003ddc8066020870004c05011800360804fa9003c0c801e7b2b5000ea080134900905480a2183738003e08001b100a114810c0801f99002274803ccb9f1c005c35a284007e0800e09015cf880ba0808fb9004b4c80b20804e910052e080480805fc500309080ea0800ad9056b5c809208007ed0245f880b853197801560800b510042cc849a080010d0be55880d60800905001d04802a03bfb8001808045bb001e188020080432700516880163025a4000808082f9001054802a118e98003408124b5001260816e080002508000fb0724d5000815e6ec006608002955debe88030086b42b0001e88028037998005a08006790089ac804a61b7d000c0,
  0x8001750476c8802403e5d00070b3c85003323e55bc00e404ef2c01c602df4800240801669008730800e01d1d4000a8824e0001403f338000a4ac97c00025d78a000040801f010019388018a30f6800120801279043b848054082f6d7000504819e08002876f426081b808000430fecf0818a080c9790002ac802008052db00bd448004351354002a08057d101a40080800801f4902bd00800a024ec400ec08033a3070d44805808003fd4a4b1c801208005d517f340811608007b500e74481620805c89001c10813c0a6908007e080059502b1648056080028100bef0800408012b512e838801aabdb6400b41736bc0028080121d0332ac803e01a9c000a6215a5402280802a970604148246090a68007a080177700119c80223459600014271978006601b904001e0800821005870801836e8000060100003d7167408070019f200008,
  0x96119d000024804e08032a700dff88024080002b0a43a08014080157d0434a8803408000b58d9690800202cb54001c08014210f6504801e48da28000808432ef000428800603effc0060066bfc00a00e7aa4002c020a8c006a080003d1a33d0c03008005cb00939080d40856b0f00011880c0035fa8012c27bab0001208003a90aa9ec87ba747468000208014751e35fc802266d950002c08029230013188034080024130b3d08096cf777c00200c2c24003408002b300c74480060801d21001b3080980804261009d00802e0802e070168cc803608017cb0023888006292f2c000609cde0002c03a7d800220802b4f00066c8074397b3400700803ae50004ec800e08000a7080049d0690e1000610f784003c7ff864002adb66380076080012518b9c480f20a198a10000088364080048b2a32d080200800713002390801203dc34000a08012bf009d08803c0801d95001a4080a4,
  0x8086e9001c2c80860404f80090066a18001008044a1001b4880140d4830000a080079f04b33c801e08086f5007c80803202f57c001e0800c9d003220800c081b515000938801c5d5550002a0800b7b02a15c804a0802e1f036cf880309b7ef8041a081e1490015dc820a3c4f00014808889a300003080ec088d78003438a6300018a52a0000180378f0006648ad6400a407ffac0042a7b5e80028125a48005408851d70000c08030a5c2a00002080179f1644ec805e02f6a0000e0803d0301d89c80120a0fa0001c08062e9000318800e080626500a15c8016073860015c095b13b000018835008005150a2878824608193970000a480a2081199900056880420f83a4003411535c002a8ee618007408002dd762eb080a212c0c4008e08010af049b9081da12a5b40074081aa4d0001348010080694f0016bc800838198c0010,
  0x57dbd4001e080568d0153b88022080051705a15c8030080234500981c8012080cc59000270804808021c707f8008080080016100d30081bc631b3801780777a8000c0800047149880803609399c002c161a94000c03050c004e06ed58000a3d0f8c0002081b4af000730805808033b9001ec0825a08008c30be94c82824f7ea8007e2cecc4012408383d100021c80780801ec5003ad4807a171fe00174093c080010080004308002bd03af9900366dd2bc000678ae60000c057618007a08001512fd23c80064fed18000422a940002c261838003c0804783000d1080c40802527028c388018080005908007b504528900540361b0006208000df03cadc802805517c00182fd77400500d664c008a080022d0078888076078924000c08006d30fe7e485a0083815f0002dc812e0800d03031198820808002a108d078804e08000494f230c806c080195101908c8018,
  0x80049303d48c80ae01c3700042052b5c002a0800d130c6cf8802a07d264006c61eb3c0024cae85c00546bd95c008808072d901824c81380d3eb400320815805000118801c080003d044940800e081491700028480120807a4b0019008078c09310004e27047c00600800be100173c8006372f58001255a534006052eefc003a02ae7000024cc3ac0004084856b00006c800608cc05900001880cc0802635009960800c08039dd02cad88014afb5e0005a0801d71017b24803a750a9803e40668d00030080008908000b33f7ad1006e01b2b400061e4b880004080033d01c4a08024080402100088880660818e330000b480083ebb2c0054080116f02c83c802a080d03300110080069edd4c00362525a8018c08ad46d00005084ea77f91c000608001193d3c5080320800a8107454c801e0801181005e30801c083e40100004880205b88d80072,
  0x5d292c000c6e7f14004c0893dc003c2f286c003008008e90df0a4802a08015910034f8801e08000fb308bbc802a0276a800b60800c9d00aabc80220316f800140801091004e10804c1ab5d8006009ea48002c08002572f0b60803008006a30fa9c086060805cbf00034483d80808fc90001b4802e0449b8003008003d1ceb488801231653c003208004d5004240801c79ca88003c4fd250000e0805e0d00426480a647a8b8001496d18000488ad090004608709fd00003c800e05c0c800586d3908002a234f0c000603b3580026acff0c008201a868005402844000f80800b0300b1d0801c0fce58000c080005908000b50ce401002a08005510285548056cfe300009abcd5c4006608009253e8b00805608000c110499c82802e7b740348060e6400120809b6f001320800608012531c0e9c80380482ec003c,
  0x5061a8007a080157d003ca4804e080250701aab880220b5a4c00863fda9800e808006b963c1f8811608016070ca2dc81ba08307d5000078802a080157f0049bc803c0807027000b64801e080009508002f901a731024206ad7402e608000c72d56a080b00722800004081cdc50001f8804206ab24002a08000470367e080120800199008cc480480cb6c4000208001f300bc38800a620b44000c080871f000b34800808005ab0088b4801608031ff011b80803015c7e00044080092f017f488016082f0770009cc809e7e06d0006606fe0c00160800cb3065d78801850aa680020323278001c081c8bb001b9080680809f3b003140804e7574d40058088f7650000248110080201d0009ec835a06caa004b008c0c00006089c99d0000bc804608b71c3000018804431fb200064c25608006c080003b4dc880805c12f8d8004c08005d5149c708006081e335000c9c8006091fc80002,
  0x802d4d03a8cc80f22afb3800463450b40026080064101d42082168bc6f400360d6c58002832bb48000c43f26000080d0e5000100800dab00117080240809ce900589880480800c8301162880485d5508000601e6cc003c0800fa12888f480267850f8000a20067c009008003470a87d480308bc8240032034e40001c15c5b800060838c4b00015c8018080f2bf0002ac8024080dded00057c804e08000f106f7088066029c1c00300800a810033b480a202e8a800b47600b000ce076bc4005a080496d001f40840808012b9012d70800a080064100500480060882c9d000030804a3f51dc00600801369227c24804c080dff100273c802c6b743c001e08051250004d0800a080f47f0049ec804208038ff004368803671d9240056080275f004460802e0812d2d00030c80300312e4002a08000fb2d2850806218313c002808005650a12bc811a,
  0x289b080090d1ba08004c25c7a000120800c2f00516c80262ba110000c31d4380024080046300d150804c0815fa30000d8802408000b508001eb08b65100181dfb80005a080048b0c7e5480360802b8d000de08018032490000c30f8e8001e0800b1b04595480360372900014538be800728521fc00940e6334000c080020901dfdc80620862f7d0000a080d03380400066080003b08000a31b833500de0833e51000228803e0800e17013b74847e3f3b4001020801cc900cb7c80a8080062f8b5f9c8044024a4c004c0800133060bac802c0826239000df4806aab2fa00008080001f080062b098ab1002a10bb6c00045d54fc0002080703300983080120854b3b00002c804208003590089d8800408002c508002e700cc01002a089e3530000b4800ea84ff000c4080be5b000d98821e0fc44c05160cb320000432e548005c080136d007760801628fc8c004e080364f000438801e,
  0xb50c6c003c080022300b4ac801c25bfe40056aea1b000061bfdf4009c08008210090ec802208000ad08002e3019f990006080061f004f748044080062b008f6c800a0800eed01a10080e00cc5c001aa05ad04000c0ee1ec017a08004810800737004d2100f00800a85015500801603d11c00124cbbd00006082bc3d000414804e02a528006611fde4024877be1c01c2080161b0cefd8809008000ad1035f88034084f9d300006080540807e3500094880d408010fd004c90800a08007c902358c801e08000b3c8370080540842580054080013d2aed308002080c25300094c80220805a0102c208802405cb20002a6947dc00301877340032080ab01000e38800a0808da7007a94803c080002f08000f109494500622ad238003c081b99b0019c0801001c6e0001a08064f10094ac807c9766ec0116086526900003884863d4bcc005e0800f4d007500804e0809ef900621c8044080122300ef248162,
  0x8000fb080061101d491003c01bf4800a808004697cef18802ac941c402d6080b32d00430885ac03b2b00014af0bc8002a0800167173d7c8130080174100ca74800e08761f500003880280800aab1e1548803c0800d850603f0804e4720d4000808007c902279c8006080303b083558800a080f563000f84804208000a7080010f3f7aa10008080ce7b001910800a346344003e080026b216c408066085cb6700005c80105d549c0032080409101b550803608673400120452e000a0080013d1c8720800e7a2154014a0800a210b41d0805a08031c700091c80240800f17018fc480fc0800dfd001b04807e35018000ca080003b03c6cc81f40800833057c4c81ea03813000c6032f3400c05d546c0018ad7f24001e1c4bc80086080039703cd3c803c0864440004166b3c00d20804e790004988048080059f034a8882401876f8000c4b31e0005006f4c000d239b9240048,
  0x80f4550021c4801c0806401007404808608005cf0079788006c77e64004e0b3530005a0804d83001c0481ba08045e303d60880b40800e751581008014080170f00a4d8800a0801529002634800208003fd0119c0804208012b3000cec80424f3e880094080013d08001c10e4211003e0f99a4001203c4d0001e065ce40010081359b0000fc802a0800b2d101940800eaf246c00420804c7901aae08078080008308002b3028371021408009f7021858809c060330003608004a9008bd4820608001b10800295052b99021a08002f501d7b482c05cc5940012bde20000400802027064f808006082242d00012c80440800ce508633c803407641c00120704a00032278e94007eaa630000428d7214002a64d738004608079d90138cc806c412e540020a497d4008408e6d4100005c805408003050079ac80220da3d0001e080d5f50047948062080396b00fd70800a52fa1c000e0812f2b0018a08028,
  0x8061b50127f880688ae2b800240810a330005b0802a01cbec0030084e7670002d4800401a364005a080188f033b40804408001b7018218805e08001cd08006830142d500ae0800059cafaa0809c08002dd00604880b41ada8000500806bbd00ade0821a080daf500033c80023380f800040803bf50143a0807a84880c002a0a13ecb00000881d4060c7000169b91e400120800b47001fe0802c1a5558000608097370009ec801e0800955086740801c0802089011958807408056ff007ca080245b79f8001608000c529982c807e8187900174080db67004a8880cc0802fdb0235b0804a09fe6c009c0805e9f000d6482020948600090080022d00e94080200ff88000be08042b501bd5c801848eb5c00380800a67001bac80ae0823fd1000128802e030b1c00540800905001c2c802c0be61c0024a015ac01ae082cb7f00010880b60db07402ce08077ef00180080906edf600032,
  0x1ac88010a0871cc01f81d6ddc009002ebdc000c080015b01c7b484ec02114c00040802861000aa48012080065b0416e8801408005ab0049408024083861b0004e880a025c60800240311100018180001321e040807a080009705f4ec801e3f6f1000340248b8003c762b100026080023901c8a4800a5cb6b0006c329508000e08002a508003e501060d001208095890032c880040bfb5000d81eac8000300fcae0000c080014b013038801204b68400060a0518004201dfc4000c0804c73001c8c8060034f2c000e0801147467920801c08019cf1696f880c608001df012ce480540b5f74010219dbb0009008003475a73b081bc0233880246525bac011a10000b34c99c880501683b8000c1af96000900805ba3001dc0803c080012501b728800608088d300020c8024083914008408030d1013c3c80f6080021d0f620080dc,
  0x83bca100005081a2087fd7700002480143ecc9c009a0801b6b013b3080021407ac003008112eb001ffc80641e89340020a6357c00ae08000b3080065301a559002a02a6d40004080087134418480060803565032280805408000ef047598801408007792057f08022032f7c003e0802c170010908058528fc000ec083818001e01ab2400580811525000f0c80120800cf70b57e8824c0805e45021cc080de08005d137fbcc848007ca34006c0807f8700416480020803c97000f888006081cac005443e26c00603846dc00361e57c800e4347380000c084b3800241bcf20000c3ebf48008ea7af24000c080041b004a6480260800f1731914880340801faf0331e0801e0800a933341ac80140343cc0006080016f204b30803685112c007c0800f6720d6fc800601e0c001580803aa9000bb0819c06ec5800020843a1d0002fc800a08000fb0114c0800c,
  0x25a6c001808291590000c480120a6432f00001080280575a00002080156506de04802208000e90181f880245a35d0000e0a564c006a0805a7f008460801e33f5dc001808003f101b48c804a080d2fb000ee0803c08127f700170880460835ee5000114801a0286a80010047628007e46413c00080911d40028c6adc40002542d8800d217c44c0090083d0070000f480281cf20c044608071fb000f6882941d086001060c114c00c2088cf000302745100094080022314d4f8803c3039f0001210fd94016208023510017b88066080107300a074800608085b70004b0800caac0b800146a0690000619d204000a507870000e08006f700e3ec80300838e9d00067c801e08000df0827088076b4fda4000208000b505354880ea028d2c00100689ac003e06b01801240802c810503d0824e08398110004fc8312,
  0x1e5b6000060801bef0a85448022080688700bfd0801a0802149003cc48040a735d40002267d18006404fa70003808071f50087a08046080009d08000df01ea8d000c024b4c00a85bfb6c005a0d28e80062d4fee40006095be8003a097618f00000c809258931000a00800a6f00273082340811f0b0001f8806e081912d0000d483c00800d81715e3481f00800529b1e304800e08013eb00e750801008001d3058ad0803c08001610c1c388006080092509af8c8074082785900008c80344cdc9400123234a8003601a39400c208ca2a3000098808e07065c000e0800cb9027250809c08007eb00bf68801e080394103055c801c0803fcd001614803208000ef08001153a4f0100060d31fc0028080016f0473948006088068005a038c34002c09fdf4001c08199130015fc809c0a896bd00000c803608004c748de9080de0acf4c700000c8392126b300226439e8403bc03f8e40024,
  0xb11c400160839b590005888008080bd4f000bd8800a8592e400202900e40036087fb2900014880340794a0003081bac000b4080e2750034c8807801f81800a2080d2350059c4805c1f8ecc06a6086a5c100012080120800dab09a02c80120800c2f52537880660291840026080023306f040800a05247c00506a1c24009401d19c010a76eef0005a5f9df40042c5bef800665d74bc004e08003a1005e1080c6747274003c0805bfd00f28c802a7d91c8001c0832173000060805a0800e570055bc80360801025080580803005b860002c0e2618005a10d3ec005814be0c002a08005d52c28908014080019900a1f8804e084436f0001dc80d008012370658ec808002e45c00d602d900078001ec00002008013df0013c0800609eb9710000148046c87288019408000a308000d386c0010006080023b00f53c802208043250018908008,
  0xa18d14009408000e30db7448026080030506e618800a080a58b0010a48044b0a73c006a08030a900676880e0080034706cf28802e92571c004a083426d0001d8804207d434006c983314003c0801d1b003d84806002073400fc0800b5703c424805203703800d408290ad0000708036909224004808004c7008a5c806c0801a3f0024648412274ae8008608005b3002d4c801e7561d0000640973c0046080033d2b46e880d281e4e400300b2bcc00680afaa4001c08000c70a4ed4801e0a7670002a2e4c4c0098025264005812f21c03860339700006081732d000d3480160801d890051d8802008002510800373009fb900041bd1d00024080014b080019100d699002622b544001e080055dcce8c08064d86408012c17376004ac03954800780800a7b2b8e08804206327400240985a31000014803c08036bb01769c800478d1dc0044,
  0x8002e714216480483c46bc002c0804c1b003334814203a368005c24c670000a08026830303fc813203580800ae032a6c006602013000c608000e50104ac86ba088350002c063dd800161a8fec000c080265900dbb48014081fd3f0014a4802a0824b65000478806c092b8e700002080060fa73c00240891ead000044804e05cc300012080300d007a6c8022044ce8006e33dc0c0006080a2830006e080120802e5b002bf480240804a5d013fe48010081c4930000b480540f3fcc005a0807781001038802c08054c5003aa0800c96e7b8000c5a3a300058080008908000c1d82701000e578134002e082f8a3000078803203b4ac006451e24402d008008dd0041648552094ca5b000018803c08035b70007e08014284cf8004c498960009205fcd40028081b34700015c8042ba6558000852d2880024044ef000542659b80006,
  0x80102b5b73dc80c6092e98006c08002515271f0800e01f65401780800bfb02673c8062704980005203a7dc00140801d3900319c805e083f62b0000a8805402331002180bf6e001aa08010c105295480f00680ec0028081848d0000b4802a0803a6d064a588020081421f000b9880760800d8b481dc48012049cc8000e88e97c0010082f1d100030c800c086368b00006c8012080022d0e2680801417ee68009a2e09d4003c2179d40018069e34004a0fbbe802a6080002f080039721585502ee080101f00c1c0800408037d503e628800602c7cc0036a4b440002404594800ae122db4002608b129f000070801c0829651000348802008241ed0000f880b20800623006aa480840802b3d0081548044080052715322c801833b94400046ad72400060800287005ca080321326ac001c63ce7c00060800a8b0cf9d880060802bf3000b34804a082eb80022,
  0xcc3b8f000004815008024cd000ba4800402ca54003c08002ef5fda14801a08000b5116818800a080028d010374806808046e5003ea4806c040bac00ac09b454008ca38214001c083f6610000cc80300479dc001e0803ebd008e08803e1475140046080025f8f20e080aaa8781401240801c3d00234c803824cfac002208362b100009080500800d01001c30805402f36800e8080024b013128806801e058065207422c00380310fc00360b1574900000880460803ad500b01c801a080002b08000e32821a9000407cda000268bf4d40030080016f01408480900809f770013b4802e080364d0410b8802a08761b10000b4802603411800403e4f78000c080247f02e7408012081251d000aa4809c0809dc30020c48006082d63d00010880da080558500a5048132080061f0089c08114080dd5f0017a880c408001cd011850801208038ff000b4c801e0813c1b000b10804813f56000300801f0d0512408006,
  0x7d7cc016e134b080024083a3b7000120807e01d0c4001420c4d400700805efd00ad4c8038080ede5000a7c80180341cc004e044f20000ca73018001608c0aeb00002480061349d00008085ecff000040804c059e080024280000372eca0800802e55000340801db3009df8808c080010100faf0803ca96d48003c0801139333e2080120805c8901459c808408412db0004c4802208003350d6c5081c219c05c03de763cb000780800b9b074340802409b2f80152085e6bb0000c4803c080900d00038c80363df490001e08032a7000afc800c02dfa4004e0801ebb001a80803408bda19000018801808003cb003b28801a081cbdf000d3c8288080062300638c80301f83bc00a8069344001e01e0b800040782100002080cfef00019480225257f8000602def4006c0859cfb00009c806201b44001420800a1f00503482580803c710171b48188,
  0x806bbf0008a48028081ddbb00009c800c48c804000e10f12000040800287008538800c0803d6f00048080360803ab701d2bc80249647340018080c9af00843c800208003a9787be880d007b6a8004808000fb02479880260283940010056514000e08357070000e080280800083080018d03a0b100d834c3e000380805a0101379080ae08016550413ec80f00803e11001124802204ce30054005841000f810568000580803f6700d710801a080544100133480241d3e04001e4b921800160f939c00140800251015d6481320804ac5001120800a03dfbc001a325c880040116a78000e0801ce1009f64803a080010f00fca8801e710214007a0bceb8002a080006b080071302d70d007208013d500b6e0807008000c701554080f20a3b44001eb41ba00028080486d011d3080240802c0f035628800608164650013a4805a080094904c5a882240849df3000100820808003b30067b08276,
  0xcbccb8008604fcdc008204d718008c08004b11b547080340364f8008601a96c01ce080040701b3a080183d2cd0000408003c717b9088014080340f0005c080c408007ed006738815e082fd350006dc8006080014b0403d0809402a2280014a3c3a00024523f18041408003ad0087b0802e044db401280800347235fdc80361db5e8000a8fe02c003008157870001148012080f67f000780802a75513c0012080013700f708800cb096d0000c0800599015138801203b90400e4080043f0097a48030024e9400780803d7904deec802c080015d03061c801e08009ef020018801c0801541007cb0803e95912c00a807149401020807af90034008024089f9800240800751cd11d080d608000b54802348036080a2bb0002b880ec01d18000060800e7d01511c861204c670018490622800080894c090000c880300812f7700027881781a23c80062,
  0x800923229f34803402883c003008001e7009b6480080dd984001005592c001a080dcb5001720801c01a9580024080d77b007fe0802c0800fbb3b20588078065288004c08001b102cd00804208297370008ac808a0801c4505ede88006025164008a0d9c68001a2ed50c002e021108006e080025701a1d480ae0f808000c40801ecb00f948801e081895f000e64822288a928002c879d600018080066500f9708040036870009208000b397d4a48006087aa1d00004080125ac3ac000c0feecc004c080128f3bd774807208078d3000c488054080043f61f02080b601ca0c003c081428b000794807c01c52401980c5afc006c0927fc00200801f91057ac4803a08009770294788080525c6800223324fc018e01b05802bc02da5000ea2c9e5c0072080045500c0d88074080ac57000e508028080771b00f480805008009f5328c608004,
  0x802983005b7c800cac8644006c081b1400de08011ef104cf081a2100001730bb1480720800cf700a27880a4026560006008103910002208072ae19fc000407c50c001a01a380002a09f930d000014800a080074b006978805a08001a5351c54800c8ebe04004802499c001408008bd0b59e480043303b40006080009745e580803001a820003e83c04400e2262aa0005008002d72fe54082026209c4064a08001a3008a688040087e58002a0801f9706dca480b4ac0fbc002608034d3022660800a0800f0d03b24480060809f6d000300800e09ccdc0018080b1dd0010248030080e417000154804008001fd123ef4803cca83cc003601e450000e08007bb16c054807608018670018d880140800305038a408076080e5750003cc803808152bf0033348024059f2400aedb5b4002c47494680334421c500096080193306b06483680809e510010348024,
  0x800b3f2eac4080020803bff0009f48054086ddc005208106730000f0806207198401740800c5f081bb48172081216d0001e0800c09cac8004e02fd3c00861d9e6000040812b3f001bd88060080babf0055f880c898e8080006080434f0093948046081423d0000f080a4683d980148c28c0803200255680006028a44000c739de4003a08097cd00018080320820a290009bc80280800bb700264c8048080006d08003a1038b45002a262308005008005d5cb2388816008000f102dd3883200c3238000a080085900474c80082c663c0028089e5c0024081147f0004d48006080006b08000d3457c81004a0800ae718772c800a189a3800664d0274000e08003df030af08096084fb4f000074802809291c007408049e7000334800a25b228000208003fb03a8ac806a065a600470315bc0008a1d1aac00420aec38015003d05800040828f810004808002,
  0x80067f5864c4800608008a501873880240e0b8001d608777970000bc803c37b5fc001e0b74a0000604f024003008002cf00718c81000823eeb000c5480780800761006b4c801809e4fc006603ce88000207a2cc000c0800af104c21c804c0801cf3033324805ab4c4e0010e08098c30015cc876a17e31000060802c2f02e96c80241cf354005808bd6b5000054800694cda000182d621000020801529060e8c8016080187f083700808c04ba48001008008f90455b881142323200024080058f005a788002080227f00494c802408136ab00047c804808013870281a4812608079ff00a7508046080296f02ddec801a993c70006609065c003a0836d0008c0800841012e0880045416b0000802cf00004e4d498c014e3e5ab80224036680004c31ffc8003e082946d00053c816075adc4018e08002337751f08034080004f4b370880b4,
  0x800d0f0bfcc880be080551b0005f48050032164008e047040003c0825955000078818608010f327df44844008019331e25648172080040f04c1888060049c080128af3048003408007c9231120804808000fb080010f024b110018080050b01c0e080061d63f4001408022e1007fac801e07ea10006008005aba96190804808043bd026fe0800a08011c32ec92c80502b20f400060800b9b0468e080460bbd34000203e7b0006608140f300151480fa03627000200801f7b0232108024086308005e0209ac01760800ed50143608022080c68500764486ae035280002040fb400022093cb2900000c804208003730044888044080085f173cf0803a21fad4000808002c502921c806008008f9088904801cd03b3c003c76419c00c608000a33745b0808c0629a8000c098d40007e0800493005aec80100800d030024e4800e030998002408006fd2ea74080100562200066,
  0x1dd4bc0024081051900267c802467f92c006cbfb62c005608008e903b2d88046046ca4000e252770000c65a9f800d2081826f000a04802408008bd0089e480d26d2ab8001c08262510009f080b0026e10004e0804e91026834802a02f3e000183a0f900016080017b0259a4802a57633000a801fc200152a9994c05fe045a80006c92aa68001808005810767b8800808018ad004658801635d78c001a080047f0716d88016080078b0203ac80201762b40022080041903dbd8807408016e10016f0804605ca5400323a4180009a080008302a78c804208003df0100388072675b1c00540950040014080119b02cc8c80461a9b08002648092c00b408012790c36f480462fc628003c07c650000eba0fbc00cc03adbc0004080076d01491c80424622d0003270564400108dfb34004a,
  0x4ce24003824f93400220813e770001c8800608018431d6db48030176a3c003006ab6c004e0cd3800036044fdc00080800a6704a0ec8046d14048003c248100002008004cf123c40800a02076c007a080031d006d7880400806ae7010938806e080a4d100172c81ba0543a80090077a48006201bd7c0084531e2c00d60800de72a5bb082e8080d9eb00018081be0295e4014402578400244a226400660800f5b0050c8807208090730081a48022083c3b50000c0800608017950028bc803209f34a5000010806a74eadc003c03762c0018081d15b00060c8008045bec00122174600058080042d0cfc9080d2be9e6c0006404940004e100006104406483ae08bcc8300004880c608028d50a2e348344c4e89c018c08028ed05289480183922840028022a34000c70b0fc00140811fcf000104807208023c900f5488076,
  0x24a6c008e6038580198080163d0015d884aa1ddf3c0014087152d000164801e080157d1a9da080300801169007580801608006df003eac80660801e4f0c88c880088f4268003c080b4f700040081660822b1f00030c812e34a12800c0080044f03ad488018080a5110007e8800a08009a320ada4802a08183b30012c080540684180014181db000760626f4006c5bfbe40036080008b08000e90ae0c100e0257800006008000d308003c7021ec100640276d8001e0805c0900fbac801a0800f2902cd0880a20806727000c2c817a08003a91231d083de080f35f00105481b03f509c0070080017b07e8348030088c42500002480300802635009c54802c08000590af364800492625c001808000b303542480600800c890021e48060080513500036c801223b1a0002a0800617055be4804205eb78004e96ec1c000656cbe00012084987d0000fc80846cab54004e020ef8006e97a74c0010,
  0xafdb0002408000dfcac34880725da16c00f40352740042435a98035408011c3082d70812208002ab00b2fc80700803f3b0007a48008402e8c000ccb372c000c08018c1027bcc809a0800fa10011b8811408003ad7a85308012b419d4001408ec0c001c22c91400500807dbf0009ec801808c1baf00002c801e08873790000e0801c080ef1b00607880260800277008aac809a0801471010cf880740800dfd0f3e808028080021d052ad081948fbe0805e01aea88021e0ec6e4001e01cd9000120373f4000a081f2e50000a880509601a800700833f8500007880186c53e800120d4e8c00483087e400087b10fc002a0807133007ab0807c222258000227a024005e08008cb100c08807e0802cdb03fd2c8080080881b00d51c805ada1458001e192adc00522ec638004acda9840004087394b00009c802a474ca800da,
  0x80478700076080a00cdfe0000808000c10800119014ff1001637a6dc003c08673330000e48008098451f00001480480337b4002e0801a230012f0805a102234002a0f7788000205227c008217be60001208001010d54448078024cfc0002084c28002e05a0e4007e0bfaf0003015d7d0000608585c7000234802a080357b0011d0802c51d5b801085b0cb80048080ff5b0002f880c0035af8008a01b4f404b408538730002f4829c081173100038c801c0804f2500981c805c150794000c06f1cc007c1b702c007a0806d0d00bdb080dc080cff1006888801808019ed007cc8800e07a45c000a08069b5002718804a08024fb053bb4801008006b903039c800208c3c0001208020a10007048082080c31100073880de080d12f000744804e08002570462c0806e08021e500552480a00801b411320fc82deb462080034080015d014b8080441871980024,
  0x80157f0015e080368caa54003a08005e736fb4080b406e8680024080144d013ad080140801f9d000a88804c080a21300243080b40800dbd016c688008037568009c08360e3000760801e032ddc0052112ec0003c0800925197c8880d4080193300d6a0801608008e9001e24803c1b762c004a08131570000e8803606cacc004e8064200016080193100426c835007628c02b008061ff020c7c8018080094f005d3c80140800e95001dd4800602da70002a08006a102b3f4803a081333d000558802a080ad3f002e2c805a08004e101b3008014075d28003c6c32200048081a1070007108058080269f0d0f2080a40a56fc30000088018689a0800ae0772ac001e08005ad002a50802808021c1032040816a08cc3c006a035688002c1b7dc00082098b2c0018039f84002cb94cec004c055bb40228ae692401e808004e100884c827c0805cd70005448012,
  0x8ff758007e2658a4005e027570007808000a3018fc08074080003d08005f30a1ab90252072e8c0270080035502a8a480fc0278bc001c086974b000054802a0801c091767908002cd000c00a69d9f80002c0318c800a608f9a37000054800603a1d0001a2801cc00280801c2b0245f4803c083357b00038480187e22ec001e2ca6d8007ecc04d4001820a11401d43222cc008a0800af300f7808068083c173000110804c0801ba700205880202cdbc8004e32e54c00280805b4b001c5c801408001152ce8a480160802a2f02d40880c697296c004a0f5d08004e0492bc008e1380c0012c0801a0300169881d408004bd4c524080a8080029303f75080de080038f044bbc807801e8f4000c080049d00a83c802c01c04c00180d252400661c38c8001e080296904a6ec807816364c00300804c550005a48262080167524d4588134,
  0x17757000a40490b8004607fcbc01460a435d70000108096928864001608000d3080011b1243c9009e0802db503706c8016080024b0fda70804a080099b00c524800a090fc4500001880120800e57063f3c807a0822a8900011080ae2a0fd40016080d261000258802a37395c00242df54c0018041cdc005612d7f000420832c3b00032c804208001fd03ae5883b40801e4f015d00819e0987fb100001c800c0802813001844805adb038800220803bff005ebc80181ffd6400127243e0005a080035f2d83f480780b3a240192d7dd08030e0d1f54000a0800e5d00b1d880420809d55000c6c80020ad5a00012080006b08000fb1a66fd00360807e290097d0801c080016700de78807a072dcc00220220e0001e080026b1378d4804202dc600036080021d01547480de080057713dd7881700805989000ff8805e02120400200800745047d34800a02dbe8003c080c55f0001508014,
  0x801241001e10801808034130238a080220804b13000abc802a02989800140252e0002240fd3400180a666bd00000c803808bf5fd000034802a0817735001b08807006304801382705e80054080871f0001b080320810c5b0004dc80100707ac001a0800c070023788072080069d00d4fc80280a00b2100000c8030080cd9700243c806608015c50013f8800838d008004608000e938dc9c852e080fb7d000120800e08036b900668c800a35865000780e070000024c4be400048d2c9400860800905aa64b882222f73f4015008002e3018ee4804208010690200808030080239501b5e081000800d87006a2080260cf9ac00340802fb300365480360809d97002700801e080060d00da1c800208113390008c080640800de701c9f8808c08070c30006e0814e160f5c001a0a799000820800cbb0141cc801e2c781000c202749c009a0800337005478812e3ae3dc0334080018d009b648102,
  0x80033d0265f880de0800025601b84802a189798006201c2dc00120a34b650000108124082856d000258800212fbfc007608009f70f8d1880320801df91a5f54803408000590cdb8480080a049c000408000df08004c7033d2d007210af70001e0801625001e5480380829cc3000374801c0800e170931ec856a08006ad00ebf882660802c8103ae4c8060b2f7fc000c080076d054614803c08216b300035c800421afbc00080802d49000b44806c0800335210a3480700fec3400120800061080017b6045790072b29fa4001a32221000826e166c00fe08002690649d0800a0802dd300528c802c08005ad7982d480420ab8e0000603c33400160802d61012018806e08016af26953c801c08010c900111c807204b63000540457080038082a1990002d885940802069008ab0826808003f10a3e60800c1f27c8003c080e80f0002d0802c1875e8003a21d1c4004208145150000c0801808031db002a908020,
  0x80079f01d3408066081a7ad000c9c80320808f230068308090598010000c08000710300e880de082f0ed000094813808002a501867c807c08001cd08002230495b506561000097590128c01c08c38d10000908048080010f0189c08002080139f04cec4801682d010006808003550050c0800408005f322e738804e10d5ec0062080011903524880a60801b6500a494804a080150b00324880ac0804dfb01c7a0800c02dfd8000257c91c00066daf38003a0222fc0002080a4ef00190080582b83f0003215cae4004608067270007e0802c093488003c064630005a027e2c00f070c53400ac08004c108008bd002f7d011408003fd5ae1b4814c088ebc00ee080555b002f5884d0098228001008004a3003b58802c0d613000120bab6c006c08013af0105bc8010080169f0014c4800e0809d310064b8804808023b1009308802804ec78006e08000d301237c803c63d0e400760b2e780078,
  0x800065080009d057919000c0802c87000a2080120427d400d4082a8290002fc82e60800cf1001bd882365a0c1c035a059f9801140800191786440800a076a4c00423d09c80050080de830005c880580801345009a6880200e18980016cd8dbc006008360d100009c803208012370775a8807c08a4500008080035905654080220800eed55a2d480300800dcd0c5de4801208017b306583880502fc6c800180ff5d80004080279d0a1ca0802a0801b7301df4c805c891074006c080269b095e0c81fc080010704c584806e0802fed008c98849c5a0ed00066453a44000202e3a00064bfc028001408003fb003d70801208002232f768c801804f32403603dfafc000408014bd00e8ec801208000a308002ab036c91002a081429f000114802611c330001632ca9c001e0802a65089388804203090c002008313e500049c800c0803bb9003154800a0800445129a3880061a93640036,
  0x11ffd40006020720004c08023f30092e880ce0829e1300051481e408ab93500005481a40800bcf01cdac84d60800f4d11b970801cd09c38002a42c18c00240b8584000c08003cb045c54801408c4493000014800c081040b00041c802a08250eb000b50809c0af028002a0dbaf400240800b9300da7480060800ef902cd70808808024bb001a40805409d218007206b82c00360f0e28001e089d92b00006c8020034bc4006c2da0e40046080a8c7004548800808001bb01ec5880544331f000e201d7540260045e44016c01f2b40080080babf00706c802a77e300001220400403a008003f5020dfc80c01a29440002021058002a9929cc00400802221017c1c807ad542b0000c0809bcb00ba98804c080024108006b900af21007a0842253000104800a080815f012e58804a01bd6c006008018a70026d480040a3254001a080181d130bc88028,
  0x72b2f00072080092b05b204802a0810a2d0002088030130e8801900806a37002da880d2196074019a0210a000425cc3ec00060803ba7000eb080180a3760000a02a27c005a35614800f00800e9b0012d881a08810a801a202949c01d05ddfc4004c41493c001a085d52d000158809c0800989006a908004080063d7c19e880140d916000640c62b8003008202c7000a688074085ee5b00007080047bcfd800845f1000005a18b964002c0b34f4000c0802ab90098bc81ae0800ae72d168080aa08002cf040c54808e0313b000aa08011a501d5cc80060a2a1000e2b9718c02f41e227400800ff1c4003c0ea82c000c08012970035848018080018d1998f48058080073706ba84803c38d744003e0715a000280801c2b18621080060800f53168564801e08002a500967880aa0f88cc007845397c000c,
  0x86c24002e080005305acf080065bf4dc001238f160000e01b26c004e08705070001b8801c080048100a8308180080068302efb082d008029ed028b308408045fc0009c0800b290072d8802c59b610001e080337302764c8006080462701e7a880f408012b5000c00800e02090c0016024f18002c0807ef7000b20809008045f700724080663052b400304ea31c003c0866f6d000124806a08016bd002ce880060801279005f64803c080015b1156d480321900a000b208004434b3864802a080079f653628849e03d97404565484c00032080096b005aac80340801a2f022d04802c0ceb3c0028080071300410480200800a630062fc8052853d280012080036d01e03c80320812e6900136080402f38e00006022e8400ae080080f00e3e880183e0808001408000e30846e0800a32046c001abf2828002408038990013108018060b2000120803b390200248066,
  0x1c080003040f920008608090df00098c838e08001370d53488006080590300fa14809e08042230033b0807e3d253c03d00800959558bc480080886f1b000034804608018eb00a2788014033e90002a0809dc3006ff4800408039eb001b0c803008053db01812c8006081a16d000198800c020850001209d1640024080018517f79c8062080092f48eec0803435f208007208022e5000b9481a40f6e04000e0803df301781080060800841059ad48042080a105006200807c0a258800380b2e823000008824417a2d00050174f10000a08007b500203480380957a770000148012080532300e0a8805202871c00c6091ba801bc0825600038082548d0000d0828c0802e9d005c58826602210c0024596f8c0018080159101f24480460800607002cb8804208002ef006c8480200801eef007d5c802406c7ac000c080045d0a948480844eb2b4004612c390004408000fbb54ca8804e,
  0x153fb4000e08092ad0004c0807607ba5c00680800511008aec802408012b9001dec80c0266b2400ee02fee000300d3c8000022b6f9c00d0198cfc000e0801f3901cb40826e24b58c016e084f765000258812e0806ee90081d4811e699db0007a09688400ee6fcf6000205acda000400394200026083e4cb00052c80a22f48300064039d08003cd406100008080020b04e4008024080016700f83880240683b0004c10795800300800529021948805a0801afb00432c80f2c1fca00108081a771000e30802e183f6c00180ad9f4009c25b08400360373e00294080008b08003050a5fd9031e0805e1301a1b48050d2d1b4004e0800089080015106590100702036a000501c1f8000b4415bc8000c08424810004008018080575f0004f0800c08762c5000028808e02fd9c00e4080cd5b00021c80260800b473b37588004,
  0x90f0c00c60806c8f01f4a08050030d4001920802681002fa4803a16cd5800480829123000948801e0857c3b00027c8032084018f000068813c08025070b688081ce080058f00acbc80c2042ce0004208065fb0002bc81421e0be8000c0803023000840803608995810000e480aa08001d3080079d00d78100ca2b85f400a221b0b80024080102501b2a08078080013701ad3080ce0800871058364801208024cd003e9080100409b00020019e100078446920003c02c678001608057e502193c803c080fb2f000d2c827608008212210588020076558003c81d9a00090682a80006408005d500493880320800e3b004c94818a080205104c1408120080007f032a00804a0a0534000a09b936d000018806e05b28c001e15bd4000d6083e5070004bc80f2081e27d000f508022c8e6d40050080358d02bd9c8018187ec4001e0299e00028044af0004a41c9840010,
  0x139cd800a0080135d027648830e080195b00c9948006080062b023780803008022db0011608070080092b007440807208007f75820e48072485ce80366035364009222a518006c194410005a29e63400fa1dc688005002e20800121b5d640004075fb40030080075140bd14802001dbf40090080102b001c54802a080673f00abb88058080267b030a38800208000e9065144807c080263f000a44801e080264b094bc0803807bd90000c080036dd28258801e0801633000ac4802e22d8e0000e08018df05427480164aca48008001cbc8023808000171036c88014049840035a358f0c011e08006b90077d0805406ed7801d6046724008208000534315688036080040900845480840807baf0013bc809208006df08b6a080300232000036170b94004c2d867c003808169cf00010c80180800eb1000f74802a9f8828006408002930f30c0802a,
  0x801e0100c6c0800e0802eb700b834802e03c61800620806b89003884802e731e38013a08016af002e8480dc0800a9900ecdc806608010f3387cf080442952580084086f6000180800115080015b05b0d1000a08107690001148024080080f008a0c80a819f3bc00140800f0d0162dc800408006d900ac8c8008080d1030003d480220822a2f0000c080f808018eb000bb081e602139400840805209000a3c85401e35a40028086e99f0000848018042da400480800ed12f12648012080055d011208803e0805179001054801e08002ab0541f0801602e224002a080044f007830800e08073570021a4802e08002230dc5d88024c7a01000480801ba70105c0800c175cf8000609d4f4000e0800649204c808022033f0c00184fe12c001e080002908002e3094b91001e08000e909f00c8024080201101a21480240805a0d00a58480240817fa5000384803e033ec0001008008a5002a608014080f2f90008a880c405e3b00044,
  0x812168000a482fac0012080091d2b2d2080140800ac11a2a98804e075254003622a170006c084c021000398802208033d300159c800878db64003008044f9003afc800a97bb700072050a540414080079d014c7c802c080155f030434810c0800119010b6c80aa68000027adcbcc0c674ae7402be08021e900a4d880300b12e15000008803c02cf200010079800000e080038f3c092c807c080164f2d384c807e08029470a6cb08002080363b00058c8096080007f0800737024a4100ac08033eb002388802414dba000069bc52c00060dd74800c8080015b12cfc8818014c408014808008e911a01880480803c4f064c68806008e0581000078805c0803c170225a080a0080115950a120847617b0ac013008000b5080024108af9d0036080a5dd005b38800609442ff00002480b0081eb75001244803608058270002b0801608006bb1b509480080916bfd00001c801e0b5e23100000880480891be3000028802a080094f017c5c803a,
  0x2c518001608009f51b852c803cdcc524002c3a54ac0004080637f0009fc80740cabbc000a08012c11faa78803c08000e90baf308066872274005005440c0186085c2c7000028860c08002594d6e0080160801ad5071ebc818e08087f7000388809608645bf00013c800a01a4d80036080939700036c804208015f700337880060800be15360f4801e0800427080045d006e410026203204003015935c0012134f3000061defb4001c0815ba10007a4802005ffe400e2340f08001e08003d10471e480366ee980001e080015d02e71c801201dca0000606c1a4002a080eab9003840801e08023ef03c1a48018839e2c00c8080d42700029c803a3f243000e408013912a154882c60807d9f000514835e08098c90078c08152092e64017e3abd200188080481301ebb08024080565f00b6a88022137ab4000e08002b304d94880a05d8e0800660bee9c0002,
  0x805149034e6880220801e0b0120b4804e9d336800443705a0003609529c00602656c4005408009050022ac806401b444008c08c84c00240800e4b1183fc80dc1bcbdc026008061570025ac808e429ff0013a080052f2d589c8202080028100bfe8820002ce48001e865e34005a0804025000b1880700400c8003808023bf022688802408065ff001010803c0805c77003488809653f53c0046080024b099ae0801e02244c00541fe414000e0800455222b60802e08054c50004a4800608017a5003948803c03d5c0006c080c0190012a8807808147b300211880d479e4f0024a08006fd11484c8032081c5dd001748805a08004a9024af482fa081215d0010d080780800119015ec0803a080044908004550075e5002a0801db7044658802494029000600817b6700027083d40805ea5020a68802408051c100190080182e4f30005408011d1031b588004234d20003008107290003c0805c,
  0x570f000b0080496901ea108058080138104f14080b401c0c800d2080024102220c803e0d7a680042100001708000351e404d00580e280c001a080285b006bf080ea1ef6ac00a6080e1bb000ed080380b054000827ec1ec006808a340f00007c81300806b9f0036e484b04f1bbc0006083c4690004208008137570000c0bdbd80078080043f086c7880060800dd50a684c8066080011506659080460800a930082448060080015103728480e00808fb7001f1c801e06cc9800060857ec00042343cc0080081c44500058c805806077400900a785c007408004550f8a44812c5b8f7c00700800a3101055482242db08c00640802d4900066c801a081772b0002e0808808000293aef3080ea3181a403300800db77b9abc8126080078b008f1080260806085022cac80120d7320003a3d0344004a08059750006e8800602d6ec004c059e440036048d080020,
  0x8003d730daf480440807b5f0156ec8088080004f08003fd08751d002c08006b9007bec80520800a3956f040800c08052c90046f88050bfb8e80006076eec002408003f1004cfc80b44608740006128540003408124750010f8801a0801ab90453f4811a08054e9000410836008005990a18f081f8044e40009636c70401aa4f96c00018080006b08000d30ddd71407c65c148006206c5d4003a0811179003c6080140722a8004069fb58000c0a4460003008041f30009c080088572d0008e0844f7d000054800c080038b60b0dc801a088943700002880ac0800c9d021e10805a033b64000c080035f0ff7d480241237d400323a8ce8003403e3d0001e04008c002a1a76000038185bf000ee82a46c003608002770326e880f608012231cdbec8200080042db60d14808a08024050161f880520800257021f0c809608007ed18c108803c29d60000e627b8ac00b2,
  0x42d040054c2807c004e080f305000ed8841401b770008a080be090016cc802e08000a701ce00806603ab9c00aa082c3db000320802202c16c005a080121d03cc788056082471500017c800c0b9f740042080ba070023e080480802c870077b080a2023bfc01b603322000d0068f40010e5705dc000c082eaff000834803008009eb009654800e08004d537d650801633c89400300801d71006bac803e951f3800d6080118d406314837e080089f0080a0840e08cf0f700003c800e64de880036080b80700021480060817c5d0000b080600846667000050803a081395d00330c805a02359800320a5994003c67cbd4003c04063400540899c8300001c8006021040002e9a296c001208000496cd5c0804408000e33e8d48801e080ae1300094c801e5a08c000ac08018d90af908800c08004190b415080301b8d300020019e500028080079f0400e08006,
  0x801d9f0012f0807408002f903e15880040f7a400006080052f08d21c80120f2910002a08083cb00357c800e04c66000101b420000380835a4f000050802a0802d610025dc803c08097d9000a94802a340ed000dc0805b01000cd88024050730003e086d8bf000034803a364980000c081bd7b001638800c080003d40afd080060801dd700918c8066078af800124c908c004a08002ab06afc0801c8238a8008a08000c724057c80181a586c0006080006b1660988018095fe800c808006cd70b448819810cf18021a03206402520800db700315081c8080e1ef001c208110085f3d500004080300800be90046a0801e1776a400840a925c004e09d58000fa08005a70047048084053acc001a08005f30a601080040971e80006227cc4010e08005bf120420800e0802a1d07b0dc80463baf780050d9d5e800300801bd702a5a880401a5488000e,
  0x6880740096083f9410001c8801a0800a13009b6c8022080ca39000360800c08002590d0ae880500800047080014b1652d900a09b5cf800c20813c0d0005d481443f0f6401d2080016103a128802605c1c400841307d400a60804549005d4880020805deb016064806a0801871014940800cc02da800140800a75228800805e6a31f40030173304003c080157f20444481ec08472150002348050063e14006c03b29c01fc08001a503fe1c80140804a0f009e84800c08003a10083e48052100003b192b40801a080325d07ced48084210904017a081ce0500055081b608093dd00022c8082074a6000360815aed000c3c800c080b6ef001b9c804e4ecd800026086035900008c800c08000fb5dd72480303111a40028080016f2d06cc80480a05de300000c80840807ea7005d3c8026080684500d4c8843e08bf3c002a080d811000118800a080b49500b694807208004250cbf40803c08375d90000d88050294e48007c,
  0x8027730023f483ae08002510c4ba8815c08000350800065066de103fe08000c11a011c80d030d674003e4ea318000c0800dc7004390800c4b43b8001e080044501693c801008012b3025e548014832e4400340800649003a74803e0802e7901c510803037183000b208003e5944db4801ed8da100008122ba0000a64b99c000c080018500e04c804483288c001008082250008648024045114009e0806ef9004418800a063f0c003e1ea528005a0801c2b0056cc80b892973c01dc0800fd316a7ec80cc309f740004892734006608001335d0750852a025ab401f0026ab40024448e0c001203c090002a192264004e0eaea00038b51ff0002ac48ed400280800283262bcc800208001af31e2a8800a388404001a08808570000808024080038f012e3880280800bcb05a3a8801404e8c0002e04743c002a794f100006,
  0x6bec80006080227304a16c802c0853ae900002c801c082974000208abf3500008880961e86e4004608006f1006b708038bb5520001608004a9097fa4803008006a300273c802a08017ff258b4080660800dc901cfec80929a8a7000100d0710008a0a5fcc002a080062b009a6880140313a0006acad51400780dff5c00120800a81008568803208079cf014cfc80960800f5906b4f880b4085b3bd0000408226086f4c900011481460220a803e20800fd910992c803c1a23ec00780d9d34003611df30001e4ae1ac0078149afc00c808003e5080051b007cf500283b2b3c0002028c40002e03e5bc005c080006762a88c80300801357000cbc80960805a110008208036083be330004b4801813017400107a18c400e4144f540032019fa800240804eb50119b08010080185501539080140802b970571888012035e54005808127bb000e4c8030,
  0x426d000123f85fc00840801b2f00184c800a08001d351c39080120808eb10001ec8014106ec40028083f86f000174803208133690001d0802808042dd011880803c0805d05003a38805a12543c00d4080092f009434801c3899ac00660824d910004388018080115f33c25881441d8a1001fa080296f005ac48556043e90015e1aff2c001208001b7293710803608000b5080024b01d74d001ec9fc6800120823471000a3c80040ac079700000c801408012fd001fc480a8d882ac002e08016cf000a0880781fa2c8001409c7fbf00001080040801d41000d68801e0e5974001e08000a7080035507e3f1002a083b785000054804a080017508ece880c40800fe9001bc0804208f0ac000276ea280016045d5c002c080094d0af31c8046081cedd000648800c0c1110008c08016551e7a0882dc083998f0001c084986d49b00048080081571048081e00800f7f118dc080403ad640001808007e123d4508054,
  0xd8cb4001a0801d95001fd8801e1c91bc01020a3c18000c08098e3003970804208038d500d264803c1fbf940066080c5ef00276880062261d40006763a300010080276d00a5f0809808001b10115c0808e01b93c001206240000c608020fb15c084800e0643b8005410008210076308024166898004c09add0001e080e903001be4803e088e92d0000588150080012502d35880280800b15005808801a0802b4b002a64806409482a90000248056080a76b00b680827008008bf0079a083ca080015d015c3c8006080f931000f00801edc40c4002a01a490001e0d30bc00a86415a4002a080efb30003f0801208059b1001fa480b60801777087d0080fc337808005a01a7c400307cd554006c0811933000d0c8022080067f23a6a8801a78fc94003c08123bf00170c800a02203800080319580016028adc007808002f9080058f00a885001e08004255f70308050,
  0x2c314001008001370d2564801e080dde7000348800201ac54002815120c00e40a26840008080062f04a564808208000e9010e48803208007f700313c80100803b7100363c84fa0800fbb00ab708060026510003c5d858800ba080039700f67c806c20866400100a23e4004e0868c5300021080060856ad300033c801e08047990010f8800c08032c90087f080320800043a250bc80ac08005992a6fe4805a080010f107460830e0804e05003d4c803004309c00a00abfbdf00000c8002080366d0058a0802208003cb041f7c801e037b60002008009f500a5a080125c99e400b402a8bc00b808004070089dc80f608006071c7a48809c0a3380007204f7ac000e031e800070023a6001a4198ee800c20800779001f9480b826b9bc02280807d3f00b5d4802c080101f3160c4804802cbdc00180362740030080ae9d00570483700800d0f004884805a0368880006,
  0x3027800ca080127d002c7c803c08061e100be44803e8b2470006a03681c014a0c0fa8004a0265c40216026c4800ba,
]

theorem S0 : RSFrame.seg 52999795000000 52999795997744 0x410400000110500114000114100000414410014410104104001041110004451405555000554445401455550451550515555150155541451454410555555554154550511555455151455155550515505510545551454415514451551414555451555551511555551455555511555555555511455554450515511551550455555511411554411544415555555154551515415555551555551545455454555051455550515555555455554554555551555555551155551514155555555551554555555555515455155455555515555555555555555555555555555555555555554551555555550555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555515555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555555555555555551555555455555555555555451555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999794991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52999795000000 52999796000000 52999795997744 0x410400000110500114000114100000414410014410104104001041110004451405555000554445401455550451550515555150155541451454410555555554154550511555455151455155550515505510545551454415514451551414555451555551511555551455555511555555555511455554450515511551550455555511411554411544415555555154551515415555551555551545455454555051455550515555555455554554555551555555551155551514155555555551554555555555515455155455555515555555555555555555555555555555555555554551555555550555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555515555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555555555555555551555555455555555555555451555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999795 * 1000000 ≤ n → n < 52999796 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999795000000 52999794991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999795 <= b) (hhi : b < 52999796) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999795 52999796 RSData.cov b hb hlo hhi
