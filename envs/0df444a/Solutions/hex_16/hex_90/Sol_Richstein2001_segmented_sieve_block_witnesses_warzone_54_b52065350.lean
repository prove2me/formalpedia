-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065350
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:15.477577+00:00
-- url     : https://prove2.me/submissions/c187e314-c3d5-4687-944c-f071ad7dc52c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065350. Every even n in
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
  0x2bb210001e080010f06f8dc802c0da3b4002a770f4800400802077087e2880ae034bcc00087cea84015408000bf024b9481ce09346ed000018805c08021fb0f4e8080b8c9b5b0001408001eb095c78814e0c1bfc01880b8120f00000480a6087b2890000f080e47cc0c8006e080645d00304c800a08692090000a8800e080cbb30007c48028093f540008080325d00332c80300804c4b000bd4800c0e0074002a0801cb70012b080120800dc701a144801c43c64400ba0865c6900006085640764b80108022c080014434e60000c0800049080023303d0b9000c069e5000280800a1f02b0e0802039c6200054475a48001e0221cc00180800805008e04801c080043f04d814801201b690001e0284940006241e780024080038b6e0be0804e0821f0d0002ac800e08108a7002de8807e080017501471480a21b6b38003608029bf007624809c080602f0094fc95e6,
  0x8043eb0005f8800c122b300040080279b00bdf08078036300010a08435b900031483340800d1f26ef8c815c8a7fa400bc06fe3c00340627e40038080152b001094806a0800257019cc881621ce744014404f9a40084025aac0134080f859002284804808057af0035ec800a081f3690003a8806808016d90065f8800c08000290777e08012046c54001e0800e7100740080040800371cc0ac8806c080058f05a96080202073e0005814127000b4080071fdbb5c8803216ce5c00b408077b3018d1c803a080229f061c98808c0980dd3000010809006fa3000120810c1900517c815608002e700548082d0764860002801c1700006043a4c00180801c99000aec80aa299e000172025d0400300801e25000f3c801401d7a4003008627e900025480161218a8001e080680900146480545e277400420801a050023a080540805dc1000a688036080096b01c7c4801e,
  0x800df3004f74800208040a3000f8880a62b46c4003857712400be9777600108080337900153080d818b220024208e85c007e3e3ce00034183eb800080800c5f021988802208001c102dc3c8042080027700c5a0805cd4f828003a080073705e74c800208002a100a7308016080364d02424c803e10062800cc0800bdd030b50809a093379500000c835c0803f9100844c8010084b83f000084801408069bb00056c80040835bf70000e48042021330002a13491c005c1348fc0012080007f47a6808094080cd970008b8805c084a50700032080ac161358003c43dbb000260de724010848e6fc00040804bf10003cc8018082644d000444809e05f000001c0928f80270080127d010578800c08046b1001050800808001671c7e40804e08046c700643c800c080f5b1003f7c802e080bef90003f0803608002dd053a54800c0800335021c9c80a4088933f000034806608001c901ba588048,
  0x2bd34003e231980000408045e300bc28803e04a81c009608040870004108366036ed400a8327eb4005408012710042648042080246b003b688022085db2100009c8008080def5001dec80163d75080030025b4800180f4608001809aa6d90000188042081813d0003548072520fe0002a0800b9b2a9fcc80140bf48c00160a3b1800d808016e100139880360801a69001d7c806e06fdc000d217fcec002e69c840000c080152b06e2f880360800551003b1c801208c00e3000018805c026560003a08019fd0194f4804e08024050040b0802a2a146401040800f250011b4822c13f0a401260818f9d0003f0807404ee78000602e0e40046039a50004a08011830797b4802e08002e750a8a080240802027002d78803c080011901b4e081760804f6d005bb4802e2c93b80062ab9f9401cc081dd3d0000fc80e608004a906bab080606208f0006a,
  0x80c137007b4c81b4080a0d90059ac80120809715000588801e279b0400480803217041f4c800808004ff007c94808a0804625026b8880d2080bd5900035c80fa2ff760001208002c582ecfc800c080097701476c8014111a3400165e5db0005c08035770043d8802408018d100325080b80800aa9010b60816806fed0009e60687400a60c1248000e08fa2bf00001c8076045d80002a0805f470002ac80240800f0b00c5dc800e945ab8001c06e55000307d44b0002408129af000dc8800e0240bc002e0352b000c6080043f125c4c835a080535d000870809e4f745c000c0801d5d0697e480a2080a543000308800c7caa80000607871c002201e15000c608031f7006d1480320a08400070080010708001f7012d210158080051705c27082640802eb106222880e40800dc7001f60800a0cda94005c094718500001480220800a210126f08018a5bfa0003c0ccf780036,
  0x5c4b4001809eb1a900000c80020808b0d010300804c1afec800146d13c0000c024698001c08001a319fb90801401d3a800480803cf10135e8802a2b783c00be345318004a026b1c00345bb8dc002a0832bfd000228807808882b30000488014080701900130080100abc6000b603eecc00723dcfd001f80901600214080011501fe788054080013d08002ef024c91008a202ee40380080394100104c802206e328002a080041907ccec80260800e590285388010c2aeb8007e0276e4001e08006a300798080120803bff00996c8038251d8c004803181c00040804729022dac809608000ef08002b301daa90060080b64700b298804a0de99400c408000a7080030505dd2d0050081ab330021ac814a081fa5f000b18804608032c9043ddc80180807e79004bcc803c02034c0032022b80002e0811e91001824802c083006500020c8072183e08022208003f117524c83d8,
  0x8013f305474480980801de1000eec803c62cfb4000a029fb8000e080570700028c806410688401620804a0f04323080c0083d9310002d080080e7f800006029f6c00060801ecb025e68802227a74c004a0801795001030801008003e500a7108044080587b024c388082a1259c0134080065367f96c850e0ff2a0019a08cd04006c0828093000074800a08e5c0001a85a38c0016080001f150720804a619d4400e201beb80002080446504bb0c80160801511016848801864ec480002080092b0033048072080096b0032c080221330a400180805215000414803202d6580010081702d00022880d23873240038082e30f00020c80120806f2f00043080160f0aa4003c08002dd0110ac8014c8424400d6081b0d7001bd8823601a52405c23a81c800500806785000238804208000df03dc6480be033a08000606cb4c00848112240060,
  0x812faf001ce88094a6fce00068080336b04b830801608052bb0003cc804a0239f000100800c0b0300f0805608039a101093c805220826000f00808d5f00888080600df2c0001a080227300724480046c4b9c001e05563800d408005ad14a6e080340800167025488809c08064ab000600800e0800e3b087bbc810604bfd80158067c58041a19440400de3df388000c6fd2200058d901700050192c10000408078dd0095e8804e080003508000df064825003e18dff0001c0814ddd0006a88006877b6c000c0801039007044810408008ef0056a480a00800371005604801e080019901365080d408006f7005f98805203101400540edec4001a089d0e7000068800401d0a00060345720003008002ab08003a100c181004408014b7003b388018080457f001448822002e818027008003c7041688808a07efcc000e08010fd2df638806008002f596fe38809608000b50800295046925010c,
  0x8b94eb00008480080d460c005878b5d400060802011001fc880900b6c28002002e018001e080007f1998bc80120800175080026b01d079000c0898ffb000050808a080060700d834801802637401d4080862f003ebc82140806c7d000c5482541195dc00d208010930037308078080051b005b6080ca0f1734000c2a7c14001208000170a61d0c0d406287800d008002099e6f88803e085edb10000448016080000d892aa080060807b8b00029480860fa9e800827868940036080dae7000678803c0841d91000060804208018df00612c808a0800e2f0d42c8801a02b4fc009007271c014a1b3e20019c08000e30301f88026b72714008402c3a402220840f99000050805e0baaec0014623d8c0012045398003008000fb3d2c28804815db5800a008838c10000d8832c080061f0056c08010080259703eee0800c3ea6a8004216bc840024081c69d00039c801a,
  0x19abb80016080d493001074804e0800883019e60801e0800029080002f9ee74d000cb14a34001aa460d800100800c61004e78803608086d1001c44857e414170001c08018a7013cc881c2093409500000c805c080018d3f22f480100801c3318d56c801408018ad00f154824405e43400b41d1b04002c0801f0100550c804e33b770001c0a9d580014080041b012a70809008015d700f2f080040805c4700a548805c080007f02cfb0801808001e70800445007d810004080089b002808801a0252a400120802ccb03fbe0805208c6ac00140b19d400420800b110038908048081666d0002c0808a0800d13003bec80ac0d3254048095fb74004a08001393d3e4080840803b1b039c888004100003b05577080240800fd300205880a408112610000e08054080a40f00081880180dc1080030825ed8004e43705c0022364218009c10f530003804642002860800295050eec804e08041f30019988072,
  0xb893f40082100001f08000e51784a103fcb88198001e08000fb48b8a48168080266f082a648002080010701a438800a0800493048e4c80020a10c0003a08000894b081c801a0cfab8004c0cdb00005622e5fc000cd406bc0052a91688000e02fdac002a519b68001e0f3c14001e080b3810019f080180808d29004b808054080175d001cb8800c08052810008c0805a2be63402640419bc03520803c9701d760803809bdb83000010800c080024108007db00a7f90016050f0400240cfb1c003208007132c6740804c173058001208016ed081744806602b2a8001a02812c0034164c64023608018b3279df082581000013b43b00800c022c1800400801c130010088008084661b000478801e08003b90087ac8012275b7800d60580a4003808004690124948028020c4c002a08035bf0012a8808a080052701197c802a0803bb900a8f08120af23f00014,
  0x87e04008c0806e15006f94802e084328f000048807e06eb2c00860800c5b001c0080040800bdd002538805008001cd30170883ba10055c0240334eac01260825ebf000d18804e080019908001f703de1500522ffd18002608012df029234800408005176dbabc80420c3f00002614cbdc0052080095507c47080360803f0d00084c80120800061080010122f681002416507800668f7564002a022158008c02290001b00802a97002720801c08113db004a588030291828001804a4780012080090500491481b001a5ec00d208008dd0066f080e40d98a80024134ee000aa22a2e4018a0800503002f8883080800e8f262498805408bebbf000080804208021e500a8ec802ab187f8000c66f830006a081a7af0003e4801e070380000cc73ff80020afc388001c08029750040b08090bace1001a4c4de6800320819f850022e48030111f940030,
  0x2614800e4080c76700012081e8080032900e510804008a850300003081406c64f0000608011fb00d0ac803a32f07000182762a0001e081306900327c801a0687b000220453cc00660801faf1433a0809008007cf0e16c080060f32c40062080492b002a10800c084abf90001d8805a08001f701addc8040054a1400140800647027284800a0938580104c5d7a00046bfd384004202acf000180bec2000865d4a24004243d29000c008000f10789b083701a37900158595f00029a0a53d4001c0800e3b09761480d2080008b01b630801808006532e5fc0801e67092c00060809a550006488032080217301194480060807121000518800408004cf0165008006080f8a100045c80420800089080016105d39100180fd44000687af4b00010ab5eb0000e08002dda9ebb4800a081001b0003608090080003d048000800608c10c000c080006d047d9c8030,
  0x801fb5016c0884ca08033a3002f24805e08000bf074988820008019c70a3ad8806408000611089608038080124109a33080280800293025da0805c82d6180016080072700711c8018880ddc00500dfc0c00540efb840048081bf730001dc800a080032b05f2e0802cacc7a800060805bb100fe3c804008008a5adf934801407f54c00065c3bd8000a081c8fd00057c80300b86440084712bfc003208008ef007e0881720800347004a9480e07ddd64034208030710014c08418ad2410002c085a481000158802408a8bef00005080820802e19001734800e023f90003c3c5468000a080114700867c800e081627d000178800a283b3c005c0801a3500143c80640800e5900e9ac804e08022b700445880180d771800127cf16400140ddfcc009a062088001a09f8440030299ddc0016080021d0151f8805408004cd221d60803681d52401049d724c04a2,
  0x277b440040c37fa402e80805617001fd4805402aec400021012300060483230000c08008bd015688800c974ea0001008000179ab0008062752cbc002408008dd0481c4804e08016eb14e5f8803a7a969400f208006cd003400803cdb1e28003c0800b6f20b010802e01eb94000208002390091f08016080bd8b0041f480c608053b9003f4880c0cac668049e154c8c0006080078b38829080081ac92000481227d0009608466ed00015480160816903000588800262feb4007828bdf4008a080045500359080fc2916b80168390db8026a080501d004a8c806ad29540001808018df0063f0802408021e9001c38805a443ab4000c08004cd4a9d548026023770000605629c0006047c9800b40ae650003c037708004608008cb134214808a0bef3800fc08002b3037320800808004b103c4d0802ab251c40142,
  0x80007f0305f0800a080955d0002048074088bd0b00001c80184004cc006a082643700045080420801f510284c4800c80a06c0012947cd000b608007db0084a48034088dde100009c801e0809467000540802c1853d8006a085c88500008480320413f000d20824ac900028c81260801bd1008240833a0803be30011ac813a080138b064868828008084cd002a18809254956c0022080260b0622b0800290edf4001808081c700446c80041a2af4003e08010f10010b880ca08009a309f7448032180001314cfc080a00800053060480803e0d2e14000608018f5058e088070080142122f4b8806c08001019f54c0803c0800a7b04bbb880500803091021ea88058080006d080035b06499900aa5504fc002801dba4000e140138004e0c60d4003c081aef300008c80464bf16800680802d3b09a10881660e970c02b808003fd008a5480200800bf502f2248048aa3aa4004e080025908002a10069a1014801c0b00002,
  0x8010af025a8080040a2f48006c08002951f49a080080804c99002d5080281ba4400036156414000608009850ce658812008001011bdf6880380807c1b000d58826a083ef400160800191023e088008070a18000a080025f07067480420801c4f00315080ea97b57c00207e266c00f626b1f0007604eedc00a22c22c000369de534001202d150007a0802501001ec480040a5534000c080611b005b2c80260272f000360255ac0030080020b26332480520802303000f60806cd8dc680072131d54009e08011c548c0c880b4279f80005834143000d212b574004a8e68280376080fe5f0001a4802a0801391002568801e01c4c400c6029310000c0946a230000188002083576b000044803a0800fef20be00800608111290018e482a85ac8840054080fe4d00023c803c1a518c004e28598800340607800038,
  0x801e7103c4c8810a363ea400a20800bb700421081320800d2d00578c801008003550d7e2c803608019c701cc20804808000b308002a503ec11000c080d0810006a8805a080e161000d8c8026088208b0001188058092c43100001880060a7f34001888dc64006608011152bd040808408013f900f138810409f80a7000010800a02b1dc00080800fa7021994804608143c3003480801262969400140537c40042184450004208003cb6c049480181207fc0436a0059000142788480016099a1f100000c8012080c7cf000fd88062c55e04007012f27c00444dea2c00aca52b140060d627a40188080550d007fe4805e08011e709a878805a0801981012e7c800e206a6801248f83b000a43af38800280f05e8000e31193c008e023820002a3e97240048084d90500005480a408029a108569480180837a6b0000ac804208002870121c08072080183507b09485ee,
  0x801c4f00099480240cb674008a08001158190108066080684b00c0948016080013d037098803843fad800881d0298005a0a775b500000c8008229c9c0012153d30003c0838a89000118800c962f20001608017c9008814800eacb448004c08093b50001808090080044917af6080502f45c002140801d9f0650b8816a8b4f9c00ac0809f610006e483920830a0d0001588006080017f0215248010080087181270c8030080366d016104803ea0474001bc5d59680004080006d08001b70408c100200801f4b040880804608005cf008b7480200800355028d6c801c08041b7000654802a31d2c8008476db2000060800c8940c89c80182f946c00ba0800a4908b290806c08106d90045a8803e03686c005e080014b0567608006080311900288c802608089b9000608800c08067bd00ee7080120bb2d4002808089fb00413480ec07e08c006c0216ac0138080044f22acfc822e08012bf057b00828c,
  0x80127d45c018801e60efdc002a910ba80008083c5ef0002f8801e08033eb002a1c800a0800aa90064c8805408005fb6249c0802408012710039a8805c115ac0009c08335930002d880fc080018d08002870352f1000c08222e90000b8803c0800259014c008010ad77e000488407b000181b1e60001a080040f005b5480049daa3c00080804b1f000f04801e01ee98002e34effc00389a8fc4007e080011b81ffb0806408004eb6230b8813e080564b01016480663906c0004a08011d70302748024081cfe50012ac805a60d3300058080118d0a4b8081ce0800c5f00bff4828827669c0252080064900d9b08008083898f0006e0805208040450421ec80780824c17000714805008189b3001f348012080580d004358803c08059d1003f70806603718c00160543d8000e48de8c006408073e5001164803e0800859031178801608000b3040be480020806971000698804208003b3035d04803001f214009c,
  0xd01f800060800c5b0d9634802a30b7c800460805b97009bc4812e0803c4f04f9f0804c149718001e0801669053d548078080009d080035f042235008c08026cb000a648022080051101977080ba08077d5010a7c80784f0e84001e08062d501ea50800c103ae8002a0806db100306c801411d704007808010870d8314803ad4434800f2498b14005a080010108003fd0296c1008802a21001560b8a7c005c3b7d3404660800355221a0080c0d4178000140804b3b001958801c03c960001408003f5003db8803c0a7080005808180550013508006080016f039edc802c080065b02e0348018080cb9f001cb4800a08036e904cdb8801a084d5eb000034804608757cf0001988072080010f012a8c80ba15f3300014077018007803cc68002a0802ccb002ddc801e08025070058e88040080092b08fcb8800e122c7400b40800de70512e480720d838001e613b12405fe0803cc70051d88030,
  0x801cf9048b288032b509840016080010d0802c8807a0c6ae4002ac280f0004608016e50d9c2c809c08065e300099c80480827d2d00024c80a803609c000e0801d1b0100d0804c1669f800442ca19000100805093018d50812208419cb0000ec84c001f11c00723a71780026056e940028045e4c0026080028d1bc2e080ee02c96400c05736cc000c083e2c00200800cb30934dc80183af8ec001e08006f1b404c0801e981de40006a2db8800a81b1c58006408015431ec1e08174200fe800a401ab1000600801445019bb0801c075ac8001e0a0734001e0803e87004140834e08000972348c4853648d1a8000c15ea20000408000d3067d5880024c8e84000c05534c0010080040f0328448006d76f70004a080f17b000134802e08161a500066080060803f8b034134804e08213af0002b8807a080247d01769c8036,
  0x8002950055cc802496742c001e0800029067160803402c1a800dacfdeec00de080dc93000148825e25fb7c0024080051101f93480d01ed02c002a08008330147f082240cf24800b2cc3ef4004a494b1000100800a3903d950800c0805261002178809c080006d08000c10685e10024aa88a80012080052900e2bc8006b83ba8008c0808f8300611080340821de70007f8805008011d10013d88064080044303cb40803c3fc52800c208003df025acc80040801369009bf4802a08005db013a88805004116800160800101059acc809c09c36e700000c80b60804ac3003f98811a269014000c03c7f4004008255a90002c4850c11e70c003015560c004008007eb08a5c4804e069078000e0804b77003b5c807808218030008748064b430cc005003d9c401d4048e8c006a176aa8004808c79f300007880142cd8500022080004f080009d039b9500300801159293bbc8042,
  0x377a00042080118d001d4c803008046a90008c4800616a8b000860801b2f000e2c80100801d7b0055a4801a0836f8b000050807c0e7ca8006c15ee80000608062ad00036c80020800ffd152a708018230840004c4d8cf80036080327b02fd84801841a1d4005a08019791e649880360800a6700915c804808006df019f2c802c03c21400220848d2b000240801e08d8c3b000084810a0573100178999180018c0800bdd0016f884b0791e68004e5dcf0c001808000e52c4c54800204c048001c07a700001a08d024f00001c80a058cd1c010eb65fb000482d9f60001401c0e80064080025f7fd550803e080fadf00081480120856e81000050803a0817e37000264801a01f7d8000408024f701206080320800bcf0024dc801808006cd017a64802a082e0a300080880040824abb000150800e01c24c000c0218e40090abe4a400783072640024,
  0x802263019b488012080cd31004524806208005930982d080160802e0700d6ec8072083336b00018081b6080040918d1048030080045500b694854e08005db00c36880820805e13018a448032080091d595db08016080da5100201c80540493d4001a0804cf3006ba8802a0807243000554808292b6b00008026d400004080b005000198801ed9ff14001a2bcb6800340806d250002a0803808000d3080040903c671003c085ff890001588022080127d3b682c80127aa990005a02e02c0044080ae61000b9c802a08000e3042680802a08013270c5e1c806008005c90800a490026bd002e080963d001d7080e40800095080009702daf900022f758c004603787800140800e9b2e633080104b5af0000e539e4c00240283ac0028080312700864c800e0800565009c208064028278001a0822c2d0009c4803a1000043044a90809808001e75c5300803055ec2001440afb0803b491f550035a0802b6f03df6c80240803acd002bdc800a,
  0x867de3000030801e02aa14000c01da9c00180800d550186248030573d14003e081391500193080100804e67026f70800c5714b8002a8ff904003c08002930fc8c48054080184903945c807a080061f1dfdd081600800e5700309081dc080277f0060088130080101f00e028806208734bd000064801607cab800d20801a870035c480bc087c681000154816008010730109d480c802aac4000cd525fc005e08027ef01dce88032081c0ab00185c802208021c701a28080240803703001cf8800c01e1e0003608005c9010d64801408007c9bfc89c80400800089034c4480e6070640010e0616f401500801b310057048216080520900044881c80a29880018c4d33800781a48080024082e3ed0005e0804008001d303a860803c080016f080038f016519007425a98000301d8060004c0804fa5008aa880060803b71000fcc80060c3870000c10039800260c50440046080526d0025808084,
  0x80058106a0608012080692f01582c812c0c0cb73000004801205a28000480800fbb1f39108010080019108001df00a35100140824605001118800c0801cf900aff080485bc300029a04cda4002a080044900372880409d1268009c0802f4d03354082dc05d4c802760800cb900420c806c0800347080040701bb350002079b40004c0801669003be880744740400004089f8330000188054080028720c670801a93d22c001003a914002c080916700025480288588dc003e08020690008988012025f24000695a63800a0b25af80044080015b014020806a2de88c0078844944005c08002774d78e480524e3d80021e2c332c016e0803437079c48801e6e9254001e03b0b0005e08900cb00006c810428414c007e057fd00048031b20000603b0cc007c144abc00b6bd161001e008015bb0b189081d47aa5c80028299da80024,
  0x80f8d7000470800a0806dcf00ef9480d83cf06c003008023530c9f24813e3f0930000e080013908002ef01961d0082080018d080025f022771012c3305e800bc0601400100029340019a080111500103c825c082cd9d0001bc80bc08012cd003584801608000c5141c90808415469800601489080080088c94d0000e880468d1f74002c5aac84004c0a40dc00020800e7d00f1b88036a72c0c002e062160000e0f27d4001888aa340064b6e1340236080df09003a6080182298d0000c09ecc800fa7fb264015608000a35424a8806c0804c0d00276082580825ea30000f08270080110b00d1d0802408000bf08000f102311900260800c61001a6c8048090c2c008e082906b0003f080440808b2100165880303d8bf8000a01b21c004a29198000100812a87000120805c0b8178004802310800a8079838000a08410a100021c8002daba500048,
  0x674800025c0805efd00e3888006085b24003e0cc1400082849834001208000c508000fb0785290086081c445000a2480280a179c000608003cb00a050801e0802a83023b2c801ebb9c98000e080047fd225c4806a080018d067f98806c8a96900038170380000a0822e830000cc803208ac8a900003880602da168002808002590263b8804e081512700011480060800dab2007f0803c08004cf43a718802cd2f080003c080abaf000158801608019fd0684848030036b3400666036f0046a3f58cc007c08004b100690c80240800a7b001e3c8008080115f003cd4808215fb28000e08004fd53d3d480be080023300a3b0801e08120950000e480420234f0004a08533402a0033b7400b20809ff50047e880d2080a43b00309c80440800059080006706b7ed000c080567500c61c8016113d1800240800c61004ec080029c847c002a0ccb0800100800d69372be88078063c180044,
  0x56e3b0024010000131a3c10803008008e920289080501fc150000a1acba4002056bf0c00368fbb1000903ce5d000520235d4007e08000951c1010806e08004eb1204e4801839be5400240800407004ed4808e0828057000240805a03b2440002081352f0010d880b20800d0300b154803e080019101bf28803c1a89d001200800551031310800c845398004e080227500244c80ac064164004252dbe00096080045d00bd9c84c208000e38c5650809c08007095ce578802c08044830026e08022d40a8400060801ae3015cf080140801499024218803408022e5021840806e08002bd0051a480360872e8d00008880600800049080019913b7a9003043a04800de080e1c100161c803a0800b11009a688140080501b016bf880240800bb90021a0801208024cb0deb6c800a0803037012df88048d5d66801be080062306089c806401a5a401100858b610003048210386684001608002571408c88134,
  0x801e4911024c801608004cf0f6240800c0801edd000828806c1f0b90004e2bc3d400a44dd77c00221ee928001e08008dd01b72c800e035e90001c1000029234498801408071ef000410801808016ed021dc0801c02f26800140820281000260801211e8c400120ae4579000008802e0801b9d016c14803c0800c89002cf4809c080006d0f3c3c801e6c6510000c0800d3d004c08809c0800083020a00873a0800a1f0f50ec81b00263cc000c092e0e100002c801608a6180080085f28004e028744001c08665b100017480060805f7b025ea880120829737000264800c08003e500bd5480180800029080020b4bd7f5007e144c60007e0805e69001a0480082eeaf400180f94240034047a9c00062903100020080a6510053508084080903b00c7188024080004f08000655f6ae1002a09c55c0034094077d00000c800e169e58009a0840cbb000204811a080203315b0a0844a08050830016d4816e,
  0x31894c005e81b56800200493480064080025901dd008072a957ec0054080128f01956c8030080189b002724800c08007cd00368480bc080bafd00026c80400bf724008c0824ee900043c8010085aad90000b4800e0800a498794108040a06230033e0803847001aec80c02a6b7400fa0802f45031ec0829c199598004608002a5080047f0092ad0006080044925e5d08096080755f001efc80080800ed50274dc82144ae37400246f8fc4003219c4e0000408000650845e8803809e908003c08315eb000910801c07a718001a06815c00460800107014b088024080146b01bf30800808010b151872080160b115c00021e1690004206ea94006408273d30000fc8084080017f0690b4800e080009d12f28080282340f0005a0800a9f00444c82f608122750001d0835408030fb009b38838231611c001208006a36d1640804a0805f110030dc8018206abc00407e765c0008,
  0x4b5240042c080be21001dc880069cf0bc000a080fdc90003788006102e3400240805ffb00387c803c080011b08005cf016b85001e03174000780800ef9424050802c0804bdd033178804c296b20000808020e709b650800408000351c4778805a211854003008028df0005dc80a2080047fa3f830803808000a7019700803c1144b8000a0800cb900306c803c6c5dfc00183ddb5c000604adc0008608100010002548012080026500929080d2080b9cb00094c822e0801597000d308052080840500065480ea08d30eb000048803608d41b3000024800630bee0000e05054c0046080fa0d000948815818d478000676ffdc006a0800c07003588805a08032f9000d8c847001f5a400123c11f000160801223002d3c8084080006508001f7023ebd00423d5a3800660880e8d00003c800c08102230000fc80126ae2d0002c085211d000068807c080015d080043f01b2a1000202b73c003404f1040038,
  0x4e0c0003008059e301b06080360d986c003c075414000608000fb069570804203ccb400c870a4ac00180802ed300eb6c802a080b40d0001b8800a030f0c00320801da50029e080e408007090744e880d82a495800600800a13009bc880a20439e400280548c4001242027000180800557005f408012080094300cb1c80300809f4300099c803c085ed7700012c866225a4800154c391680054085ac77000090803c219ac800a40197f000241fed180034080001f0da3408012192c84001a07e418002436b3200004a97958001208000830534b480480800eed004a64808a080022d0326708050080293f015a108012056aa4001e6ca7f000460801e4d09c75c809e080edd9001408805e0282540074080116f22a7dc800408016e5001ddc807a61205800120b2934019808374b300006480de1f20680210045c6801bc,
  0x800d2b002a6c802c080cf070004f4807808006df009094805e0801b2f13d250807205f64c005a08019fd0149b8803c08007550024c080487df5b00056b919dc002208670630000c08054080067f01468880d422d530004008019b502b5f0830208005cf4bf04c80222ca7f80066080cc430003fc800e0800305056b4080242d0668008e08000b501b3fc806e3afd8000060808ab300073c804065b41c00740f1a8400e270d9e80036080018504cc2c801e59bfe000386470b00010524c7000180e922000124e8a0c002a08018770749e8800608088eb003a5c801803731400420c98880044080189d0126e080340531d8003c08002cf5184c0808a080060d061584803e0d949001260800c9d0147f482c2080004f07dfa080120800119019734802c038ce4003402d024006806925c041404731400d8584734004001c74c008a,
  0x800e7d6ae93c80424add50005ab2ce9c0020084c440006080102b071770800c0801357011eb8806408002abca3d7080201321f0001608089510110dc8026080031d00e8b8801603d95c0006080123706d740800c129b88006c08007130c8910804893a140001a026a4c000a6637c8003208031910007ac8016ad0d18001209258c004a098bdf1000010803c0800df3071f788148080026b0108d88036268d04004218d968005a0d15ec00180800e271e2b2c8134080d6a5001a148016080018d080022d02c941010a08087a1000ab484f00801c2d002b2c802cc344240028b80b0c0050080080501da1c800a10000d320b650802a086c3110000b4808a080003508000671a40a900020800dfd03b27c80180801e250e5b7480ae6e6ea8000601d78c005e08017090019b080500802159055df0803c1ec458000403519000144098e80294083be8d000040806c100015d094228800a,
  0xc47d000380800abd05c1e08010080083f03ce40801a084aebd000064807c0317c40012088ce99000030801408b24e3000098806a06a61400183a611c004204d4c000501ef4a00252080374f03bdf480460e0190000630f84c00063371e8007208081af00e2ec801e040848002a080321d000834803608133bb002fb882cc13fa6003ae080064d00b00c8030b45f3c00160800b472d4d2880780803a270053b88002055f9c001008c2efd00003c802a0803127000d50802a080007104bb3480440805bf10124cc800c0899d55000044804c18f36c000c0801cb50073ec800808590d10000dc80660e309000fc07788800040e0910000c080018daef2b880860855fd900013c8022111ca8007e08bd04001812699c003e0800925622000801c080012513a2c8802c08583e7000110806a6cf39c00842f844c02428895d004d4080065300e0a881ea,
  0x80058f0897e48030080628d0002ac80300811a4f0006cc804e0803df30006c08002080086900b7d48066143d7000520f906c002c080094f7be95c80d6029f880050080ce7b000328806c04d350020a080c92f00068c82146f89dc001a301ba000344ebf2800060800133161b44801e0800fb3005850800c080003b08000b5150c4900540b2d10007805bb00020c01eb98003c9988f0000c080075729e8e8801c5893e00018178c50002611ea2c01182a5634001408006531e2224832e0800d3d02aff08008081799f0001a080a6080011500d1dc8024081885f0003b4800e05a49000180800b650103008064080f30b001968804208023d5018ef4801e29d5580054080025f0bee308056912d0c00b408060f5001f6482220800049030938812c082ea33000860803675a3f40010080271702f22c801860dd0400320824e95000100823a5859ec002408148a9001e4c803a,
  0x21f28000608095c00ee0be290018e05ff3c0166080006556db5880a208000251f16ac8014078f14000a0800f070092b880180816211002b088152057854003a080014b0691e08012080e22b001f5c80ba1fdef8000e07a39c00640804e2b0046ec800c088bc0100003c800e0312b0004e77b3540024665c5c003c0804453004a14802e08262bb0004f8801a08000290b0644800aad7870005008000e50800445046e110126080010708003d701dced030c25f70c00d0080c3e9006b0480960800bfb23eb6080501cef40006c08002878cfc0880fc145ab000b4080009d2d398881fe08000c11448b4804c08006470c97bc801a0800c310a57c0801cc0f4980050086c0650000e8801008196b7000a988060110568001e08002870d5c5480ba080429d043f08800c08010510c92408080d352c00046080006d080068302e11d000c0801eef00078c80560916db9000010821c086cc0d00006881bc055c400052,
  0x3d891c00460248d000420822031000144807e01b3f0006c0dec48003cc1c7a000200800d3f0047e08034d1fa78006c0800047081ba080200811e5d0036e0801c1bf648000208006cd4b619c807604369800261eebac0004080011b08847c803e0800107054ba880c60806f4d00066480460800d87002af080380805d190004a0808808023830e27d0809210453c00d208000ad055b6883541cc9a000b4082f3e30001488066050fbc01020806c65004c8880161ad8ac0006026d90005a080016700fc6c803e0800d010020c0801017ca600056080a1ad0006ac801008000efa26444803208001c1a1a3b0809408009c704dec881689c7248002a0806b57000834807a0804879000430808208002cf080035b00ce6500200acf340120084ee410001948094080177b059c0480080800047032c8c80641192a4007408005d50cf8ec84060800b030015a88018090138001e080628300053480aa,
  0xb8959402f401b8b400360846d0001c08096e5004e1880600801471000f4880140806371002390802206cf6c002a08004c10094c8807802d198000e08006b903644c8046080004f0939c0803e1138fc001c0800f0b0134dc804208017b30059b8808c08010930541d081780804261000780838c7590880004080623b0067e080080802033060ef0805a082b3250001cc801c080120d002f4c80741aa29c00b808001d30752f480ec0e8dbc023e080016705a0d88006081db790005f48008d17244003c08017cb03366480ba0800883085730805208002bd1b3b7c802c03b44c00180283e400520229200048058ad0001e1f2fb4001e08035dd016c98806008965ef0000d88072080547100f8048014041524001006cc9c0092019918003001e59800420800eb10363c48024bb0fc40012080018d0fc178804e0ba19400ae0801115295e808172067f8c0590,
  0x8001b11ced1481880802f41002e4c808208034af0463f8814a08004b127be14800602f08800aa026b6c00880855ced000054800e08000610c4dc880660830cfd000154801e0ceae00040080c775003720804408b155f0000588066080e00500085480c60bdc80005208000ad0d1a0c815e080349d000fe08010080003d08000c505280100082b26d0004c1f924800cc08003ad03a74081aa08bf2c00d8327abc00120800515bccad8800e02419c013e114e00005e269a5401f808060110220448032080009d0b0ab08006056e6c0030080a079000b3c801e0363c8000c081a1010000b0803a08000b508000f1117415019a02c938024a425f1c01fa08047b1000400800a08004fd02577c80507beb24007608000a308000bf1546210024081518d002208800e1610a40012080463d000578801c0800a8b652260801484d2c8011e01c9d400601fd574006608004bd00501080384ea940016e,
  0x53f5840034080048b0097d480420ef3a000020b78cc004808000f10bd46c801297a51800220800d870551dc803608003fb0484f880662979e40098294934000a04cde8002a0d56540032080650b000250802208024dd0011048002020be800043f62a0005408025f900148880ae0800151012fb480300800239074e148170596174000c0a048690000148016bf6a18060c08065f301ba8080327dd14c00228b0b1800300803e050027a88008085a6df000028800c08037ab060a70801e1517b4002e0831553000138803e2e06e4003607ff10000607100c000419292400f6081e4750002d0801e0802d9d01a07c826c0808065005a1480040803b810040a4802c080107904a62480600801d39027b2480220834cff0000d880320cb1a4001808003e5005b34800608052e5004fe8802a02edec002a080685900a850810008001f302a0f080f2083365f0007e48208,
  0x80010d080011538437d00223ed570004201af9400248954ac00d2b2ed2000420d43dc00b60812bed000170800a08022ed0b30ac801a092468000c062890007808003fd558ca08030026c8000720b6ec400baa84e58019646b72c001e1f6ec0075c6d5d98003e0802c8702240c806608000bf013b40c012081cc8b00166c800a0800805006b588012085b0510000548002a03160000447d3480006090b70f00003c800c08002a108005bf00992500aa0800ceb1da0a0800c01e268000a49329c00cca80c24003e0800f2901c160806c0808d37000238801808016330db5c88066080120d00103c8012655448000c0800e7119bcb08024a6f658000c08000c708002e7083f51010683d75c003062784c00300800f5b003264833808028ed00775c803605af5805a603a394004c32940c000208008dd129d6080520809bbd00075c800603b9700032,
  0x802fc3007868805208002816932dc804a080dabd0041e080cc087d24f00008880100ae46800260800d875b583c804e10000352623c0804808025cf000bb08096080096b002b1c804e032de802440804bdd0005a082a80802a01014b908046054a7400e005450c001c4f9ac400e6121cc00016023c640006080035560fb588012031b8400320800161347900811431b1e800f6095a07900001480a205fc78002821baa8001e17aaa400481faba400500803215000a34801208002a1061d9880760800107251fac8102080010d0176e880380a829a300000880100805a290009d8808a080bedb001bcc800e2de608005a0801e2b095a5c817a0800223109af0859a16ea64001e08003c7007a00801c4df478000c0804ed70160b0801209749400060cee8000740a58180022074c940060166404001e532ba800120800071233f0480307a1cb40080,
  0x80045d020680801c547c98004808133c700046880a80299280032080067961482480c0080038f0750ec8030040ccc003a088315b0000308048cdb3600026052edc000c229e1c00641ea5b4002a080006d0b0460800808000e30104f080040807195008a78800e6f4d9c00040b69dc00bc080006d09ec148066050720008238793c007a11f5e800b8080800b004698812216cf5400109187a4003cc4b72c00e0638d7400ca1051f800b608052ab008cd480961ed03002c408062fb016148825608012b3001fec803c066e34004207e24000060800829001dc4804808043e100252c801a7b7d9000c001c3900028aa9a60010e10ae8c0002102800000a0800b1b9e309480200800463004bc4819e07c21000a00801bef1226d08018029700000c504cd8003c019ad0000608000b5124b0c8026,
  0x8004e1003e58803008008831b2598804208008db09876c801a08000e5048530808a0802f83041c9c8084255d3c00c00800a8b00269c811808a68400ba08001e70157b082de8a67e4003a473100002c08b755f000038808a094dbc007e076fa8008e01a25c000208003d704e898800a0a98ce700000c8014080000d16a97480520801297001de8801203e0dc00f20800c0b05f8f081fc0812ff5002568804408002831a85108072080602f00158c80461016a00012033294010a2c62b8004208018d10023fc803a9171f0004831c9e000142f3198000402c0d000e60805c2900508480f662ce48001808001df0b5438801808090e900ab2880761049c4001e01d1f0008c3360580228029c3800240800c7310a8c085928ec014001a08000fb0b4c58808208002a10a73dc801201f440000c0800ce50161e88054080010d66ac808054084bb0b000378802c,
  0x1082400084080098f0081a88008019c580004080007f080036d05346100300800445007ec0802008000b301490080960898047000034803a080028d08002e70064e10014be1438000a5c44bc0060080230b001e248060080ebc100072c8074057f1c0046993810001ec15444001207281000600915ff70000308030081829300051080481c9aa000120806a6701995c80321517a800c0080068300317880cc08036f700188081cc0800fb5001038813a080042d0afef482b0080041b008d54802014a01c01aa0802443047d80800a080678500045c800e2c4a300024081cd83000328800a080da3f000cfc800c0807ef1000ec48062449d68000429385000260832ea90002bc801c02523c0042144168004a0803703015a64802247901000c008000ad0800199152a3101b2058244011208013070022988104080123717ae6080940805e130081d880140801b4f001630806404b0780248080564d0070188178,
  0x35820001a08014710020ec800608023e3021c20811276056c000c082554100012c8020080149f002b9c803a129210002c04e65800040800cf70786f08042080358100ce4c8026c02cc002a40dae3800600f55f8001413d830005a45cfbc006a0800923069bb8802c08027730016f080b41b6008006a08024f500c7ec807808248390000b4800208005115aa880805a05abec001c55422c0008081451f00016c802208012531e984080440813e8f0002f8805a084aad1000064817207986000200820e15000da0822824fdf0003c0806ca1008788804003b4d80024080c7bb0013508078080023b071e208068080a3db00059081fe3687f404bc08095810011e4800a083d0af000348802a06756c002a08000a70800133531661001208032cf06539480300806751009a74802a0802f57004848805a01a7b4000202ec3000400fbcd00002153d94003a7096c8000c,
  0x8004c7031268802a78ca9c00600c7c3400220803d1f0009f0805a081564f00036c801408006558cda9c8034080040908006bb007a0500060800e3b003c0080d20803dbb00b43c8018080017f080026501b4bd005a082f2b10005b8803c08006cd0d9b008024193db8004808026ef077a7882ae1e1bec0088d3f74c00f03bf5a40270993a7402d2080240b002dc8801c0802605001da0800e339e3c004e080007142c1d8804608197bd001554803001cb6c005c080028308007270079f5003ca7353c002a08003c70800469012f29000cccd460001e0e305c003608eccc9000068801608bc0b300003c8066080040f0800679006e4100c6080022d1fa4b4804a08082430005608024080022315f6f880fa08018ad02268c80c8080260b003d7c80ea11398001720800dc700441c819413d70400a20800cb301487081f20801d530008b48046019a40000e08179b90016cc80280513fc004e08000591470a880720a34c4027018ab0c00ea,
  0x8002f900765880840827a570002008376080008b12e364807a080102b00232080c401a9b800843664b0002c08065b90085a8804c0800137031ce080200719e0002a3c872c000408018430502a48006080485b000e28807e057c9c007a4581b80262080163d00498c80f2080402500a8e08004081ff2b00040881260948f3d0000248080bfcaac009608001b1010ea0821c419768003a0800c3100e88c800e0a75815000008805a0765f4004e0800eb11439f880460896b1100003c802c080028102cb34804c0aea7400bc1e4c9400100ae41400360800833004428800c081348100177080300b89b000484c6bc00018080063d0050108150080016f080023b00d891027808007c305a08080e402271800700801c45000a68809208155d50001fc801608002410092b8800e108c6404a262a6d8006c08005ab008790801a249cf4004602a450002c08039e5001898800c0802d4d0357a0803c,
  0x1637d0002a6ab5dc00260994d000480d14a0009602d0c4001c0800c6d010f2c80020800b290104a88046349b9c00843c2a3c001807ca04002a0800029080004f14dde100fc080f20f000b28801e09a314001e080006d03801080b40801273395748800c0800db709f0f0813416940801fe08135e5000b1481ae0824a250000908002426c5c005e0800f4f13aeb0803e13c61c003008e34bb00002c806a2c8c8000320800aa90042648004080144d004fa480546c8e2c002498fc3400062013d8008a080bf710001d4802408001df00fbdc807e7b684000501d16a000220800fe91b11f4803848f50c00820801ab114a0a88054080045d0426c0807e080eb3f000624801a080103f00181082100217900040107550003e0801343054a3c8046080052902bc98801208000a7080029505afe5002a0813369001110801a080e567001144808e0ad6a0007e09ff0c000e,
  0x8003a90431808054041e7800840802d65009310807ebe33f4018a0800f290377408012080250700f69c8014080098500703c801e068e18007eb45d94000608008f50495b081301fb09000720802c590aea1480a80803001090dbc84a4080aa8100b0dc81bc0802eb10846cc802608000df080044f018dd1000ac4aff4000204d8a80028736b480024635fa0011c7a49f800d2057b9c000669da3800160801855007b0c80368a31e00032dbbd040060082654f000c1c80480803fcd0004fc80428634c8000a06e4e4001e080007f08001256f7cf9002a0800137080051b01746d00620889c0005e38622c00bc36329c0630080dc6f002e94812c047dd400121615d0001e0801f39000784801ec0135800160801ec712414c80e00805597005d2c8010080018d08001c909fc6d001e087c900024086448004e0827575000144800c089c30d00003c80b4423894001e,
  0x8508d50000ac848c9a567401381eb114001c3b53d40030080244d00b25c800c080184d03f8dc801a080562f0010788064080003b2fcdc08068180001171ff308114dbda7800040800251080052900b94100d808087a9005430800c0800d01001ab8804e080296f000aa48060081d417000114801a082668900011880220935c2f000024803c080224f00294c8024080008b080010d30744d002a111f300008080001308002c514690100460800097a0440c802a05cfa00066080bc23000894802408005cb019b5480b601a1a00016080c065000d2c81282fb5ac003055da8c0010067fec00366b92c8002c98072000fc1181f801e6396b9c05620800da300f6d8803c08018eb0a80608084c4a658003208012d11f372c80040804ce10161f4809207a46800120800cc720512480040666cc001e0267600002080083f0020b480221adfa8000c076980000e091a89f00004c8046080fff1002358802c,
  0x10634400d2081025900343884ee0cebe40226080005908002771a9dc1000e0c9c8c001208001cf036e808006088f4c004601fff8002a0801de1037e9c803608004090039488062163f9c0010080683b0003cc8050086d7c30000d48046033ac8000c080000b2c4c0080200805539000440801002b32000200b87e000340825f3d00010880b436c930005cb3565800a808025ab000cb880a0071aa8005a080151700117c80da0805cc90092e083ac08000655809f8813eb5fc8c001a0810c330013e88012080159b1b116c80240892fed000044806608012bf0a406080660801f010007b480160688c8006ea6fde400c608018df0365c0807608ac2ad00003c801408019b105bf04806408045e303537c800c08012c100324c8030084c33900003c80da08009890429b8802e0800e871b8b5c805427570c00182d2934005608006f7013dd881ec080060d009380804008000670d4700803008003cb0254a08056,
  0x5b58801fc080139f000b40803c76234800a8024f48002c08136430018a0802e080a56d000aa4800c080fc790003fc803208b538006608018d900133c80287336d4003e5319d000900b177000ea027c9400665663900006131ec4005808010c900144c80c818655c00240bab0c00240800709064f648022036b100008777940001e059b5402be3a754803d821a4480070059da8000808087cb003de8805208000890803f4801e28b88800480808fc9003e288032419a8c0064a44cfc004e123270001261782c002008028510324748046daebc0002a1f2cfc003e23675000600800985d10a10819e08058ab009fdc801008001d30208148030d16e440018584c04001a08027530241108010080022300d8f08012c791dc000c09345c0030b772b400120413700012,
  0x80041b003eb083040587b8000ea822fc0006079f60001042db00002a917d24004208006fb02593880060802ce1052f8c801e08000ef02376080685b2c1000c071269000540bc9d800040802ae3003f60801808148310009908042080015b0105e4801a08008ef0e55f880fa0800a9f0078cc818002508c042e0b0b18002215600c00561b3418003608020630049e4800a0801aab0042a8802a0808d5b005e44803208000b5057e8080120b7df69000004801672e0d000621431dc0136080017500f30080620808cf300763481b08704ac016008045ad000b1c8006080704f000c30803c08005290720d8801e0802ccb07b534800e080832d003dc080361dcf7400341c2654001e0dd1300018080004991d40082520800f4305177482ac0b862c0030080016700bb4480140803a6d0102d4801e0800199413fc0803c2f88e8000c0821ae50002b0801603a20c0026,
  0x6fcc001b60ed32400f608185d10001f880e608150df0002a4804e027d00001208093e5000e24805e2d6a2000563a32d4000abbdbe0008c258d4803a00803ae500100882786a5748005e08001616b4a5c8014080f2ff00022c800a080028d0147608008161ef000300b5630004099cbd00018060c00000e08000b50d40148024080020900c9948054260cd400c4060bc40020080174126b02480c016b334003a269c88002a080071306f0fc803c2220b400300800c2500b3c480480800ae7898b6c800608020fb05097080200813a990001908154080346d0372a8816a0cb11b90000048064082f59f0000fc805608001191c97c081600ac08000bc4c70d803525a46bc00540800649120bdc80200562dc007608007452160f0802a08014b1119a3c803808009c71e49ac803c0802ea50007948094081a23d001a94809c080e003000ef4805057a4ec0102,
  0x800b5d05236080460adcac02f6080064d006938800c0801fd3092b70800408002f94f53488020021958000a080115f01944c802a5cc52000200803feb0147208028022530007e01b684008a4668c000425bb00c00780f2fac00ec0816ebf000514802208039a103b37080180f2e80005c062c780018048da8000408012df039ab080203b4110003601b23c005e11167800560800e2102bc54800a08f9e800240802c93001fe080081a9d10014a19dbe401320590180022b5ad840072095039100003080780800293c7260081e627ff8403ce09e1877000008802e0800329080050b007efd003c080042509855c8032080016f323060801008001b704bcc0802c18a0b8006a220e3c00140260a4000a08b64f7000048805483a33000020427ac00041621a400380822a2f0002e480300698540084233e940046,
  0x80060d002b908076080189d00a134801e080073700e1d8801a1ab1b400240801025311aec8030080bc6f0030a480340f4f5c001428f75c00420e46380070080018d00ab48820a1af01c003008023ad000b3480020801e2f0681808036763484005404eea40030080e0b7000f6480180df10c000613e0700054080028d080034700dd09006c055ab001ea0844537000054816a0a82bf3000008809c13ef7000de44c6fc01a21f6e900066080445902bb3c803c8009dc002415dbe4009c0503f40014080a23100e2c4801c08002d701350c8050172f9c000c092c9c000a0801d8901878080260dd29400c4080049d00354c819404277c000c080481300dfdc803c1b0d04000a0800acf0101a080aa24be1c00c6080004f06cb00804e64283c00640e2d4c000c080302303108c80420bdf00001e2728a400140850dc043e,
  0x4021c0024b6b7a4005e080332f02628081380800101080010d35145100500800a9f0652d080186ecd40000a09a0a4004208105430000d880321291dc004e028978000608001f700d4fc805e08000ad0151e080320801b6b0b023c81023a7708012408005d502331081ce0800239be2edc82ae1d756802be080134301af9c801e0828adb00008080340807af90004988012080021d080044f012c6d007e0805ed9001818800c12a7a0000208102fd00291480485912ec00420805fe7001108801e0800b3f010ff4802808003cb00a9ec8054cf9f6c00ba01c020009808011fb003c10800c0802011005038801808008db04bbd880b827af68003e0801727000ee4800a2d4d88001808014b70e6ef880600839db500004880da4a4884014206d680006c071148009c08043f100123084080ff9600014518498004e080f1750001ac80ac0800b99003a5c81260ae618004208002dd005eec80c2,
  0x8378f1000388804608b3b6f00002480960806dcd004c20803c0804133044bc8806c0800e71059010800c0801237023c28802a06a7940060080166f02808c801252908000020802e0700e34480528b6638000201e5a400040802861020cf48042271ae80038022bc80012081e83b0003ec80040801ddb02e38c8030080b65900047480540802c39008664801e08f4780054086b7c50000c0801e0201e4000c7c4d54003009b458300000c80020800fad0b8df8808e03060c00800801cf9043fe4804e0804e53000a30801608010f30e390480026c9aa000d008000590b5680c01408000c708006c502519901b608058f100311c826808000c1080027704e27d007402cccc00a208059b30164f0804c781bd8001e080089b023c7c800c080004326af0c801402065c002208005bf007e78808a0800af101620c809c080008b080044502472d010e0800bcb02ac9081b808db5b3000040808e09b244009e0a477d1000008807008040250080e88002,
  0x8039dd0034d08040a952d0000e080662902159c806601d998010c08005098297d08066080039703a674800c080213500c90c801a2207c800460801b37002fac827208191ad0000e8803677c474002e08003ad0263a081e6080089f0cf24c832008f35ad000014816c080029512813c804405f96c002a0801159000e20800a0841e1b000324802608013070d54c0803a0800ae5001b6c800202e258001c08000a703e85080c808005ad27380080340802a9d038ad8806208001fd00d30480543df6340058080e5a50004bc806c290e8c00cc08093970106d4802c094d14000a080075100e8e080566ec4ac005a0590c000960d8c4c006c0800eef00dccc8016064a10009e08004935d4004818c080011508002b306b5f500f0081ba7f000194800a036708001e080016708001a304218d00060800c7300288080900800a75006d20803e8f215402a04c24c4001c080475100cc24833e50ad700004080a80b0024a88008,
  0x8004c108a7b48018080048b0a5e3c805e08001eb00b0a08006080003b071454800e59c2580060081caff000c6880880800c8900acf882ac0803c1f009f30814a03df5c00d20807bc7000a688078030d3800141f6c40006a0801d4b00b0f4807802ae04004477666c001e247118002802c238007263e97c0032080025f032ea0802803ab30003e08059ed00ad4480249e3194002a08046a9000bc8804c0807beb00e16080e61597f4004c082b9bd000204818c080259f00369c80620aeaa0003c7359e8004805c288000c17d340008404647800c6080015d011344844a08040430003e8803a19acc40194230d94003008082f9000244800c0d1f3c0082d569000030080006508000a30410a10030081a4dd0000c08032031ea400160800935011fd0800e122fec000a7aad800030080112d0161a0802407b55800ba080006b117d14801a,
  0x493d68000408000e3015330808c0800fb3000e9880520800dcd044e2c82ea596b40009408035b7010548803808017ff180dd8801e91d5f40006080134929de208016080e2af00194480e40800829006b9480445c6e240016080069d00c37880300a7bc800ec080005308000830e690103d021282000662f76cc001204e750003218770c005201b4c80024082ccd7000120805c08005291c5db8802a08c02c004806748c003c0802543001cf480960800b152648e0804203e044001e08003471603a0803c3656c800e408008cb0376a081140800aa90596f88004020730000c080002b080083f071869008a08006170046d480fc0812ef50006cc80d40df70c01ea080187d0020708156083a1cf00015c8038b7e47c000a1d1d2000fc0c52c8001408d1c0002e152f64002a080001f501f90811608036cd004a44812c08012231d72b480ca02677801c447e5100012,
  0x8e6cc002ea3e8a0001e084819100012c801e08009eb0028c8808654d6dc00a008007e10094bc80ce0800059215c00807c0803aa9054cd880bc08017270152f081b008207fd00169080280253e0000608141ad000c6c807a08199390002e080240800e17001558802a08000c10800805017aad003a080004f2bf5f0800c87ef8800a2084d5c00440802f510005b4801c08003e500531c801a080044993c080805e4fe81c02340818f9b0000fc8152098558001808001c9053a588024c8a6400046080006128242c815e0802c090578c88016139ca40006080521500c8408506035dbc008886def400d205550000625a095c002a08000c702d758807c0804c21029d30807408030c7001dd8802a080dac900083c800c18b1c4001208a0bbf0000588046080036d007af480060880245000120802a01d31c006626934000020463cc01261597f001180809535001d4081d008005150205a08024,
  0x800047080014b29c2b10024890c2800920800ad943360480280bd27c011c08000c7012e3c810808001c900cb1481a408199a50002b48042080a3af006200808a0801b4f0011248010080abfb00063c800608000a7080017b02304100060817a350002948072080065b560910803c01def8004e98ec14006e0800293077e6081380840159000070800a30ce7c009c04d4cc001208000a308002cf025201002a6f615c006c09806c500000c8048080021d0411cc808a03da10000c0e1258003e080068502800c802a0805bd50003f8800a43c314001435b2bc019e31675000460805d31001104805a0808911012e1085002ba5300018080ae610001a0802e08001cf071904801e080016f0800481016429000e422bfc00245a775400700801db70061448020025ec4005809ed5401940898ca700002c814e0801253003ab08006857ea40074106ef4005809e2440002059b78002a034504000c,
  0x8002b302cc4c800c080075500644480800c32540046080471701af28806211894c027a08003370062d082040c9a6800c2080232906a12c803608004cd0bdaa8801e08012bf001394802a0935080030c098c80028080552700b178800602daec00d808014a10041dc804a0b3f1800ba03b95c011a342080009c080016166c388804c08006492e24b0800608f334d00003c808a0756f00344080364f001708801c4dd15000420800ce500165c8002060fb8001c0861703000030800e08007bb0201ec8046080221b0044b88038080dd150007e881240816d35000c308002080017508006fb00fd1d00420800d2b4bc458802e0800043080016706d38d007e0800971137a90835c0803be10399b8800a0803c1100911480260818f9d0001d881860886cc00100801f85000da4804e0e8d100078100001dc771008044333bc80036034f540030358ed402b208083cb00123880dc08006fd00a7108024080020b7da378803c,
  0x8002c5033a688086044b64004e01e290001e0b5c240372b011900036080177b005f44801e080c06500038880420c938d700000480e202c4c0008001d5c002a0080041b08e58080463b5a4c00960802e1902cda8809003f588001806073800020800acf16e70c80ae2ade58004008006550055f8802a16317c000c0800ad900186c803c04ad8400602727e4005a080ec210006c080360803f59001d1c800c8287d4003c0805bf300060c801a0dcaf0001c08003f58812c882be08000472637fc80f80800233035824808e9532b00044292088001808224b9000148804e0801949020fe48016d11cf000500fb6f000420800cf171086480ac0817ff9000a8c8002084070f0000b0807614571c00440800329080033b0056e5006a0da35800380436e802fa08002cf5c2abc80781d1a24001224df1000ca0800c31002004804408114610009748034,
  0x80026508003a10066610050080d5df002d40802406bdc803600800dbd004be880220868d2300009c80a4a5f004001c080114500729c802602fd38000c08005cb3d7750803c028ac800220e4744000808b40fb00001c8028083a35100036c809233fcd00006082306b00106c8022337c80001a08011d111e4bc805a081d3410000e8800608281f500062c8016081180d000120804234e00c002a079e78001e0800bfb00300c80361aa7e0005408018d900361880c008002bd0679f8803c31e84005166ff2dc03fe16ecb800b21434fc000808410810001f4806c2ae35c0004149124000831b76c003608107290017f880040801aab0ce340804a080013d149884804608009fd005520803802a05000040295c8000203619c00063504f8005e080045d106b9c800e080058f007c40802e0803cb502b9a4800e369038002808011e70168d8805c080353b009ec08064,
  0x3ad55000600802d1f04e69081402df290005808003371c74008026082591f000064804808037d5001e9481060ba2b8003c0800a7b404ee08068086d5950000d0809a0800f07004a34806208581930000c8806c0802777010100803c080130d259b98808e1028f400020802b69002098800c080137b024070801008027350089d0808401e858002406d6e000ce0be83bd000004804c25a5bc02d8084536d0000a4819e08070ed0023c081de080002b06e58c80140807e67001c0c81b0080040f0482fc807e025780003623553400c408005ab2872a48050022ec4004008003fb01ad0c800c0800dff667c74801a0800b470f28a08048083aa2d0000d0800a08020690126cc80aa0801b6501c0a8801c47a6300012051b4c002417d0fc00120800b3f008be0802405860800200618c8003a080050b00c9fc81083b1054003e0d0718001c080235307c4a0801208004190e72348552032d1800fc,
  0x804c990005ec81180801da700d4dc830263502002e60864afb00003c8018216da4006880606c003c03ae4c00240802bfd00070c803023e0cc000a08000c1273ae0803e0800397464d7c804e348f6800162e16040014084a1c100004c8006080157d00a02880a00305e800140801253002800812403f738003c037440002a06c39c004e46f770001a081851700034483180801ec7018de4813608023950a9380802a080be070005ac80500cfb5400160a3aa000780800c9100d9b080080808f710004a0819608188ab001dac802a49caa00036080158f1e333c810a4312a0006608001d3054bec80520803d43000c90806e0808699000d1c801e16652800280897aab000018802c08006fd034c308064081f29b000b28805408002a5006e408038083184700007080c408004c7003528808a080017bafa40c801a081f18300128080460885765000024804a08000a71593e084c003d9e00078,
  0x80227f00163c8046080401b042930800608001cf179c4c8098c3fc3401502b8604017490103c00be08001b79dcbf08002080008b08001391ec46d00280800b8913178480320800905cb0cd8802a5eb724002273d7c00024080f529000978801a4129f4001608a951d0000d88084918690007e1343f400180801bf7015ec480180800e6b11ca6c80180807195000a5c80c81acaa4006cc16c040052080020b048e58806e02f20400287aa204001a04ec880016080002507577480440d2554006408003fd00465c80de08004630050a082ba080c3ad0001c4821606b0c0015a08c1b91000054801e3eae70001a08000bf08002bd016a25004c04fd1c00d2080044500e2e0803c0b5c9801c208232c70005dc80140802c810af85c801608000a70655b0803808033f1015020801e08077a70109e480061a6758003008101890004588048080162500161880042aace000b408008ad0198a88032,
  0x818dcf000798803e73a104000a193818000c5d70b000140802e0d053c68859808005c900d008810a085021500008c803a08000593dc53080200807597002350805e080af9900bb8c804a1a7d60002a85c8ac00040800ec321d9bc80cc7b47f4001a080033b005be8802e08058550024548008a2700c00660800841044200800a236f040080080069d00454480f60801d2318d90080a00c2ac0002449b85800666f37bc00428045e800061d5d4c009e0803c7102566080280850f53000210806008006fb0046b0802a080006d080024b02d0b500122616a80042047544002412f8040014080028308003ad0280dd00040800abd011a3c808a0912def000018806c12e49000146de1d8016808000592ce7c8833c1ba700007008004fd904b60802c08003730096e8804c0800b9b049e308012085d33d0000cc802a08025d90598f8803c49764000c00800e090474c0807a679ce40078,
  0x800949003d408072080dbad00571480b48491dc000a0800bdd0091e0800e02b5440070523f8c00184b786c009645745800180791b8000608395ed0002dc801403580c00be63ea780006087869100003c80300835a1f000504800c08007d300c9cc80300806e750008c4800e08022310f84388016080155f022ecc803c05a57c001e9e4a680006747804005c080141b002374802e0803b21006c7880fe758ddc0046082c6a7000420800638472c0024032e5c001e080003508000bf04941100262a4304003401e90c014002b0cc025801a47402a4080146f03ba9c80c80803d3f044b24800a08003f50d50c0800802aaf0002a0841fe700008c80640800f47003f8480120ab570001a080025f02cc5c8042080023302fa5880040801a0300351080ea080008b02e5e48038d77d2400040803103021564803608026dd01a62880f00254e801224c2c94002e,
  0x12792800100802a13070c68835a0805a0d005f9480f81c447c001c09915bb00000c802c06a8f4001e08011a5004aa8800a0800191365c94800c07200c0038080dc93001acc807008001c908001fd059cdd03e408009f500ef9480500800313184f9480520800083043bc0803203d32400d208009e30b60f8801808017b9007f8880727ce70c00420f15a0003a09d074009608002e701cf80803210f15c001c04e354004e0805da90011e8807e05765401ee2e5250040c08007e104bdc8810406a190013e9b9a1c002808000a302e85480304aa54c002a02feb0012060c1b000a8c57cc000840332e8002c08004c70602e080220ba834001e080021d024060801405a308000603c674001e08000650800269047c9100060c1f0c003c06a87400a2080049d09944881500801fff00102880100dccc802a20d83dc0028096759300000c834a,
  0x800c0b05bcb080c808003b91bcf80812c3c528800ba3488a404fc97518c001e0343800006034404012208000a703025080547612d8005a0fe83c001c0806ee30018fc8078080b3f9002c0480300803a790014dc802a59cfe80012080051b049c8c819202ef50001a08001eb0360348006046d30002e08037750052bc806608f586d00001881220804c73001db480fa08046790073b0800808001a5b1080080ae04d614001e01ae8800221e27e4002a176010003608004cd0168cc819a0800d0f014b3081b60ccff3700000480a288d980001e3fe78c005e0808d8500211882a808003a10084688028027a68004203bafc000e0800233cbe7188090791138009408000b508000c1021c0100a408003d101ceb8807c08016451218c08024329508003c080178d15f30080080800e870c2ed0805808000df029040809846b410001c0894373000078804e081230b0027848032,
  0x80051100648c8018128fc4001e08000ad0bd1f8800612b484001408012b30010cc80303edc6400062a467800ea877804000c0800a311f1954806c0e266400042b7f04006c0800337021bc480020825a47000110800c08015bb17d6e8809008030fb0011c8803402625000f80800b930602608040080267b0e00a08062042824004839a67c00340a0a4c006008082850004ec809e01d42800880802eeb00a8a8800608000950203dc822e080015d04791080920800b15003f94843c080524b0235bc8042083b98d00033080360800d1f0d4a3c801881bc64001208000e903a890800806d9000024080785900a5e8805a0dc964003008b7c3b00002c80580c0e04001e878778004e084d8fd00006c8006080949f0003908044080075100edc8806608019db03499c8006082f0e7000050806cc2366800de7b6574000c368c0c008a08002a502599080520802e2d021864801e,
  0x4b60f0005a08023090708e4807808948e3000024817a08000e308001cd065b0903b008000672006c88004081d3930001508018071a00000227b4f400780801583000eb48060b00cd4001c17cde4008c78182c00b404525c001808106af004ba4802a08013f90530f0801008002ef032730800c0800449005b988012beff14007a362740001e0801a6b0033bc801c0800971030b4c800224e7c8007e080024b00e83c805e0806d7b0027f080da08004c7012d7c803c0801ae31d1f14803005bb14004808007f70065cc804e0800727016f788010080098900b0888072080022d007434800208020fb0433f080482ae3c0021c2fd728024a08463c90002c48552080079f138b70801808006410047a080bc08005cb8e6b28800a0800de703801c807a080157f0011e0801e02bd5c00100801c4f00af8c800c0d1a84003008006f735d5f48018d543bc003c04689c000e03141800421fcaec0010,
  0x59acc00080802dd30014e4800a0801db30fc090800860e5000052080003d080026b0abe35000808069f70138bc80581a703c000e080260f001880810c0806df700151880aa0ca15c008435966c00780801ff3007f9c809c5d539c002208005e7003060812c081228f0029888084080e525000240800808096ef004c708030080046301a77080722b6ad401cc08b82403f208001bb08c4508006020a940016084cff1000198804e08002bd00fc6c8030095d83700000c802a06a9c8000208000fb0845d4805a081a1f1000d10802e47975400543536f4006206ab0801ce99dda4002edaea70003e080004f191cd4801208b390001808013df000d6080dc0ed498004402a62001a208001cf07acf480c89c7b2c004808ca331000014805e08000b301b3c0800606aa040180080089f2ae3048080080b179000364800c0801475002654800608329e3000050806c31a2880004,
  0x54780012630cc24004804ffd400300ed0fc0084090d2e7000024800e543520004008011d7001f2080380800f0d001870808408030ef009038812a20ee84016a08004c107b200808e02e7dc030e77958801f80801bc5000d88803c0fcd60001e19e214000a0360f000069c9abc00440801aff00766c803a0800059057af880780516a8001808008ad004ea88050080aa4d000418808808127390019c8801e08009f50022ec80bc080abdd000fbc803403cfb400de0a39e0001408003b3032fa880248a6430000640ac24003c08005a732eeec80280812f13001854802408007cd777c0c81943cbc24004c08006c502ec5c86ea1aacc000120800f3100509480921a8b38000416acd000a4080377f0011c880660801c2d001ab48040028c8c0002080322902fd288048080010101955880601e329800280801843055908800e446c6c0034,
  0x1d865400160800a3100dd408012b1474c00060290700014026f78004e74a6a400281d481c00060802d65000630807e08011e71d117480f00839f1f00015c803c085371100009c813202ef6803ba0802b7b00711c8012080102553a120803c021078002008000f101a588803608056ff000aac800c0821d6700026c80120802b330572c0806001ac00001e0802fdb00b29c80420800af3006a408048081276d003dd080580800b57010e008072080042710aed482f60803a79012a30805a0374cc0010080008308000c107f9ed001a1299e8005813dec80008080009d025378803408058ff000900802408028bb0421388092081751300082c831e0f9a480006080352d00216480780800d2d003e2c802e08000130800017120001006c08bf9800960800ed102361c800838bf9401fc080033b03614480564ded780036080460100223c80360800b470015d0805a04ca8c008e7adae0005a08066eb0006fc8036,
  0xda9cc01020c1f48006608000ef02764c800c5303440024080037701f50480547c02ac006008352ab0005b480121460c0002e0814ab3000684802408007db2b3fa4804e18780000380801d7b005030800608000530590ec807c08002830b1654801e0802a9d000f3080140800755080083f0024c900ea08023b1002f5c8004125574000c0801cc9009fe4803819e13c0016426228003c34c6e0004408005f30b9ed8801e0800c910026d4801208069e30009c881da08005fb00af6c801295b5a000307e8e00074e0800223203784805c3885c40070080690d0030e4800c08b4e7d000024806ed0d048000408005b36b3310800e73609c0064044334004e080410b000870803c04c7e800686d23c800280c8598001408002e712d8d0806c07dc980016037c2c00300804e67004f5c80080883cf900008c801c081c8bb00078c80960801d750097c880564e77cc0090,
  0x8044ab00990c806827b9d400460800d85003648801e0800185392f1c8012686958001e080788b000f24801a0800cf100e698806a0984b40062080fbb700089080460236dc005a080032b039b1080c608007c913c2fc801408153c5002e04800a11f6e8007840eb880020080f925000148804808002830371a880240800b8d22cb8080c0050900044a08005d10e9d7c814a08fd01f000028803002ecb8000c080015b00bc20808e0891b40096080265900c228801a42268c001008002bd080039700528d01040801af3001f3c80cc07595c004c0827f4d00041480187bbab4014a154a880024d753800044080062f0071c8804212f5ec0084030124001e08cd70000a0800aab3a98b4800c13e18c001e02d4c80024c51a80005015e0600016627b7c0084083489d0004a4802440578c02ca44c1f0044a0800c730edabc800e08943190000208012,
  0x80df2b001100801edc298c004208005d530afc080c09832c000280806a7b0048f0810e5c79e4003e0867ced0000e88166080090701770c85c4080080f72cccc8036b14cf8000208017e900d10c813208001a54dacb08018080042d013780800408011632f9a78809c0801f7b000840803208e8f1300001c8028627954002c08000e9080043f03083d0054080da5d0007c4803456f13c004e1e4638000808043bd020f088004080003b08000471c605100800bab9000301a6d50001e3177d4005208175e1001470803808011a5007640806608002e38976dc800c910d7400a64234b0001419b008007208023c9000bd480dc196efc0116021b6002143ca2d800301b9c48048608005150119dc801a03cdb80006080085d0036748046080052f5f1cc08014082fc090008988034080010708005d101cd7100ce0777ec002406d45400dc79cdc400143669d400220800065027ac8802a,
  0x304e80028083a8370001088698267bc8003a080726700468c81940a7bcc000408326bf000804800c080004908001d3032f65003c0804d9b00038480480800115080028105a72d00b00801c2707cb1c802243ef00001a3638fc0040083c4730002dc803c0800883002c0480086d9ebc000a08009ad147d5080a20800119080042700cdbd002608001671077a080ea19f88c0012084ee330000f88066350d3400420805e0d0060b88040080144d000d38801408016f90114d0801815440000b4080006b0263a885500807baf00526880a208011d70022748044087f76300007c82bc08001990178ec8006080030100b2088036080b40b00bae4801e08020e700c00080540801835002748801408009fd97d1b0801e022f34001208030fd03ef30803a08014b7236994801a0809b630018288004080013d080023301986100920804577026224802e08013f9004560800c5734f8001408020e302866080b4080f2570003f88010026f58002a25c164008ca46adc0036,
  0x800685014b18802a148e64001284dcd00004208c68009c24f810001e080041b180ccc800810898c00ca2cb050005430d54800240907e0002a025b3c003e040fd0004208021af01f00482c855d36400740800f5904171480100800e75123eac807222d010006e73b2b400460800a390467b880420cdc1401b8080062b00707c8370080486b0188dc8006598878003208043cf00530c800a08205000b404fd58000808089230007d88006080136d000d9480060801369282800801e083a7ed0000648016080006754b328808a3a311c000808000b3084bcc800a0f8fa000480800017227130805c08000a308002ab04cdc9007e1ca7bc002816005c000e1055500064b9c3e80080078a78006619eea40034220f44000608000715436488012378f6c005408493510001ec804ed87d40001808003df01fbf08014,
  0x92277f00002480142fbb1c00365be9080016221814001a01dd580018080ee67000218801e0822d4005e350910000208009fd0192bc804e080035f7e7190800a0800517002b74801e21cf6000240800e5701d2f8801e6dd7fc005408032a70006e48020080003b04630c801c0802197005f9480240800b4700249c81020800b1163be50805a0800af102576480120813685000348803e0425fc018414cdb404881ceb0c001864f4840306080b18002a06ca8400760c1308002a04095c005008002cf29b79c809605dbd800169fa11c004e080028d2d10e0801408001bb8fa27880580809a2500b4d8801401d020003408012411eade8800805e8c8000408002873d8120810e08005e7b9e2fc801e08003470bc0b88026080033b00f5b4802a08e1f800167dd24c00a80800595700d94800608002b3080032b010561000e08051a70019cc8030081a27300044c801e,
  0x93bac00a80800241028f5c80de1b8820002a02f994001e09573000480c1800000e03721400100787ec00302dfbac004e1f3038008608003b3757cb480420807825000398801608044c9012414801e1141b00038043ea0000c0800083274598806c0800cb9141dd0807c08000ad0189a880b408079cd011eb080b03b54f000363484e4004e0817a590001b88192349e7401d2080215901d3a081ec08046d300c37880085d722800360823cd70001948052086067f00004880620c1bac00fc0803c71022dcc801008000c10950c4803203b858003c05249000400802cb300d53080740932d80030027c28003408017f305190080320800a6f003d04805a0804c0d0002f8801c0808077001e90809602c5a4005608009350519b8801208259d900052c804c4c1a3c00f20800c7302a2d8847808030e5000e28824e030f2c001c5520840024,
  0x800dbd02bfa0801008001df0c69c0800c081746b000168802c057430001c2177280024080048b054690800c0800be9039dc8801e1b1d7c003c08003c700d4948008080187d000af48064b1f14400e004dfa400600cb2040016080020b007800805a0803413000fb4801e11de10001e02c574004e5c19d8001e160cd4001a5fcc6803b4747460047a4da06400423a6e580010273af8007a0817639001804801004c1ac001407ae94002e318f9000080803a2b006fa080d008012b514c580801808001610ede70807e067674004808017b911ccac8084087ccc1000114800e0ee22000161d1d5c0012036d500036080031d0087e4800208019810152608028080e789000330802408000c10173b8817c01a9f002b008059450003f0802a08003d100e40c801e080de5b00546080e02688e000420802b7b09478c8180037f0c0178,
  0x2488c00d00a280b900000c807805d95400260831c0d0008c0808408029e9000c3880060831f3700020c80160800e17006180803c080059f003048801e08042cb037e9c805c3d764400b4a8e5b4006a08003c7009ac88014c65210002a01cbc40102080041b008ff8801010783800ba086ed40086080016703138880dc08000613ea60080e408054610046f881a0080204d040138819ea404f4001008005bf01b62480606d13c4004408120f50024d4804c080020906824480024f3cd8001607215c0096baeee0005a084ad9b00015c800c057ffc00360801e2b008c888014d8cb0000420800aab00691c802e0801d9f001860802c08569b7000238810e080010708001b10e47f5043e08359cf000050836606c64c000410df94006c05a33c00da07e310001c0deac8002a0803c6b0004ec80260daac80040129618005a046d7c001e0804b130085688014,
  0xae4e8000c08000430d2950800a04569c005c08d584700001c80f406675c000e080050b705380802a080095511dbb4802408008dd00b50480b80828ac5000084801a08007ed00fdc08018bc2510001e022184012c080a62500085487481c5d8c00f6080275f01b90080680b66b0000c535b88007cd6d520001aa2aae4000a7e466800082982c800180800ce5003058804615f7bc0014028b1400300806f9d016ae4802208000fb08005e70249c1008a19b60c00620800251111c2880460801c55000c6c809e089e83f000020802a085b9570000dc80281523f40036340d1000a8103a400020048b00004e080110b008ddc807030105c0102081bb81000480806e08004eb08a794803094091c0022080002508000653f600100c608806d500015c802408af9c00741b9db40012091ee0003c0800bb90068a8822808024cb002f1883d0080868000e,
  0x8010fd2f9d74801608073df019098805c60556000ee08008c3012dec826008044db016ea480640beb54004e0862887000060806e6e8834002865da44016201b4b000261c3aa4001c08000ef03fe4c80560800463018280801e01c38400300805b4900121c807008042830004bc801405ee1c005427155c00d80801fbb010f4c826a0802597000ad08028080130d1114e08032080127101bf64801603687000684ac6000006080017b080050901aac5002401f5a4003a080023941491880240800061378510801e0806989000f9c8036081bda30005e8806e0296540052bf5608006c084f3ed000390804a081f141000d24807817ab2c05320800bdd020cb88128080134f00c938808808005a7030fa88024080018d01806080120801bc5004f14807e08000a71b564080140811e3d001d78802213e834001e0812bed003918800e08106610001dc804c080074bc18d5c80200d48640004080004f08000c7405595401a,
  0x27d0fc00f404b18c00a4080676f001484809408011ab005154849e060fd800fc01e0c000e00800029124880804202e394001e0800a7f041840800608016090058ac801208003fd074e90803c23ff480018055da800100801e2f0009488014081ba01000c208018080275500e230805808000a38828408054081e7610000d8801a0800c3103aebc807cdc29b40054081b6a30000fc82b403e0e40118ba77dc022a08008830025d8804c080a0ab006540808431a118003c03a440001a80cb6c01380800fa7023924804808ef64013e0284b0006c37d998003c08003550235c0800465e1e801923ed51c000e0b3fc800160801a7b0042cc800e0800dc91493b08004080340100de78803c2392b0001408001eb01f538805408037a9024520810c0801e3d01c90881380820bcd00013881a050e5680066c2356c001c080228708b5b480ea080004f45a8c0809e,
  0x7f8f4001008043250015fc801208078ad001c088014080150b006b208136082bd7b000354802a0824f2f00012082d608a4bd300003c80b608000e908002a10e4aa9006a0442a4008c2d275c01ce0800e75001400813e0801f0f001f9c802e0800c0b059118808008695fb00005880060804f49003ea4803c65d0ac0052080184d020d00807201e06c001a06c9f800820801367028c4480440804d51005084804299ba080046080033500c9fc80905a3dec0072080173303e74881e88ab85802320803d2d0014c4800c080de7700126c80780f50f4000608004810f7800806c093408008c0684b0005a04c85c020e08024f7002ac08164081e71f0004d880a20801a23000ca4806003bb940010776b74008c0d547c00100800209007e54802c0bedb40004055ac4000e53b16000661c7e8400be01b7f800180822c370000a880661d705401b00804e4f00480c8098,
  0x1236f80052820b6c0014080028d0415e4801208004553ee2e88048136f480016032d9c0032081390d000aa8800608231d70003ac800a053c28000e1c26ec01541000013c5a12c806208017f3004450802a257a64000a125c88007e08000fb0173f4805404f74c000e08006470040e880240800df301a24080100800f4f0036608036080184908f1fc802608127a30006f8807e08a044b00005c808423d7dc005208006ad00f6c080980805f77001c90802e080071f061a1c868a0802a5f000ba0807412068800120fb0e4001e29e3d800a264f2940030258704000c1c7cbc000c2a2bfc00160819c4500118880064b21fc00020802cb3001b88804c83265000e008005c930a090800a080346d02b08c801a8dae8800540800dd50a3100801c080e29d001518800c2fa1b000020a0fcc005e0805f0900f81081860803631040bcc8074080025108004bd00d1fd0018,
  0x801d230383b880ec080051705816081ec08001cd058018807608003cb67d2d48014271d5c010c08014b10041f4806e0800565002b4080480802c8700acd0806408051f5016878802667a2e400221c156800380b652570000088006080ac6100031c81120b65c8048c39bb20001a0840fc700009480100800e1d0384cc80260b19800058080e8010037508066022b9c018c080392500a0748090080388f00984c822e081a3710002d080786cc780001408000e53fea5880541494b0005416d138001e0e3e6c0010080fa9d0000e48038080ce9900107c80300804b6d00172c802e4f398000440620a80012080118119eb148072c7517000940800257017e9880c60321cc014ac1423802c6c3161c004e17e280000c517c28003a08011150027b480740807e4300046c80a608000d30281408036677694008002f5b400240fc98c01000309fc0092,
  0x8074a7006aa4802c61fe1c04ea08193b500130880ce172354013809cd9c0012080011b283e8880462e5e1c00d8080310305697c80086ebe5c003a0807a0f000f78803e0834bd700010c805801a16c02c60ec090004608011a701fcd480120800bdd04c8c08054106c08000803cde8006c0d8bb00028080900d000c6080325039fc00100800b7b09267c801a084f90d0002a8803a08ef039000054802c0a786c000a09201d5000018803e14f23c006c0800cf7089aec801e08000b539aa68806c15a5e000c62ea1f40180c27c2c00a808001b112cc948016081c2310000a8800c08018b300894080120808245001adc8186080366b007f508138080065b2fcca0812203717401b609ceb0024a08002dd59247c800c08590c30001a480124463a0005a080f60b00048c8050080bb3d00013c802208001a588d688802a08000bf0127ec8012070ef000020802c3906a9fc800a,
  0xd603800cc0972000014085c56f000098807e080164f002f44800449a1fc00c808085cd00310c8078080756b01797480181777040024478ec4002208064c1006a38802008072770088b8806c074f80008408018ad0071988016080035f27e5bc80622e58380004180000748a38080140805897001c2880d649773c004a3ceae802b00803eef0066a882d20800a9953f134804608199550004c8804ec54234000e062d1000f61000cc003a0800935033ed08098d23ac000280cc510003e0800cbb01522c801e082362d000f68802a0800b3f144e54801e08009a3644e5880940800301dae680801a080029300860c802a033dd80036080843b00100c800a0944e8f00001880500c5c08001e0c2ef4000a0800e2100b3288054080061f03fd20800e080051b327664800c087d42b00004c807c15300c005a6da700000c0800a1319da48802c81dbb00064087682f0001988042,
  0x802ce10173ac800627054000083a127000480811b2d004be080be0239dc00324a99c0002208a3e7d000024800c03285c00141530c40012080062b002488807c0a63e0001231761c024608191e10001b08038087d000676b2356c000c0e781c007208000e30391c8800209dabc003604a438002e0cfc24001e080019903a4d08030132ab0002c0801e6d002ba8808208022db000d8c801a0811e6f0010a0807008000e90954c08002080090700218c801e1c9f00003a24d3bc00446e30ec000609c805b000008801e08008234b808c8010080019101c9bc802ac7a958003e04369400060803079006f4080fc0800e2f1165b8801c080028d95bf5080fe7588f400e4082775b00007480d008000a70219e4804a023c48004c0258000530081e1bb000160801e16bb8c010e2a329800340800407010c208036092dcc016e,
  0x836544008c080037100814c80948465f4003804c9ac006424329402d65725b001400800101014050804808005bf02ffc0801202362c00f0377c24000a08001b10210488012080727100023480141a546c00100800e170931bc821821c76c01f60f696001c408045490004a88022080137b00330c8024cf7374001e080009717259080440bb7f8000c080059f00967080180d6e80002ab09a6400520a0998008408008bd53e38080180512d00036605a0c001e086a02d000138802408035a1000ba0804a0800bfb00160c808e02f1f00074759ec800120801d3f0b4a4c800408050ed0006b480800800ddb0105a4818a15b718019a0f186405da021ea000300ee5c00048080033500ce708032caf31c0012080955d010018803c08006cd01e3708022080006109af148026067360001e01cdec002408000ef02c7bc8028,
  0x8006234c62488030080060701a1a8802a08124b5000c9c8032080020902ae00805803921000fe03fdfc0042a5b5900052add15c01140807b3700761481b208000fb02be2085880801d231119b08010080083307e690801420c888001c371550000808e300007c08a1f80074080124100afa0803455f248001e01ca6400020800eef006d7880123f23ec004e08004e103491880282d6f18003610094400241000011714864802c0807f1500ba1c808a02322800468c00ac017c8c2024003c08044450007f481960e766000ae08268c10007d480620800095357a0080e44a64c800040431d00032053a44003a08001fd0117d8804a08025970042bc806c6932fc049e08000df4973f080280801a0512b9a08012080cf790006e48048085b5400120800265ce3928800604e06c003c4fa424000e03606800100800af3068d78802a,
  0x800a2106f6c880460379bc003c0811081000abc8026080226700818880360800b29210f04807e08001610170c08004080122b02ff288012085409500017480300983640050080510b0325dc8018080199913276c80120804db30131c0804608001f703765c802a01d160006813b4f0000c089775900002880300802d43007108802808005a710b0d8800c08000a308002830199b10048dab4a0003c40402800080802947002a58800c08003ad632800804c51d8d800660f675c005a036d08001408006fb2132c0805e0800233d667c4803c08009053ed96c81200800d55082374801208b16ad00007884fe0802fd100066c82ee080265303bcd08090085d257000090800635562c003e1467e8007808004b10f9e98802a4baa740006b3de980048080229101be188028187518002c6c24e0001cbf3d1800560cac3c000a059e38004a01c6dc006a080022d02eec0802a080021d444594802a,
  0x8047a500bc5880025ccaf40036080d49500114880100806cc7001038803c0af08000bc0838bbd0006f880be080042506710481d601fc6000280800a6f6944d080d408004439ae2688018080a6d5004f2880ae09cc9400280800281022e248026088f40035e1a64e40192080179b08c9a0813208001cf105d74801e0806ee3004ec08020080629f002500804c08018f50da058801408a6e83000040802424de2800e20801f4902abac8008b017cc0006b3a14800041da210001e12c894007a05f6e0000a02bdf400624dfb1801540800d852b4820813a0800a49005da480d808051f5005264817808040df01d0ac813408013df0728d4801e8414380016080170f00294c80f65fbef0002a0800737007674800c5c67cc00062c5d58002c080416b051ac0804c0811c800a2142e6c0020080b0b10004f4804044735400d402948c02e226a7880360,
  0x80220f002874809048b9ac00a880d4140008083de1d0004fc805e0d0ad0037802f1c003a4553d98001c08010bb134340801830c51000120802f5701490480260801f7b0227e0800c080035b3fa528801208080c9004a248034080020b00d1048038026774004c2e401c00080a7c2c0066049738005a98384c00420600e0026e01cb6c002001b0c400240800f5b00358480040801c33000ccc806008014e700164480de7e208800021899d4000408000c5080010725152d006e0df7b0002808083b10011408020164180007c08002f900646880ba0807d3b000b04802cce2d2400ba0800137506c48805808625730001f8804a08c18850000448142080010102ef8084ce67ee4c003208006ad09d180801e0800d69005324803603ed08005e0bd264001453d21400780800a63024e44800c08015bb00115c80300803463001ffc801008047b100a2248072,
  0x4dfcd8008a36f91400cc0800dbd02261c805a081ee110000b880700800e9b0384d8804e08068b101b39c825e080007f08003b304e9c100d4080011509c60880a80807f31000f988240adee280088147288003c08012d1025440803e6297d400240516ec00420d2878001079ff68005a080025f01e8ac802a080038b48a9b0811a0c2cac010827435c005c023d340030080075503676c802256e710000c0473e8004208366a300030c80260830efb000058807e04e95c021a109ea8023c01c220000a080ae0500bf1c8036081e715000360807e02163c00ce08018d718bde8800a0804f870112ec81700b7cc4022804d60c0022080020b080038f00948100300ed36000380801279009cb0801008020470010b08014080018594ed18801209929c000a08001e7080025f0082b100600ee5900054558198007808008cb005268804408006a34f12d0800c9c509800a6,
  0x7867c4003a0b4690002008064490107f0801e02f32c001ea28b48002808001b1012828801408011050043c0800a080629500078c806e0494b0005a030be4010c080021d3d3fec80360800e95003588822434d81004ea08098290092f4803202393800220805f1101223480060816ef50001688050c1e328005e08001d3153b3480862fcaa000a20800a930450c480a0080101f001fa480661f5210001e080035f02f4e4801a080051b003fe0800c08014b7001a1880407f810800e40c9fc000920e3b7c000c662074002a060470010601f344001e0bb308006e08002e700b3e480b20814ffb0031c88122019c0c037c09ce85100000c80aa92e0b8001e03bcd4002e01e000007a331d540024082051300030480040800d7900174c801e08000ad01878080600800233073d4081a608001af28f834802808000b30800265020ea50002080266f001ee080e4,
  0x8002390316b4802a032bf0002408017e1284ab8803c080144d005cf08016080078d01145480d2080058f0a956083b0166400019608050a100164480bc583c1c0066080b303000230803408023800060888217000024804a07bad80352080067f01335c803c7e027c002408ca9c000608000b50156d8801a028744000c080004908001513ae04d00a208003f50039e8803098cdb8001602472c000802596c000a080094d03253880c808069b50034d8800a08008290187748092080004703c490804208001e702c02c80dc080a3310005ac835c294ebc002411d9ec001c04173c0020082ea3f0001cc80ea020d08008201d4b402ea080028d00ac30805a08017d504badc80040df2cc0024084fc3300012c8020080016f1e61c480580831cd500099c800e080006508003d704a3e100f4080063d012e288144022cb0000808007f703052080120802b3f001b7c801e3f97400082080018500ce94802c,
  0x22e90001208003b9003ffc8054080005308001750319bd006e0806409001078801063d5a8008005fb28001ea54ad40022080c49100091880d4080142100790080100b8920000c080059907684880f0082b54f0001f88066026eec001a08007131973c8801c0801297000db08036080a74500044480506a968400be25c608005c0800ae7006df0817208020ef0639cc801a024c980016080022d00d5e4809e6099b001020800dfd0a547c808401c5d4003a0811695000150801e08812e900015c802a08000471b7920805caefc98000a35724c0188080479900271c80d208002bd119f6080360800e5d0023448208bdb75401100800a990544fc812a080b91d000210803c08054f7004008802408672e300015080060810655000d5c8012081b8a7000d80802a59cff40014080036d04a4ac8028080028d34a274803c080006708001fd2606c500d408003a90052b480160800133014cb8801a08023f90d1eac801e08014b1039e68805a,
  0x57c72000b42238d8006c08036af01e5a0800e0802821025dd4805a03ffb0004ca8c7f800720807d9f008acc805402172c000c0800f25006edc80320d511000120803ed70012c48022080006d05f6e880085f65b8007808004cf01f4c88064080001764b540812e07739c000608cdf800242e17d000120800b23001e0480e806f68405cc0806fcd00137c80662d7148001208007cf184b14801608051a10109c8803008311b300058880c8060f88016e0819d05000304804608001a301c3b080062a3b7c005401c77c00240800035061b0cc030096dcf900000c800c02196c005c02981c0030044c8c001e12b1c80018080047f02c4f88010666b88004408059f300f4908046080169702dffc800c24bea4000208009a91d159880b443bce000060800335439aec80227c9a100078088633b00006081400800af1154ca084cc02b9f8000c,
  0x80364d00dc18800a020244008c0815e21000acc801001c3ec0014082445d0000ac801017d0b4002c080163d10830482408813a4006a080000d0800301128a1900500800061080024b0908a900940800c61069bd081280a8bc0003c080107b003e68814a0624ec02227328f0002808004090f32a082fa0800b3f00204c803805476c005e0802e39001f80803808000a7081cd080820800c7700225c80060813cb50006008026cff104005808000df01de5c803e021058000a08057770007d4802a2f4c60004e7508ac00ec0809e1700a72480180adf44008401e9d40004080281b00707480380275cc00060b68f0006408024c5019cf8801e080007f080044901d22d00b408001912e99ec80fe0f81e80042019a14006402f2ec004e126de0013a08007db07315c80de55eef0019602943c002a08004c70c3450800221c73c00406abc6c043430912400b2,
  0x3698800b4046df000040359b8006c083310008608002230c58ac80d01b47c4004808044450007ec81fa043580004608016eb2a2d6c82ee08001070c29e882e21444bc003e18fbc80036080013d1a1b24807637f68000080805e2b001810801e090064f000014801e080027700840880480801297000ec8804608056b10036fc801a080d6bd003a78806008115b10040b880be080042524bde4800e0801645199730805a0764240064080c9d90001bc803208000e903f2b0800408002590141a8804e0ffce4000805920c005208007c9bb30c8821c037e60001406650801420804bf1000fe48188abce84011408019fd05542481cc0801505002ea480025604e00006b67f6400720800529008990809608018c70f3e5c8048a9c454004ca00a640278080b14d0014d48016027c000018080008b05a9f0801a081e6e3000bb4801c08060bb013d4c809608023f3003b588050,
  0x56280004e0801af30012cc80145e3ebc00f0080017f08002e3013995001c32436c002a0756300056081ca1500030480f00801f491041ec82e008214cd00033c80aa08017e9090bb083f0080108506001082560806ef90044ac801289bb00000608001cf080026500f5f500260bdec80058080ce2f000168800c08003b3003ea0800808010fd00a690805a08004a3325424801608030a30005d0804e440b74000c0974f4004408005ab01ddbc80a2448ff000580800013080025913fec1003e07fa8c002a080548f031b708004082d7010008288014451f40009a218de400f0100001f8d72cc810a205b380556042174001a080913d000398805808000970ced78800e24f8fc001006972c003c08003d1013464800c080071f3988d4801403af0c0160084c94f0003e481be0800959028bf88046080062f00ab24800e080d8ad005750801e07b694001008050b7018e04800e0cfef8002a1098740036,
  0x800e270012c4846e0972e00138137270003c08022390398c88018080066501b4888046051714001e0813a81000840806258303c000a657ee8001e08c82c000c08b4dc1000054801208020a1009810804838a960001882afd00078906cc0006808165b500035080d004899000180600600008029530002a080b7d30023ec8028080472300cb94801a4056c80058649968002ca3357000280801349002820841c080a7b90017c88018b1eb1804d2080018d010e84801a080148d02cc60801808036050222d080460819afb0002dc8038a1d7dc002a08001150f1ae08058080fe9b0008d0800c3b6208000e8172c400184e4e4c004005bb24004e5b85100020c07db00052082a9f70000548036081d839000660801a163c7c0010080051b0785dc8036080036d02e320803c080315d040c38801a08144ad0002e4804e0835413000328804c,
  0x804243000a9880241ba7d0005a24bc3400600800115080011b08513500261d9630001e0807dcb00144480a8339974007c080c71b00033c804e01fdd001dc1c1f9800f40804c99000c908164080682d0207b883840cfa000004246a68003c080001d0ece8080b60806da5015dac800a5d90000072a03a1c001e093d200002080082300314c800a115d28000c08016d9000ed0802610daec0078080015d1a287c809a08005810cfb40800e08006833ede6c800c09289c0028b8248c006c080025f080048100dcbd007e0829e090004f880320801d7108237c806008000e301951481c608000e3080014b0e33b90050893408003a08012cd00264c800808003f101174c8012dc14d0007008000bf225330800c08018710037f88008bde098004011b60800060800257285fb4801208042b50100f880061fbad4005629c9800048040cf0002e1602fc00964b1ea80236,
  0x800277012dac801e0800cb30051e880240818f5500038080040803ee700ba48801808099490001f880380bbac8000a08044510241748002084c457000140804008086f5000cc080620808edb000454802a080207d000998804c13e93000727310c400ba13b70800143d9690000a7ed95c002001d99c003c08005c9005aac800c01df3c009002d404025ed3c79004d8609f60002608001b7080038b040f3d000608013af0fafd8802e0604d4001440ee140010080079d998f04806808002f500f134800608002e35751e8803a08015c102fd848006080f821000108805a03c27c004a08003050350008082077784003e385b80005209fcb400c8080032b00ac0c808e080283f006390801221ddac005a0c39780002046b44000a08067df001ec08012085743d000054801e08016e50096608002080e1f70026cc8006080860900ce90810208002c53bb3dc808ed1d3f0000c,
  0x80022d2df7bc803202019800120802659060e0c800c0803581002e7c800401da540014081165d00111480060801181325ff0801c08006411814b88086138074002e0800aa901d4908002060cac004e056030002a1d5f4c00a008020ff002ea481b6080039703a1d083025681d4026e8877f0027e080116f001abc804602cef8002408000a308002390402610030080006508001a505a5414050080fc730007a08010080010f02e500801a06dda4007e39733000c008005816a50b0806404cbd8001a0be256d0000048004293424001a0804a1d0005088004082f35d000570802608009d9a3d57c802a0800b2d03a0d0800a0804d2701ffd480a804c3ec001808002d72f27948146080260f00113083160848b7d00003c8008080ffa700034c801603f048001423f8c0049008000476bcd60806e08005652e6054803408370c0120ba396c001803855c003802a2bc002808030bf0011c48014,
  0x2c27c001e0805afb003f70806c08001e7018b188048ab55b8004808006f1004558801004c5a8001a08004a900744480061000011546de8800415d170000808324fd0004008088082b849000150805008074ab000830806a080019900dfbc8080b88d34002e08004bd0035a08002022f24001c140fac00b608010bb005488805203131404ac0fc0ec01780800ac100414c81ca0804135004228801203df7c001208fc2590000108010080021d2205f0801201cb840002082148d000328807e080064d24feb480be08013eb0e7f90800c0800647002a78800208008db0148c4806a0800035113a00802658fdfc003401c584001808071630003e4800808089b90014a48030080f2330007e4805e0a4c100014499c7801087daf68080e070cec000ec30380005e05fd3c00240800b89905ea4805401e24c009c080067f02922c805402a32400661c6f38001e,
  0x20df2c00780801d530375348034089909500003c805008024b5004c5481448b645c0088080015d0133bc802a08000ad7983c0801e044c940006195eb8001408039250046908016080471700119480140800ed1001a548082080033b6031c8800c0805d5b007aa0809e08004937ab78c803a050d30002a08005b3164a54802c0beb6400dc080ae4f0029348086080eb070002c084560a9cc401cc0801c4f0025ec800c07d514004e027a0800361417bc0060d8d3ec003e08000ad0231e08028119e50002608267d1000e54802208019510ec340808a088824006c080064d0099e480380801127037e5c801808023c9000c348034080161904851c800e04381000120859707000074802a0801051004fe8803c08001af0fe14080223d722c00540502740096088e5250000d8820608020c3001edc813608021350121b082ba08044bf007a8c831c08055e70008dc805a08002c501fad0807e1b19bc0014,
  0x969efb000028802a69d33c0094080319f002d3c806c04e45c04ec0800cb500851481d60800199024b20802a30ef44006c0801c1300f70c8004080028700e3648020082149700073c8072080445300201880040800dab00aec08042080107b00ad64800cb8cfa4002608006170086f880647b369000a2080069d05823c8014086a1a5000064800c0800b15009cbc80120800971039c88803608021f1004b04808a08000531b012881a2080011b10962c803c57c90c032c08a7f400d208008bd003710815008003a10394f08048048800024c3a82d80088080004956d13880182b8e88001808009a30053b88020080c69700393880040800611027f308014080594d00d76880540802ddf01eb20800a080219700528c8008080016f00a424800408d24ff000054806c08065fb00027c80080801ba702b69c813003633c01080800b1b0117cc808408007cf00ea24814c080481d00fb3c8300086a93100010480d002a8ac01760800871004f908006,
  0x80fe750016508018080065b04f260800814b6d0001c01f098000c8ead0000621d9ecc007c080040908004d500bb5d00fca24a34012c069804021c080020903b1548290277cac003c080e97b001f7c807207c0400024080001dd75bb8818a0c3c9c001403f17c001c08053f30037d480123818a0003202fa9400160803b5900117080060800cb30075548014081c5c70010948066082d2ef000230800c080124706e008801c080071f256980800c08583cd00004880f8080179f04be38800cb5f6a000483279500100056c70008002731001a8080023909fa80832cad0a380060080102b4fb1b8803008030a3006a5880f408000b302772080140800955002278801e0801b5500266c808408018e5038f8c80100800815379efc8012a977f0002c3741b8004c0800d4f096a8080360a911c00ba08003f10142e08092524bdc001c19434c000c0801a2d000d44801a,
  0x805615012e2480120800167182518801808097a50081e8802e08015110020948062164ff8004006b80803c205e1cc009a0800abdcf3db0800208055fd000334802203f6a8001e084108d0005ac807446481c0022080260500330083567550a400a208002b3008cf0809608005151815dc8034080f0a9002b44802a0800a49002fb8806c0205b0005c062b58001209472400101a61e4001e08000bf09e328800c0800a7500870080320804bb5031dbc8004100003d5cc49c80920aab900016080326b021594803001b4a4004a0800d03003290804609d35c01e83ba50c02d004b2a401560e4ed8034208047cb000454802e08000fb01d688801e0801021003d14804e08009710d7c10801e08003ad00a8b48012044f7000446dbc88007260308c00de099d28007e08015670078dc8052041628000c080eed50013508012080008b03fa2c8012080058f08007d3004309006c,
  0x80673f001dac805ab2cf200062080152b000cf4807858dfe4004803955c007e05b72001900816c7b0003c0804a0bfb9b900000481b4080180719358480720804b2502bce083f208001c901e32c80400800ec3091ac480ba7f60680030080470f000978803201f18c00d8080008b080013d3f5fcd004c08009f770db5c80720829e6d0001f8801e148194001e205c20000c081b0a1000708802c09086cb000010804c32e8a80002105df400122df9b0000c5d6598000608022e1001d5480660800617007300806c02c2a8006604d8b4003a080094f009f4881da08001c90159e48564637bb401560800a93007a408050096cdd10000208024080f2f9000c088058036d98000608006ad4ebe74800813b3a400a208008c326c67880060800d87146f5480220801e1712139880080800239025388801c7dae100062081068b00208c804804c32400703fb7b4001208001250a9218803e,
  0x8028ed01207880140807a4b00e120861201ed0401f808c8315000094803403216c0006143a48003206b47c001616d298003c08003f1080048b00afb1001ab48dbc00160800d6904b2d080f80800b6501e58080361a059c002a080c6b9000340801008062fb0067208036080102506d83c8032080bef9000650801c0803091000b58802a176124005a08016e107a970802c080521b0153f8805203cc6c0036080098900898880540ac3800018080c8dd0001b080066b21c400c008013ff02c9ac800c4c2a44000c055fa40062080277305d9b080e2094c4400900809a9d0003e4833c128cac0422126df0016c0ba0d8001495629000420809575002bdc804c0812f9100144c803c080204d00105c80300800425019e0c800808008f5015eb4801c3fa524000608008a5076ba880120938f9100000c805c089bcdb00001c803087f9bc000608003ad1ef2e0807c024078002a,
  0x3a8a20001a2dba5c002432eae400241ce47c00ea0850971000088804001ae08009c0804b1300cbd08012080032b00554480a208e611f0000188134019a800282ba552401906b280c003204f04800ae0800d3f001ce4802e04a7c0004a094c7a3000034802a0893a7300002880280800bf551d5d8803c0806947002c10800864a380002a364e1c004608015c51d4660801808025bd0029708068041ea0000a03c44400600b118c000e0809589000c1080ac080089b005f28808c080075721aac0821408003dfd51ff881a608001f303718c811211fb6800d4080038b004100801610ac04001426d82c00120926f800b810ba9800260800de500430c800a0800649621318803201a86c00a0080919d00081c803e081337900060880100829b150008e880261e6ee400540800c91057004801208000d30722e0800a02711400de1d3f100084,
  0x81374d0008a0804210000fb62223c802a0806475003e588044080026582d3008112080051704916481be08029c30013a0818a080d37b00018c80f204e02800ba08003ad00f244808a0800b11018ca080b806fcf0000608012411be09480780803d91000444808408235970000b4801208003d1063af8801e0805ebb000bdc8032027a180118206c88001a0800dc7002144804e08000ad0148b880100800fa306322881fe73067400500800f173632e4801e08909000b808003ad0372c080080d2f50000a04734c00480805363004be480080979dc003008002cf00647c8064080229f068a6c80de175ea800120802a8902cae4801a080835d0001c080c6081449d00014c80fc4b42c400e408008270337e480b20bb53001da08005cb054834807402acec000a0800f534615e0808008004d50562a0800c1800007979e388030228998002408025b105b2a080640818a750001988044080078b2b9bb080420805c0500130c80d6,
  0x806d0f004d7c808408018df105fb480d246fe1803ce080c56f00130480e8080022d04c98c802008ac46b0000bc802a1d4dd800960801bef0e1e84807608006ad01c3b081b80800089080010f05a101001008006c5041220800c08338d1000438803e0821c61001444801008052ff013cbc804208009ad003fd880d2080139d01d3c4807e0804633000ac8802a08212b300018c80200800d2b04deb480a608000fb08001cf0125e9008a44c454001a08079cd000620801e0bbdcc00180802cb3007aec80a008004cd05e08c81c20628b00182084eb2d00032c805adba29802b81378d800c60800167019fcc811813c50c003e042e50003a0807a0f001ee4806e0800133080016f016a01007e080eb63005524800a409e90004e2dd56c000c08001cd014d2480240800cfb0369fc80660800a8b0744d8803c0821bcf0003f0808c080232907a7c8822e08060bb0093bc81da08016690fa2c880180812dd30023f88016273a4400180bff1c001e08009fd083dc08030,
  0x803d7b001bcc801202b2f0003e0800b7b03c374801c0805ed90222cc800808002a5ad2bbc80544a8874000a0804445034d70802a080044f12039c809608005d14163d0800e08a951700007480160801a3508e3c880a80800ffd0030a880e6081548b0008e480040800191032afc8188ac4c2401960a3548005c8698700096081411f00029c80a001dfdc0410081125500028c806c06c91c0016080095548714080a80f5eb0000801a4e000100801d7d0755408024080001f3eb908804a02f92400c408003737bbb8c800e08075b50032c0801c080352d08080880300800e5d012228805a080017f080019906fb1d0014080257300cf94801e080253d01dfb0801808290cf000260814e0806c8f000ccc806013869c008a2ac2d000800801e8900c850803c0981e800e408247150008f0803601a4d40060041eac0088080003b08003df065cdd003608002dd00b20880246d5cc0007e04a394001402d3ac0034,
  0x8c39000460833e990001148060bc1bdc00180802d9d0a4b2c802c0cd7c3d000004800c080363107858c8036084ca290000b8803c0806a750012e0804e1367a400120800c77242de0800c08001a33d9b988016080143b02c0dc807801d82c0092080052f803d3880a00819d29000258821c0adf70013a0878bb700012481a20800287020808842c0800f474db98080140804219049d188030035fc8000602cf6c00060800185085de0801e08387950001f48016935da800060bd654000e08f8d0000c026be8000695207c005e080022d1ee0d0802cd6fbf8001808681b50000e8802e08006ad0030e480b605b9a0001c10246800424918140032375200001e037acc010008066470004748072080391d00072080da257dd4012008006a30326a4821a64b9a800200860785000028801e0829e97000064802808057c5000294804a08000bf08000e9073919036a0371940018,
  0xfb49000b0081068d001f1080060800fa7063f74800408074dd0096e48006084f30003c0d72f80062080bbc900165480ac099444005a08008ad004998802008008bf001f78806c080010f0175708046080179f04527c800e6e8628001808018fd0033e8802e35ea7c00e02cd784000417f964000c08027170b83d4805408000ef01f59c804208007130b9250801a0ad1c402520801fbb00ecd880060801fa5003d7c8040080340100933c80aa08062a500104880042b9b9000c00800cb3017250803e080130d00278c826a14e6a003d839623000060801e4d008d2c801c0860797000084800608005939d836080180802f51004170800c08002f503bda88018101e08003c039cf0008cbc34f8003c1d38600006221fb400ac032c7c001e080068302b380801e0800611054d748012130ce000a20c08f400e4080062b0800805002cc501f40843f310002448076080b61b0002408128,
  0x61ed54000a08333df00004880920814afb0003c4801079ed8c000e08000830eb868801001b22800540829a37000300800c08000a3080027703a729000e080d19900013480180802e7902747c8082080004f08002090545e9002c864440003c6ee3b800820801feb001f8c803c083cadf00005480060cc0c006600800985010680829410000257f069880860b8a205000004801803c4640024b2331c00066a4ca8002a08598c700004c802e080055d294a68804a080279d04d78c80100805cc300fb1c80480800827361b54802a080139f005b80800c080ed6b001788801e080020907d7fc80260802da901b4a08042023144005e082d0c50001208026bf58ec000408001a3080083300a68d006e08004554ddcb08030089dd000060801b8300802480b4097f30500001c800c08215d10001cc800449fcd400c2085e471000038802e08004ff012dbc80440800f070016cc80124378d00090080457d0145d080a0080003b2dd170853008004cf009df081f0,
  0x80063dab555c802431da6c000c0d395c0012051270001e4ae8cc0050080a12900071c801c080098f035ea4809201c67800d896b798008e23ccdc0404091ce40022087a80003c0800be1004488803c0804451005df080b00801a69000af0800a08013bb0026348030081254b000144803803246401000800b3f0035ac82a808039dd000dac8012046058005208001fd48fb34800c23aeac001208510b500007880080803023017d98806008002e307abd8801208000b501eafc802a08014e3036550801008004ff1d5fb080120a964f700000c80900444240048080087161bc54801a080d4a500020880eaae295406660800d1301685880dc082b37b00009080120a0b54002608a5ac7000040800a08015bb0011ac802408008bd00638480180800b5112bd24800e88faa800d00e233800f0267f78002c09f8c0007e0800f43096e9c8034080017b015b7c8030080260f0059c48020,
  0xb2b15c00f604d6580146221c14001e6a8820006c054ed800480858643000068804608076f100630c81e8105454003425229400320296900060083d2af000550848a082e5bf000114800608011f514f4f08056080898100386c802408006fd244a8c8066081f95100017080101aec500038030fe0001208072cd00c104806a086e0800a22441f4000c080039700410480d420a3f4000601eed8005e080130d02402480d2302b380008080c367001538804c6e727000420f711c00620800b3f954838804201a4ac0010a3e50400fe0801b6b02b6b8807e0bca4d7000004802e08000a3b631908098080026b0295a0811408009d906b258832208002957f12148002d25cf0000a08042dd028b9c811408b081b00002480360800f29007ae880f2080136d0224bc82a625bb48008a080041b1009dc800ca780c4008e1e83d0000e080476f00934c8010,
  0x80da7b000260803408002d70699d88014497b9001fe081970f000154800c175f9c00100807d33000504809c08017630182dc826a08049d3002cd0815c065ec80066028ddc00627ff41800160800c9500afec800808009258a6e84803408028ed069edc8032086c41b00004080960806e45007744802a0800ed500c8c0809a3f444c0032085c88500003880fa0553ec000e08013af000c38802e0804219000e04810802b0140110084f6b500004c800608003b9012e80800408019fd0b7a68809c0804159033cc080440800fa7003388800aba359400e01a27bc00480800be906180484d42258e4026e090ef8300003080140814183002f98801c84e13000022d3bbc0010ce28b40050081515500011c802408256670002ec804c08004b100873c802608c0dc7000080802408024dd05b988804e34108c01060589500096024ccc005408001af00b88c800c080c031006d74800c080007108008f9025cd5003c,
  0x14f90c002408011c300423480040800ae7002fdc801e16a298004818adb80012385adc002a080f70f000210809208017f3002ddc81e00358f400fa2575380032081c38500187480300801a87145d6c802815366c00920800b6f112000807c077ce800420802a8b000e64800802909c001e0af7fd7000008824408003d7005130803c0981a8010e080074547556c80ec03edc400e8085907100021c819a084603900014081ec035e28017808000a73ef1a8800c08001394e2fa0805015004000be08002e3121d948002055ac0004208010691f5544802e08009f70851a080060808ad7003f84803e1a0a0800ca0804a5d001ecc800e030ce8008408006a100e420806403f228003e972b1402a401b36c005016a804004c0d7b74001808266450000848014080232703511c80346cdd4c000c080011b0201cc8002060080004208018c100184c804e,
  0x80398b0023d881c61383e4003232a788004c4c53f0000211f42c003608467ab000080801e0806d27000784807c021b04003c080017f08001df0755650006080065308efc88060080076dce056880120804c8d001a94803c0b5b5400240a2206500000c804a327ef000480800043aeb000802a08044530093f480100801bd9004eb4809808407e90000dc81120807bb3015048808a52bb64007a080ce7b0003d080300242f0000608025f700748c802a0e759000940801697004a5882780800a6301bf58800c08000f122c9408010080b9cb00a56080207ecca0001c083075b0001988018d49b680026080534500139c80d6042480005a0846805000174828e02211000b408307270001f88002085f4df0001cc8048080dfa300070c80060883780018bd06e80034080068305601080268b8ba4001cc68d240032d54e68003c03a7f003180801b65009c80824c03b94800a2,
  0x17f2e400280f9dd4000e08008e9003b90801e08001d3080036d00c7f500b408033a3002d7480781a1c2c023a08ccc801aa08024fb000d2480ba08003550aece0802a080c0bb000c34801c08023e31101fc8002283310001cc3f348000208000970cd1ec80586d590c002a76d850002004837000ea14fc5403d6080224b00a050800208009ad30f87480c4080100f078a5c801e0808f83012d088036ab522c007e08006df2237a080560664ac00040802ba304b2f48020081b2d5001b948022057b88009c040290028408548db0001a8804c482b50001211fbec001e08002e3144b7080180800d1f005100807e080253101d10c80600f3f6c001208000e3042c6080480800107031a70800808096fb001e8080061413040060082dbed0000c4803c2ace3c001c0805a17026cf48044080046901246c8078052ea403a60801541031440809e0f294403780802a730b5324804e,
  0x8017c90011d0808c080101f013498800409e4900032080646700b1ac804e080f91100251080de080021d051404802208f351700003080f00802b4f0c5e50822a0804efb00ed1481ea0800e3b1f29188002099104000a0570f0000e08001b722a054803411f79c005009b8317000014812a064308008c080038b00d240803408167930001688032080006d0b98acc0041b26ac00066451e0003e081fdd1000074801201aa4000400836d690000c08134080023b0067a883b80803d2d02a4c8802603c41c001c080004756e35c801803983400360806727000b28809c08836bf00009083f0080394100dd10800801bee0006cb85d18002e3adc1c007407d5640058055374002c080024b080050900ca55002431246c001819b9bc000661548800100439c8000e08018550120448022080012508001c90850c9002a0801bd704485c80720802353000e40800c719b98003e253b340048,
  0x40d2bc000c64b3e400123fd63800060945e40036585630002a52e95400420800b2d68ba288030441378001a02d73400240355fc0258080096b349bbc81683e6e1c0046846ed00062082af9100019480281684a40014add2b4000a1f5a80000c224778001e080001708000e31464b500e6201020002a42b35c001e274850000a0e54f4013806d8fc00320802629009418800a080fa9900177c8018093f9c000c026b74000e5d6eb0006c0803f3b0171e8810602046c003c21ccfc008a09780003480829daf00009081b00800fe900b370810a08007ed00b89c82ec0801fff001254800c080181d00ac4480500800bb70e284c800a080005908000a7058279002601bbec0054081091b0024c48070d641cc005602451800300b03deb00000880043a3a10001222293c000e0825dbd0001708010,
  0x20848009a08013c301ac6481400237ac004607e858002a0237e40002086b2670000b08006040cdc000ad13bb000e00939b0000c051598016c080229100948080540802fcf027108800608000fb080010f1eb1fd008408001c100f03c801e08006dfc28d28801408022e50843a080400800a310016e080260ab5ec006002a2cc009c290294031e0834e0002e0aa8bf100000c800c084ad8300003c808a08000ef8109a880a41ba5b00232054cb4001a0808f710024b880f4080018508001bb0f8c71001213254c003801e55400400800407725a548012080034703ed78804402e0d0007208014a109ff2c833645190000d83c6c7000040ddf58003208ff2a5000034805e080d82f003d088090080c4610075d88032080229d00745c801c738c3c006808d46dd00002c804c080269b0121ec80780836e710000b48152123e90027013741001e0081cfdf000b508046,
  0x2ed5500014081d923000128801e08001150a840c802e0811c9b001cb080e608004a3006eec804208257d5000340803043e820004c0802ab9008bf880360696b4001a088608900003880180a29b4f00000880a05b324800b408001010fa4708044080032908006fd007f59004e264124002207a0b8001e080442300f3cc80500809e23000bfc802e08004ffbc41b08006080191b002a0c8012693000009c08011c509f168802c02fc5000b20801bbf03fda48350048fac02620b1348004a08268d300074c80280800905007fa4809c041a9c00780814d37001e9c811a080004f07f4b8805a081d5ff000b04800c0800a6f017484806005a75c001a1797f800360801615001e1c80040814077000ccc803e3ff8f8001265cfcc000626433800d291366c00540b2894004608054710038d0803c0e49d800da04b17c002a0829521000070808a7804240388080014b0104f48212,
  0x801c9906822480100800d4f0048b4803c0801fbb0c0654802c103b5c000c025724004e080cd630053d88004080004f08003c7071b21011a0804b77006aec800e0805abb002b30809606e7740054081909300031c801008003fb00dcd4803e08007c9003ca080467d85fc0030080020b12ab5480021b2150003408001cd0d5dc8803c188d90001208003a901046480483ff7d4001a080147506660885ac080076d0ecef081020f403c00d80b1c04005a0804723004ec8816e09e940300001480ea08338cf000148802e0815c2300021c804a08092990017c88012266d14000a09e550002a08024410023948006275f100020080187d0009d080160a059c0006080ea110019c8802a080213501a604803c0a0dcaf00000c8012083af6d000348809608c874100003c804e5040c0016e0802bfd0019d480428d1620003208011fb0187f481ea0806c19000f7884c40cca6000a0030a2000360806b5700036c8012,
  0x8377b90000ac80100803ad500adac80540802d07000ffc8050088fb8b00001c805e5dc0a8009016588800a814b33800960818fad00038480a25ddae8001a080083f00478480661aa0b8004e02ca1c00040801843000e0480320800e8f002fe0803008005e70a5c8080182c48f000ea9ffd4c0084081938b0000dc81a8080095503180c810801bad40326159008009408001b1186de0800c097c42b000018804402630000ac08008410457c880140800061c07a80801c026e3800240800905005700808c0812ea700437880600801727141c0880062f3744003008029690005e480f6080b6b10006d080d86113e001ea019d34004e081c57900009080421d9664004a0800e9b0212f8801e062a040052080083f3695e8804808025bd00ca3880020903bf700001c811e2615880026080fbf300011c807c140f7c0188080a17d0001dc82f208c6f5b00003081dc09c8180036,
  0x208d5400160a5bb8000c080035502e1708020081f64f0002b080a60800af106c69c802c084ae8d00031c802eb0bcb0002608022750060d480ea2d92f00012024b44001c08001910189b4801808057d302d80480120800053036d8080363daa2400422000005777bd08068084a843000040801c0eb87800080802135130d08802ab7db74001c0800c831c62548110024b8c0624026ce400100800e8700f21c800c1272fc002608046d3005f00805e25023c002603ff68009492103002ac029c88005408006552a3f9080060800a8b0aee4c800e32e0780016080006108002e706372d00320804609002698801e0800257006bbc80302fb06c0022080f880014997330003408001b706aae880543402000066080078d01791c802616ddf800546041c0013e760afc003005ae2c0190671c3403ba251a3000da08003fd58bac48018,
  0x800455d6212080a8069ff00032197ddc007065a3fc00744c4b24001e080467f0052b880700831cf3000078830216b46c03280e35d402e80ee6d40014082a68b00074c80063b9db0002808009fd01c0e0802c0800c11001e8880126447040004067e840018080134f0686c4807455c48c004c0801e25002e2c8018107d24000656cbb00078080c3d100654080bc297028000a027ce4001a8e20800010bbe72000140800355004f88802208006fd2594c480620fa430003a07a1fc000e08024b501d7a0803601c684024608019db0023788360cf8c1800100805675001248846a02ad3c0004082d74b000414803006d6d400660804c7f000540801808106910005708032c81fbc000a08036610005e8801e3643bc00360274b0003808010af082d00803c090d88004c0807b5f018f90800603e2740008,
  0x80771b00059480d4073e4401120c50b8002006dfd800a80834aab000268808208000a73c7c14800c0800b03117204801e08001390111c0800c026f88001e08068ff001b0c801e08064c10144f0800c409ff8000608001f703f714800808078bf00cde48034080e3570001a480440801345022454800484aa4c0098081d50d0007c4809a0803ec9004c2080600800a4901cc208024080032900c6488014470f90003c080136d256d1880822aafbc00660810ad7000108815011bc3806f8080017b03474880240800a21001d9080340c49c8005a080299b00cf6c802a09e5e000320803e87000a9480700460d4001a1da3f80030081cc800040925800002080648d000e3c807e14b1800040080464304c500800e08007eb001fe4800408003a90162b48042021bb800380800a63013838803c0801d21009a708022080b8af0002c4806008059db00162c80860b32a0002a0800bfb2de63c8016,
  0x808fe10028b880060800c5f56307480ca122da800020fb77c00640444fc006008001f3054e348002080b8eb00b4e8802a08006d977675c800a073290001845942000180e81d0002a246f5403aa0805b87012008801e35434c0088080243d009c848006080035f022f50801a08063d90002e48142cd70b8044ab971d4000201e56000480813a8f000850809a0800425071d6c80140d90b4000a03906000020eb384002a0800be13c10588024029500001e8df544007008005fb6c186c802a0801b3700093080de02028c00f6889de8004e08198d30000fc801e05b9b0004a096eb4004215e128000a02ae64000e2dbdf8003a0806ccb003ffc803668437800aa080913d002b6c806408016b50075fc808608005770092c08024105c08028e0800a93ac480c825e0c662001981c753000420803cd1000a84807c,
  0x801ce104be60802819a730000e368024010208236030008b0801008927830000908078db6060005418cbb8014c3fda20008808001cf08005db00f69100c808009a30222408106215bbc012caa8a7c0024080036d4a223c803c0817639000f9c803608010a5006a50823a084550500035482c60800c2f0030d080420800f5b2166f4801e080aa8d0006b0801808003b9080043f006741002a08198590000c4803608008cb30058080060da384005461981400108bb42c005a734a1800240801a51002a308026080023b00c88480420814cd1000a60802404e27800223b9ff4003c0803be101bf0c81ca0824fdd0003888060dbabf80138170cc80064080029500f870806c081b4ff000138801e025eb4007e08001eb07bb40805408004270048d8802001c9a803040810763000b7081340800b29026f9880dc080002f07b9308008098b46d00002080220290c4001202a378003c08011a10684c0802c,
  0x65644000c080050900a5c4801e08364c30007b880060566cc002ac0ad78003c08000351fb3a080900801d71025000837e6f218c01c2168680027013ee60001008000674b2e80805a01a49c0018085bf85000084800808a14ef000064801c0800e3522cd648024098e44004e0812e41000330809c77d9a8000c019aa0001e08000fb02ccf4800e0889d0b00003880580800a631d9f28801419b2f0002a08141670010b48004080ae710002f4801e066bb8001a0acb94002eba02e8001819b5880054b6547000a477951800243295a0007c08019a9000d0880f82dcb98064e08adcf300007c80103960fc000c0800107080015d0193a5001e135d38000608003fd0464f4803e08085d30037a080040800eef0022f880c2881c84002a080005308000bf074e01002a022bc4000602d6a00016080044508005ab006505000c0806c9b00234c802404ce54007a,
  0x8001a300b748804e019a94003e0803b1b053b6080f00800083032000804e0801f910167848172080663100228080928b330c047ad6e728003408001e7068a0080440212c800840e38d0001606e9f400389793fc000a08000710227408062d958440018448c4c001c1f00a4004a080038f00b6008006598f1c00340800a93bccb7480480804f75007f5c800608008230b6fd0802008004e1053a50800629d874006a08432d10003f0801808157c70013e081500800ab5010500872008001b700a2c0800c03cbb800780331f8000c075420002608011ab467134805208004451e0330801a8e4bc400240800b9b007414804c080510d000474806c08095b1003f9c80961457e8001a0ff3bc00103c5064000e080ab7300060880420802209115db4801e2b60d800184613c8002e28fbcc002c63295c0018048cd40060080116f0044748024,
  0x44eb0401d80c43ec009818fbec003c01972c01b409497402a00807b1900567c80b6086d6c1000110800611807c00463022c80072168cb4007a0803a630646c0804c088ba8001e19bf54000c65cb14001a08007090033a0805408e49c7000038800a080013300c0fc800208002e700b620803c137038004603881400260800d0f0b0a70803c0a1678002895509801680802629034ab8841633afac000608d1fd1000040801c019ab800980800fef04a888833a22b8340002080089b0020e0801c0800ac1022f3880540801343093780801e0d821c000e080276d0045c8800608003550a59ac81083ee42c001e14f210001636f11400020eb7200034080e02d0010c880c20c690c300000480220800259249b10804208000df08000e504784500562c7440001008001610800337018ba1402a0800065026f6480320800359009508809424414001a4,
  0x80048b1a793480e2095160019a403dec003008010a3133e4c801e0219b000300802fa5002d50800c08009f501f538808e0252fc00182a0384002a18ad58005c08001cd80000080f609bc5c005208006b90656d0803c0800137652cc8800e08000c11c6a2c801208231a3000148819808006a307c1c8807208052b10009f4800a6c717000120803d1900174c8056080159b00d640806a08005a7084264801852a0c40254082121100040c80d00804de10055bc83e0073acc01c824296c003408000c102aec48012088a33d000078802c08038b7007f40804203aa840028080052f313314801286bf9800a208257bd000384802a080b6ed001fb08032080013d5a43dc80521d497800063ef88c003e0221600012080d77b00026c80300803eff00088c80ac080017b074e8c801e2e957800080819f6d000148801e08002e3138a0c802a0983c8005228c71c00da0dc0f0017a,
  0x807c3100048c803c08017410276fc800601cfb00032d9bbcc00060800119201e8080120801d390042ec804224611801e465a6f000a40800449037508806a0821b7b00006c80500802d1f000efc80040801b4f04125c805c6685fc002e049ae800b4857af001020430ec00680812a0f0000ec8012080205100a5c880e80833b800f8048e180052081b5150013a480064c9638004a0800a6302d3bc80607be11c002402453c000a08023ad0fe3b8846a081b25700013c8012087b427000040804e080009508000ad037b2d01d80801f0d0044f48060199d4c006e02ced80018080296900daa88016039d5c01627ee778003c74ab4000141c1878001830d0d800480805d7901694880ccb5f9400136080050900acec800e472e88004608020a1003e04800608013190031208020aac26000705d858000a8080047f03525080960454d40350,
  0x8f057500005c80760800335080055100c7b100960805b8700560480020800827097fa08006089c46d00005c800451486c00380825079000b14800609aceff00001080cc0801da7009458819c6da10000c606cdbc0362088a08f0000b082f20800f47001164806687960000020807a05000344800a0800407003768800808c6180012081ce97000d04802e079f9800240802e2d0197d08068084e83900004080101a11200020080fbe90004a0802e1c30740048080474b000924802c08e87e900005c80940803a310025748014069fec006cba5cd400040f50340092029c98007615b15400540803d1b000504810a08a1e0d000020801e088ccc003608161a1000158802405597000340235c800a802d948013ac42574026a0800a131337b084960469a40014964d84003a085be95000108800608028ed0010448020498d9c00520800049080018507aec9000c02c9a00036,
  0x4e9c0001e080303700588c80540800b230b5044802408016eb002ba480120801aff001410802a251ff40032080085120b7a8816602a4bc03840800b8900348c809e08036cd008458800401e7e0006e60653c000a08057a90238b0804a08008db4230a4803c0c30b53000004809a064dd0002a08006cd070c4480ea08007bb0d0e78802c681130001e0cd34c0088080486b004af480f0080085f001ac4816e389b3800260800ce300658480240800551045824807808098bf00244c80220a1760002007ca20001008000f1042cc0804a87844c005a08030fd0034288058062e980008080f5fb00098880180326a800ba0804f6d02a56c80f0099bbc900001480d0031d34036c0dc32c00080b96c8b00000481320800833011578800608c11d500002c80781c67bc0022080178d0059b8800e081d57500122c801e211810001c28d1d8000208002f50bf0d480161bd2480026,
  0x3291b8007808053950308c8809601e72400ee080022d03e7608008d23dd000a60aff74001208001011391a080300804c790003c0800c080ec2900019880840512a0003c0465d8003c0290d00014384b380064,
]

theorem S0 : RSFrame.seg 52065350000000 52065350997392 0x410400000110500114000114100000414410014510504114000114110004414414114410504104414004510004514404114510504514404114510500504404151550504115154511514515514510155555511455415555555444551515555551554515455555555555455551555551545555555555551555555451551555555551555555455555555555555555555555555555554555555555555551555455455555555555555555555555555555555555551555555555555555555551555455555555555515555555555555555555555555555555555555555555455555555555555555555555555555555555551555555455555555555455551555555555551555555555555555455455555555555555455555555555555555555555555455555555551555455555555551555551555555551555555555555555555455555555551555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065349991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52065350000000 52065351000000 52065350997392 0x410400000110500114000114100000414410014510504114000114110004414414114410504104414004510004514404114510504514404114510500504404151550504115154511514515514510155555511455415555555444551515555551554515455555555555455551555551545555555555551555555451551555555551555555455555555555555555555555555555554555555555555551555455455555555555555555555555555555555555551555555555555555555551555455555555555515555555555555555555555555555555555555555555455555555555555555555555555555555555551555555455555555555455551555555555551555555555555555455455555555555555455555555555555555555555555455555555551555455555555551555551555555551555555555555555555455555555551555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065350 * 1000000 ≤ n → n < 52065351 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065350000000 52065349991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065350 <= b) (hhi : b < 52065351) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065350 52065351 RSData.cov b hb hlo hhi
