-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999613
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:38.471539+00:00
-- url     : https://prove2.me/submissions/6b2f88fe-3c15-49ed-b4ec-ceb9c477f241

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999613. Every even n in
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
  0x80fc73004b9c800211db9000ae0805491000c64801c03bd8400020800c2f002098801e0801931000a6c80a61012b00084080ad3f0055988012081a7d70003fc80200b4994004c080ba7d00144c801a080867d00a9e8800a08005c900621c8006b9110800780800133063768804405e22000063727ac0072080ba410030b080ba0800f0d004154802e100000d080008320a8a102c609dced5000014810e08006df564848853e0806b93005bec8056cbc1d00022080810d00642c806605da80001808008ad253e90800608002dd00b01c8024080083301a2d4800e0801e8f003760801202cf0c001601a970002608002c502c97480603aeaf40016080280d071ef8800e01b82c000408000c7080052901aa0d003205723000ae0842c190000948042081cd6f00185080520b13b4000c0805d1700066c800c08008cb0e541c8036072f3000380800071023cc08012081e9550001e4800a2d32e800200b50c590000089628,
  0x82ba030000b48030081c8fd0001bc801e717b88000c254f40001408235b10003988048086db800ba080112d000ed481920cc29000040e1e580350046748001050ddf8001808fbda9000018812208144850000d4805808f745f00003c803208004a900a0a08076082a0400540af3bc002a0800bdd00e958801203909c000816d12c005808002652b4844805403d1f4001e1b267000840803f590004f8801208064f90013148008080059928648c80a808052bb001cb4802e080003d080006b619969001e0f01d4001e021ab0005033f010001e292e2c00281ebd6c000608043a900124880441a683000102165d00024188508001202d20400185342ac000c0834565000204822a08002a123e838849c01b870017c08003a9008dc8800608016ed0147f4804c08011a51d4084804e08016f9001f3880320800923011fcc8004080220f05307c809c,
  0x80010d96f6948018080df690002a481de080007108cd4880cc78b37001da080098501ec9c842808003d11a30a48136045ea0003c08002a5377958806c085528b0000f080840825f450008b880062cf8a40006080db17008370800e0eb0ac003c080026b0064fc802e0d1280003208035770025dc8028706a94002c02dc5c001e08054b3001328801808050b70123f8802a5de7ac0036088f45900003880340800241080028d01bc6100180590700018040c8000600a8540005a08008290120b4800ea037b00006037abc006008016a912370c80480bf4f3d000004817408075a1000664815c06a68403040800d79006864818e0805dc7000a3081740805f77005378802e11ba34002608013bb1e37c0804608001c9079c2c803c084d135000144806805fbdc00480cb75070000048028080010f016704802408000b308000c5022d95001222f9e000b68b748c003c0800209027ed48046502710001e,
  0x1cc26000200213e0000c7bce08002e042ec40014078eb4003c01e07c0082080004f0349c88056080534100211c82ca0807277007a18802e083ea0500006c805001c9ac0040080ace100246c8020080017f0172b48084080833f002d1c8006027838002a0f2b84000a080006108001cf091411007808003470f186080329ccc14002a0801039390bf88010080303b00187880782541d8002008003d118ae9880c008001c100990881000b52a800de032334017408002f500dbfc846a0800fd3006be0803c0a5c3800280800445008f5880300878fc5000078804e093da4002a06f018000e11e3cc00be095f25f000030801a080493d00049c805a2cc6f8001c08014e7032790805c08189f50003e880969152bc001606b4c0003808019810759b080486b65c0003a0c3b34002c080446f011adc80b40802db50021a4801c0ef0c40002080e4c7000290807e,
  0xfe2d0001806d76001080800acf003170801c08011e7093dc8803c0a59600026032c54007008002ef20ebe480260b2dca3000008800a0e9fdc0078960dec00181699bc003c1a33dc016a080e0d50029d88468217be80154080d0bd0027f0824208037d5003a8480dc08000fb08005a7025b850030ac64c40048080064700f5648018085be4900024c80560833e99000208801e308284000c08007f702fc84802a080022307ee80803608c112f00001c802e5762b8002408052e501d970808c0802e25005168800c0802329023a40801008000d301a8e0801e0804549000594805408001a54acd0cc012080001108000533aea0900a2222ef4006e1ce6b800be0800151080015b02cb2d02100800407068e5c8138080b6390002dc80e6261c20001c080194500f9d8848008140dd002e9880383cf87800187876180034ba9f60003c088308007408004450800515007a8100840800ed50017388016b2227c0036,
  0x12d6a4002045a7cc0040080474b0036cc802c08017b3000b9c801e0a0e68000c0800265008b608034080177b00427880320809d0100028c80060a4caeb000008806408000bf08004c701f80100680e0a50004e080139f038c5c804608000b52acc18802a08007b515f864807e08219a70000a8817c0802615000940847e8a60e400140386fc0018053e7c003c0800095037f34806c03b90c006c08111a30002cc80520800095072060804808000b5c959108008799f00003004036000360942ced00001c8028c14a24001e8e19e8003002d25800307dce3801ec08000c716ca10800c0805855000678808a04a7540002080024b0554e08006080143b00787c8048082e19b000064801825963c004008000d30d065c81e608127d300175882e4080009508090080602ea2c002d40802441003a0880900800a99004818801a13afe4001808038400161a1a0800267147cc0006,
  0x96d9c0001c0230280012029ebc00180802e0d002de480304f7f7c0002049090000c05210800b4080269b004af0804608eb2e500002481766762e8011208001bb085b0c81be116a880010080005308000b3036ac900720805c2f0003cc8056057908007e080097101e2bc800a0800371862248801e08003e50119f4800257732800a820dd48013e25750402580804a6b00753481384056640094080259300600c803c41b35c007a08fa98001e0800e7d0769948028080357b0023dc8066080023904026080420801763006774802a1eb838008c08005cb0b96908018d17ec000820874a7100018c800828c1a4000adb43080030080009d0421088012799c5c0014084c66900005c803608059ff015380808882533000a243e0cc03480f6d74024808006237e0fdc810c0801319009834807a08004eb2a2000824a081dd97000e4c802a080a7290010088006,
  0x2364c034e0807489000510802cd7d39800f624f7e40088080079d05b98c801e08440d50001e0815608165e5000bdc80023b287000060624bc008e100002f3cd42880020c4ccd70000048054080052702ecc4802a0800503018808807008581cb0000d883000800119029a1880a4080386f00d3a0801c0803e29000fa880020800e575155dc8012080003d10ec408012080137b002134801808048e5005ad4803c1bda5c0042197e90001e098374300001480300806fcb00704c804c8fa60c00080801da5003b8c8042080015d01b608804201a00c00600d2dac000a0800175111570800809e54000160db90c00660800c07004fc880da082831300044c80940801c7302c4b4815e0815cb50008b0806403b0e801463a8d64006c08005ad00ccf480300804c2100f154808208018d70f6360802608011a100211480840813823001b1c85140800623011db48032080f36700014080400803f67000840805a080374f0006248026,
  0x801393099b28801e08031ed0005ac808c107a6400220803139001320800208021d70010ac802e080040708004a3003c01005c083a7ab00006881f2080096b1123e4806408000d3063f9c807a08d2180034080014b1aa0c0805415e7180014347b10017208069b30037d48318080092b00783c800801b62c001808007573b68e480240802303013f84800608039ef027a188024080183b000c808022134544000e08025e107df60807e0546f4006077c6bc008aba05b00214c128e8002c51f0d000061d4764004001ce54000e0804f9102b618803601ecdc00820801241002b38800c080006b2ae460809215bfe400ca08023e300de188024285a2000ba08020e30aa4e4803050744400ce71bfd0022207ffc400be086de4f0000908018080059354cb40800e080352d0058dc806a08055b7006030801e0804465004f5c805c080d5650064dc807c6870b40026068d9800a6,
  0x80074f01bd5083de0800d850035348008080713300032c80900802e2d00052c800c0e57bc00280807591002e448014080e55700072480b408447f10000ec804068490c00ccc71e2c005a080018d4f24208014424e080016081f109000084802c5216fc005a84a000000410b97801dc083da0f00004081e40810c4b00166880980811a55001fd8801e88cc2400d0082543f00084c801a0936c80046080127d0a2a5c80020800617047518809a080016f0198cc804e08034a500b7d8808c0800f4f3c3040800a0801ba700264c80b606584000e4081fc1f000f38803a0841f3300003c80c8081037f00085c814e0806cc701b858844608193e10021ec802401b37c000a080055139d53080080800f6b20c66080280804ac500a2f081460749e4004002e7c4001e08062ff00ee688044049fc000fc082763d000c88801c08017e91c0c50809e057ee40010080421f0010d48096024f7800e4080118300bdc08024,
  0x5f8ecc033608002932c9340813e0802a650072e480360855e3b0001f8805a0c31bc025439c9f400060355f0003608052e5000b148052080243d0010e0804a0829f9900011c80280b39dc010a0800b7b08531880280c39d8004ada243c009438262c0030044b7400260806283019bd08018080566b019880803c1648e8030c0973c17000010827668bf54006008029a1022504807802d89c00700800821003f84800ec0485800100815f350025088012080d96f0072fc800608023a70a6ea88072ba855c00720834a810000c0801a34700c0036080c3ad000860803a0800065179f9480c608005d5006d20803c0804e35002fb880420f39b4004208005570b9be0808c08269330001b8814e08002d75e3c1481bca7928c003e0800bcb001888802806a06800140807577005f0080960804fd900161c809a08000b508001510eb921003c24ea180014080009707d60080065fad840172,
  0x80783500091c80121b6fe80004080a4f3000840804a08013ff18cb8c804808006230045c4803c0ca594002807119c000c193c2c00381616fc006608397ff000280800a080045d004a4c8002080240b000a48805208000e508003ad0402fd001a0437b00048652a000006082ee350000d4801e01e7d8004656d84c003e08162d1000cd0803608026c908c96c80726cb8a000d608ae59b000024825a10000292e5d00802409b9380054086003700025085fa080ca69000134806c09faf400120849e00022080275303d6d4801a08009ad6fa38880160a0715b00000c803c08076df001974800c6a1934000e080115f00f8f08006080349708146c800a0800455007ef0801802e38000020461a40012080abaf002d68801008011592df1c88014c53f3000105514f0003e282c44001608007f716b078801208001754a7bf4802a0800a610332d081280800a1f01a68080a008000531f3ec0808a,
  0x8004d56e7fbc803601ce200024080061f011378801c0801f9d1081e08018111f3000145ee29800120815a5b0001f4800a08003d7022830804803870000020804e910004ac800408097f70023ac802006886c003ca03714005e080c0b300048080241cf188006e0811939000974844e020640015e08035710023ec80f051d1a4030c81f05c001c2df12c001e02eba800120a0674002416d4b400320b3c565000008806c0456d000340ae16800300576180002083f1190000ac8042210020000412c0a8001a08000e5080011911164d000a08032b3018c908002039f64001008014cb00a1dc803c080801d00d5cc803c080489700035481040803d7b000f2c800c0c817c009a08000ef14c65880321ac4d4001e080ac8b000598823e062c4c01ce0803707003cf0850a08003054100dc802a0800ffd082638801e8cfcf4000c4895640044,
  0x814953000440804208001153097c4805414fb4c01d202f490029c0e4718015a08015b5013be48062225ac00042080ce0b000734805408003df0a0edc801208cfbf500005080547a3548005e08000a30e5a6480200800061028e4c803c080014b080040f0286f5001e030868001c08017770053a08002024914001c0f4b6c0092804c8000ea08141c500121480dc5d987c00d4750f44003471682c000c06915c00061af04000300db1e0002a035ebc00082e0a3c0010a1604c001407d2240040080290500122480c8c8031400d2084059500040084d49c357801a2108ad400120ace9001043df1f800120803d9103403c802a0843333000230803c08c560b00002880160801fe1000804808005c0bc002808000a3080010f0925a5003c080007f08000ad0ecd9d000c080009704cecc80aa01fbc8000a0800eb709c24c807e378918003e,
  0x8016930040088014940910001e02be1402440800f7f0020648150080b9cb0007bc806e0802ba50025d0803a080ef9300104480380fbc6c00063aa4800004080101f1677d88050080023953861880040823c11000c90802c4db23800a8080275303e5a882b0080ed0700154880380e81a8000ad729bc006210bb80002e0821005000aec801a0803b2d01855080b8080085906b28080140802e79004d78802808005150033a88038755ba8004c080010f080018502ee0100260806be1009a0c802e0800a9f0036a8806eaf71dc008aa10698003c123cd0002e0800dcd04ffd4801a522e60000a08001f3080023b01380d001a0800a7b0061a8803c0759e0001c080546d00ae78809c034fb0000e04b7f400be02eae80024088bdab0000308300080005308000590ee0b1002a4f68b400cc15b1cc001a104cf00012080ea2f001474800a848d780042a7c0f40014080f9a300037c8006,
  0x74f90000c080029506b278804682194c02120800e3b24a7388078083532d0005188160355ff800c83904e8001e080018d080036d03eefd001c080010d016cbc802401da84000c257cf4003e080181300b7c882a461d79000de1b9edc022802661c009c0b4d8c000c0806fb500dc8c802c080082900dd9c8010080d169002904800266d2380012115d3c0090080050b83b9c480040d278c003e08009e3006c708012b95c5400182ccbfc01020801eef1686b8833c035360009005c9000010080015d121c2080367f547400b4348d2c012811bb34001004aafc004444c78c001008006cd0628448098080189b027614808a213550016c06f348013e0b09dc00a82069ac005c081abe50000dc801601a9e800482a0798007808020e7012eb8804213095c0044180ae4003609af0e900001080ac,
  0x2c8520004808206f9000830801e08314bf0000c4806c0801d710021c48010213c2400060800db70025b0801e080963b000d8c801a0eb82000164e82ec0080080da590027ec802a3ca5200070174180004467b068000c0c0ce000042610a800360800e9b1c4c1c80120800dfd05f7a8801212fedc009208004d5003500805a082c0230003bc80400800d85014cac80660800d550cd500839c080bacb003348807208012b500773485460803ffd027bb8800e080162503a77480120803b23002cd8800c08003710e0800808a0800ef90044fc80160800469022bc0804e08053ef005e74801e08009d9006c48802005b9b800060c46593000004800608055e7000d10805878ac20003e08004a300e76480065033680022059acc00180801cb7001d048020086fea10000648012080002b158180801e0800aed00aacc80182c7a6c00e4540e5c00160800a3d011160801e5569d40084080efe10001448056,
  0x16419c003e10469001ba0d5d74004e01e960006847cdb0002e08000a30575948512cb7bb00048080002f066d00803665db9c001e24002800360a138c0010080035f00cbc480d24c2738001e080385300171c8024081354d000564800238d2200010081cc03000a80802c11676801240800029066de0802c4ebe8800700800293006e288002715f24001608001a500cd0880c6080198100342c806e04339002760802b7b000a6c801c080026b381c9c80440865fc3000034800408022730da0f4803c0810ae9002bbc801e1590d800ba08003a901716c803808153c5002f0c801208009ef002060808214037c004e6ecd0001380802d4300183082c44aedb8010408006b922ab00802217cb5c007408000430d51c48004080401b00062480680c3de9100000480842193dc0096169108029e08031d509504c8020092537d00001c80701c9ac40026,
  0x1e438003c057f30001208340ff00008480060800fad01c5608044305878002e0399b4016a080ddab001dd883ba08019b10009f4808208005bf548f7080360800ce5016ac480862742f8001c080094d038b80803202290c000a08000c703f5e8800e080c2b3000de48064083baef00009c8044080440b005ca480480826aa30003ec809a2f8d28000c01f2c000180e6a30009e080015b02a3d4800653792800400800a8b008538803c01d430002a080025f00840c80ce080312700bc2080662627a400100d47e406b40807bf100c14480360818d09000f60804a080260f01fba4800c0f066400a8038834000a06c990000802b4800034080da0f00184880200800c95139bb880280803703001b788012024c9c00ba080047f1b9a5080201521b000340800f29061f988002080218500775c801e084e643000038803a080599f002dcc80a209b4f0005408acbeb000048801e,
  0x135cfc00120b268000504a8ae0003008f9800090080fe090017e08022080020b1899fc80c208036ad0346788006080187f11b9ac80163c58200012080243d001fbc815e0806fcd0012808036084a9b90002cc80b25fe0b00030080008b272550805c086c6230000c882880857863000338806001a3c800720803a2700a8ec800c082b9f900094c8022025f38002455d3400096381e7c0012237930000621a92c00780785c4001a8b3940003c0801ea118dfa8801e080006d0879ec80940803f4100b2bc80cc08000c507caf4802602f3000072084b05900022c82d61c7b90004038dff0007808000ef778b0080180803983001e30800c08024170048a8802a080064d0472bc81e8b3ceb40072080010708001b705fbf1003008010f300241082080800f95009cc0810a037aec02fa2579980022080c6b300066c804202e5900014cd52f8004e080548f019b5c8052,
  0x8065ad00034882067a791c028001e81c0020084935500008c800c080692f004e2c804c62589c000c086a9c000e2282f8003c020f200060032320008e1e0534007a146890020e0834b3100030c8080080004707ed0c82a4080e14f0002dc80420801a2d037488808a0a9584002a0802e5b001680801408000df0800115233db9007884ea68003a080051554d7f4802408008bf045d8c80320800bdd016688807e17a32c004804588c002eba4ce00140071da00262083913100033c805601db9000360476ec000617841800ee3856d4004208008f5029b68800e08039fb02a284801c0800593076d7c8002080044537e2c0803a0486fc01b8131a140064036f2404e0080018d22b5f4801493f7dc00366c71c00046128f4c007a6a82c0004c04bd98004a08005510052b4803ab5ec6002900801639033500802e,
  0x80222b002b58802801d418000c080049d005fa08018080146b06c6f0803c0244f8006c0800e4b010b60810a044cbc02a408057a90329dc801a0804fb7001c7080ea080014b066154813601da900006080035b14a8348044081af7b0002d4807e082a3bb000440801c104b0800080800a8b9400e8803409093000260323fc000402526c00120802e6f0558d8800802d6b800462b3284000c0800061080029308520d009e08056ff026728805208001b700ab3c801a08012b3008470802e1ec4740324080824900089482e402479c004808003b90058ac801206f8500034080dfb700043880140231e000160808369003a2c80c8869d4c00be0801a7b01375880fccd2c90011c0804ac5012da880040804f9100f150809608015292710ec800208013d9307580802808001a3009c30800e041894001e0315c800a20982a89000014801e080086900f2a8803c02b520018a1007040042,
  0xf45f8003c806350005810000bf7f09808006080982f009ef480380434bc00461d8818007809259c30000488012476acc00bc080c0f10006f4800a08003730074b880120801fbb02d02480600369e400141476c4009c37030c001e080095f29ce5880ae081fae90000bc822c080006515fc0c8200657dfc00340e67b400ec092a20b00001481f287a180009c95dde800100800097080071301c909000876532802620564fc001e080201d0523f88068180001723ab088012080b1f1000f8c801c88065c002408017d5003bf480420801ad500fd20806c0800469264ee8801e081c9d3000ef48002176a3800400801e2f07ec78804416d900003a08045ef001be480a4030c440120023f840340119b5c006808174bb0001c4800408076690005ac80300828a8d00074480b641e820029e08000ef080013d01d76d00201f72fc006004cedc00400d6b84000e,
  0x36cdc000cbceb140054023d4c00a6132e58003002a9a8000208050770002fc8042080006106a810c0820800a7506e6048176049640001c0804fa9002568803008013bb0ed738808c84b750040839e20001c8080582d0004308016129954003690c7c800382ee5c800dc0814ca700159080080800edb0d226080a20deae4003ac09f78008608018c11155f4802a762c28005808003fb00fa08801e229e240044080683f00f9ec801201faf0004008054a9000630801a0802a9d0037cc804608040eb001e90811008a3f0d00005080e401dea800a60803c53002fdc8120080134300c5c4810a0396080078080db550055b880168a0ffc00960800fd30e4a20803008000713e6b80801e081e1cd0008648084497eec00aa080281b00674882a687c0d4002205b908001e965f94009808015cd0126148006080c0ef00172080280800b8d015bd08374,
  0x80085f0588908002618f4c0016409c800030052020007e0a050c001a08002a1072230806008000894c17b0807c10bb2800780daad80404083cef5000040812a080543500b70c808c080c12b002d1481120804c930422d08080034370000c34e9f80040679398005408030950005d08096080059f018c0c807e0802c4106082880145e67e00022254d0c004408002514daecc801e0864e3b0000c8802a42295c00301d045c006c080c6eb007c9480522759e800c807a788008e05c5a400a2080316d01345883a2029f4c003808028210021ac82ca08017e90164f080c4100002f978fd8801408007cd399e00806608001b7080026900efa5001c08003c70fb8748072080079d004878803202f84c0004084054300024c801a080510d002f388012158ad400340800e7513a4e48126433ce0001e0811b550000fc802c029a740016170220009c0383880002,
  0x803c17000490800ab0eca406500272ec00060940e43000010801c280ff8000c1bfea0004217bbb4001e08000e3080031d021a21002c079378000a08025f903ee14801451ecd4005e0800833001b90801a0800b5d11ca5c80900bb382700000480281b9f6c004208200f5000138800603c03c003208004b1014bb88078080035908003c700d1d90036080f20900020c805e082ad0100006080de080010f014c1c801418f7040082080a03f00ead880542c26b000087b4cc00010080091d02f2e0806001a6a0001e165a740018080ec4d00023480742a665c012608000a7043dc0863667bc4400040801597034af4801a0808041001328801e09c46f900001c800401ce3c00aa08000e313b100800a086e0390001d4804e049e30004e080266500e964801e0800a6f00d9c8811c063f40004c152bc8001e080011914bb548048080013308005d100bd2500840801181003ec48002080045500c1d08010,
  0x1b0a2c0042080065502bce0803e080401b00134c80340804297014d548012027df80036080204d00108c80320814ffb00102880280d1a48000e090703500004c8078080724301a4d4800a08002810800283015739008cc130c0004808002bd1b4c70800402f2c80024192c60004a8a1a8c00180800a6302b58c805208022e5133c3880540e91f0002408001b70b362880685737e800a608007c9001cd48048080314501bf0c837a080044f080060d007c5902c40802c77058520827a063bf4003203fdd800be080672702403c805a080156700a698801a02a74c0034463d64006e0801e0107a4a08028a1a7b00012a7196c00120534480020087e529000118800a0a81ec000804c29400702defc4000e0263f8001e0853b91000094800608000e5100720803a080051b0cb94c803601c440002408003b90068e88090073818007808006070060a880300435a8032c,
  0x801d2300c30480060a93df7000008803608c2ea5000034806a12f828002a14a3fc00c608005e7008bc88072c63654001a2b04c0003c080013d030518800604a3cc000a08008a5008358800e14d4b40016080003b080041b09ff61001208018550036fc805a0803e23000a688020080023b01191880309cd9780004080067900c4208012080041900882c80b401a16c00a808013ff000e7c82a20cc340032808010a500ba90821c08087710062e8800c0824e71000120803c0804c33001728801206bd3c0008080de7d0051dc800603b188004e08142a900271c802a36381800b808016b50618a8800c08001f7017250800808002c500c0a0804003b0a00042308c1c00020802c9f0011a8806c051d00008403c0c8001c080aac50081c0819a06416c02f408012c10075ac801e080f4030003f8842a080cb63002274806e08018d7007558804e081855f002984802408023f9001d6c80120801d390095908046,
  0x808bdb00a6448078082190b0000fc81ee1966f002289fb200057c567788001008006df00a87880ba081c6d500012c803e0809b63001438801008000ad080013901cff9003c03daa000144c0e0800040825d3900015080800819b9100041080040371880018080187d000b8880660807f5b002184802638a7600018080011b0102d0803a4fa40c006874c054006a021d68010232ecd400ba0dfda0000e0e3fa400cc080e93b000224855c41b6d4021658c368005c080007105717080360218d40036080aa1700063880180257680052082411b00123c8024080c2bd000474800cc1a16c006202a800001e126d94000c0adfcc003008020a10021ac8034081cdc300068480440807edf00616c80120801091005128808e0800493009aec802a0d4a180042033c9c000ea3a2e8010cc407700014026ea8032408029c30016a0840e,
  0x8001bb0e5fc483640805e1b00494480540279b400920803c35019ab081082487a0036c0488680054a04de0004e0808335002a4480180a24ac004c3908dc004e03c8a000426f6b7c007208005090121f880060803d1f026f7c808c083d2490000448018031c94002e08049730357488008051fe8004607bfb400b40800287030774807a0803059064070802e03a6ec006c088debf00009c806808057e500cdc486b4080142f09b7ac80060804a810037b880280940c800567156c40016434a300042080259700180c800c0e6d0c0020147a24001e0802f75001ee88094080083f2852d08012082418d000354801a0827b29000688806a107f34002a08001f300b01080a203738c007e08008270386d08032025724000c07db6c003a08001b101b300804e0801b5901ff748078025eb4009602d5e8005c047590000a080b0470001a48030,
  0x7d304004a0e7808002e48384c0006a0d880002401e70800d209c054004e081dae3001848816a10d164030a08001cf076b90803608fba6b000024800c080006d08accc800e0800a3100df108048080010f1ea0a0804802efd00028080189d231000803e151a5400b80802e0700870c8024094b6c00060800373080042d005dc100480837c1f000150807402b1080016083b71f00003c8066080b06900369082cc0803bc3008288807008024850e19d8801e080071300c4a480500597a40046512d90003234669c004e58e19000640800fd301a328816a4fe50c0096d2750801de08101a5001a34806e6068b000a6046494003608a3a7d00004880fc0800a5700a320803e080b40d00b24c801cc125dc000802085400100801d9f0008f48006140af00014498478003a080025104386c801a7ed1e000820261fc008a08088fd0005b88062,
  0x1e5f440058080207d0010bc80200bf03fb00000480d234902801720800af107c29c80140ceb0402560804717027a2080928ab6cc0016080036d02c5b0800808036cd000740805a08000bf02261c800c0802ddf008c3c80220419d0005002f290001008000c599e2b0805408171610000a8807e01d04c000c08003d70b21f4800c080c3cb00018c8006080068300b3108008194500053416541800720800a6100182c80b2080010d54dfb080e607d31400e402f774000a08001e70dea08805c09a0bc7000010802a1879cc0064054a1400547b0b1c011a0800067085188801202b3ec00d4080062b0025e4803c9081ac0012080183b05ff3080360800b51001454801c11d83400d2081297f000618801208001f701d4548054081fd3f000234801e080045d0ca140805c21ef6802ca4e449c01da2de8c0002a080d7270007f48012080587301b2a8809c0806ebf010fd0800a,
  0x8e304d000028803a01c56c001e081406f0001c880780211980014d696700022080060700ffcc8030080059300c7ec803e080061f004550811e08018b30203ac8074081e60b000a7c811e08001f3012b1080e6080161300bbe4808e0825bd300079882a8757838000c08306cb0001008006021674005e1d89f8002608020e70d93cc804cc878c4009c08071d1000fe4804e08003fb02ad80817c032ae8003a46b7d4004801a814000804342c01de1149180054080e71f000150801a0800fd1001c0480f60a42c21000010805a186ecc004c95d954001808077c5006954801208009ef277050807a080144d0c55fc803008616090001c4810008016e502e5fc80a208003371e27d880540802d49002d30801a0800ce50041b480641fca340044092163100002c803c0834a6500037c8090080a0ab000634816001d5d401e8076c0400880803dab014124803205779000281111e0001a,
  0x834c4000a0806b570007b08008080007f094480805e08005fb00cc6c8006080404300322880180212b8000e02755c016c080013727ae54804206db30026c56cf3800d6081234d0002ac8552032958000808026590035d8802a0eedbc00181402cc005208039e5004470801402b048001c0889723000090802a0800eb71eed6c80186969fc00ce072bf00012301564001008003470196d4806008147b30001a4800e035d700010082a8b30002d080185a3e40002c2d0158000c0801471001630802801e0000080080179f1cd500807208188ef001f9c813806b05c01c804a074009007b934015456cd8400bc5bc66402400fe23c029e36b5e0002a2fd03c002a080074bb780e8802a11c34c002408731bf00003c804e083afc10005408018080008308008ad0227d1007a1be4ec001c01d4cc000809c70c001e,
  0x176e440024088c5f900003c805c2be824002e08004a972b0d080c01cbc900030a5c1b000a46449c8000a0d70ac00320816f9d0000b080a8c73ee000dc4c669802f0cd72a8028208d945f00002c806cdaffec0174080653f00158c801e081ba870002c88040bbe9a8004a0805a1100055c807e08002516f495880221bce7c005c08095e3000bb480226d5b8800d827be08001208013f30037bc806c17460c001219ae68000204a2f400cad9b630001e132114001e08452990000a8801a08004ff003ba480ac08001252b97c4811a08043b5015eb8818657965403aab668b8017417969000d2080051100fdc4802a08016b500a688801e080501d00abc4809c0800293080033d008da5000465b68c006808001c903db34802440240400a00802875015dd4807e0dafe800260234dc002e08005513389a0800e1ad89c0090,
  0x807c73001b6c801803b76c00120800751008e3880a20803c0102aa5c805a04a2b0003621d23c004234efc00006cf867c007a1ab8400102080153d0023b48052c5fbc8001e1346940002cadb48001c08006f100a1a080060b3a540006654c1800060800cb3008e44801440766c0028080568f004d1c8026b52208002e33474c0006080af6d004a108068079580004031da00005c08001b1031498801c13a6d000ba88a76c006c08000e30823ec80668aacf8006008000b50e959880084d96c80018080014b02c24886fa39aca4015e08007b5017b1880b4080006d08000df1bec61004008087590020a0802408078830015a8800e0f92d40034080024b95499c80c6080018d080025f00ae4900b01949d80042081c919000554800408032c900312c80380800443018bcc801c01a01c004226157000183b244000020f253c0028,
  0x2ab24004c0870a9b00006c80061ddbe804940806ccb00ba10803408000fb0800443049339012643d78400a40807a0f008e5481ea08000c71bb880803e0598c400100844ec300003c80140bf2fc001602bbf001ca0e6a8c001808000a305df0480360919683000020807275ed14002a0801de100d05880045b60e00054047c580002083091f000a4c806008010bb05a424801846b064018a08001f3864f908038080002f065800804c080002508000610decd900c2034c3401440801fff0017b481aa553378001208090370052ac801c0516e4003c08033ad000ce4806608023dd090288801e08015c506a6148056080062304c580800aaaaf240048280000388ecbc816a069f580058046c080518080556700030880180809f7d00080880360806f1700fdcc8010080091d5fb794800208004eb478ad880640801cb70b63a0800c08003011300c8806008d2a31000018803c081a101000390801a081b6850009bc8010,
  0x803cc70011a0802c5bbf980006080016f080036d020835000a1a5ae800de3777240476080038b007b40802e0800f5b17e97480541fb5dc0024080388f01956c802c63cbfc000a080061f00b3b8805608001676a3d9c80a01375d400060800859047c10801a0815b4700071c80040475140036080100f59f838801a3f9ac4013008010fd1abe0c839208006d30034f0802808001250139e0801208356f90000b480507c41ec003008ad1c001e06328000167e1a940018a01184004e08075910003d8807e19fefc0056080aeb90011608018047c30002a080380b00139c82e2376e0800d60800b2d010efc80c84df7dc006c0a78dc00480800241080044300e955002808011630098c4800c05a024000e08024af014350805a032ca400ca08010730206e8807208003a11a88848014080049d02bb5c802ed2fb40001801e93000d8080007108002951a2f21003c0205080026,
  0x75cff0000e3f3854008a3a6f60001e080041b003a8480226d87e000080816a2d0005b0802a098a0d500001c8130d41b040084080082745b67c802a0857400020080061f014a808046be96a400060441d8005c0800ae7001cf0800649bd7c00360894475000068802e3000003aa3c5c801e2d08a00038080535d01bf1080420800269053084807608008bf06abc080542b84680014c1b6b001540804ccd00829880200822bef000158805a0802f5700e0bc80a8043bbc003c0802a9704d05482c846d6ac0266d4add0006608006cd0f40248144082e4450007b482b808023c90297d4805225d7d8001208000c53349ec802a0800dd3013710803008009f70237308014576818002808005cb0dac288032080005908001198c4a25000a0802597003480801208044bd00050480140801c8b02d914802e081ee530019988036080050b007f8c8072080006d032e68801e13017c008c2e85d4006a,
  0x80fe8f000664806030ae1c0046153c90012008049190088b08014026a8806d20800d8511eabc803008065fb000634805a07b1d000280801391001e60800c080cbb3001848801a0805c7d0012ac80120800f4300199080180805ba3002c80800602d7dc004c153e64003c08009491ada8c80e40800f4f005cac8030080098f00245480f808a663100007c800426142c001e103cc800020959b5f00001c800a08004a300321080380800c5f237f808012080074b00c61480549a786c000a0802443000f608014080d21f0038f8806408108a70001b08032dcab840028cc051c0288084536d0004ec8020056134010609b5e005ba08088d30050b4803c080044534b854801c4c0aac0018087252f00002480067a4240008c0292b80042087258100004c804008035bd05d3b4801a09367b3000010804e08008e10a0b74803c080026b01f9948010080022d193cec80480dfdf40026048f200028,
  0x800dff08b0e0801e08016ed0053f480780802dd3002b8c805a8adec0001e5d4d34003c0cb3dc001a17d6980028a1dd980044080060d01240080160802c170050c48026054aa800100435d80048080042d357258804a35968c0018080281300631c8060064b1400720802867000b50806674d614004e03df78000cc5977002740800e8f0873a882b2080161b06873c83f20816bdf001940800a0800da308c1fc803c080156b03467480180c4fbc001a41e9f00004079308000c080077900d7708056081219f0008848016080833500928880140807ba90057b080240804bdd00239880900a435cb000008803475b2e0005a08003f1436ddc80444f9a440012179a8000040c09a8002614e28c00420805d55000388802408059ed0002e0805408003df050ab8802e207cfc001a0800dc7061fa8800c083ed7f0002b0801204df6c00fa0800ab5084fa8800e,
  0x80496d00124c8040080039700f2f4800c090f00700003c800e337e700004080055100424880720693e4001a3262d00478080d7a1001b60818208006a3003364803408000a336bc94802c8433f4001202a29800460800d3f0ac4c480242d86ac00745046ac00ea0800a6f061d9881c20800119017efc80280817e33001e84801884f534002608012970035488028080227303bbc8800eb49644000606ee600090080042d1d6a4080a6080092302d0b4804808005bfdc7b148006268ed800660800059080017f035a85002a35b9380002983e34001e7656e8008a0806427000254805a0843f7300013081de11f3dc003208004810073f08048080070903a180808808028bb01adf080aedc508404e808000490800097032c8d0054080016f00ef6c8124bf990400080800685002adc806a080061f0484508050125630001e1c23a40010084cfb10000548056b862580058119448003c,
  0x8016330031c4803a0815355000408800c0800185060cc08048080279b001a10800c08017e90fa278806833512800a008001df044fb8816a0235b4046e04019800640817207001c50800802c08000120800265033644801608018c71701f0805c08030ef01716880a00801a6b0553c8801408001df08002f9008f310040080902301107080c008001a3141f90804807e78000ce03b1bc007208054b3025a0081ec084767d0000f8808808002230966188072080094d298cd4801a548800001c08119a7000858803c66bc10004201ac4c002c0e5534004808013ed0e1ab48058779184005406ca74001a08000a7087148811e06b6c4006c080e7dd00023480da48be30023e29ebfc00360800a399700088032081284d0000d480346a6e54003208203a1000cf880a0080078b05dc7881f8058ff800a408362c300010080a20800fad0a706c803c0835aaf00015481540801d3f001be480b60801fd30babb08066,
  0x2306403b00adabc0108080c71b00067480ea0800611002f4881b608036bb00166c80302d87ec005e77d570001ebefa1c0024082945900072c8054082780f0000e480060337c8002c08d200000a03810c00a23fe4a8004213e3cc0032080007f6a784080589bd9f0004208013d50a4b2c80120803e05000af880320504a400660800bb9021478813c080035f009240813a0800a9f0015ac8648080405d05096c8034080110b008cf480320801381001690800601edac0090a4b694004282bf400040080a4ed002640801a2b6d44000a080d2350036d8801e06cffc004401ccfc008414b25c000a01add8000c080009d080016701fc81000603a734006002ce1400080b9c2c006a08003374eddd08060653250001272600c00260ba22000044480980018083243b0000d880501126580064123600025a,
  0x39e9d40010395cf400c2080098f0a1e60806604918c02401e5b5400160802c0f000b588024080d711007020805a51348c000e080004939f3708066465bfc000a0800b8d023a908024062688006c080011b080019907299100c00810c190040b08020081250002a08010bb000f3481140548440102045310021c0823f09000098800a10b1ec00ae08002d7230568807e9c2e14002a08000f1080025901e6190020081048d000748806a080019107d6dc807e074f28001808003e50bad98807e01f52400420801c99079608805c08009a3002360820a26e56400ba03bfd801840800277051750801a1bc80c00720918d23000038803408008db005370801208008bd00318c802a0800d0317a5e88012080035501bf0c801a08006d3015740802808004a90dee1080060871e130000b4803e080946900ca18806001b4580040074c8800240800047057ea0801a080457d000584807e080002508001c142bad101ea,
  0x801945005934801208006f1105e28804a0812eef00031480221081b000060a872c0036080384b0013088020050618002808227e3000618800801a968002a082f3e90000dc8004080325d02a984800608001f708002b305217100500803509043a308360080c365003af0856808c1cf3000060818808014590c625080040c84780062b523d4001008aa8c000c15381c00260800a975cea808018789b90000c081108300518880548b87f00010081a5df00213080086bf860000c08009f500465880460800e4b020c6480782b18ec003c0801e95024e7c801808040f701893c8054082cef900069c800608020c30413d080a2080109d0a23b4803c083d24003c08005031083e4801408001671c7d34802a02c2c00070082dccd00072080180431d000427552bc01b8080d55f00084483dc073fd40012080018d60432080206738e00058080035504989080081494e000720800e3500191c803c,
  0x1f82e80018080582700031880200808023001b88804008083ff000378804a081dd3d00040c800c0251e400b40893eb7000044803c08003770177ec80224bfcd8002006209800a00800067065dd8805c08764b3000040808808002cf017d30810a01f69c045008069a30067f480c0080326f025e7c80280803659000e4c8002048728001c0800cbb7505d080187a8d400074593d2800760803f590039fc8066420360005408063710051d880060801afb161d54800c08118a9004bcc801e022728000864c73800040804b13002a00808c08004072b75d88060080e521001978825c080031d08003290279f1004a9992fc000c0800b4700e20480160816c8b0003188026080dea7000f6480ca08cf881000018809c0800067040f80801e08018a700306c809c09a5fc03ce1647d00072080024b13e49c806c08001b1080024102bafd003a0462c000060800647013f8c80ce01f1a80058437b98008c080205104c2508022,
  0x80422f00047480e608004eb226c3080e81ad5400060080025f287a00803e03fb2400040240fc000639369000140800ddb01ea28802808048e5009588808c455420003408000a308000b3179449003c033f000362080386f019d548042020078034208b4d2d000034803618d258001008002ab040668c01a0375ec003a08000e308001750378010050080050b09d1e0800c0801b410488388010080443b0072d880909b4a9800f00dd8f8000672ba3c008a080b48b00046880320801625088714800a08001df0de39080360801af30121d48002129aa000040800335058218802a08189d700029480480828ca9000d2c805a0800989002b808062080a3b7003c8c802a0806aa30015c88058c56c2800fc14de400380380140005208010a501a5a4801208021c7003d388024080021d0152d0815e0804d29004d848054080a8c1003724807c030144004208019b50d263080e608024c50048dc808e0209b80198,
  0x8047c3001de8801a08004ff00404c803a08002690800737007aa100420806d250005948006080011b080020b07adf1009e080a855002d4c8010080008908000b3a1427d000e0800d1f179ca880480800a61005668801c02997000740804339041458807e0f8444016008001332bb87c857e66803001b4080014b080026505824900264dd4dc00b20804c73000618808a0e7294005a3881d000ce16a7a4004008019510045e4800208000bf6aa950800a0800ceb0059c480121e42d8000e13b554003a0a69c80122080013901c8a4801c8af5040048551cac006e08007d3094c00800408ca219000018802c1349e0002208003ad0811a480243ec904003808f30c0012095c80004e080115f0018ec802a080664700407081960809ca300912c84e8080121f0024dc80ea06e0c0001e08213fd0015148016080556f014208801406df10004e080146f2b30b4800408006b91907c4802a2eed0800320812ea700038c813c,
  0x16dc70000c08032f90057188116818f2401ba16b588015203ab6401f210ced001a80800d793e0a00822e0800e1d0ec72480780d110c000808d3c4004e080058f0de658802a0800551005e4c800c68893c000a0801e0100a548802408000e9b10b40807e4263e40044085b417000184808a0800e9b0031d880822482a4006c0800b23538a1c81226e819800cc398db0009c69b61801c8cc8cc800040802029087ae0801e08008230ea87c80a411eaec016e08000c117044080100821ca1000720803c081aeab00067880060800d0100639c8036471c9000ba14f67c004a03ddc802c4080c7390085a082bc080f30b00082880240800a7f004020800c081c837001428800208005272836cc8066080e3570001e88024080007108002392a6bb1007008002bd113670824e811e14006a234de00138504510002c39a178000a13a16c001a08001cda348f08004,
  0x3376a000480857511000130805e082464d00006c8018081273f000234801e08001cd127ae88026cb6e0c00120801ca500114880281224a8000c08000b50629d0805a024b1c000c0800151046c5c80600806845003f6c806608000953ddda8803208dff45000014811208008219e019080ea08013c31e045c8072080078d3a9758807408005db081070802a082351b0012ac80a8068b9c006a080026b0087d8801a271244046c0801a050e31b4801e0800a6101bbd0803008003df029e5080089224200028080066530e91080860a81fc00f6081b80300014881a8ad0e38005c1e24b00022080048b0059dc800c08000c72beb34804a080715d0002e0801c08011830084d880082d156800040d67d0001a0a1c5c002aa17ab8007e3a47f40046333a80006e0861f7f00005c8066a2d2f8000c0809c230001c08042080042d00bbb480841179ac001c0800de71736c480320a76c970000088004,
  0x808dc5000a8c803c06401400089fd354003402db04008013da2c0016153588005a0465b4000c080033b35748c802006f3a4001c4fb3240062100000d08000e9646db1006c755d58002e080238f04bbc480ba0281b800960806c7d000b7c801e85c6e000083cdeb000a0d7dab000b0a6c3d002ec01d05800260806d2b00139c80ca080076145e11880300808dad00043880cc026dc0003008000ad08000fb0ac321001246143c004a74de08003002bce8030c6a0750007816cfc000420827540084081141f0009ec80580802a83014574801a08037f7004d90809c080136d02d898803c0801e8901612080121e85dc00340800c9100783c800844533c000a05a510013808000f1080030501770100181d3010001a08004a9158a74807c8b4c1c00120800481348a8080b4d28838015c0800089410be08032cae70c01ce,
  0x2c8a8004e0800b030cfd4c80360802c590005e08016024aec01be0803e570563d8804008ce0e1000018801429db300040080065b00ef7080540809b9f001bd8802608003ad06d574805a0803e0900d7c88018080991f004078803c08007edd1f140836a0c12fc03f629988000f008008db003060802002c4a0001c080042dae4a8880120d634400bcc9e78c0042080181d00374880100800ce32910a8801408007cf2fecc0803c080037700d9a8802a02497c00062088b800180803a15008d2880c4021e70004a080cbd50044a4802e0800e2f0011408066080118d02673c80a808005271cf4ac801a10b79001122554bc04c808010f30c5e7484e20566d8002a924cd40018052174002808eee4004a0800757017c30803008029d50005f08004059958001e1a676c001a0804d1b005bb881020b3a64000c076c6400280a6734000e080009508000a7ab81b1002e,
  0x1faa9c0006080bfcf000b108012081147100024c8026043580009a0803161018e648012402168003c0435f00032982f1c00d230ca58002e08000ef08e8e4800257abe800b4080a12f008a20803608006d91f009480300feaf4004203e7500052207f9c002a0800edb012be8801aa8448c0388080035950e80c823c0802ddf0415e481480801a930008f4801208013af01e8e8802c082ac7d0000d080640c8ce80042604dac017a06a11000540805cf9013a5880060cfbf4005c0800dc901f9dc800c0eb7cc000c0804e35000344801e083e3ef000068813c0800eed008ac0804437b6c8000a08006230280d48014080504500409480181000065515a1c801e0820a550000d080700806ac90005d080fe1f3c0c01540947c3700000c83265e804001b402488800120e7084003e187a68005816ada800ae1dbfa4003208317830004788030,
  0x80016703ad10800c08013430589f8801e08017e12219c4801431793c00dc08078dd00803480122ab808000e08293c5000484808208002ab0962e880120994bc0012080e1770005d0801808029030c16e0803e08b2c7b0000348078080408700d13c802806daf4003c03b2bc00800801a11011a6480a8080cf8900508c83880818ceb0009e481be080004709e570800436331800ba05733c003e81de3800760803eb900279c80e00802d9d01337c806a8285e8003212578c005478005c009686cb600100114ae0001e08293e9000a14803047b2e4007208005d50031e0806c080038f09b0288054080024b00dc20800e52729c0022259bc0001a08478810002148036080102b015020801e0803b2101ec14801008c731900006c808c05313400100821b7b000174806230ce98028c080075500837082f408009e300c468812e087b24500002c805a0800b9b002348810c08019490427208012,
  0x1f7244000608022f705e2f0801e0803923003b6480380807e91001324800c080048b00a33c801608194810016e08038080477101a950801243b20c01180a24b4f00000c8122047c18005201ad9c0366166cc8006c08009550167d080020800a390a27c4800c0528f4001001ca04005401ac640062d9e47800ee11454c034e0902283000030803208010f100383c800608024c5001cc0801e080108500150480460831663000168805a3f555c0018080336702279480b41559340068087fdfb00004480060800b510e90908006c9769c000c0800925942b2480522c07a80038080cc59000a28809a436d340032655780001c0800e4b00d3388008081698700011880c6080344500196c8096084b7af00008083cc192d28005a080f87b004dbc82340e659c013208005031dc7e880281afec8003c08001f70f6ea080442d83f800400802195002298800c08005150037808018,
  0x1c95c00da08e64ef000050802212231c001e651930000e1d0d2c000a080a45700018080d80ba690000808039a10218c0803c0800419075ba8802a51a574000a0260a000f07a5200001ad23d5400f40800185392fdc808c9d3c3c0036080011b33fbe080ac08002690061f8813e079d6400660802309000b408002029e84002408012cd01b794804608061c9009798800e080605f0144bc82aa14a558001e1465bc020406c0fc006c409014002408001df080025100b815004a03aa8000480813967000410804e02d3bc0036080082300744880120803a4b0442b480dcaccac40048064824002008028df00059c8006024590003a01ca9401dc1e7de4022074172c00c008d134700003c8062081179100338082b808004692f999080c60c8fe4018408001a3d277c480020800e5d00aef8800a084ccc00080935d63000014801c,
  0x8006fb0029b8807a023b84001e08d30ab00005880244bbd70001e080266f0016dc80180596cc005804bc6c007208008f5071cd080602ec890012c08035d50007088084080648d0095708024665a480104080211300fce080664b2ddc000a1ffe00003608030710464dc807e02d708000e080af33002b4c802e080e42b0001e0837208301250004bc80f00801475000aec800833e17c000c1ce64400120805a2f003250801e0817177000104801ca9d40c003808ffcc00b409ba5c0178040a4c00bc224ddc0052cb97d8004808002831f01288050080824f000818800c01c7b0003c0a0cb43000008814a166984001208052270016c0803a05751c005c023024001c29034c012e08000a7080027701708100160800cb502ae4c81260800cfb094a8880b6036d1c03460252f00180327270001a5439dc000608005110048b08076,
  0x7c2d00004080008b080028d01c66900740804a5700044080040de4f800840800a7fbe113080aa080469d039314808e0813ba30000c080786e66100006088b331000084803208003ad06b3e08060080683b00832080460a0d98500000c800602f32800300806c35002ad8805608a863b000034807e4800002ce7c50c040080244d000d80836c07d4d80050080574d0131c880841d09000060080476f002140803408293210005288002080024108ce94806417340c00b60830a0d0000e081a49e084800301bb8d800e80e590800ea03183c00aa8a5b00000c1ad4480078080011b084a58801c0832dbf0000c0809608043a50088d480541425cc004208059890013988032080013d08006f100d3e5000a06d590001408003df029de880521848cc002a22d610004e080566b00102c81260cc558027e91a1bc0094080004f02fae4805a08000c10d6a10808c08004cf21603880ee5f118c002a,
  0x861b1d000030807862b02000c815bc90001008000350800101094891002008018d9001a308028080214f001560809804117002b09f82500188081fdf9000080806c08003a90056d8806c0e8670000a080e73d00210c800c0801b47000c0c802a566bb0005404ced8000640d8ec009008000c10476dc8002062e5800ee0246cc006e0800841d347408066080e8eb001f54815c93c4b4003c080064130e45c8270080006108000df08563d0066080470501d078841408069000ba0800fb50411dc8024081e67100017c802208056330335108056023384007c080002f7cfa048018cb0a2400ae08003470330c0800606d56c000e8f370800100801ead10f3f880360800fb3078114804208002a108002dd03d36900240801981004440803008bf8bd000060800c08034a5001cf8803607c71c0018222da4001e081a1f1001b90812c080682d00feb8803e63fa1c00b405b88c00043a0fbc01be,
  0x17cfb4028e023fc0002e08007ed00891c8018133d7c00060c9d380084082920001e6bf994002a080049d0d659080c20a3334002e01a910009c022308003608023c901d03480240801cc90087b4808c080078d07c6b4805e082232700009081be080026b079ff480160800e210019088012080011906cf0c808a082edb900015080e00c60d0016e08008830210f4808e0800dff745068800c08002dd00b640804e08002f900b0f4800e0800281030248804e08002510a10ec80f6080a27900040080160800aed011274800e08030d1012448846e64b28c002e08001bb080059f010381000e080089b47a634828e0801093007718800c0807051001df0806a55c9a4007208018df04810880061bad6400365e9b00005008005cf0033a080041e04c8003608001c9016b5480320425380010083d4800540800bf500b1c080240803173051288803e057c4c001c08000473e127c805a1bd1d00060,
  0x804c7f002510806a061f14054007f14c0024080207704242c806e080377f0063e8802208000350830dc80021cefd0009608247af00006480cc0250f402a40800305009204801208029050076e080d80802eeb0007b08014081ff0d000338806080e5580052080337f000cfc801405e0b4001e574b40002a0857ef50001b4803007949c004c080188508289c80140803be1001c9c801008574ed00009c8014080018505528c8196080120d0028c883cc080013308002510177c100f6080055ddd4eac8002084c66f0000508016753aa4007e080103f0019988014080180711d100804205e1ec007e0800f4d1ae280811a08b788900003480460802e0d08b2c08042359d240038465f7c001802e20400f4080161b00b2bc805c03a72c00040db2ac001a0804db1003140806a0800bcb20b494804e08001e7d9a79080683e618000fc08fc18023a08042e3000a4c803a080247d0011a0805602651c000c,
  0xbc574800482c220802020869d2d00009c81ec1bb8a400023b96480114080005303658080e209c1a4001e081219f001080800808b0c0500007080582800003d36e40800201b394003002083c0036080045dd06f90801008002a121aa7080d20455c4005408029a100afa4804e080d5df000a98801a3bfe24025208042430007f0815a3df38c003e582e6000360806c97017134811802a4d40012174960001e3435e400080915457000014804e080112d005b78807c08897410000c0815e080310902506483dc7f0a94001406854c00720356c00010070260002a080184d00b49c800608000a303f3c0800608078a100033c801405fa2c00580801b4f02fed4804827f6e40134080242902bd84815a02b77000ec053a08006a0855a2f00012c8062080959b00574080220803b5f0180848026045830001802d680001008006f1196c208008,
  0x8003a10068a480240807393014efc802a04f6a000280802777000870802a0800503721e0c80e608040df003fb080ee2b0c8c001208011e7106bf0800202af440018080036d01d3d480d0080349d019aac8200080cf7900539c84320236c800040802b3d01e15080020802f7d006ebc802e6b8d7000843a528800600800fbb00de788114080040f0074a0810e080038f009b348012085a16f000060803279a44c004608003d701035080440800a7b12cc58803c10b490000455ae98009c08008bfda70f08066033984003c48c93c004408010f123c42c801c08058ff013a1c80020802795002cd8805a081b34700193c800433060c004e081e6fd0006308024080490d004de8800c08135370000f08486100002b6d1cc4805c028fb4001c08001074c056c803e098aba900002880180807a69000db880a6080004f08000d3125fad004a080085d43afc8c02408009a904d4e080580e4990000c568128001e0807d33000d5c8002,
  0x80198102d294809e044c900136080c88f00015c80240800f0708a9b4806008000df0174e480200808af1011d94801c08001d301988480502a8f14001c64af940066080013901068080c0080481d000c0080742cf90800f40800eb7021ab085a245c9ec00ea08098810002c880180800be91069a8803008028db015ec8801823a8a8002e04491c001e100a4000780800ffd322ad080e002d95000120800059124de4800a08005b308006cd005b3900601b34080006181e8400a4080097110ad048034080388f04ade4800214d41800a80800d030134488004080004308003e5110401000802cb10003a0832f2f000294803c080154106345c804802507400a2080f605003d50845e5395ac015a080045d00714081800801c09082bc0800c08000c50636a8805ac9744c00320802e3701a870803008381550002f080e82476e00032c88414000a08002a1038f88804204770c004e100071f0027188086,
  0x357834005a080024bb6aeb882880800841013938812e08000b5087ba480307db59400220814863001f38801a0803a150050e4815408021b30552b481940800e3b011f3c800c0813ab700019c81f00801091001e3c801808031430212ac80620801511003d28801c0801d89022ec0806214b304001e08054c5007c408090341da0007e0c649c008e082eac500007880304b0be80024063c6000060800a491605e4800e040f780064baa0500096229f2c020c957d7c00d6080607900120080300801fe10ee7a08036080359b00186c804a0806e290006208042081624f000274802204a11800180801633007b188030080050b08005cb003a990140080528100282880b408000d3081e208360089bda30000208010c1f98000840807fb500a6f88006020fdc0032435448005a0800ef900d49c802a141e000064032d4800145f40b001d40887ef90000888006080399b0006148004081b90500069c8084,
  0x813c0d001a9c800a08008ef00dad0801a435ac40006080067f378c5080720804d330003dc820808002cf0b8c14801e0800dff096fc081dc19629801084fb298001c08016691097408060089e800068154790004c049ff8008408011d101d5b080c89c928000940f493800c803cad800a008002e3008d48800e03de3400127af73800040800049080006109684100500803b7b0025a0816e080047f1a2bec80520800ffb00a02080c00834c27000060811c08004090064d880fa07464c00920809f3700c3b080c408010a5192738805a49389c000e0804729005248803c0803bd7006580801006ca20002a08002e702c43c802608063ef000dc0802a080010f0311e48232032d18008c0249d0001e0b2f4c00c408116ad000744814c0801f4b009fa4804c2c5d4c004202dd08006244a52c00c6080440b029ba8801c037bf0000201ccb40094d55bbc000c,
  0x80815f00156080129dc9d40068076e2c0154080102b0122348012af0b600012080036d01449c8062082298b000278807c4e6f0001be0801c3d0056bc82140801aff10e30c806205393800520800841095b1480ae036708010a01fa2c0018081ccdb000b0c8042080038b00fcd0804e061b2c00220802add000f30802a0651b400120abd08009e08184c7002404823a0804f3f000c0881bc0a9bb00022080062317f61c80182d4a0400060806f4d00051080420800ab500a11c801a080016108001a5012189004608018770012fc80140800bdd0046b4803608009a901d8788088083a8f10005288260080f08f003b08805a0b9e5ab000004804c080010706d6bc8116db0d7000463cf354004802e7c400c86c10dc0040080328d00f8648092adb5a000180ba5b000100837bf1000090803016b2d0026a080005302dec48354086f2650001ec80140b2a44000c16d1640018,
  0x86efcb000104801e09e368000c0c0a70024c039e18000408005cf080073700453100121964f40006122a60000c08031a900f618806c02475000020811f4b00010480225e4f580030a4ae58002a038154001e27a0c8001a0a0fdc005a0802fc3003a708258080009701c2a080f4080042500931882de089c92f00007480e2435d9800300801ae30170b8805c0801087001420807e0831440046080016701a7488066d39d7c004208001f3040ae8801a2923840004083830500006c804a08002330800599011fd9004618156c00420249a8005c0800281797b10801c0801db316d17880560800b5162f92c8180080a6f700928c80e208004cf005f58808c0a64b0002211373c0072080010f27acc88080ccbac8039cc969b0000a0800f3104629c80720800097cf21a88048084ade50000788008080086943db4880540800f4301c0108078080230b05f2a080840817a1f000e68801c,
  0x95a0dc003c49f8bc0072081ef1f0003b08042081a2190000c48052080a85f0075a88086082272d0001ac80820802923000d388068100016f046df880460800b03024ce4800c080360707fddc801208011c33ceb80804808000df0800359042bd1013e081aa2900177c80d40328ac044e080006708002e7107911007a080561500074c801e08000df080022d07b101002e19da84000e1b8ff80024081b817000140804889629002080292e00138a82e50000605436c000e05c948001282708400881d535c002008000a70279d480220800829004a70806808255f1000880800676b494000a1e8be0001a4c744400305cf1a4001008001df0463bc8018be8ec4007408271d9000164803c08002b300cf7480be080618b003ae08006080454900af1480b60b61a110000088474080949f0002c0809c167608019e0815065001094803072cbe40022091bc39000018802c08000e3013bd0801e71b0cc0048,
  0x80035b05b2008072093cfc02d8080015b00e074800a1fb198001201d3340006080003d83f6b8802c080045d003e908048093940003c0800b03121ee8801c08000c50800115022111000e06904c000a08302dd000060805008000c702b7c080f0080658d0019608438080049337f5708048080463d004ea080d20800119015514800a01a898006e080150b00eda481c20923c7700003880040ca2c000060812eb3001adc8006185628001e06999c000c08350210002348074292c1c00160800047056f40805408003d1378c48801a069eec002808029210039e4804a0b16800006080481d00067c800412cd140018d7396400323403880004996870006092a4b0005408021f5001398807404d68000240800f5300360880dc080051b02118081040a5d147000008832e08c4c0d00002480ba0a4a4800069319bc001e20c6a0000804caf0009c080037317ccd88036,
  0x855c7f00003c803c08003a91f8d44801e02e06800800bc61800f4080035f051ab08020ad18b0000a080635f004764801a080047f06fdd880640a2e40017a0805281001044811a2d1ab800260962b400bedab1d0002a080015d34be1c802a08068d70006a8803808016390166a880960973b400100814999000cb4806287c398001c01cc5000800804e3500e990805a08016b51056dc811a09eb8800487198d801c208f104013e08001df0aaa28800498bef0007e412a1c000c081563d0010bc803c080006508002bd1761e5008a080013308001c10c783103ec05eb58006a23dc3c000c0db38400140802f51001bc4800a0818eab000090805025361000463e5c14003c0c2db4003c080f5830001d4804e07429800540800aa92151308014081e84b0006e88004ace6c0005a10eb340020d90454005408031d5027f448076a79a78009c,
  0x5a463800540804bb5000420829a136d1c01f2081d08f0000d8801a0d0a8c005e6cf3780032080288102e57480c65216d8001280317c008408090430001f480281af694000208021850163888052057aa400a805408400260410c800340819eeb00024080080c0c10003a080b6630048548036080392504575080aa093b18d00002c80ba0800e750b9df8800a98ac0c002a0809c9d003a20802a18498c00440805f950044fc8138080094f02887c80ee05bab800de3af464022e080e0d700096080140804be30178188160080029501081881c808fbf8006031cfc8004a08046d300223c80185ab21c0016080094903e298802c0801d2102a520800a0809af7006ec4802c0e1034002408de31100005c80608fea2c002208028d500be6880029fa40c00722323400328080026b0800481017af100b6206a4c0186080156b002c68800a0802029168c24809c,
  0x19bbb40096312be0008a34393c00427f2e68000408010510285c0800c08029030946c880e4100001f308ca080aa0804c7900916c81360ddb20000c0800c89002fb8800608000ef06a4dc805a1c9ff801e808007d309716881ce057bd400c6be699000ba080012504de4c807c080050b050ebc802a0800f0b03f3908018080020b0cbee0800e08cb86100001c800c0803d3f01dd44800402d90c000808018d1033e9c80be8d2cb80116080040751f5a4827a05b0980006080a20700030c80300800a2107aab4802a0ce29800540802285065b50801404b998002e080019908001c1071ebd004a937f4801720d1d8400a803e16c037808022a306723c8036080018d02e6388026080893900686c803a6521880002087f69900001c802a01ac5000600b65d00012080358100295c802408097a500d1cc80429a34e0002808001a3050af082a205b13c002e080010d0d3d108054,
  0x244030000608336a700091c803c0d9c94000608008a50b59608028048ab000d20809ef900ac5c803608052ff000cc080500807a05000ce08036050e34002a081039f0015a08004080a301000738801e0a2444014427570c0200080fe41000124820e08000fb00f8e88282080006d10ab14802a39462000382460d0000a024324001808000a308000c72d350500a80801e2b05d84c803243937800060800d3f00961c80840800551009b14804e2b6198001005a28800140800257080040701f941001e027d64007e33c3b80028253488023a049ee400202ddf3c000655acc8002a0ebb0403ca3610500062080c81d006ecc801e6a93f00040080035b012030803e0826f4b000cac800acee380000e0800d870c0dac8046080594b000cd8802008017630038688018083b2190001a8801c0802ea3000630805a1ee064001a0818ba70009e8806408000a31d838081fa,
  0x8079070004e0800608058a90007a4802646ca38001c031fb003420802ff900075c84b89972c4005a738518000a08026f5010314805a0800d2b35b62081b00307800018080254b0007b0805c089b789000028800c088b9df000080800c0325b8003679fcdc001e080050b00a040802add96540070080edf500051c800c08151450002f48014080eea30044748018475cb4002448946c00b226b0500050080150b2902f0801c08001bb009d08808c08002592ea680801e080031d03e42c80180806fe30074ec803a0800095080013d2fa061003205530400a008054b300ab2480480804b0d03b3ac801ac74908038e081cc5b00021c839003ca5c0030080bb3d002724808c080730d01192c80120800b4700a3a0809cc60808001e0e02940006084072f0000a08072080015d0633a480308cf73400160f0150005a0800e71003f2480ea02ea2800b4132480001e0a5e34004a,
  0x8e20f1000044804e0800d55019be8804608182210012b4803c0d3efc001e02a228004e08009ef0642e4801210c7b8000c0805e39000870802c080979300ed3880a621078c0054baf9fc001208030a300a080832c080b609000778866608001b724c194803002f0e4001610143000120800b1503708c802a080d979005aa8803e080f5b10047b4806c0804d6b02dd3c801263ea200004033438004e0800d8b001ddc80200802ac5006d64801c080040974676c8024022d0400020803d21009178801e4cf0f4005208024290e46a88044081c0ab0003708004d1a048000e0af45c0018081d7a10002248082080022d224dd8801e0279e40048543edc00069430e0002a11451c00b40800683014394800602d768004808002c564db3880360909540024080302300cd8c80140850b0d000064801608002e300a9808024080349d000b58805a0b3f1c008c0819bb90004dc8046,
  0x53b5c021e0800ce5041d20800c0558f80648050938001613be3400020813b6b000aa8804008045bb002118802a0800515038784800c1433dc00560345100028089bb1f000060807eadce5c00420c5b20002a01f3bc0098497944001208a03870000b8800c5aa5e00006080062f098d64807c080005905dfb4802c1fa5240046047ef80014080006d08000a70462b10006b29e7400640c855c003048ea2400741eaed4004008001f30fafd4800601f878001e080494500138c800c25f4040002024470032a6846ac06660827b75000190806c024b4800160831b610000b480120495a80024020c4000c60802d3b0060e4806608013f30149b88006080401b0007bc802a065e9800021b95d4000a08024a1056df0801e097e1f900000c800834b87400583db24c00440bd22a70000048004d8af140020,
  0x80fb7d00618080cc080417b049c38800e0821e290000f480700802f5102b6748002601da800520800b65001e9c80320809a57007e208078044630000a0e52fc00140801079002b3c800a08001fd7b576080a8628410019a08479bf00004480102b8864003824f7640018601e34003477eaac0026086d85f0000e88042060d34004608032630035b8800e370c0400106ac164004e08014710018c0817c08017c9003448843803f788031e08007db01ddbc80124f4558000a1897ec0018080763301266c8006080063d098bf880680800949002fc8802e0810fd90002f4801e080069d0048c0800e08514930000ac801c026fac00a40800c310028ac800608006490436e880640800ac1015f908044068528019c12c2d000121028ac000c069474000e080c149000718804cd331a0002a08030fb0004bc800608011154161c0803c08001df0bf6b8801e142a7c0078,
  0xb894a80018080826f000568805e08001cf0142ec800e0801e89000c1080f6080096b0111f4801e08001510db598807208013ed0ff704810ec24898047a080025900b854801e0801247002de88010081533b00040880780800049173b988006080ec6f001374800c080076d08309481104ce5bc00247033fc008e6ce7c0002660a1bc00040a40d0d00000c808c05fc0c000a214740006008000e5080016f01d881006601a9c4007e141e5800720c97440042080050306fab08036080006b0618e4801a080062bd8e1b080049ad988006e08d0faf00001c8058080481301c23c805ada950800b60548d400460807e9b004b908056032d940250080002f080035f08bb3d004803162c003808012bf00c334809608013430079d8804c083ee4b0000608008080023b080028301d811008a080041988ebcc805236286804d00a3a85f0000088030080a6e70004a8801c08001f3080040f00816100722c4a440050081bd4002e,
  0x2518ac001e080017f010f78800408048ef01bfc080600802800072080008308000ad022c5d002408413db000114800208004b122763080dc08000a710687884080800bcb00bb68801a08508f1000044800a080025701ddc08054080020b0160688006aff2fc0060cf30540036080079f0cc2a0800e081e3a90000a4800c158be4002e47ef50003201cb4c003c080441700bd74803608039b3005eb8801c08001cd089bb080840806791003af88006080013708e83c805c2ce52c004e1920580138083bdd90001a8804809b6a800220802e1f03f81c801a0948f090000108024080c56b0001b88072c7510404660808bbb005028800c0809c4d0016e0801408023830009c880960801f990021f480840800d55001b5c822c080010108002dd0491c5003608001670480c0804e08109f70001ec806208006b9046fa0805e080ac8b00051c80240854a1b00003c800824fde4004c09122eb000024800606b9b8008a0841ac70002f4803c0854f401e2,
  0x7aafc0002080043f12f548801c080007f035eb0816a5f2cc4027004e94c02d00804ec100211c81801df60c02580895d0100001c801e080ab5b0008f0800a08c844000c0800107034b0c803c08000b504743c802a1a3e0800063439140038089914005e0807f19001da080180815e510005d0800c0210a8000606408c0020b2bd540030080810d0005b4809a59ad68003c08000c10fc240810a08002ab008c3c828e0803037001610811e0800c410319d4804e08cc0af000018801e177d8c00181dd99c009e080061717c7d080a00814a6d001950821208015410c790c81ec08107f90057dc804c14e65c003e08000351174c080a863d130001e080007f06bf848052080ec4d0002d0800855de0000040801a05001b188024039510001e082659900093c805a01efc0009202375c010c06330c02d8042824008e0676680014081692b000e908006,
  0x820bab000e4480100804879007134808a080028d0b35f8803e0da0fc01840c6dd4003e080124107db188034083e84f000120804e080385700047480bc0338e40456080014b05aee080ca08d9ac300003c80140801d230288ac802808006b928b7d4802a042000005cb642f800400800745300be8802c0801b730035f08042db1c4c0046080139d00156080024a3314000c8b4d8c000a0207f00002080fbc300104c8154639fb401d4098a1fb00000c801408016b50167e4801019ee0400060867fb7000138805453f46000fe08052a50014ec829e08002cf02d58881d6a48c1c013c0a3e24003268c7a0000a08004fd1191b48042090f01900001880d20800ae50014f48006085057b00007880360a014f700000c8050087916f000184801e08016ed00af70801808068ff0003a080180801bd71cd8f080300214d000703922b0003008000f101ce30804e4eb4e400360a2d38007e,
  0x8088f30001ec801e08053450021d880a80800d8178ad88800c3c999000062b5b4c00c050e74c00020800581154d00801001fc2000320806e9500dc3c804842e3b40010080006508000b361596d002a073de807580375c801d808004450800623006859001a080d89100058480160800a7f015d388012080033b68502c8020080015d72833c800408048b9001c2c800609b64000a208838c007808017f3193a648024086a540032080006d16fe20805a084814500028c80a233cfe80030080130d00c658800408011f5050d0080200808f4500c5c0803c058a78004e868f3400700801e4f00582c800e080ddbf002110804843c2e001ec08014451f93d8817e0beb84021808012cd004c7c818a08000fb1131d880320802a4f000dc480040683ac0074080350900b264802e080004f04c338806c035280006e083d5c00060273b800e208001eb30e18480842acf3c01860803cb50080408002,
  0xdabe18021008003df00b95880660801b9d03ee8c80ea080081500aa88821c080033d2a2190833622563c00ea08012cd083790801e1fc47c000e084a28004c0801c991376a080260bd8cc001246da70000a080015d04d274807a08216f7000088800a0a899c00380bb4bc00242339b4001826b2c4005208002332207b8804408004a30070c0807008098cf00d02080440d070800100ca63800065386bc000208002574f0d78800c08012fd004d50800aad1264006e08002410070a0809c5983280390de0ba802a073e57802ee38bb8c0022065c580042028a3400060824d07000258802a2bbfcc000c080a6ab002f34801804be940020100054000408002770313148006080092b5a2aa880f20b185400422117800010dd0b20002c01b728000c08000c1034a30801808c8309000040803a0800925304e24800c,
  0x46e9480084080023b185cd081c408001bb4e8938818005d7d800de081276d000cbc823a0800287006248800408221e90000908080080041901b950806a08000f101260c8036b209b0001e52943400320801b41003e90805208001eb12fd44809c0835743000834802a08000df05efe0802a08002a108196c80180d770c005607e910025c0b20c800020815719000c1c80160c8c8800200800481008b58801208012af13a8348060081e61f0000bc80160d4058006608002cf01c134803008005930c885c812008005513183cc83080801a7b001dbc80123256e800c408022ed0038d080680800151020c00808a0801169031ccc80220800d5500f1c8806e08008a502e12480a80800061080044505bcc501980a24f5900001480040805261022dc480120fdce0001a08000c503722c80b408d9ac0084a5215c00182fba5400d0080af75001a6480324a56e800645ab2800012046bcc00e66131900004,
  0x77dabc000808005cb132764800c080029502be948004080c6eb000204801e080001114b80080140a6ec450000088024080303b004330801608004a9213084800610000257fe0a8805408203650003908048b695200036080b40d00296480420800b3f0a64708006083e40100003c80960800c0763d968804411def000de08011a724a34c85da080040f098a00806e092a44004008a915700002480300801475155ff48050081e17b0001f480040800b51001efc805a0801bd7026388800e08078ad00c014800a9e2ae8008408013f304ab5080d219503c00a81c0d4c005605fcb0002e0800fb50dce2480260bf0f800d64b474c002008016c3018ee4802e080d4590001e0802603cfbc000a080015b06354080143f24b800160805aa90065048008037d9c001e08056330306a080d8081103b0001d08006080025708002a5039db500700e60f400ce4b323801560807c69000514800c529e74003408028f70082448042,
  0x6868800601c9ed80054080035f004e60805a58f20c0066263be000240886080054080026502235080423121bc0072b44f0800da0815c41000254802408000e5013994801808003592e328c80786a063c024608001c9163c6080464612bc00063a09f8008a0803ba70461648020080283f0256ac80be229818010205fafc023008308110003048018198a4c001c91169400201bef3c01780801df90137ac80060801945072390802c0411f8002a0800199222824800447544c003808051a7008354804e050cf0002a029a7c00701b2154005608541850000d081f60bf964001235da80001e0803ab7006744803208105d90002608054039cb80106da99c400f608001b7271140814408f528100004880082e24e8001c1158f0000808002650df22080600200200396080b6d7002ce480f0d933b40094,
  0x746b0001608017f5029a8480740800a3d04d9cc801c031ecc003c0800f4d00b0dc801e085fa47000030801807d340003c3cac98006202e694008e01d2f8006020de5800980dc2f8006c0e9da001300800a57a0ac40814c034a38003603323c0048104a6400d60f2a00003605afcc0060080e2d30001ec800e7f0438004808002e7005f7883725ef12c00160801619000cd88006bf21c4006c0800a93061c2c821e080b5e700228880180d956800280804639000c4880180800da303f1f880180801723005d78805a080061f016194801a080044500d190822808005cb05df2081ba0326340062454b88003c0800313014690800a083a8890001a48026603e500070082ed750000f080780663000030080085d0635a0801408048a100071880ba0800a6f001b1482b86ef1a4008a080210d00428080100822e830011a0801e3f43bc004e,
  0x8168d1001de48076080062b005cb8800c08000533a58a0809c0802f0b0141188068080110b03d26880cc0801a4d020cc0805a080ce6500099480223d7e98001e0802f8300348c802a0800f6703634880080802077000838803a0800133124224800e680828010008000bf1d0718817408000172b725080e60802b6900061c82aa0801d7b003090803c0800d4f0493f8802c036dc0010808004b102e990806408098fb003e888222080079f00953480661696f8000243cff400662b8a48012604e3ac000a080062310b3a88032042fec006a08001151ffa10801a0987ffd000014800408018d1138744802423d78c000e14fcb0012a059e2c003808004bd017cbc805a08090fd00033880a20801b910565f48124c3126c026c0800d1302c1ac82a00800c5b5f07ac8024080115f349504803a0801763111a08800c080020910ad608030080346900be80811c0800e5909ac5880b208009e32df384805408042f10004a4800e080058f0044608018,
  0x80ae050001ac800402b4dc000652659000385409200058024e700060148590001808001190a4640803601d10c000c023784015e080009d10c000816807123000049e1ac80014255500003436e3b8003608055a902c2bc8012029238006607af7c002408012df0a0014802a081f2a1000720800606b78400321887d0004008002c50749d08066080025f008274804a0830727000770806605c38c00a00c2a9c00d4081e57500130482380800e3b273b3480fc080015b0968dc80d23f5c7000420804c61000414808c0800409045544807208093dd00059080280805617002340800c84fd9801400a8f76900000880f03ca6a801bc08008292dc1d081720800dff00a56c8024b65d94000e080443b0163d8804c05d870002c0802a8b0d6658800c081ed03000280801202b9640132078e7800a6080a09d001644808c8f00840018,
  0x800e9b00dbb481680800eed0eee3c8176506bd80022080283100daf4800802cb3c003a0b8bc0007a02245c004e08fda5d000010805e122d24001208078bf0008708062081fed1000a6c803405a56400020b4b60008e0801fff003ef4803030935401648a66c40226b041b0017608005d14e215c80700802b4f0008648072185b2000b00800e09006380806408006f1093888800e1e76c402283ec4ac0174082dd67000b0c801c08016a901746c800290f6e800522335440026080eaf5006788803c2776c000100240600072187e5400080816d590001cc80b80226ec001a08090530012e8803c08019330175708016073f5c00300800125d70514801808000fb4340348068461a8c0034080007f080016f0fecf5010801d6ac00c2659788017408002bd0fd660813e089354b00001c839c080592102af34803a080013908001fd01b0a9000c1a7720003e,
  0x800b1551e6c8815c0841d9b0000d0816813cbe0005a067d0c004608005db0d1ee080080803143005a50803c08b80800280828bbf0003488054080038faeb2208018b95cb000687b14e0006a0e95740018039534004e02df00008c0497c80208080024100a398825a0c443d1000004801e0800de54eaf18801c080016103381080140800cb900390880b2080618b01650c805a08053fb000510801a0e8754001008000b3046e9c8012c94f9800980800d81006a188096080269f01840c81ba0880cad000108821e080011504d08c807608004a9079b00801408004ff00eaf8805808e198b00007880120314f4000c0fd9bc00260804ffd01c460805218de54030e0800f070755608012b587cc000408001f38c52b4800e08000b50800683014459004272861400fa080401b0004e080b0804bc0005a08005e705b694805a02906800400502c8005a08af2400d20801c19001080801e,
  0x263dc00426ff97800bc9c2d70003408004ff005898808c113c30001c52e7c8001e0800aa90d788c8024080349701221c801208068d100d0b0801a2052f40090a3bd0c00de080023b120dc084a201dcf4001e08003a904bb40800c0800f4f13a1a88104080157d080f60801005a600000c180001f099b88801e0805fcf02ac9c801408022310306c4807207e62000289fec100012312f3c0056080483d0068808084080012508001f70d5e09004080632801020800a63004b6c8012080086900f2d0806c1b1068024e080510700111480240e70ac002eae2fb8002680062c00360ddb0000100801697000de0801a39b0b4000a08009ef00e3b880680ace380018215128003a0800281257fc4801e08019fd036a38802608ac49900002c81a4022b7c03d064ad6c006007137c001e08001cf0beb18802001c5b800240807105000ef08024,
  0x80008908000d30f28c103a8058790007e08015cd00eaec801c08003e50322d4804a0442e80082140b5c001e0a6d58002479b960000208031d500058c800c09f224005208c1559000060800604365c003001dd8400180807c73011244803e0802c8700068880c40800751006540803e1d4b54017a080028d08004e1005c3100ee080100f0029dc8048083785b000294802008065f30008e4800a01b630000c0800d870a0ab8808c08000df340e20800a08015413440ac8042080009708000e32dade9001e080020b6048fc81160804307018c2081440803c7100299884800800c6d0090588028027be8003c09657000180800269037f20802c08003a90e865880160804633002acc809c080018d048774805c5ab2f400300800e8f0058ac82e8080f60b0001dc80580f3ccc0026080031d02a1c0800a11628c004e08005bf19ef3080a2085e4d70000b4801208002e314ff8880020800985002b848022080010d080017500dfe100569dda140004,
  0x8008f593799880500800fd101fa68800a080fac0012076dd000480800b9b135ba080c80805e450041508058499f2000067b207c003808103e500256c804e49d998001608722d50000b4801808005e700680480e4657d7400422791e0000e08009232ad75c802a0841ecd000070806c68d7b8004c346440005c080010708001f30846e90018323f7801000800059505758805c0803509002c2080a2c5821400f6d03c7000fc080cdfd002038826828f06802c6105f1c0034080069d008214806624361800d46817c0004c08007cf012d68804808023ef000d08800c0809cf100108080300800133311520804e080031d013d9480260d55380078bf4458002e08001f7008ab482107ec3e400500805c510012c480240800d1f0165f4802a050b9000dc08002aba0b10880aa31566400cc48c7dc00821cd4d8000e09164c00360378a00150,
  0x8005e70027c080de08934490000b4803e08078d3001258803a05a1a400020800101080013310e671003c71d02802ec08018b304c2c080fe08017d5000ca480d6080001d08000610fa879002402ccd0003c0812be90005e881eec74aa400de0800071080009706a7c100de07d59c008a91fcd0001e083342100008c80b20802849009f908006080486d02430c801a21acf00084080cf610012c880dc2315d000b6171c5c00d00802b8d03855c80e408002e7006cfc807802ebe401b8081312900049c801c136f4400ec01fce400240803e33000cbc801808005993a83d4805e0e6718006008026dd000b28805a08089b300042c80d80b787c00f2020f50013601fd04003202bd00007e02bed400101540a40050083a6e50000ac8040132384015e0800b2d003518814e63bb74002a080026b00b7d8802c08017cb01c940806016be00005e98c6ac00f008000a3029db483ae,
  0x8007d3da6b8480a608231250003c08054974f580006080f319000294803c08000833c59c4800c08006d901adb4800807bd7c0012436798008e06d4ac000808019c71260a4802e08022a3059dc0801208000b3080042707200d00300805dc7005d0c8050080035b01bfbc8018089f81b0000bc80589e00dc0060080260b0029ac80980958d0b000014801e0800c5f0059b0801801d360004c0800679022998801e0e246400e60802b310053c087d83fe250001e08057af000da48006038e9800240805683027d8080260800f5901a87c806008044ab000614802488804c002a0a8d7c1000008806c0808c81004100808a080016708002a102be150072080782500b2a880520810a11002ba4803c0ba9e40018226c7400061a6d9000360805b2b0018cc800608022bd010b7880a808009a39c103880080800bc3001bf8801c0800bcb1111208006bd6d2c0006080105121e5f8800e0802813000934804e08057a9000a70806408002c50387788024,
  0x8002d719a414801610432800f6080395b00290480e60800043043fd0800a0334140002086aec7000128806a2fe4040002080685d0015e080120e8f0c00340800aa907c2cc804a93b38002c44a5d780006334984001055e1ec0036958920000209f00af00001482dc7e193c0304080082100c504805a0886d430000488014067c4000a0080009d08002a515768100540800f7f0037388002080654d00530c8028080336b00297c801e0413e800720eddbc00300200c40060080157f00c74480a2378c0000bc0807ba9002228801e082390f00010c802408582970000348114c69c7400de0874a190000e0803c08014e70483e880063ba374000a0299b800ba3bd9b400ae08000c59da4d88038085f7610000f8833c080127d144170831e0800167021d0480168f2ff8000c08001c11f9bf0801212495c0060080085d046734800c09361d700003c80180801b91017f1c808c,
  0x8000ad047bc8800e7491c40004044364006c055d34008a3789d8000e08044ad008234806603fd600018021350006a01d3f4005a034098001a080087136f4fc800a080003d07602080080800fb5001d508022081202b000e94803e08015cd01c9f080b803456000e61b331c024a0813cbb0000c08164080477d021ef880b208084610096fc80c80805077000fac80040800a81009d2c81880802c77039ebc8054080006b64856c81da08001eb0603d080de0391f4001802cef4005e08000834473a880020f269c0010080048b611214805a08662cf0000f08036072e94002408047cb020454800c03a794000c0889a40038080010f0240f480720821cdd0003f881f80800043a39ce8827a08007db2b7dcc83da0800da3021ec0802e09f28e300000c8042080b579000960800c020fe80008141748001cc26e80003604b54c0048457d7c00060800aed8328188002,
  0x800e5700d5188060092328002408016d9011c1080c008005cb0032d0801a08447010001e480700800c070b5af4812ec2abc001740316d8003008003b908006110067a90102533eb4008a0ed0a0007008000c508000e3029401008c55f5c803c004625800760a0e1fb00000c8018030054001e08002bdaf19d0803008000c73e7ab0801204b6fc000e08006d900daf08064084f2530001088066086a840038081c06f0015a480ccbe768c000a080b92f0006c0801208045f700060c805c065bac00101d5a4c0030081bb2d0003e4801a080ddf5000d108010080082900c210801e05814c002c690a9400107970ac005c52c64c001608003f10167e880440804087000430802a0801369006904800a08000c50305b880540801aad035fa08096080028108002a502666500240800595015ce4806c080939500ba0c804213221000c80ba98001d808000e92b1f10851e08091450018748052055a70000c,
  0x2e2f8400a47c3e34002e08066cd001d1080300800f53220530805a0dc0d40054080dbcd00023481f40fd7bc0030085b52f000154800a08002870115f8802c046760007808100ab000530811824eac000140828885000068801e080c28f00388480220f9fa8000ca7670000140809b9f0009388004086bffb0001b0803008002b33134d0801e080215b0017f480740888d4b0000bc802a0800c890020a885500a6f68000e038924006c150bfc002eb1f5b800141932e00016080016f044fac80441815f400060801db3060260804608044fb00bde4803822522c00040800aab00270c801e03b0a0001a08005090054c48064721dac00a2082cb1300006082ea06ccec018035060c004e080003b040ab08004a6a3e8001808000ef948288801e024abc003c4cd7e400c00800c6d004bb48026080147101e8a8802e080037700426c801a0df0e80058,
  0x80083300ad10807e0813c150002dc8024080645d0003fc800e0804fcf00e3b0804e12eaac00420800a1300af70803cda28080060080081500e6f8802e0a2c2400ae0800773084540808c185828000608000b505e0c482941e4bdc0336a9b458008a77086c00120a05e19000010801008001cf06d3b0803817da40001608005d58395a4805a09b8e000060a0aa4500000c811c20efac009c04564c00400bbfa40006085f62f000048802a533874005486640c0030087b9d700009c8024080029505e05c80061db1e800120800bf5545e2c803808018430118fc80a00801505002d6c80240800443080045d005995000604470000200800ce588c04080a802daf0003c08017a5104848801e0804adb00139c807c080701f00063c804a1bc2f00168a27760028008007b5137fa0825a0803bf502d3ac800a0800137cd2a08806c080004f080011b3ebec1000208005f30037b4805a1a3fd8000a,
  0x802b6f00436480a2028640002a0836f370004dc801001af3400241a15ac001a080232900ca308022085b147000084800e0f239001ae02c07c019a0803aa9001ca0800c0800f6b00d7c8801608041b700afec802402dbac00140800e4b1abe4481ae080025f0074708020080fc95001090803407b67800ba6cda1c00720801afb00303081ce1cfa1c01be028d980154080adcb000690803e085f2d900019c80060800f4f021d88800678a934004008037f1063f6c802a0800641164b0880020800d4f0074ec8012080002509a10080ae0219dc01e6080872b0013d880160809d27000f6c80920bf578000a080fdc001815a584001408025f9014bb480840801093001d5480e208007c3005370803c106e1800320ad5ac01480d4994006010000595948dc80560977ddb00002880640801b410217508080081c0010001d0806604946c0154080f8270008348084a1fd3c0042,
  0x807907011d3c80020800e091f48f080460827c1f000084801446483c04e41adfe4001a654c800082080bcb9001a04801204e468001e08001b70181a480f613df7000240800191330018800c08a8cb5000090806e0800e8700dc3482880802e5700166c80d004fdc4001e9d405800480800fef0de0a8800817f348001007927800080800f952795c8804e08003fb07eb4480580800b29526adc8068080095f251b84803a0800a9f00223880200594280048da48f8001c18e220006e0c334a7000004802a08011630707f080460802a8906e934800e0804d2f00645882500800295080038b0057a9017401b3c0040418a268001c0a290000600805a2900c9c0802601e9ac0052080041901af708036073a7c0050680b24003401ce6c003c02772c0014080263503fe448012080017500f328805204a5740014034f94005408027af0036bc806036c25c0030,
  0x7210800360803c1f003594806e136f1000640800a630475f8800208008a505fa7c8006cc67a8005a14a3d4003a047730007a076a0c012c08024dd00853481ba08a0e850000308030080003da88a90856c080348b003a78804208132cb00016c80220900f000a40240080042057ac4001628ba680014080357d0039d0800403ac380104080007f08000e3a67b0100580ba75000141a5708001c0803a6300ef10803c08001150cd5788014080207702f9908064080061700acf88018080213503f738806e7f9804000408005ab01c98c81d6080085f1e0c98818a1bc84c00aa08a22710000e082a6081c6c7000ab48018080cfef007714808201caa0004221f6240036080008901a55080060801091005e74800c08002090f0d44803e0538d0002e1379dc0020128884006c08002f9045c2c804608000352d31b0803ebc11f4000a08043eb0015c080980800aa9002450802e,
  0x805f63000adc83520803dc100be50815e6ebe8c0022697ef00078080867d0024c08012080051700ca8c806e084ec0000a080136912342c8014080059500af7c803a1102b000300844d43000510807408019ed0027f88018970da8001608002652c6ba4804eb4f750009008000c7017d30800263d334005837fa04006c050244001408d8cfd00006480460804541039f308002bfda84000a080297500433880141ea7f0001208083b9000794812606014000f60b16d404620800c610044908384432e3800940805077012de0801e081d107000474803604cfc8001e0870b7900018c802408030bf05d0848012150690003e33b92c001619420800260813fbd0000dc80540800167804b9c800a081a0a5000120804e091ca400741be624009a092611b00001880065ba19c00740e25140100080144d0a5a8c80fe080b2ff000308802e14283c0012,
  0xca494021e01cbc8016608006410072cc827e08016f7000f50800a080c99d0005648008080011b01013c800608000c1080010102c6e1003c18491800040208e000025bbddc0058080187127ef4c80500f861400cc0800d1f065ffc80121874f0003a0f635400060b7bd00072080079f004b24802008001af00e27c803a0aed68007a0800a57ca65d48016080293f01af5880080801a7d04139882aa07b7a4001e0800c91001e4880241784d000cc08341050000d8825408000b5727a50836a0801d3900147c80384416a4004243332800060803f0b0054ec800cca76540010080289701602c80244aa5040006080083f008d9080362136fc001808000a70208bc800603a42800aea8269400686eed54002a032d58000ad541c4000e0805123000f88801032c2f8009ca411e0002c0828b800a803d64800c4089ed43000030830e,
  0x560b80044080b9890002f0808208008db120f9c810821e04c00080800da300d73c803602d440007808014cb2fc890803c0801b591188588040080015b8ec638804a0800fa10553cc825e0800989003e688072083be030002ec802a08083dd00e6b0806a7f9a7c005a08016bd0552a8800e5e4b7c0022080d17d00559880320839a2d00019480ac0803f41001fa48018833214005008023a70768d48058080f5b70027fc838c080035900eeac80f00315c400763bfd18000c083d1c30000f080480c6f60008008001cd2085a081ea0805363000ec4808c225704006607dcc80052080006d1055348024080ce7d002ae4800803b6a400067c16600022080321707686c80380801c3d000fec800a080002b080042505a91900d2080248510224c817029659c001c080023308002590569dd000208043cf001258801c080118300a6e08044080018d00e00880ac08003050ee5c0800808007c301b5f0802a0858a400580f6d5c02ac,
  0x5d1560030601e26401be08002ef080035b02c3a900460800133078474801e08a04e10000f08026d4f524000608174bb0008688036080ab710002a4800c080249b00166c8054080062fad43d4809a056418001a08013c3001e5c8028097d66b00000c804a0802239005b00803642376c002802831400480811f590018e4804e022248008a0800e35001734826a08058df006330833687b61c003208049550396208016066474000c0801697004f8c80561f333002fa080fd6f0009a4805a16a8e8001c05cc10006e08000fb01f57c8052443370000208000297a3e7c801e272930006408008a5c57ac88030080229d006e8880261466e40012028ec8007201d044002e0802173000e5880420805c8900027c808c0800be10525ac802e080051b6ae000805408024f5007b1880c2080049d05149480c43c1a1c0338080274d02b6cc80d636e850001e080512500333c802a0800139060d208024,
  0x1d29ec000e0802e39014f68809c0800167025520c0905ae8c000429e3df4013245f4e80336077cec002e0801733297210801e08010a3113b448038cd71ec00460dc4e8004e62736c001403c904000648d1c8005a08018b30db52c803c080826f015b0c8004a0c3ec001e08021c700244880e408019cf0a4f108210045ed0006608000c102897480a8080040f02ea4c802a7029c0004838c730001208e805500003c806208002d7023f38811a080006d1cd9b482080804d2f02f1fc804e1755d8003c116790016e0f5a2400ae08002ab0fe68880aa085d3c001808cd6d300004c804e0219f8003608e75c001e08002510484f0801e0801d2301f51c8478080315d00057c8018212afc00081040b4000a08004e1009c90802c021a18001808000e503bfa8800408018a700fc608024080004f08000ef091db90074081ee11000170802408012b9007af88064,
  0x80c0d7000fe480660d996801406aa888035e080962f000234803e08274c9000430804e082245d000bbc80240e1b74000c08816c000c05b294001201bd2800820800bcf0613148054080151f000cb48018083775100005480740802add008bcc81bc9a499c0268034d94007e42d470003c06f978001e08017a52a6bc48054080077300399c803609bd63300001880e6084b81d00009482a0095219d00001480b80806283000d1481500f567c00de080048b01287080320b67bc000c0801541000e0c80120808a85003fd0801615120c002c04fce4000c0800a8100c454807008000e901284c801e080060703175880a808006f17ea518802009e4a9f00000880282e78980062080120d00d6c4802a353ba001840800095210138802008000a7023fa881243e14b0017c1fb928001c0343e000f604064400020801e01003250805204f8b4000208000490510f8800a,
  0x114f5800643df7d00024cab1f8000c080002b08006490629d100080815409000c208048575ad0004603a58401b02952e400120cd8c0002a084b4c700042c8050083f66b00034c801608259ff000060807408005fb00a7f8801c0bf2800020079f400012080441700ac2480540805dc7001904808a08011392a58a0801e03dacc000c0800fe90014bc801608052c3001320804a08010c101e4dc864224c4a8004608000e300ff3c805c119864005a080214f006f1080d0080074b5b4730800205342c0012080a17500197880222d6a140012081875700042080661b2244000874e18c0010166af400060800239067d588008051f88005808079ab0002588026069464000c080121d00cc4c81080b4344009c08020c500d2648052080026b1110188012034c7400de08b80c30000188056ca5944002e06db60000814b7900034af987800ea,
  0xad1a0400186787b4009a0805e2b00040880320801d9500ffbc8058080150b00b61c8134030f0400a6080079d022530800601a70c0026ad9ac8002873a6e8008c11669000541d8018008e080403f000a2c80ae080b827001710813808079f700a140832c1ce44801f01f0c68002008e651b00002880520f4d4c005608055510096e8802a0320b4001c080313905b584803e080006b2172d0805401cbe8005402ebe000280800c91408c9080f236a0240030cf2dd4003c032954002a08005a70530c0804e218974003408000530800101a47aa500800800ffb00115c802e08009ad013b60803001b780001e083c5c90002f4805a232650000808001912ed380823e0802f5700c72c833808025ab001c3c811808002bd12786c812c082c52d00008480244a6cf4001e01f218005608028db00085c8012081d7470001e88022a66c44000803a1740066,
  0x801f1b0230b480640ccd4400662f52a800bc0800e870e5b5080cc1e62a800f6109514009408041ab00129c805aadf310000c0805a0d000438800c0af0e0009c07a11803a8200a7802a60b0364001aa5d5b8000608005e7007f64802e08001fd1495b0809808002410a1b4080101c2ae00002045b3c000c0830c49000284802808139270004bc800608004638ae6b8806e0802b55001204800c02ba5c003008250b50005fc8006297ff800a00828cf700019880360800287055134821807f8c400360800409009c808010191e200008c39070002808000e37a730080920817d89000304800c0800a7500b39c83de08000d3d3a7988016cce814002a0800e3b00442880b0047068000c080049300b7d0803c2caec8009607519c00280815a1f00051c801408004bd0046cc801613e7f8006205bd54008e0809557003df881625366f40074,
  0x1a62bc0008084c14007e0800ed500332881c61cec0c001404e064000a0524100006080f18d0003cc803e08012310043a8803c08005cb00f7308090080024b19277081c80803daf0395808180080092f0a498080640802581005d1880d8030f48006e0800f950572ec800403c264000608000f1021e5880120800089080017b0c05c5002a08000df080023907eea1003008299170000c0800e080096b100bac800a22eab0004408013af02ded8800a08000fb02162480320800d3f0138d081ea0e2eb401ce318ea0001208ba6790000b480261105f0001e0809a5700368c800c080b3e30027ec8066080a321000e9080161eb154003208516bf00008081000c2880005a0845ecb00003c8062080028d054418800c0804c0d000af0800c0800fd3000f6883908ce1180006020f44004e0800199009df0800607d1dc009423facc006c183bac002a1285b000500800959001f70801608000d303a62c8074,
  0x8048a102858480500800d03069cc4802a080017b080024b02b4a900e40a243004ec132e9800a24dcdbc023a0382c0002a02e8dc002a02ed68003c399fa00030641e40000a306bac00081ea0dc0066054cb0003408011830026888090a536a80006083b0d1000504805a0295f8005a0802975006a148060080047f00e934803608002ef08004c700bda90018080019910528880180831c85000408801244d8c4001208008bd12e880806001d9400060080501d016800801e0800373136884803c0800e710095c48054080026b005ff480360266e8003666258c001e56e830000608002cf7c4dfc80a4c838c4003cc2624c00c047b424037608006cd102d68805c0802507001960815008004a90038008132179924003a08028490611588006106ca400ba53e4e8003c080015b0395708018081663f0021008024080065b094c988024c566100036,
  0x33f4c001c0828643000d5c80181285440008063314042a0212b8006e08042b5000ea4832202dbb80072080707500a34480782f802c01529c01f00006c8c02c0052080001f1d4c00801e0802ce303c12c8026080179b000d58800c0801e4d000e608040032760000e08070ed0002748034277e3c004a0841525000068803c081bfd10001d0800a080224b0391ec80e0b8bd4c0046080303b049470805a0801609004f5c803c0b7a8c00020800c0b017d4080161d17a4002411669401fe080d513000450814608004093a7944833c080b6a5003bbc808a0804a5d00093880ea0d027c00c6080cb3b0002d880ac080023308005c90091810086080380b004e7c803c482cfc005e045cc0000602469c004882512c00ae09f6a770000188024080003b08001e7050a0100200847fed000340804e0200e4006c10f9240046034d4000420854d130002c48006080248500ad708012,
  0xbffe4404fe08005cf0aede0808c01a9a8003a08515990000b4812c08000a71d9fac800208016f700362880100800cfb003fa8807a0803ec9005ec480660800da301c738806c080007f08003e50588410048087aa43000110805a208dec000a0800a67596fe8803e145754005a080222b13bb78804c08005f31519e08048d293f00008173e00003008000d3080044905f7a1000a08001cd4ec18c80200812eb30003ac80540800827431aec807c0804e79000cfc808c080d9f100818c805e022bd802900808edb0075b880fc894a4000ee0263dc03860800f0d18daf88022081428b000144800808133d300304c800608009254b1b688022189b7c0050080010d0800329010ae500120848cfd00005080580819093000240800cb80e48001408090c500c580807201fbac008a0801ec5000d18801608008290065ac801414dc5c00640588fc0006080010d0238208014854c3800401c2378002408014991a7570811c081352f0003288012,
  0x80021d0176e88318067cc8008c08206830000a081480282f000020800527047aa4801c0801e1713b11480385ef61c00120e1b800060035b40005e080acaf000aa48048b799b4004e02e8a800600b1c48006eb5c4cc004608000a30f1230800c080042d033e2880306acf38007412041001000813ba90013b0804a173e4c00300801693071aa4803a08003cb009948804a080080f9fb59c806008000e9080029302a7c5002a5e0ac0022c01e31803ec08002dd01d270804cb9ee18003e08023450760ac80480803b530055f48034626cc4001a080008b40d03080fa08000bf028f14803002fb74001e4005c0006e081981f00031c80165e990800085bcfd80016046dac004408a526f00004c80520800119019230801e0bb5e400660801459004b48802008002f501d7c880ae08032e907e9c4800608071ef00052080cc0800abd2441088016080006d038acc8180,
  0x137ec8003e080279b0daf54801c0807883007ddc80a401c934003a0800dd5002358802a0825b770009548008c1264c002e08423fd0001c8818c05829000cc027408002c080008b05f900817808011fb004d7081080801e010120008002080877f0001dc8046080481900a950806808030e501d4a080d808025cd01bf7081020801625002114803068de54000a080010d08002ab0a3f990084199d7000f2080197900338c82e83d0124000c08002ef02ebbc80708dac1400245a3564001e0800c114014c08002047f2c004608001af079d10808008064f101c6f0810e0801e710b378c80e808000fb5044d4804a07a290013c08756eb0000788048081ea570000a8804808000df0795a880740807c07001a9081920801d7b17498c80160801525055860801e0805fa100176480120800f252d8a00800c080118111c1d880180804483000cd8801e08e7011000024803e080142f007d00800a0817ae5000ec481400800a31156d3c803608003713f8600816c,
  0x8006230ed1c482e2264f680160161d780030c84138000814d8680036080616f001114801c085c5510001ec800605e1b800b004ca08003a035ab4009c158d84004208000c76f71b8808008010792e1db8800608002ef01abcc8006080e8ed000800803a083f9650000fc803c15e7cc005a080024100996080320802c39097c6c813cd4fc940014080152b0e1b84806026158c000a0800b99011fe88068080cea7000178804608005770112d480d4081a9c0162080048b0a274081c007464001e627189c003202219000a608008ad013b0c80cc04bf2400e60803d1f000a608228041ff0001c080018554efb8800c0803e330003c08044084548009a080803f00d98c800c08052c7001e9c8008082a8b100082480660806f530038f0804c080038b02f0588002080109d001024808811f2bc00180802a010040d48134080067f04a524820a0801139017798816e06ac040052,
  0x8005ad7c1ca0804a039574012a08032cf03c7f8805408098f50003f0801e08017a5002064800e029768000c08031ed004a608058035550005408050e3015f7880307cf8a8003e0800a970233bc805208004630bd73880622e2d2400fa554370004808001610b3d00804208001f3037884804a8c2d4800ea0800115080013d0c07fd01ba08000d30800133116ca100481a8a70012208062d50006ec80120808d9b0076e880ca08008bd00401481ac080046306e9ec8036266ff0000a08008233de2dcc0120801bbf0316f8806005062800380823f1d0000f8806a78d32c0050080015d02563481c0080eeab00195c801a15ddc000c40800d2d057dc8804e136fbc00c24861e8006608117910013cc80820802a73000be8820408113cf0030c080e073f880016c051e580002471ddc00340bc13c001408181970000f4801608972670000a8801a08002090268f480480805a77004b94811803c11400d4,
  0xba61f8001a0802a9d009b4480400800da30011c48098c8416c000a04fd10001e080015b00c264808008032ad0740d4808a08009590062c080ac873ca800205e1138014a25e274027404bb640012046a28008608003fd07396c801c080480b00a3bc81b8083956300011c80a808021e5000d8482281034cc00c60800761003368803408020e70045c08012531d44001243e58800140808ed3001ed080160800ae501f89c800e080b377000278800a03e1e4009c095de4000c02b20c0006080e53700211880ec0805093000bc080f643b944032a4b820001840800dd31a9f58815e0f26b4002401f3f400103d5dec00200937c27000034800a3bb080000c48ce28001803d0f800021dcaf4001c09f75c008c01e10c00a68bb76800120800053080008b28a5d5003c0f4134001e0801381018e4080a2081227b0002f480ae,
  0x801db30177a8802c2fc0c0000a0ffcfc01a08c0dec014a0ca3480024080307d00dcf0801c082edd10000a8803c044220010808150430004508032081081100137c806a08009a3da77c8800208023bf00283c801208074dd0011b080101bca50001a04301c004e08105a100248080700803d2100096081560801223056a8480aa08001bb0800259077da100f0080004725f2408052088b8400d80808ac700d8cc805c134c9c0016a04d7800380830f13000208801802a4d80024cda96002080a875003724e833400021e74080072a741c40066022538003008005298313b88078870188000a080028100de84803c0ced3c00380ce1ac0088080052fb6fbd4817a020298019a080391d000964806608022ed000668803c08000613a8ef0800a05a3fc0030081916b00027c8032080396b0016b8804c09c24000083bb9d00138080149f02f240801c,
  0x800f310a75bc802a082237f00094880660802627000c54801808417a7000414807a08019310020f8804e2110f401000819db3000a2c802c080283f019c2480045ef44c00780524c400500822225000b2480840800e6b14ad4c809008bf3db00005c8498038c7400580b29d400c6080169703d248800c2b59c0003c08010e720833880b40fcf60002a84a1c4005647ffe0001c080060d00e118802a08001d301953c802a080c2b3001f80801e02e67400600d3b3c00a40802273002cb480c4080059fa15494808608005db9b0d0880fc08017d50015d0805a406684006a2af558000e080014b019954800a19b6d800608971c8002a0b346c0014080037785e44c801c08005933aab7480360802fd1002ef88026234fd4006a081d1fd0000d8805c0800bc306bbc0803a082fccf0008c48054080144d1261bc815e0cc81801c0080009d5b83a8826404842000060801d09000dbc807e,
  0x1ea00044209ecdc004454f46c00040800067080026b0cb40d007e09d6b0001e0800ac1002b14800c0801d8707dd0c800e080006110418080040376c8006e0266b400100804a7d0009fc80060800e3528f410800e05bd14001802503c00282339c4007e0829b6900013880140802807003d70804608009e3035d6c806208001fd1197e0802e08014e700aee4801408771710001b4802a75da7800a8080197900d94880240a123001b408002332071c8800c08026830d09b08096080346900312c8006227328002008001676dc838805814959804560800371682d048216613e9000320804dd7000664802a0800d0f0013b8803008042050096888028040d88005a08f724002a01bc00000832fe90004808005f3005ea0805e69bd0c00381bfd1c004e080015113afa8801208054c500042480a8080109100c14c800a0802141001d70800e080025f0068a48012083c847000050800a,
  0x81e38f0007f8811001c41800ee0800065080052703807d000e08036e90437e0801008006f10cbac080120d5ccc000208003e5011a08802208001bb0356f480061cb678016208620db00005482240800347083f5c804809d78400420805419000c08805a081594d0003ac8040083ff8b00039c80620860607000070800c29cbe8004004414800540804f250099f0804202d084003c0802a6d002ab484ca01f8e0001033dec000780800509005eb080260803635001924803c081789100050c82700818ba10000a480a0080130d000c9c803e5423f0004ed985cc009c08046010019fc800c0801bf700562c800a08008150ed210807a0801e95002464801608019ed0015f0808c03d6e80082080060706addc80440860305000034803a08000ad08006530309a9005406ab900012c84444000c084bc40024083a9e500030c80140811c3b00058c803a080008b050490809208002ab16e0bc80ee0e76f0028a0801c130bfce4822e,
  0x800883018e3c8012080413b002558803013b3280054c0abb001b40655c802760a0b87f00000c825403a93400180c758c00420858b6b0002208022397d7c001e08c8c5900006080200e25e0000a1c14fc001808018e501ca94804e082036b0000c08002083d05700034480060aa0f00108264d60002e14f58c01ac084e68b000284814e08000f1080013d053a9101b80f24200006080229d0009d4801801efbc007068b94400381eebb4007839cbb4009aa2117000aa0801f911068ec804e0801c3d004840805808000fb08001cd0af2310030080037709339080380800af3004e40804608059f500bd848150080a321000a8c80f80814f3b0000ec81240c491400c0388b0c00380805a6700cacc801608033a10021c080363d44e400541b471c01d6080039728a980807e4291b401e691d458001c021a80001a01e36400060800de702ecc08064,
  0x15a8b4004409665c0048029cb4002408001b1030764800a0802c59021c78802a27be8c0006083b63b0003a8802c01ebc000a80800c6103da90803a0831fa300045c8002080a4630005c88048080061101d48880b408030d1003580827c3913880004082a997000a80803e084d8d3000194809017dd34002e08010a50b76188014035da0001202791c001208001af27f5d8801289a844005e9ee84800020809aff002ce48010375ce400780209f4004a0801537268fd080040ef4a80156ceb1ac019407753c05080b685c00929b3380000a086ec0900017480060801afb000c6081fea2863400860824faf000148802208008cb4d12348006080013d08005db00ba79003c9ef7900032a1032c0006081732d0003e08006832084003a08016a915a020807208018f500365480080831a9900026c804608001bb091aa0805008000a323a28080700ab6600032,
  0x80015b01fbe480120c13f800920805e27005894803a082576900009080ec168748000c215c0000ae9852a4004618a3c800780801e07107328805a080214f0048b4815e0825f750004488268080134f33646881ca38f1f4000a506640005ab85414000e5c04d0000c08034d30180e8801203af4c005a081e15d000b80803a04b92402600a79e401d208015bb00a6c8801802125800ae08018c70018e4800c02e9a40006080016f03d428800c50d4e000bc08018670009888078080abf5006a18806c6fbfe000240804ffd02f76880fa07e74400b008019db00161c805a1bc3d00052082411f0008dc8056080199918580080cc032af8001e0805efd00cf4c801030795c002a08079b1001d88808a54372c0078080836500123c80a40800c5b001444801e05c2f00064452718010208000f1ddd6b480b40816a2300038480c00809df100ad4c8408,
  0x24d45402920ae9c0011c08031a90044a8831601ac7c001208002e70a60f8800803bd080030c0a748002490fa000004ca8198000e0d3124002408012b3000c7480a008052bb000e34800c080699700099c806c1768d4007408f531d00005c80880800f7f01feb4807820360400bc27efe4009c0a1a64007e19a05002267e25d4000c080005333ee5c8044047324002a080035902465080600803b390040f0807808010874df7e0802a080011514f74480040800a39074f1c80324ce92003167a62d40012080a63d0003f0802a080156b1d9424808a0823af10000d8803c0ea270005627908c0126080021d028c2880100800ae50033488050910238003c080335b000ec08024037a18012a080142f12e34c804208021850244208006080a1ed00b364803002ef8c00660800ab506ab788008020108010c0815d9d00294081100801d23028d60803a,
  0x8006d3002f54801c080060704dd5480240825991000204803c13b894002a01bd5000a81666e0001e08082150107dc803c1e61ec0036240300001a08156c001004262400062adaa000182dec70000e0c2af4005e08016550d6188801254d314004ed446d800140807de9007330802a0878779000064801208007bb011bd88004080374500081080ba08000e308adbc807a02a4b802d0080222500089881540802903000780803601e0fc0026080d489002258812c18ff70000a1020e4007a081f3fd001178800408029650013208104080d6c7002608812608052db00d90c80a00800f5b0056dc80480d116c005a49c608000e0638240022041a1800262f957c00221b6ca8001e1501ec004e08004c700f6c080069da82c001808001eb1b82ec801a0809fe500379080d815e8a00076080105100c35481400bc8da10000048168,
  0x801e1702fa248030230154000e08c976f0000408040080285b001140805608064db01b0dc807e30428800301eefa800b808000710348a880bc08003d70110308226080079d07eb1c80080802e3f0011248054080235900d1fc804808c13b1000074800604c81000fa0800b9301476c801e06f18001f827eaf0018608079f300162c81aa5248b0010e15642c005c08c249500001c8006080028d0659b080281ea800000208002bd08002e7007ae500a20859d4d0000388042088c6c00220d4310003cd7d07800500469a8000c065d4000a85e2650012455b0d80078080c96b00037880445bc6f0005a08032d10047d48120080113904699c83001fe934010808043a500055c80c6056fe0000a13a2a40062d0c3a800100802ff903eb6880c2080280300173c80e2080025fc7f0e080420803fdd00873c803c080077304fe0c806208002e35415e0811808000d3600b10801a,
  0x800139080025f0172b5003a024fc0001e08052090055d480d208085a300066082841b9bc801563fb05400280269f4033e38a8e00028100001fa36350800e080341307537c8036080269b0109488046028bb40006080024b5fd63080501fce1000100836e650003f08042aa751c00320800be10635d8801608cb3e7000084800608004eb00c9f0800e24988c001ca6a25c008446acdc00c60ceb08011a0a6b54004208002ef05c6d0803c0800095032e68800c0800de502d5a08008080bee70008308022be2204000608123d900018080420800aa9007bb480260801ab1000970802408000e308001c1039189002408020ed0255e080040822291000a3881da1addd401f4133fc4005a4e899804602660e800a2c6af1400380871ba9000064800a0800133043bc08044296d580006080cce5000e6c804c0809acf00210c812208015050a523080640808411005208804a080af430004cc801c,
  0x80083312474c806c080038fd7f6948042378a68013408001fd01bfb08238081c5c70009608026080134500596c802a043a8000700919e000484553700050080017b0633b08022080bab5001d04808c53aa5403220802ec300e1f080fedac11400c627cd28000c082274100061080d00c7710004e12915c005408000fb07b954801ad36058006603100c002a08006f10800745002fd900280387d800180802bcd000dc8800c0828d17000960800e0880c400540800a7b671134815408000a308001e70ce76d014c080642100026c8022160038000e06e34400520412f80144259b900344beba1800fa080933b01091481041c549400181772540018296a4c00160a1f40001204eedc00a403d67c0070080080528fe0c80360803e11027a6880d20f60e400060432780008080015b00fe1880060806db100590c8054080018d105a3c8030,
  0x1e6a8004e08051710008ac8014127a140036080022d017c68804c14f0a0004408356e100006880600802fcf00069880100803ffd000438806803ab280004618ba0000c080213501a29880480800e8f004788814001bda800940800871047a90819a025f1c018a081a6ab001ff880aa0807d4d00028480104709dc001e08001df08002690138a900d2080017513d10c808005b9c4018001ba5400e447aacc00ac0792b4003803a6b40054083408d00031c80be5280c0000603068400380952fc0004b77aac0056a82e30004e080eb8100137c806a0ac6e000600803659040c20817c080a87d005828831e08016d31a5c54803a083a3d3000078800208003e50760dc8046081c06f0005b88002080017500a52c802884369c00fe0800d21005f688022080c69700203480021ea9300010276e10008a15227400200800c830022c4805433ff4c0010,
  0x801d4100262c80644b80c400ec094b27100001c854a019f800032999ca4001608000bf0f5730803008000a3080032b0297310006080085f00a3ec8030080007f08001393f479500020801a89002ce0804230f05c0022080015100ac38800e1064e4004c080cc2b00017480300804f810082d4801408021f5007eec801608001b727357080a405ad28005a08094a50003048246080009708003fb0553e9003003eb8800ba0800cb500d7fc80a80896e9300004c804e2b3b080094080025f1789808038080ae71006b90816255d3ec000a0807721013428800208021b502c54c800408795400440347840010080024b08004450074c5009c06f78c012c0746ac00f6080036d00ac0880120828757000b4c804221cc60000608010af09a68c80020835ecf0004d08028080008302b80080600800fb312bf40834e01df1c0294093f54001a15d0d800040804307000840800808013f30012d0800c08000e3080031d011fd900104333980048,
  0x800083024d88801c08022850105308272078dcc01f8b5ffc401bc083fde10002fc823808099850001a4808408bd81b00002480c008078fb006ce48038679a6c001208004e119f768800a0800a932c5c5c80181c788c004e0801ab1007d28809808010511b1d48811e27a5b400020801337023f78803618ce2c001208043370003b8803068fd5800700b08c8002401bf90002c08121b700144880a8081098b002d28805e0802eb700bf34805a11b66800060ab054039008022db000e04804405ede402d45b86240032080080503f038807c0800c0700e8e080060803c65002f04802c1d384c00160803701006270801e219fe400503bd6d400de084bb6f000058805a0800443004a54804e086b7800222ab4fc006e08014e7000d58801805360800b8080018d08001d300b41900242c96a00086080010d08003ad058ab5005a0801cf3004120803c4f6108008e07320c002c,
  0x80065b082e788396080102537fa6480c628d7c000c02088c0001e08045d9010a0480020805f6500098080342999e80044cbb4b0000c08065b9009ab8805a08c736900002c801810825c00967d2868004608000ad0167348014325184001679eac800020800aed00273480c60864549000118800c1c79e0003a04464c0050081f295000154808e0c6f300024080824f000318808c160bd0018c77d7280774028fd0003408f22ff000018804273bc840032080006bcfd000800a463df400020a808eb0000088010080305500a608802a080226302b5fc80120814065001050801808004eba417e0803008000e914c9408078d9aa30002008002a1015f108078080033d018f20808208057d10002c480c00854e7b00018c800e08001cd009e008078103550009008008830143f080100459f000060802e9700b904801a0407900016145944006208025cf0a1860803c,
  0x8081af00096c803208008cb0d3c008006080035b0273ac8046080002b0800755058a59004209f9fc005c3d06b40012080048b9d2998802a0807e730005248028100022d625d348006190ab8003808004490309e8803024dec800241e9dc0001601bc240078085102b00003c80680847be50001e4807e04d19801d4452510007e086f70900014c852e08001372f5378800a080e7f100099c8026088538002808002dd0070688018143bc80006080163d001e9c800c080064100d67480260901d800a6ab14c4005608013450273d08046378b4c0002080edfb002380801c08b0cb9000078800c82d3100062080085d00238c809a0800d6902cd48803608033a1000a5c800604adc000c601c56c000c5f7d2c00361cd2b0006008099f100093080360a55cb900000c800e04f9a800486ef6a8010034e018000805d518005a04e6ac02e00235bc022e,
  0xa4ac84002a0800067080008b4e12c1001808001cd61b330801408006bbbcea78800a0801a4d001224800618000172fdeb8801a220c5400c60cba88002a0b8394037c08002d700f5c481a008023bf01d84c808e0800517003660800c081ffc1001548806608060e90002f480601f1cc4002008004c7005f74801c080169f013b3c8002080125f013340800608011e7015e5c801e08008c30adcd880821bc0cc00f657895802fc08009853601d0805e03132c00120599700014187ce8004608006d3016d6480a8080640300108c80380831cf300018480760813a410002708062050ec400042c696400c891bba4007e081dca5000d4880180a4ac4f00000880180d02580016752d6c003008111b30018fc80b608018a700cb2086e808009f5994e3080240800355168678800681d7c4003e0800685005480808e080071303219c804a094dfb3000010801608005cb00daac80d44bc244002e027ae0001e,
  0xbde6b805ca0800557024c0c80360800c5b3b23088054ababc000e608125cb003cc480280800b9b0076ec80020802e97003b6080de3706e4000a0801a050f7fb080de08534e300008480720805fa1002370802a5b3d94002c0801433001154801e088a643000098801c0800a8b8c3eb08002097cdc014a3cc7e8001210ea9c00340825b3100039c8014599bdc0030080bd8f003a3c80060bce280022080174100db6c800203fe5000400804bad001830811c0b843800fc0800d2b0291e0805a0d78f401e06dc7140172136ba8011c0803a6301add0801614cf940008082182300050c807004ed2c000e0a988800241e52d0005a080fa0d00026c8034080760f002ba4801a01d080001e080060d003d24801e0804fd90073d8807e080023305c8948064476754023607b36801920800071135dcc80586a05cc002a081bcad0005708032412b4400dc,
  0x800233185d08801608001f7009174800603b700002a0800dd5001a04803623c34000260333f400100800a7b03bbd4803c07eabc00320804e3d00c1a8802e0b033400b408000970450cc80a8043bcc002608009ef0af208800a0288840008080015b074fbc80281000053a6a18480380800137080082100ea45047a03fd40005e080b20100b28c8060081262b000474805c3b5d0c0010080064104074c800608000ad026be0803808016970072108046080002b404b74c0a839519c00500800e271c5074821c080013d3882ac80900800b2993b29c80300823c050001f480220800cfb0028f88036bc7c2400325855f8004c087af2900003080420800dc70015cc80120803d43029538802a779a84005408007e100516c8074129f1c008a1bdb7000b4080c9190008d8800a086bb6700009c803e0754b8007c0800089aa868080060800eef004bb4800c02c1cc00262576f0000a0800251044d54808a,
  0x6671400066636dd4005c347a34008a02163800160805cc90002ac802637159000520800bdd0099e48062030548004802ff680058700008001208012df07ca348006148788001a118b7c00480c313400520797d0001808000c101b540801808025cd0420f08006080038f39b1cc808c0801d1b002d5c80101000815005f7c8080021044002810bf9c00442693b401ce03a768012411f1f000e0080664d0133f0807e0805c1d00445483f608000ef04ab18823a923ad400160801c8b0a6d88802a0d400400ba0811449000180804808006794f8f3080020800427060b5480460800599011e20801e0800a8523f52c80080808293008f84801c0800223080052f0069e500660800d8b02be30806e0800757679274805a08020a10a6b8080280800bc3071bb08078080b2c70012c080726fe01c001e01db20001802b4700020164270001c080008b8488c88020,
  0x8019491cbe7881ae3e4a5c011c080030508004bd00f23d008e0801d3f01fab88026358664000458f40400440a69b40066086ec4d00004080160804a030313d4808a0800de701d400800c0804c15007bd880a40800a97003620805e081169f00045c802408006790087fc804a08011d71b0748800a0800dbd01e33c805608031db002d68804c0856975000030815208003e5021efc82b8090547b00003482621737180024103590004430aee8001608eba7100002480420440e8005c26996000700771c0006c01c758001e08007eb001ca4800285d318000a058fec004e0802ea500bd1880248f93d000540807a5f005cb880145c6ae00030169180002a080243d0018bc80122eb5f8005a03523c004008051490086dc805a08035650111608036080285d03dac4809808003cb19855c81440b79a0f0000048442083268300028880360800503267e948060080599f002874810a0801d9f15ea2881fc,
  0xafb58005208001a300fbdc805a08022db01b6308030080e22b0024308024038c88003e01b404001645fc60006204b0dc009a08172f1000fd88026506f2400b24a36e8000e33bd5c008808000a7066fe4813808002ab0421a4803c0811fcf00036c80420808d5b003ba0804808018e51cd1308002b63374000a0811695000cd885d008007c9082fc88134d22f50000402257800480ff798001408054c5000b30801e0836f7d000344802819d664002c204f8c00460806b890141c0803231a4640054141a6c001008034bb00348c802008003c700afb4800c0800e95003f7c80ee0801d210ad5208026080cf61001f6480d208378ad000070804608002b387a32c80ce080961f001358804c04b2d000080810e1d0001a080640801d5d000858801e080279b0026648092269258021c0800c0700bec080100800071029220801e1c122c00a40811bd50013cc80462c64f0017c,
  0x3bb8d800380800377004d9880be08004450ab384805a080028714896880182f2188001208013eb18c39c800808025cd00df04802a01cd9002e6de0c0c001a9c593000220a376d700000c806c0814cff0001a4801204c050000603e25c0086035068000c1da100003608002e36702a480041f6c44006eb98270002405a4b8002e08004cf008ebc802008036bb0006148024082745d000f94801608008c30a76e88096dd267400d26b3898001238af3c003203a30000881bb5500012080060700c09c807e18fbd002ac0801f1b0a36688164995150005206d164002c24dbc4000a20d7e00006197c4c002002800400ba788c6001083230900196160a64005608019a3025bf881bc0efc8000ba0b146c000a08001396b0778809603081c0044656464001608001afbfa1988008,
  0x800137033e3480bc08086b3005494810e0dcd1801c80803901003c688022080492b014904801208000bf26c460802629d08c000a08015cd1ec9c08066087704100003c8018080042d01856480a808013c000c0803e8705c664800606da100002080006703b95480460735c0003861c9d0004c465be8021c25428001ac0bfe880058080048b0126d8802a080730d0016d4802a0811cff0032108018080157d0038a080d247fba4002a1a452800e6065c5c00a008002dd026304802a080021d01a4d8803e08052090003ec8166561c000050080015108002e702002100b40805b2b014eb880fc080002f17800080ae10ef74000a561a5000321dd944001e02e7b00078111100002408021e5001828801e4a1764043e0800083071c00803a03f6cc001805b80c000c080102501545c80961931580030aae068003808489f10003288010080e0710008888030,
  0xab2f8009a080004708000673efe5d00547914fc0066658710001e0801d53144444802608419f5000158839076ede800280dbc48001a0800b5d0916f480580809cbb0030b4802a080050b0578a08030955500002042e3c0000c0802a7300218880760802ce10016bc800ca9abec008a7d1f90003e08060bf0006d4831ea4f678008408013ff1e6850804c0800c1101102880420800125056cf4806208027e302ad90801015d1d0004208004630295ec8024090894003c084344b00012c80a808007cd15551480022259e8001e529e640022bb5f180036080b7910011f480ae080016f19ebd08218080007f08000a70946c1025e0801565007a14809c080007f03d00480704b04a40008081967b00008c800c08006b93082f48016080402b002748803608000fb080013307f8cd000606c7e00078084c82500003080360c900c004208068ff003e40803c08000650456d88044057640002e08bc18500006c809c,
  0x21c7b0000e0800f0d04174c805a026060002a0804f81002cec805208000b315b1d8807412154000228070fc003801e9a400181ccfc4004cb92dac000e0d1e1800660f0e8c00b20eb7b8047608001a5016f0c804c14256c0030036c9c00180808e8d00285c805a0801c4b1aea1080060801b7300f84c802431ef9c00440814f150004cc80a20800dab26c510811e08a6ff10000b480bc0dde94002a083faff0000c880e470a2c00138080170f079db081200802bf3051fb0800c08002bd080058f010839002211258400245915640012080413b0033d880060ca3bc000608059f5005cd0800281ed44001039aaf4008608037d500308080160800755053694809c0800c7301ae8c80120803805016038802c080139f08842081541339f80002084ff9300018480540800e8f00b794825811ab8c00b40800773002a8c8010080b6ed000aec8060080013d02673c800e,
  0x9e862d00000880600800827006c98806408002510130b08002080cf6500088c82041ab7a401240e211c0044b6cfb40372236270001c0f47e8000608040df003ec4801a067b8800160801c5501995c800c17718c001204773000603fcd50001e08001af01077c800e0801ad70025d881020807fc90152fc80d23adf9000b2185a6c000208001b70fdb3880b4081059d000140809406418800aa0c0fdc00cc095999100002c81060e8f20022e0805387009c84802a084561f00015080060967bc000e08043a9001718801807851800460800e9503e46c8050080016717b4bc80160800bf500294080121d22b40092080a0df0023d885924a1a8c001e0800529007e18804e7325dc0002093aa800284778b80008080051509d318806a01b48c006002d12c0002080f529000100804cd93bd800860838c7b000094808205c9880174,
  0x2e1764001608001cd01125080300800eed017f108078080029322032080961433c400da08002b3069c80800c0800b8d003ba8808a0800e1d00d5d4800c61b3d4002a0800779004058802e0806d25000924832c03b4dc0016080068306df9880780806e890004c8801e080032b02fab480300a8bf4002045c47c003a08029030005b880080809da5000f28801e083db3b00008c80220978780024080015b08003350534310036080236b00a7dc817a080280700219081ce080955f0013d4817003371c01ea080015d079d40800208340d300013c80244d39ec00300800d210019cc800608008db002bd8800408bc80000c0803c4f0008e88032081264100033480162911c8003806aa080034a90b0000080800151692e1080180c5a40008a0800133080065b00dffd001c0801cb70fc204806008099af000a4480c808000d308004c101f49d003a27c570001e57c9b4007a080153d1df48080ea02fe0c0070080021d13d814822a,
  0x805117014118817a08018ad007bcc8122bcb3a002e082e4e0002605a61400dc023a5400625e29c8003a0813589001fd480020801085023aa080520800043080004f05202d0042762228006808069f701d158803a080153d00bb4480440a23f4007e08047510008b0803c080215907fac8800a080819d0022d4804e7dcf2800421414a4030808000f11ef29c806008001bb011a1c80300807633002aa4802a0800283059740800a0cf15c015e4451b001860800b4700bfcc80ea4ae8500018080c98f001f60801005f1c0000608458830000b4809605d22800c011e1e8003c08011c513c47080da2e4294003c0808f15001d24802809caa40120080804b0004a4808609e858002a08798cb00002c838e0625f8000802bc18009401e96000ae025a340032636fe000900801271197d40838408021410c8d38801e040fdc006408001eb080042d00b2ed002c,
  0x80b2d30039c0825808071ad000990808408026ef06d5d8812c10e2d000a201a37c03f20bb1a801f004ce18009202dbec0018080066543e6dc800408015c100444c805c0800cbb0028c4801e1f3aa8000a071c4c00080800427552df48016080127d0316f8800608004c70086c48086130ed0000604b1cc000a080000d080005322fdd1002acdce0c0026080718301a8108090aaca7002440800b510019f88062986234006a05fbb000060801ead163fd4809e2553580148,
]

theorem S0 : RSFrame.seg 52999613000000 52999613997796 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510500514004114100400414410414410514514114010114104414414514114514114514114510510414414114114404504414514414514514514514114510014514514514414514514514514114514414514514514514514514504514510410414514114514114110514514514514514410514114514514510514514514514514504514410514514514514504514514514514514114514110404514104514504114414514514514414410414510514504514014514514514514500514514514514014514514114015515515550505555514514554514554115555550514505514554510555554115554540514555514514514554515514455514500514515115554514515515514554555514514555504515555515514514554555555554545554555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999612991808 0x0 D0 7574 = true := by decide +kernel

theorem F : RSFrame.finOK 52999613000000 52999614000000 52999613997796 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510500514004114100400414410414410514514114010114104414414514114514114514114510510414414114114404504414514414514514514514114510014514514514414514514514514114514414514514514514514514504514510410414514114514114110514514514514514410514114514514510514514514514514504514410514514514514504514514514514514114514110404514104514504114414514514514414410414510514504514014514514514514500514514514514014514514114015515515550505555514514554514554115555550514505514554510555554115554540514555514514514554515514455514500514515115554514515515514554555514514555504515555515514514554555555554545554555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999613 * 1000000 ≤ n → n < 52999614 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999613000000 52999612991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999613 <= b) (hhi : b < 52999614) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999613 52999614 RSData.cov b hb hlo hhi
