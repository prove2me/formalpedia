-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999899
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:23.21116+00:00
-- url     : https://prove2.me/submissions/20328039-0868-4425-abf1-83ed60685d5a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999899. Every even n in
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
  0x1743b000040803ab70039488072080286100b64c801208030a900f00080aa60557c00c60ce56001b0064b4001da2b681400820801de1001c3880180806713013e188032713d440160080099b00a08c800811488c00fa096641b0000308066748d9400360800283017568805608000b508003f501895d00667cdb00008802cbb001d60802b27002fb4828e080164f0025e88012080317300067c800408011a70010bc80600d64ac00f00800df30311dc8018080228504953c8090080006bb98efc8002051ba8001c09ae3000200800097576250807c1c6db800600e17f8006c402c0000360800e870074c480260800265036f388004080016f197ac0804a080242904a50480648ebccc002405c3c40030080100302d984802002dd3c004c1f0be4002c081b1b5000f3480040497340042080582b014580805680591c0054080c1730026cc802e273990162c,
  0x80199300c7488154093ae0001e082bd5d000084806c080260f04473c80e42a63e4002008001a358f37c81d808002c5005cac801210000e9038130804a08055b1005b1c806c058d8400a808034e105689c803c08083d70002bc805e08002ab08a600813a0408dc00100800065032c4c82a62ba220020a0805eb70006e4804a0805f57001b38800609fa84002e0802ce104ffb0802008016970030108024026b58002e0d491c0018082dc55000aa4802c7b3dfc0052842d000086080222500138480242e5b14001c0855cc0074830e2400c494e5ac020402826c005c0c2da4002a0a3f76b00001080120801c4f0961c48048041e1c0024080785300959c80640f77c402d80509bc03040801d8904e7148002709e10000c080021d0e7c08800a03dd6400240802e5b0589bc80b60803d1b002830800c50c9a8001c08000e9028d40803808085fd0011b08060,
  0xfdff8001e44afe4001a5f93080016080dfa3002f7c80261d1fa003180836995000110807e9d5e5c000604697800720806011009784801001e5c400240803f3d006dec808415e3f400420952c0b000030806604860c00360800d55006e888024388bf000120808e150072548060077bec008c083d14027c3b2ff401d80b9e8c000208004c10208e88132080109136266c801c0a31f400180801d3500081c800c08030ef03d7c480180802cff0251c48038080c57700109480220e99a000660840a7b00003c8054346a4c015c08001cd3d03bc82b20800dff14ef50801408d6c250000588012024f2c001205d560008e0805261003f84805c0800a85005f44800c0801b4100106c80060800aa900d598809408003a101cb00800c08002690800371006019005a0800e5d75d5b481080804121002afc81b808008db01fa24822c08003fd20d384811c080125302797480361d23480018,
  0x475564003009c3411000014801e454d180028080001f08000a332935900180809de7000be8801808147d1000228800c080e575001a40802a08e6809000054803c080009720f5ec80320809a91004030801e086bde50001348084023f440004b52414024e082b64f0007e88160080006d08001670bfbf9001408021fb0260c080345f89680008080042701b6e880660809aeb000f3482c808391d300057c801a08022db0edc88801228b01c0010080063d0023ac800806236c01960802fc30290888002562e44001e0801d8700e038800408002bd069b10805401be5801280414c8017a52bd8400463d9e18004208013d929694c801ebf0e0801400801181012d48804008013ed000b88802008018d101b4d8803a08af67f00002484b21275e000060801b471599c480400585e40072080002f08000f1178351003608003290723fc80060a9f08003208c773300001c800cb715c4003006479c0052080c4610001688018,
  0xf7e280130080315d000978806c08013ff008ac081c433b13801ae080028d00dfec801a0814afb00017880421079d4004208025ab018ce0800408001af12745880260802a83000e2c8006080062300d540803408003df3130f8800e080b31d00972480100818c2b000b7c80c6080015106a83080560800125013f948024080475d0253b4803c08533390001cc80160800925003be8801e064efc01ac0800f1700321482800e78c4025a0817ca10006d0800a08000d30e9334801a080031d08003b900c02901064d2614010e080008b0b34c080c0146940000c0842e800140800151017e008012080042509f06480ee080024b120c008036b34f9c003212eb10000608124790000dc801608000f11d60e880080802d4300a5288058344fe80140032db8007206c0ec007e092438004208004816a22d481d20800287ddc250820005bb5002080d866000420801cf301fe54803e080025f006fe0813608010fd0cef7c8188,
  0x800061820b9080501b0670003c08013bb28a7088028081a16b00043880cc08002930a6110808c0802e1f0031e882700b82580028c94278005c0606d000180802ce30005e080120800d85032c3c804608ef8c300003080120807b1700abcc80660801a35083e80839808006df0037d082ec0801d39015a68800e0a54b4000a0800d8d00e148801a080020b02919480220800bcb1243b080e408004c1a1a9a8800608010c10a9cec800c2c6064002008c3fdf00001c801c0844c290001a480180800bf5023ff480920e9bd8017a03fbd4000c76d734001c08009591c4ff480180833bdb00036c802a08e561f0000308006080009d0dd9dc808ad4fd30003604692c0024b9ce14000e0802753000ca0806a084488d000444802c083d7d100011c800c08281cb0000c480183af3c4000a070938005c0800e6b1ae1e0802a08213e300091480463522c0002a0800295023de4816e080006704cef082a015f39000ec,
  0xdd1f800040824a000180823a9d000b7080860623d4000c0800107022e14800608b9c00052023394001a05cae800ca080b39b000384800e091e6800dc080175d094800810a08002b3100144801802db3c003006448c004c043c14001e08f730900001880ae06b9940026946420021404d2680150082265b000b288392081f99f0000948120affc94001c0800c07078ffc8036080024b2c25308012080151700c9cc802609b218b00002080660800a8b4d3c4480545bf2ec001816e8b400f49af19400ba08e4cd3000060808627baac003a080003d38a3608062080630501285c801e08013ed0031a08036080a001000ff48024019e5c001608070910003c0804e041a9c000c08009ad00bc34813808001f30c91ec81a601c2100280054450015c0817b390001c880080809521001f18800a08033250008348050d311d400640cc984001e,
  0x104ce4001c68697c009c0800a8b00a5cc804a0800a7f0030f88114080043f00ac9080d00f513000fc080044501b0d8804a040784000c3aa5ac00400801ea10015e48032080002f080029312ff09001c08018e50018f08122137efc011478508400462978e805483e52880004456d80004e0345cc001e367b480038278db8000c08007db0190a0802a6d54b4004c0cc2ac0018080038b22cd948044d4ec0c00360802d6103cef080e40803edb00042880d008001154421b8800e08246a10001fc8022080069d0800713002359001a0802ecd0843f4800a080beb7000600807808721000c8080048b0e078080120800af3002eb4801c0805fbd0053ac80483acf74007a0827e9b000b20804c01b5580018080062f138d38825e06507c00b609110d300001081c23162d4028c02895c006e831d58001c08018d100090080380966d230000108082080ab11009a5c80f2,
  0x1b3f8007008007c35d931880621b316400840eabbc00a6034f800174100006d1b931882120801ad704bee48024080cac9000d54800a02ea28000c0810a71000f00808407a808000c080074f75a1a0814a08003010287dc80140800e6b109b64807c0800685122544801a0801b3708483880220800e35016c2c80320800b7b00155080048eed08003202a17c00240aadec0034080004f080028104223500680840a4004002e68c001a0800269068230801201abf4002a0704c80196387c3c03de046050006eaa6aa400120272f0007c080a3b7000a08803e08020ef0050cc8040080076d06f9e4802c08123d3000a9c803408003a9050574800811a0c4007808004eb0133fc80c40802b6900516c80720804819001650806e08134830008ec802e066ac8001a080bf4d00223c80120833b4d000160804818d4f0004208ccec9000064802a080138b1ad9688024c79c10002a,
  0x8b7ec003a252c18001e31fe8400720811e3d0000d880626a3094000a185490004e08053ab00a0148008081a5a50001dc805e01ae08001408095ad000340801097e36000d408007130043a880ee08006fda23a5c808c523ebc006a0803f7d00a6b080a805d060015008002512d2340801801e210003c086e68001a080060d05a46c80360802a010028b8801208002a155fa1480280826ddf00102c82340829d8b0007ec8044080125f01fa8480301b6aac0078317d74028208005a700544080a8080006d11a8f08084051aa8007e09238c007804ca140016080166d19ff50805c01b54800280f9468000602a6b40006786a500038080014b017fc080040800a930187c8805a08070bb019d0480c20801c3d03d480806a0801d9503099c8080c01a9c01180801aff00098481642ab97400a008001f32d14f480660989b8005408236d50003008044,
  0x80abc500384c804e151ad000a408024050009e8803c07f9f000e408020ff0018b8821a08011c304bce4809e0807e050004e8804010fed8015e04502c000a0801327002808806c8b911000087b8b400070080033700db60800808001d30544f08090022870001608072cd01182c80242ee294001808006f105a60c80380800cf777101480300845fc00dc0800bfb00398480380800b293ad4ac81f208058b500733083520cfdec021808038330214dc8010414e1c00080805047000854801cb467d4004e0867e1d0001f8802a05b9140096080028d00cfa8805c14c36001781249500098a5c5800064080013301a8388002537a84004e08019810e2ec88046cb9724001e0abdb00050143cf00022080018d023acc80560801607004c4080361206040024034cc4000408042230010bc804208001150800125387481001202706c002008071830090748570,
  0x1bc20800880800305006f18808a022674003e0808e63001658800a1151ac007a05cfc0000a082866700006c804e08000b506f81080da0800f0b4c59a4805210000130ec838801e08003c71fcb2480a40800e2f0013dc807608004cf018258840808005f3417ca8801e182394006e080cb3b0012a0802e42d7f400de944cb8002608043c700346c8054072adc00ba080240b0015e0803a0807e7d00048c803825b6440036c3ba70000c38f888000c080258d01dfe080100802e93007980804a0be518d000004801e08008218b76f0801e0801565000d6c8024a372640384019ef400280800dbd2a0c84800c14f67c00c603b91000020809805000eec801e4ceb90001808e9f770000408004080092b026da8800c0800943046e60806808030d1000b30800a0808c5300123c804ea4f9a000ba080d4f50035c482cc081403500011c80060823c6f0008988058081e5b100010880c00800907028b188066,
  0x8002ab44b3f8801408000b56e4a6080a07d87a005780800445080049d005d7100342614c8001a01d8ac00186ab874000608003550800755007df9000431ec900062080131900184c80ac08011ab00e55c80062150280014082ceab0007c0807c0800061055ea8803008136c9000438805c07a770003a0801b230194c48270080059334f8e4803808047050007e48036083480000a01b0cc00420aa5c8003208000c70a830480168af6180032080061f040064803c0807d75001ed480340809bb100221480260800859002e88803c0f7a90000c30984802c4032ad00480022130000419ce4800062593140036273450005cbe7c3800cc087b2530000208010080f377001a40800e080044900816480b208002330c4440800606b004008c088b8f100007481900801a350174fc800e080064101b5e0800a01e98400300802419024aa4803c072eac005c111734002a,
  0x80058f06438c801e0801fbb02df60800c3c7998000e08dddc00360801ae3004f0080f62404ac00c4104bbc019a0297c801c20802507018f348024080642700f064805e068a3000440a1818004816cbb8003a167d24004e08011830028c8800208025ab00315480a0051924030002bee400e60800281138f08810c664f80002c080033b533c38801e081772b000464801c1b4c5c007a05aec00012080013308002e3015555000abed5980012080025908005bf00a945001a0800ed109bd508076080017502a8f4828a0800a7b00169082681787a000380804a5d01f4b0807e05fa640028034c74012208021950078a0800a1dd68400440800a13075614800442db6c005608002690b1250803c242d98006608133c300204480461000029515040806620fe5c007e08008dd034038800602250c028a08012fd00aa38801e2bc1240010232e54005a,
  0x80007f17a69c8032080006b02b7c882140800dab00efd082540800c3100dee8807e1276dc003a0877ea300019881d6081e8ad0000d480100ea7ec00484cc854004a08029a703bca8800a08008f910833c808c039fd40088054eac002c094d16700002c8012080269b00193080348095380092080112d09ba6480460803cc702b818806c0802903002f4083fe08015671d52f4806408020470048e48002d55968006a2371bc00060900a8001408006a10046d0804c082552f00016880780a5bb8006815faa80024882070001824cbe0005a08017bf0222d481720c2478008009d625500000881d408041cb0012208012080010f273064801608003a90098d080ae9ee71c01821d231000481e3a6000640800c1174d9d882a0080b443004f68802616a0cc00820802ea5002568803e080c0d900019c80040801d4b001cec800e3ac82800240590e000a60aeb94015c,
  0xd8df3000e28e46ac0020019e740058080006508000710968dd002c7310b4025808a91e70000a4805840c5cc000c41eeb4000608016af0034e0804808089090002d0800c121d2800500800c2f002798803a080032b0069b480362db988000e05566c003c08015912923e4804608011c5009378805008002bd3dad988034080a105000a50806808001d3080024b00ad01003a080016701e264804401d54c0040080082712d23c81769e11a80174080009d711bf0817208002f507c2548030038f4c0066030a20009008009f71d7780821c0bd0a801ca0d655c0064080028706ab84803c05f0ac0044081bb2d00008c805a14f848000c5056a0000c080706300332880540802f6f008ba0813608029a100090c812208005270d57908060080015d415ab080124b6d7c00b2081b991000ca8814408000290800095065e21002601c20400580800167213dec803c374de400360800ae50f24008042,
  0x1f560c016453e28c0072080bbed0001f080060859ad100007480b8176a6c008c08004ff00493c824414f07c00020390b000180800829009b608010081e67d000600800e0819c390012048034080018500d3a4801e50eec0008012a240003431b168001e0f279c003c080152b004efc804a159470001e0800593008c84801008031a9046a64810ea561080188191e48031e080134f026a5c8028c2750400181c8bdc0014212c84002819119c00180835cd50002c480321189c0001619f62c002a0800c257db14080d208006c5027d8c802602bbb0002a021eec01b40a6d60b00000c800608260290002b880ec06af9000160809d310002ac80740d1174004c0806da5000864800646c78800080800e2100b288806608029d7004d44804e779e0003120afafc028866e32c00dc09eded100000c800c042f6c0026,
  0x80296900bc84801608346670001508038080179f1d13a0801019f98000e0bd1cc001920801b2f00fba4801c08065c5007c8c81381ed32c01b2095f900150080048104baf080400273f0001808390050000c08032080094f09500c801808001a300d09c80660930e0001c0802a73001998808a0819fc002a08006cd1260c0801e08003f13e160c80ce1c4a38017e082529b0001a480f008004c10105cc82003df04c017a0e6f78015603923c000a08002bd041d18804e03e2ec001215d398005adb36cc001a0800083026950800a08046c70089f48054080c197008cac80141ace3c00a608000496d44008108080cf7d000330802408003fb815f58803008003590331c880b010217800a20800aab0378ac801e08018c10d52c880d008002e78ee7f8801408120a9000220807e6117bc000a0801a9306d5f082183305e001bc149ca800581f5318007808001cd08005f300b7190096,
  0x800f250013008178080038f027f90800e080132d000ea4803408221d100036c807e33f810000c092d339000018802603019c004e926c900046ce307c0054080179b1a11bc80660804eb3005bb080244d2128003c3cf2d0008608094b5000254809a357e70007401cce80076080033700615c801a203308000a03aac4000209e39002ca087475b0000a482f408d7ac013e09d5cc1000008804c081756d000ea08018759390001808006d3300d80803201eea4002808876070000e4803c11b6bc00147c712c0016080012506000081a008024d902f44080d00800329168c608146080024b009f34804209b2d000300802ecd0016f080221195ec0006ad78a000240802d4300c9d88056080b569000c94801c08004d500ef3480420822ab70002708018029e800150077d60017017900000d8080187701201080160800ef9230e7480c80d1f74012c,
  0x80091d039440806c0e15a8000c081117100401081480800097080025f0cda4100fe0617d40138083127900005c807e0bfd380018ceaff8009408000b308000e5089281006e08001bb21b65c801c231c0c00121c7ec80050027608002e0803aeb000e348012080f82100136880a81f0f68023008014b109deb88120080d531007c78827a0803ebd018bc4808a08008c30bdc90801251a704002408000a30883bc80365a6a380342080a29500e1cc800c08018c7060264801408004450049248030b294b4000c080051b0093c4801e0ae7a000360d998400361058c8002e0803659015e04801e080d75700045080d408fb8800ac0803079001050802a080008b0b0f4c80a4080586d0004048042080025f08004a901819100a8043c0000240978e8002e0302c4007205ad0800ec08058a3000620803a01e2f400320810f0d00035880160812ccb000e64805041435c037e080101f0520008180,
  0x51af80006d332e4001a0801ca502ab98803008016092918988042080015101e9448054080a6bb000d9c8082080009d080010f070a8900a208003770098948144230c4c000e0907491000040802409bcc800760a545ab00000c84e86df244027a08086b3000228804208001cd0cc294804a0801591023db0801e8a25c40088080017b1c0e54803808003f54cbcbc801c08571c000ccae894001408003d701361c80600829393000424804608008e9d66b90800c119148003c08028750ec760800c08111ad00076880260800b51007cf4801e506080001203666400a00800805012e9480fe0337a0023808007551362f0812008011d1074e508044196d98003c0364f00082023ed4001a0381e8000608004a31041048016080095f0123008030080025908003d702b3e1002039ee6002aa0306540168970494013a08000a308000e90b3a59002208001c90c04748006080af43001038803e080012508005d501174d001e,
  0x800595014410802a06beac001e08007db26c4408012409214007608008516e6010801e01a8bc004808016d917316c802a08002330346b0805a080006d36570c8044080259d00b5f484d8080170f01e564813a08051a7033190805e0236ac001a2e5dc000220831f1300062480eaaa2938006e38b6f40016080050b0501608014148c880010080580f0144d880622c2b4c000a02448000e03bf8400034080092500e958802408000351295d08018355560005008040a90037c08060cf14800048094fb3d000010801608001850b8eb4804a0f3dd000be080585d018f6c81fa0800fb32c62c0847808b21d700009080a2080cf6100102c805008000c708785c80120801ef707bf28800c01de7000b8027fc0000e7bd9ac004c01b39c002c05afc4002a08001e708001f7055d210016098a24004e08004810451c880aa0800c5f0044fc8072381fe000ee17016c0006,
  0x14740c006a080667d018d0880660800c5f0015e4808a08008bf0741a880b4749640000c080025701f93880063a41b400ae080384b078fc08006080018509e79c812e080130715998881300800f6b002fb8835c08026c3008e40804e56bb4c007e0804bb5002d08802a0815db10016e48036500c68007c08001af008e5080f6359a3c0252080fa130004e08002217294002a0800ceb66c5a8801c48ff30003e080016f1e2a648030080014b00c40480a87f642c002408008db1a8b2c802e3d1d00001e08000c50e865c802002800c002401f18c00968bceb000b808005090134a0804e0821d910007bc801408b54c00a20807a0f00f638800a0800a9944286c8038080970d0048d4839a08000c1710ca080d40800301006b78800a08001e7080048100cded005c080069d039f8c804e588fb0002808003f117e3808008080010fc2d8f0803c0805ca7003db8805808002ef051408805608024f5001ae480b868ee24012e,
  0xd925a0002603830c00127ba75000a00800577357e1080141c14e8001235c4dc003c080795700041c803608003ad082a8080ca2dea5400ba08003b943f1e881a427b5500206081c0450008a48082080059501cfe083368d05f4000c0649a4001408000e90173848102058390001e5bb724004608013431360c8802c08000890800115376c91001e01c334000a08002dd004e00807435f18800160802e39054504802608002870eb5a0806c080279b00315880280816f510000a880381cb8d8003c250150006c08000610800551073839003a0fe93400020813af30019408028081f9a90005708032080109302a7b4805a08004b1018208866008010e701e598804208267c000a08008532c8f808050100002508000df0c4ae10004062328007402edb000de0803457006a9480060801b05000f9880488b4188004008001a5557da880180bc71800c88fcf08002a0882ea30000648054,
  0x1dc1b000340804de10026e8802a83219400aa080e90f0052408064c579d800ec0f7ca000040214c80062080083f002fe485800942e0b000024800674ac180060060a6800660800fb5004cd4800606d8f0000e0806c55010dcc802a0805e450014c080220806ceb00071480240fde9c00300c2a840024069da401100f63ec00ee0800053058d10806e080089b01300c80780bed67f000004805e08019510030d88008080010f17c258806c080013308003f100f62100b83c2a90000209ae36d00001c80301c403c00521e78a8004254decc001e08001c10ad958801e0801c2d0097a48116733f00002aaa182401bc095ec40082086579b000030811c01d758034c86eaa002a8073630002808006fb0222c08024080ae7100b448803c087300005408006fd11b608803c1510e0001a1fd8cc00240800503010ffc80400a9e540042,
  0x80114700f830800a080260500078c80fc08005d100377481701470f4026408011f51b4c4c800a08003d100655880080800b0300c958804608000290a6d34806e080bd6b0055308012081406500196480041c602c00920809949000c808040080001d0800061a1a601002c08003370085b88052179cc401d408003770174cc82aca86e9401aa117d50000c080977f00052880480804511001c08801a0802f4b0015bc80060801f0f026d588010280488003e02d044004e2118d0001208001eb08005f300d24d0034082fd4900029483420802fc3003a808008022cf0003c08dcdbd0000588042080218500254c802a8b29a0001e08001072294bc8036cc12880064080202d01e570806220492c004e080047f005870820a08084950098cc8006080003b0ba1f0805a025da4002a0de4b800220801aab00b1b480e637c6a800ae0801607001454800a0804223004ed880de0800fef0da91c813e0820fcf000270801a4fdf2c0036,
  0x4759c001008047ed01155c80c008043e10111fc826cd5aa5c00180801ff300613c80420830443000190801608038410372b480380800dc700164c80840801433006694804608009f51a94608002082545f00041c8010086e53d00005480360800463009b70801e0b453400620800727077e70805e08000433276248074080238304e4e4801208003d7038a9880540330a006a00808ac10061e0810a0a37d4001808007b51495648016cc5d3000a8080269b02a0608006942624003c1e497400300800f6b5aec1c804866591c0006dab9200008070bd0001808001a501d9e080240813b0b00029880421000035a48fdc800a08080cb0009c0805a0243b400aa20a8380030128c780024080657d0111b080601a72b000ea080170901693c82bc119e74000601ae08006c02bce000301dc7c0001208008bd04098c800608000bf080023911bd1100266bc404000c2e8b0c004e,
  0x13934000160804c0f0021b48012080089fbb93b0802614b60c004018e7cc004204536000200801d3900bc2080460801091004d1c800c08008db00393c8056108c50000408000b3041c2880c008001c90b3ef8804a49397c00f00801b83005b4c828c080079f03d02c80260800d4f118b10836a0ec19c0038080036d0d50a480047b6b1c0044080118d03cdac80544ad2e400960803c7103d89880640c7a400128080446500041080b26917f4004808000657f29fc80480801f490014f4801405126c001c0802a73004bb4801e080028708005d1006091002c080308500df58804605c43c00268b9360001e080017f01dd5c800c0840ec003a0682980012110364002a080007f080014b215ee140b00d9f00015408635ef0000a8823002001804660959dc0014080029501c2d4801cca64f4001e0800053080076d049411003c0948d530000188006080179f014c048048081564f0003848020,
  0x80179f188848808281b184009c080008b04a4fc80bc0da8b403584f440c005408000c7080026b0529d5000c08023e301f734803208005b3003700800a080285b000b7c800e08097b7001490801008045f70004b0800c0801319003d08800285af440114979bf4001647934000060802db3007e24803c0801093001e6c80361123b0002a695b8c004a0808a350021c8800cd75550007c08001cd866e6880902ba4d8005c081235b002a8080840844623000218826a080024189b354802208001cf1b6d20804401a4f80094080700f0002d0823cd4cbb80198080038f11ba48803005acc80034080083f17f34080360805a1f003f2480062162b800780252d8010202a3cc000608001af00f408801e0800833017064801808054370010148048080041b08005810067d5004a238eb800a653b7f4006c080003b05202c80480801223440d548002080064d465f8080b2ab2b74000c0801f0f18b55c8062,
  0xc34f800140801381011d70800a0800623003c84812e08002f92046a0812c08028ed000c8880060805707002c9c83ba08044a1000968836a0977f9d000024800c437c0400a2082159f000198800c080040700aa408030083d249000120802a08009235c7bf480080381f400ac080021d080023b02841d0074a78834000a0800bc30037c8806c3426300006daa15c001a080b49d000230800a0283d400142789a40018080beb100028c80460803af30586f88102bac09c00422be1b0002c10ac68005208009a9c621e4806807003c001608004b115e11880800f036800700803f910300488008080071300239880480800e21004a388066084c72700014c80240800223006ed4800402408400e408017c90c07ec802c52df44005415530c004008000a7655d1c801208009eb001ef0805a023ba40050081de1f0001f4803602a2f000a8082fab500020080fa77a2c4033e2450f00084,
  0x4f94f400ae08086c3002358806c07ba20000202b294000a3e2188001e08002a5005934802608000e3011a80800425ed9800424beb8c0072080002b1b1dd0809e076e4c011802d78c001e083e033000048802a08000c11737b4801a168be000760807f15000abc801e08d6603000048800208018490119a4801808049b5002464802408000fb032f8c80a80bb15400be0808bf7003a50801e08003590143dc800c039774002a080011b086988804ea984a4005008008cb0037648154164c3405de08054df02cb5880122e1b340108089791f000094803a2b308000140a92c21000008804218ec44001008003470078fc80600802ce3006a2c800c10983c00960ba6f00048080055d004da0801a0800bb94fb76c802a0800b2d0bda28802e82fc14001877be54007a0802c690028188030087b6890000e8803a0801709002f94802a0800305023070800c0e25480030,
  0x800971004f28804c08009230ba09080aa080048b00c9a48022080184303fee8800e65501c003432085c000e080024b048098800402c730000c08021a1002c88806ea02d3c006c0800e87030bd48016085fd97000078801e08002953b685c81ac08016e1000efc83d0a527fc0198080c55f001bfc807e1f8b88003e06d4fc002a08014a100bb28803a08015d7001b6c800887a01c0036020068000c01d3c000780961ffb000010809c08007735ea0d8800c47e10000340800e3b498b28802c08000c10511c0c06401e0a8006055d50800c2172f0401cc08037010026c4803c080016f687cb4801e09598800060800dd3009414804a0803f5905e2f88006081c8f5000844805e0800a3900e28080a434944800e4081e0cb000370817405d8d8038408002dd006580802a08004e10072f48064080143b0040d4803c0804fb70009cc80060866b4b0001e0805408004c7380a78804e02949c0024,
  0x5d3ae000ae0802f29004cbc8018041394005c080244d001054802a08067130028d8802e0810efb00393c803c042eac0014080663b00ab34800a36f46800420808893000d8c80448145f4001008011fb044274808405f06400020813969001e40812c0242f8003c2c857000640801223002658803e0806e290027d480760264c00048050d9000440810680186081270d0000c4806608083d700da90805a08d78a300004c81fe5781a0001e22c2f40072080004f080008908e701002e28397400181a0eec002a080002f08000978c1361003c08000ef12d158802a32649c002a0800cb5032100807e080002917a80482fc08034af00415c829a09b3980040080357d004848806843e5d800049bc28000601d82c0006ed721cc002a089192500005080123455cc00ac080006d080028102ec5d00180fca5c0012082faef0000c08060080007108002f906930100360ba87c01a6,
  0x274c380002080015100cb54804608005cf0b5a888006080836500c594800c0800acf010a94800608c945d000048802c091fe9d000020801008000b5032880800e0748840010082282f0004148018058b3c000c198aa40012080088303bec8801201f98c005415f63c005408002f5006894806008490e700009c80128b0980000c179808001408006554648408046044d0c03e608001f70135f880640800b8d00462080080ad93000640642a801200e60880006035364003008011a70042e4808a02fb9800260867f81000184801e2ed0000066081a7e5000104814a080008b080016f18722101480827121000090800207e9dc007c080fabd00177c80d80800a75006054805c08001eb0d1ddc804e080033b1bb110800c06a5f8004209367c00ba088c00009c080569b01a79884142c0260002821c3f000060800df3001914803e080dea10001d88082080035f05ce8c8012,
  0xd0485000268d14b400540802047004c348240326cbc001608006ad0ee110800c0800e8f5bb1088002080156700eabc81480804e8b00132c803808004cdd0dd34809a0892c3b000060801a02b03c00460848d43000060805aced6fc002a080001f1c6d58803203a91c010e0801a350a0d9884420807c3700ec04811616a6780004a00da0000608017e106114c8018c29eec001e080142f0021d88056055fac0018080f8ff000274801608024bb0064e080500331c000400802fd1000540800c082a8b700007880300801607258c48801e080042503d074800e3abaf0042008283c90000b0807850b24000220800bb905fae48032045f2800880807ef100469880980802ae30019288034080631d005430815208103db00017c80ae0805e2d01ba10801c08002810ad988803008051f70047b8803c044160008a0264b4001e08008dd1d4a508084203a780044080020bccb680819e72721c0046,
  0x7a5e402bc0804bdf000e4c80c006edb40104077494000c080a231001dbc800a082a7df0000a8807233c60c00420821b7b0002708068080038b039ca0800a08004c12d2b74800e08000c7025ed080a60800fa3004284803e1833c800d0327b2801a00af9a2b00000881f80803607004f18809cb718e000107d0dc0001e08068ed00a4c4803008001b700ec1c8048088d0b90000b4805c93d264013e08002590154a080a201b614004e0800ce3005000801e20f65c00160801619000dc880120868cdd00021c8096080f859000348806e6d66f401cc081417d0000b4802a0ae780002a0801ac904c68c809608006f104c800808a0804d4101533c8026080322901a8608004080510b010d2880180b4978002cc18c1000160d3d7c03240803ed7004b0c824803c20c000608136c700130080340803b9b008d18805a055884004a3ad230003a98cc340098080fd0d000944802e,
  0x921ccc02b803591c025802d6cc000e0803bb902d80080120609740010047ba400360776d000320809343000224803008053e9000a3c80406348fc00f01c81d4000e08032b30154d0805a09fa340150586fcc015a0cb7780032858f04004e08003ad003d5880cc080e8eb0009d0801008002413c0ab0806e0bab3c002216bf30030e2b0de4027045391c00040c467400480803551000e04801e087344b0000608054080094f0043c8800c08005650d002080b4080042756fdd880200808551003878803a0e469c0050aad3a4005e3b00b80284080043f003fa0801e0800c5b17dfc4800408382c003808002c501369c8054081da0500007c803a0832ea9000870802a08005950a1394804e0268e00014080315d00269880400854c610000a88056bead5c0028080006b080020b11a7ed004a1e8f38005408018131fdc80800a0b0f6400d4,
  0x800ce500307c8066083c739000398800a472d7c004e24d6f8000208046d500139c80280804e9b002f94800c08007db8280cc805a3c5478000c080003b08001333b1901006001f2c000480800455004c5080a808002f9007260800251301c0024080296906919c808250e6b000b0080247f001a508102080233509692c81060800d2b05f2e080e646e7b4001c084bb7100033c80604e0e0400360800623040e30835a04455c023c1d0a040024020ca400340800a97001dc4806c837f240098d97ccc00de08128d7002150801008008ad00ce10800e080290300c3048042023b10000408009c7008fb8800c080035502e650801a3edba4004e7b20e000160f486c004e13d7a8005a23ce14001a6ab470018c6939f8014202efbc0042086aab10001b08090d529d000d46ae9e80190080040f018f18804a8e546c001e177098002e,
  0x806c9b000678806802d418003c08335410001c080100800eef022620803c08004cf0199988060139d88001a15ebcc003608001fd1a0678801c08008db01221080b4080023b08003ad009a0900240800d8b20f2e0806013f0200038080136700311080340803a1f007428807ac6ac54006479ca940032255ed8007e08000a7018c0480be08003d70df890802008000a308002f9045851001c216498006206ba7c002802b38c00b008005990eb4a4803a06af5000f601bf2400f60801583000dc8824e3c3a9c01c00802383009e64801e0b95e00048262530005a036ef4000e0800c8300d940807808050fb00061080522d0b7c000e6948b0004268d5e400a00849eaf00003c81880806c05007acc80ca0801159000fd8801a157994004e080082100290880242d46d000b8294ae00018082f35d00009080120800e8f05849480f202d77800c0154b08059a,
  0x82227d000fe4802465e65c008c0372f4001876b9640066080364d002198801231eefc004209c64000061abd8c00123aefb0009606411400640800cb9001c7480060801c2710b270801e05400c002c08021c70390148028080081502cdb4801a0a3ab05000008804c08004437ff26080da08010f3118b5c8024080748d007d54809a0801777001c5080181c0e00000c5c179800b008006d902e3d880220800d4f001cbc80241898f400860800b232326f0840e4837ac02e6347b3800ec08005812adeb0802a0805053000f3480a005844c0096224490000c080020b72bfb880180800e5d5d2298807208001af08002f501be6500060810279000af880840803275006090802a13c17c00560c7370000601aee4003605cd38005e085090f000264807e0801b3109cf00801e08432bb000054804ad71a1001240846bc50003a882fc0800dd300119083120454540022,
  0x86d3570000d8808408011c503e340800e01fe7c000cd9b5d4000a0800a850018d8803e063ae400e40bc26400d001a8440036080258d104478817c0800833141eb0807e08003d71d555c803c0eb5ec001608001cf08004b100d4d1004408003e50a4ca8801023bcf800d81726680002670844002a080201d01d66081900800923002f40802c04b3880250080094d0124f8822e05028c004808002d701ec6c80120801241008b08802c07af2000120818197000104801c2dc5f400320a19600088040770004405249800420245fc008408006fd023f8c802808138a700030c81f4080008308001d3077efd00760802a6500229881e213d224000c06116c00060fb6b0002e02829c0042d12b30002a08017e900d0a480080800f1700986c804e080036dccf13080fa08ddce100002480ec083ad3f00028482bc13e23401087caacc00321b2b48000a,
  0x8a31a5000018800802d0c800220803455001494808a8289f000300800269045c9080020800c5b004474802e081700b000330800c69e268000e13612400180807063000f74801002787c0056080e3d1001ea0806492c778003208014b7001cac8012044e10005e4653b400128b6050005a05db4c004e27a6e0000c22f4e80084080eb090006c0812e08001c90391dc8528034064007e081e7150000c8805802f4d8000669462c002c081538b0033bc80040800c9100f0e480800801091007ae48034081d8010001d480020a32093000010802209ea6c002001d5c4000a08000c708002650c0559001e0800653080074f002ae5000c0810a7b00051c80d2080060d020b8080120810ae9001be48054051e340012080033b9c3ff080600816bd30002708056080089f04383480721cf1c000d6080006b0386dc8002080023b0473f0804e1b77fc0184080006d06596481a45828ac03ae,
  0x8015170103cc80106a38e400020800b6f00173081180800f43015a8080d818c87000fc03e50805b808365890000a8806c01cb30001e0804c2d001584802a2cbb00003608024f700144c8020080004f08000890ca2c5001809064a700002c800602177800040808dad000510808c08d2a80004080004907ce90802008015050250d08048080e0f9000ca0802a03142c0064080122900200480140de5740012080013900fae8800a597e4c00ce0a3a739000008800402d90000020812f4900065c800439f36c00aa08000171f2fa0804c081bd010012d8800e05251400540808843009a64801ed84dc800241155400024080017f0128d8801c064bc000440275d800302d32f8001868aae8001e080a9df0003148024080e0b7002f8c809008d8b6900001c801e0802d9d03143880de08074fb0017bc81140801ec50bc9bc8076c3e8c806bc080004306a000802a08059d10003c4803a,
  0x801fa500250880a404ad700498080001f08001cf085fc1000c41ab38001008b6b370000a8802a0805dfd00ea9c80120803ff1005b5080544448e80008080016101af688012b0d1ac007007eb1c000c2b55940060040f1400241e2a240030b64b34007e080205f0259f8800c33c0c0005c020c6800240361c00052080903700891c82e80a0b8fb00000c8030a15494001a120b98000408dc3000060827bbf000414801a05e490001008005e7027510837e03c05401d608001cd181478805443a50000180801d211cbd70804c1b157800cc08001b73988e080ba0800059080007111ee6d001802de0400140806c29000cd4801c0851ba10000b48020a02f1400840aba24006008b1ab500008c80c0420224002e080432700073880aa082c63500010c814417f24c001e0800c610223608024080160f0c4348800623bed4000a08069d300d9c88032,
  0x80beb1003138805008025f900f39880840d2bc000e201bd74007a6f74a8000408039ef00378080240804bdd000bb882de071ce40042b29148000c080110b10c0a080060241840084080033500de44800408005cb00e2bc8012506520006208029ab02aecc80483513ec001c084c16500003c80da8f392000f4080016100d06881040807c3100b05081686b5660008208003470d3c8c8042080501b0088c8824e080456100319480060803b9b001610800a08029690080f4801e0802ddf014160807290b5440266080045d2d895080ac0818d15000a38803808046e5001a18802a08024dd0016fc80841801cc016e08032a7065090801808096a90025c080100805b4900ae60808c08bc32f00002880040800449218a00802c1502f80034080017f9a86c080180cf8d000ce055a14013008016d9017364801a082b37b000460800a08010fd0033548078026994004e0824cfb0006c080142f70b80070,
  0x53f040044077d1c00280800a1f15dbb4803e08035ef001da8806001a908003c0826b7f000340804c0818e03002088802c08001cd080080f00b5f1003608018fd002504802a080038b0aa330804206205c00ea080ca39003b98802e08c587f00003c80cc08002e37a327481be08041e7003098849c080003508000470a8571004408014cb011e58801002f718001a2b1074001ecf0418000adb8904000e080109110bc98802404ba000054192908001808009f7732208800a080005307131c800c197094002c15b6bc004e03177801242fc1c00230084aa000e208006cd0043bc803e10008f9019ae080522e2aa4001856b98c0018ac03bc0024ca4d3c00e61ef328000c1d06f0001c080008b09190883e403b490004408c8bcf000038800a145f74000208010872fd3b0806008016a9001310800a0803001000564807a08004bd00c2f8802a080064d01f5bc80a6,
  0x15ddf80094093faa70000308006085b8e900018c801a0800fa1162f108018088693f00004080d00800c9501e7e080ba0865ee700005480140814add002a1480a6080098f33a4b88024080122901329082d2097ba400120940e8000a01a07c004410439c011e0544b000b0adb51000c00433d002ec13201800147002b0003008007130025f080544fbff8004e08000bf013d44809002a0dc00820801f750973f880cc3f8730000e08007f70986bc800a0515a00012080319f04b5dc800e536c20000a05936400060801763013380801e08003b90fd7648026083048003c08096a1004b80800a01ec84002008003d7012df4808e0800a7b004890807802c22000380448d00082cd8aa401a60803cbf000e608280080727f003de0802a0287ac04da021d0800240aeab0001808028bb000660804e178e6c000208002832de0c0803a,
  0x8009a91ffe3c80362ce8d8000626b3440036080071f00525080a451cd2800540881e000d852b4f0002e01a7b4005a08009890193e08042080253d02358c806e088180037cca5a3800b0080004713ca78821608001910487fc80dc08011a50303e482180800c2f00d1cc80100f14f4005a0806a37001bc0801208009551d2bcc80061afd300060cb82900006046f14006c0b45940038027f7c002201b138001a080059500c7f480469b5518000e08028f7028c64801e080b999000220813804aa1000d008006ad08a630807a0971fc500001482102200fc01da02ed08001c079ef000544c22e800600828751000078801e08001910a887c8032154ac80082080025704cdc48086080188f0009c882ec080ecbf00426080740802903058498802404f1b00088080103d02166080660801d2300116480620800161013d30803a08004431238048002,
  0x2c58c011408013d5000bac805a5a4b60010e0800dfd022d4c80540800d1300320486f6080001d5fac3080080801bd1022660801e0801a3f196544801e0ef4380006080f0710006dc801c0808cab000abc80c88fb234000608afd4500005880604cc388000a0800773003eac801a081106b00370080127e9f2c00281a8dc4000e181850000c0a5051f000008801e0f417400360b5c300016089968b00003c8110080056503ceb4803a08029bf014eb0802601e3640018110d94000615e0f8007c0801f0104e87080240814c750001088032081309f002cfc806408003e501e93c800206c0980012351db400a208001e7327df08474080006508000fb0359f901da07195c004058e87c003c242c34018c0800eb702007c80c8080047f0adc0c80d808017bf124904800408006659e9ebc800608001190384f08036080058f0039548026499208000a33a88400320239e00076,
  0x8002338f3154800608bf173000048803608046b1003aec80020809f800160b1bc4001a080c83f00102880a22fdb2c004852951c0006386768008408005fb0041008046080002b21807c8014080052902e75c803a081aa8f0020b8803208001a502ebec80820800ddb07569080480801d750023a0802c1743080010050f28000c080024b012c90801208229eb0005dc806c352b9c001a080cbdd0001a080f608c4a2d00001480401d01cc001e09f618019823d1f804e808008f9284dc8817e01a1e401b20eb268000a0801cc00360806785003168803c0e0220000e03ab5c00b208008055452e080621799b400100e1cfc004a58fc18002a45d10c00182a613c00183baaf40004080065500636c802002351c003a8c8398008a9a034400500ad0d40070083c43100024c802a0a6c5000680337000082,
  0x80378d0007088018080013933c378801a10000592c045c80220801ad5000ae0801a0803541000f8c800c03546400700801357002784804a08006530116e0802208008e1192a2c8048080002f375624802608f5b37000040804806e810001c0800407037c38800c145860004a09ca82d00001c80a008012372b8f3c801a0843aab00014880640808a350005d080540fe0580038736e38007875ced800dc08046f9002c70812208049630003bc832a207598028008000f1689b9880d2abc1bc006c0a21a400ba043f68006e1601ec001608001390daac080540829d070005888026080312700056c8048074c6c001c6a6efc005609bef03000008800c187cc00016121ecc00120804c67011670801208bbcc0020019fdc005416235c01180801e6d0e69dc810a0801b2f034b20812608040a3014f9c865e0cc5b8000e08003d76157fc80480819b9d00067c803a092538005a,
  0xb12f6c0076080008b020190805008001b10099d080a0080337f001bf0803808009430169c0800a01ef24001408069b3002104802a08007f7004d30808408153a7000178801c0815b0b000a5080aa040c54005e1c602001020803cb5014364810a024d58000a0755f4000204f6f0003c0802c77039ff880d2080112708096c80b4146cfc05b2080b2c7000448804201eeb400040800295008a5480780800409d8e4e4808c08089ef001a9c80720800a210d4450801004ec30002c08017b9004888805206591c001a0800f5b0057808004be324800800805957002ca8800a052f2c006c271b54003c080014b08005bf014c95003c047d24001808008bd0b52cc801e080da05002550802c0802803002c1880821e3dd4001e080130d14db58801a08001a50c8584801008214e10000b480840801ba7002004802a59f8c8004e08038210024b480e4bc80a406f2085d1ff000160801e080077301ad44808e,
  0x3cece4001028dd3c0018080103f011934803e080079d0021c880220c801c009c08024c5000a2c803029f1fc00387770d4000a08034d30004f8800c022dd000300800b3f00183080600c6a50002608010a3001394804c1e41f4007e13acd000320e8a24003a3b53680098084ae33000038868e083b135000084801e0801f4b010fb08006b171c4000c036ccc0044205bc4007852dc9c00180867abf00005c80281df1e40006080003d080073704b559009c02d3f000081279400024031c7800ba080044977fa64801c0809e2300a2cc80f802a7c4019c08063410028ec800c0800a970015b4801a080148d22da58801e17645c000a08000490eb3988018080010f0160c880500802b3f000e1880b208d01cb000024862a080029303a200803246d35400120802a89003238801008001b70278e8803005d0a8000c0835a770000608024081a609000528800e,
  0x83158f000138800c0800aa95d342080540b3bf8001e08005bf097a64804839c72c001408019fd0029cc8070301e6c009e0806ae7001e28800c08004c101c310806002b1900016080a397000ce4801208023dd00450081380289b0006e0800185080022d00cf1d003a019ec00072081fcdb000b34814005917c013e0802d6500866081060813b2f0002c481f414236c0094080049363225c803c08000b308002cf0a358500985510d40166398af000180add60022208018f5089c4c801808007791156ec801408000c70233ec80280803cdd069024803805e6640052080d2350002a080500843fa500010080dc08008bd04e468800603a3bc00140345dc005a080518f000f2080c00a4ba0018002e96001f808e3321000010836c08012cd0016d8805ec1cc74004203e988007e08008530d5e1c80080fe084014228c87800207ef9b8003a0805083008dcc800e2a51880012,
  0x95e44000c05a2dc00305ca90c006048eb74005408624610001448066080025f9c7068828aa1d6940198181d3c004c080141b037a1c80365b13d000840800a57004f0880b00fb4c8001638000036c1b94800c0807ded0052748024080348b076674800208007571a130880060805a5b000434802a0804ccd03edc8801c080049d004c80804a6fdbec007008075e500252c80fe6ec4b000d20808ce900a9cc8010bdd7dc004a081c0550004a8804008103390002b8802a080326f032124800e0801fe70015e8804808002b31e615880280800305032b6883c860305800040800935b596b080c6049f5c001e0223f8004405bd00002a02ca7400160800107164e80802008009711369c080460800abd5cd8c480320802b990006b081480d3d4000560686d400e8717b7c01ee082b1770003888136260244001a0800125011d2880166d1c0400020460d800d0,
  0x800443037f2080a8080d16b000150806e0829a0d0007ac80a2080006d29b010803c267538005e08021a102fba4801a08100970000f880109ece38002a96ab9c001202fa3000626fefa40016022ec0004e080092f8b8534806807d5e400e80268740014327a9c0046080055ddaec50802408027ef06e02880300800d8500eaa8812223732c00460800b8900f4c880d22286b401625817f0004e080026503ff0c804a080028d00e0c0800a08116f500440480ba0800be1a7f148803c081ad110003c08008080089b002d10804c0800481003eb8815e6f6d4c010808002a10b692483a208016d30e8438802436fd40000616a60c004002e17c000e04352800220349bc00140801bd1001f3c80108fa4d4000247ebb800180d5968026a3a835c01560804f2d000958807809c4905000008800a08002ab0361ec802642d22800340800529065160804e,
  0x800a490024548018080229d08304c801a080bd1d000320802867de50003253203c003c08006a100808480229a6170001a080567500bb6c80fc044b3c0300080159101eab4809a080028700a2f0810a088fc6f000064822e2fa82000042751d8001e05ac84000608149ef00351080720801777000c24801208057a1005a78803618ae9c003c0800f29002bbc800e1775f8002e0e20d400301b7884000c02bd340018080394d072c2480a20806db70070808018080316d03eeb0802c100013911c57880040861d470000908042080015b01607480600801b5502d57c809608006bb002b80808c899dc800a80243c80192080b5a30044bc8046081dba30010f880240800a7b0d9620800202375c03b408197bf0008fc8016098658004208517bd0002348018080986f0010ec802a067c80001208da89d000024802a08001857b9318801801a688000608063c1011214807e08000a7080014b1423510018,
  0x4ee4bc006008190a3000bb4809a4c4220000c0802b7b0c94f880060803fd300f3fc801e080ab730003c0801208001a3017064805002515400ac081439f0003fc800e19f288003c028d300028181bc0000815f0b00016080029305b524800e01d5a800d608200470012cc800c06a44c00f8032d04003a080001317124080a84118d0001419ea2800240808ac7006200803008030a3000ca080a2092e0e100001c80581bce940006043e600090080701f00888080d2080223901b02480d25648b800d4080654b0002908166047ed4027208010af2804e08060080118d004820850e0d97940014087cd8100007480961b21d000040802d49009ca8803c080727700d3b0800c0881c7d000048808c02240000300815205000160802ebb88f4000608006ad576168800808001cd0923188030083e321000488800c08035bd00b2d0800a098994000c1aae1c0060,
  0x80016f03b68c8066063b30009c16539802d008002950196e880600800abd0022e880fa0e499c006e080028716292880240b6da000120ad0cc002e0800c6102fbe0810208008bf01de2c810a0818f6100024880c4d8e7c00008080615b0012d0804c0809b510002e8801825ca2800200800281080030503b489002208029bf000ef480360397c8001417ac70003a0bfe8c001e080074b002ee080320801051001324805865c3dc04161579a0009a08019fd002e44802a080199312dab88110080539f012d58800a0831b61000534800c02f5a4000608002a1b5ab80803205619400300800c31036904804008000c5080017514fbbd000c319254003c02ebb400381b254c00040d029c0018080bd9500027c805c0802f5101d2548102080020b0f72e8806608004452ebc74816c0c7f14000801b59c00e2037830018808005cb0fdac084ea08000a70800119018c0d001a080011b0dbb688012,
  0x82c15300006c801414d54400240514dc000a5bdbc8002c0800e6b029a208024295bf8001e08019db0479b480300908f0d00002c8100219ad400f6177e100188080962f0087808150080051b10f7e0804201feac0012021e3800c0081c6d50002d880f0080574700503880e4081a20d001930804e0bcd7c003a210900001808025e1000630805a080b2d30004148200028f94016c08067910004d4801e0800517117c48800c0800b7b1b7a108086082a28900083c800a080035b01c5f081280800ec31a1080800a082f0a50004ec803001a484013861a094003017664c01f808000b302568c804e1d09700002023ca40012080004f1993a8802844a9a8003c08001b10245408050766a60005411ca28005410e670002a080181d00c56c803c08009770030d4803408058ff000ad4808a08002f92622a8808019ad38005208000e50ad12480c808000b50af514803c,
  0x474d74007e0807e410018a8800e08bedad00003480a008057a9002f4c80de08f7f000f8083c0000600800823004f408006080011908007bb01183d001c3af11c000204aa3800400800edb003dc88012080cc89001e0c8062076750015c0ae54805f27c895400181e37ec0006080051b01ee88800c0817ea9000120805a1e70740026127be00004080215b013cc880180248e8000283fdc4008e1714f800382a10a8009c0606e0010c0a30380120080637f0016f88026080092502951c80180b98de9000004804608118ed003240807420234800f408017270057908066083aa9b00062481c8080393d05814c83540a30bc00201a2b34000a08128cb001e48806e08003b9021c2c802208042d30004f880023a262c00ea0800373c5e06080280beb30004e0254640038080254f006d64800c0800f0d0018c4802a08002b30349588024077d70006a,
  0x5b1cdc000808010c9005c448018080635f00104c80220862380014080006104b9808036080f233002164802408016db0010348060071cec00460875f1900018080c808006110029f0808a0801b3b1967a4800c1d639c00b2080009708004c10232e100fc3cd3c802cc01a1d000043f02580014571a6000300800bc3100dc0812a080107b1b94148030098eeff00000c801a0807039013658804e0801cc900159480a2080f2db0005d8801e04b2cc001208029c30c5c78800a080016f0317c483e6080708d00a6b880480802e0d003aa880ee08006bb0070bc804408218e7000194800608000670477888004080089f067710801e08005cbc3b3ac804808145f90005dc80300800409006cb48078081f90100027c800208000530365b080280800419d7604081a4080005908002571631b9022a1569d4013c080186728a06480620804625021b78802e080671f003204801203142800421d8e24002c19c34c00660800a6f00d9c08024817978003a,
  0x1f05b4006208020ef009f58800a2af7bc00de0803623002f28805605eb6400280804e400c2081f8cd000218806a08009f52615c484940806b93001a5c81b03381bc009a1a9f880014156c40006a089a2710000248092080438d001838800c691a30004e0800ce5385d74801c0800eb10662ac802002cf240028080037704383c8012076de8002c080013732d770800601c5c4002ed1a618005a0b7aec001208004ff004f5080320800955c3d7fc80e21428d800383ae4a8002808a1f8001e349adc003c0801b37000e9480d86c6c5400da080148d0019108006080065b03ccec8040350d0c001e08003a1012648801e041e44001e054e1001b0846750008c740068000c01bdc0006a080e40100339c80145affbc00100800b032b3f44836008147190003cc8054d344fc004e2ce3e002ca01e7740030,
  0x8021c7001058801209337f5000014808401df0c0028080690b01e69c80480826fc300051c803c0801e400440800bdd0020148070023ebc001e08001b1011bb0801a080169f04b51480dc85c4c400c602c2f8008c1076c0014a0811bc30003dc842a08000b312d1b8809e0b590c000a0b17c800660800a81d6be7c80dab12458002408029f300494080e20aeb1c0074d8c99400ca0800175b4e580801208077b90199ec803003a26c000c083e8c002025b2ec004608008dd0019988038080031d080059f0084c9005a01cb140016085188008c02c290003608005d1018d4c803a081516d0028b081f4c85dc8002a090cd2f00003483ca0800955118e0080e01d0840014408012bf001ad881de01e4ec003e0801733053d80801c0831a800300807d77000e58801e08079390149648048080001d1744a480320800d87237b9880360801f0f000e6c8022360408007e,
  0x804445003ed0801e06ad4c006c0800ce356e9d4800602b05000261c9f7c000a8b5ff0001ec7dc34000c235bb40054769f8c00380800b2d011e4c84725ff520000808005d1010a9080760800abd002754801a080028708002ef008811003008004097f7e9080b4d65c580084080155f0039a0816c0800455020bf880aa11adf4011a080840001c47b54800961074fc004858f2b4001e0800bfb00f2d0800c08004a90146e8802a38f9ac0006080004f08004bd0628690018080546d009cd880420b5fa4002009b63a700001c8030935c24002a08076f1012c10831e08000b3080041b033bbd03720806b110007108052080158300a1ac80421322e800fe0c1d93d000004816e0234100028080018dc48600801808007c3039e108006080252700855c805c080ec4d005d74804c114f3c00360800eed00a908804e03869400480c4b3c000c08092750009fc8006080024ba8d8d88020,
  0x37a03c008e08007e105214080309fc360000e034b8c002e023e3800140838e3d0001408028080158f0011d08050080026b9a9610801808001bb37f060803a0807eeb00090c801e080035b1e8d30805a031c8c003c080016712dddc805c080d7fb00392c8672080ae1300014880424d3fb402760d0c780046080003d11cb8c803608003df4080c080e603c82400180800a81011edc802808003d7442134801e042408000c02e4a0002a080028d12b85c8012080001d080015111a649000c4b1470001e08005d114b5848012083aba70000f0800c3473b80024348450000e0806be1000c8c803a080016f9db840802096160000122a65fc000a080374f00f16880440800b931015c0805e08002a1019e84801e08005ab517a58804e0800dff0823d4800c29466c0002080076d003c7080ee0806b9f00048c806c08000fb2802e48008081b6a900034c802407a36c022e0813c690000f8801608000df08001e706414d0006,
  0x8003710060208004080326f011ec8801a080535d0013fc801e0804613001148801c3a7670004209d2c3100000c80720800e5d04dda880120800a6f003a5c82309ad15c03720b94e0003a1afe14000c100001770c944801e080518f025848807885abc8001408029110068c0804c08024430014e8805429b98000240801ecb0014b8805408307f10001b0801e08407e90003e4805c096f12900001c81ccc4d94c004a082e5670004f0800a8e815c00b638d5b0000c08005cb07779880580802bfd02adc88054080079f09e280802c080ab71000358800c08347210002308066080064905f614803408000e5080016f028ca5008c095693500001c800a03fc30002412fc78001808008efb07f7881da08001f700d824825a3a241002dc08099bf00218880c44e873000360805d190002f480d2200000722bd80800210c51c002408000e3551be4801c08a4e13000084800e0804e8b004820806a8aae9c0032182af80066,
  0x1600ac00d202b9f00084080f89f000398810602f33400d8cf9b4c000c0800a6712c7bc800e0808a4f0004e8800a0a2a74003808003e500e07480eec10fc8006e41ea14008e98ee00000e0805c2f01c4d4802292fb200056084f40b00016c812608004071e158881b408001f702dfc080ec14def80004091b60015c0c4cf800020800b8d06553c824008009fd02c09c8166274cf800740cb630006a03be5c0036080526d0032108008084e59b00022080967c8cac002a0327a000300851c530002c0802808021591263908080100001160545080a808007db0199a080240801093001a08801c7743600012a443cc0014736694001208001670eacd082507d7f3001ca63a92400644587e4000e0bbbc8003c080bb690004a080940800727007968800c2cb4a0003c0800503c5d0188224080042d01aea08156087764002a,
  0x272978000a08063d900030c800c080253106473480142b2f5c005a08000b3080016f0bef41002a08004eb01cab4801807a264001e4e7300007004f920000e1143bc001c0806c5f0014ac801401a744000a12969000320800cbb068dac80243e40bc00060800eed00de38806c0800d1302fe0080a01f8e40001e14e76400142569fc00340800ffd0126cc803808008f9028b2c80ea122d1002a602912c0078023bac040608002e305923881be0802b8d004e2c804c90e3ac007e08000e32ae29880bc8517200034080c81d000258804a4a2754000ac2f610007e08006490087b4800c02598c00083fc71c00780682cc0030080439300950c80a008069d3000324800208b89090000288028047568014a08033a300065480c003c84c022e2dff780134065fb00100358dd0003272cf1400423a8b08008a,
  0x800e8701ffc0804209be4c000a08009e3001ba88012080032b01115480364173d8000c06ff0000420800a1fa244dc800c0808e15001a1c81f40910f8100001c8052083bc170001c88218cfaeb800be08008dd00b07c8018485ff400c8088708900004c810208007cd002528802808006ad0738a88080b0169800fa080018d258c6c8264080d20d002b2c801208013f3007ff8806e63d4a4002808005cb037d34802a0804b590011e88056d522c400060807edf000200802808002690076b0800e9e84ec00cc04703c002e08027b9002ca0803e08000c1c1b7f480780803c4f018934808a25ef2000cc080031d089858801c08319310000f0803e08001f308002a10169e50048080062b007054803a851a90002408726bb0000d8802003ca28047208120df000b1c83ccaec75c00800e057c0006081bbb70013c0803a01ead4007438c27c00a0080143309b8148024ae4efc00c6080068501be108044,
  0x5da48005809f537700001880140809cd70002c08018621b30002a0715cc007808017c916789c807c100000dd1870481f402776c000cc0fecc00fa08002d71c9260803c08006fd017958809835849800280800f53000fd8804808027170011e8807e061fbc00c21cf708019005302800c201b304003c08035a1000544814e080183701c3208236343b7400b808208c90000848032080a13500056081b00800137015f8080960730e4004208b8d1b00005080220803dab0279548012240d08003208216490000c4800a090a425000030811a0241ec005402e3d40020080010d059efc8040095521300000c800601e078006c080033d707250804a080bde300025c8118081106b0001bc800c08002f50100ec80ec15d45c027008146a100163c81d2080080f28c4b88014080074b5bf4f080540801d39003238802e0807741000384808c3d2a840034080c685000b4c806c91224c013a,
  0x3d025c0012081d8bd00015880366462a4001c080021d080afc812c0801f7b007404806e7f9720006c08000890800175108ba9000c07a99000460602ac0030220adc00541f701c00060f3f900048080298f00d980803c0859b5d00007880a2080538300167480380b8558900000481ec0804bbf0021d48174080d2b300558480b4080112d0219ec801e0800859013cd08030796fd0001e080015b00a49c800a0800fa1016440801e33264c00025e6400001c275cb8005a0832ef700012c803604a598001808000ad8f0cb88006acd5bc00ba080094f65047880ae09b694012810497400a0076944001e081d6f9000c30800c080ea4d000d388026081f1110000dc80280801c9900fb7c81920aec48030e08012792f96d48046079650015c0804e1902b51882e2a99df40026081a3710000e880360800065080015d031ad5003c0da21c006c080103f4b440c8004080016111c94cc056,
  0x5ea5cc00060825a75000088801008012fd02f9e8801e08007570027fc8018080013306036c804a5fed6800160800ddb004464804a376be8002e08006d91e7b6c80380800b6f438fdc8034879414003c03da1c00980816c99000f04800a02e5480006455b8c0072b9d5b80078148d28001a080049d05349480220807183001170813ebde2bc051608036bb01198880060922b2d00003c807a5be158000a23e8b4004e01f338000e08003fb017bfc801c022464001a8df53000420971a4f00001c80060809283000500807008003cb00be208030080041b005dc0805c0800bf5697d6880ca13559401984e4e24006608004d5007cc8805082e92800060805c77000884803c080a8e500d5ac8090ad34bc004c5f6f0400180800a61d5120c804a75b8a800069921ec0036080091d0022a08024146a38004e0800db7001afc81b40809eb3003234823c,
  0x803c970162608054080015102e788805a026b5c003008008dd07a22c800805c92c00940806dcd0002f4803e079c70000c08149d5000238801605d36c0014080267b002b6480420800c070d91c080840806db70013188066038bf400040802467017a548036415f68033e08004a900452c850808016f7007c74800c74bd4c0020087e04900004480240805d05002b0c800c0803a0300adbc801645523800380806c3500a4d880160e195400380807f63014e6c800c080060705d674800402562c003c0800fe9002a9c807e8e717800a808010f300211880780801e3d07fbd8800c080109d02d0f0800e08002510827ec801e0806c9b015aa8801e1000c9100dd0c8130080220f00413480200234ec00120a6e123000008801e081c60f00187c87e409e074300000c80021bf170001e08001f301b1ac800c0801091026c2c802a336298004631e48c0044080a3a500020c801008001af12cc3c805407e7140104,
  0x80025101d6c8802a01fed400c63ab448000c0810585000920808835b1d0000c0daa48003008001af08002d7038d7900500807781000428824a2ddf8c004e08024d701648880e4122dc0059405bf080018040908005c08007db001d5080120941540028093054f00000c80022d915800420800709003dcc802849104c00f009ed540020084c4330000bc800c0566240060036614005a080594d0041c88036104fa40046bc8ec000540804ac5025638805c08001c900c76080a808013ff17fd50800c065e780016080dcdf0001bc804808000b3080016104164d000856371c01d4080c8ef0080d480180801c81004ae4806a20000053a968081522add54049c09d2b4001808006236bee5480245a6c540024ce091c007e095e98004808003291f2168806208036070167ec801629d978004208071ad00a34480140802ecd06248c807008085cd00099c801e,
  0x80051503abc0802c082200900008881f208004eb003214804e24d8c8000a08b8a5f00005480200288ac002208028c1000750800602682c00260800a6f3056f88010089ee090000a880a417d11000040811c3b001308803008010af008ef8804e080044568e61480b60c03a000040800ce5001758806008004270988c880182ce3c80072080c8810002f4801e0894c21000018800c0800649115ad080c6ab9e1c014a0854af900003083300dac700030295110000808003a11cd90080640800a3122765880360800fa1000f6c801a0cfb98002822af8800ae088029f00006c800e6edcb0003608009f500d3dc800cd8104c005a08029050060f88022080087122c8e480c80801e2f09f79c80f40ec39402000800d8110de3c805e08005510c3060801e01eef401261db5a80038080017f2d02488052080076dc60174804a0c38900018080028d1286c0801e08024f507bb8480d202a5200084,
  0x9ec239000018803272ea14003c68cd6400120b6dc800300800e09017bb8800c080015b00ded080481d3b40003c080587b0006e88058294258002c080458f00a940801228f91c004c02d63c0074153d3c0040080d50b002cac8024b324f4003808003591ef6a4825208007c3997fc0817208000f11ede9c80ce080085300a3c081980837100264111b38003a603f6c0024080006d061fec80ea07b528000c0806601000d20803c080b48b0076988030080321d01d508805a0807b1d00afbc801e08021b50046988042083817f000054800e08004490325a88028080802100c078801e080100f0d9d04803601ac40001208018b3008e44800e18dc00001803c5300006080031d0f99ec804608128e3002898802c02c2a0000a0ef64c0002080008b080029502fc3900340814a4f0002a0803008000df187e00808a427e3c001e20bb30002408005ab03085880362115cc001e,
  0x100001d38226880726535ac0016080006105b2d8801e10c53c0078080189d0bd08480500803ba700149c80365f5a80000a01c284001a0a2f38004e08033a103aa9c8034080009702553c802c0a916c0018073c7c00521fa4a800540a1a60008c0801307003118807808123bf00063881fe080c2770003f48340470ff4003608022210241b08008080011b080013d05b16100120806e8100071c802a02517801680804a45001d08818c774d00004808019510093d080040801693001a28810e08048b90010748014101624003a080035f0126f0810a08020e3000a0480400803be100183c801e080014b3887a0805a794cdc000cd21d7c0008080a24d0003bc801012c60c005608009712cb47880101e75a8002604d834002802ad5c01aa0c2ec8047a0802753007fbc810e080258d073b1880f208056ff014efc8066027c58001c0802c93001e30808a08016d904fd94802a,
  0x8008710340d88034080015b080031d024cc1001e0800de70260ac800203aa80009c0800a3173daf8807c023790015208180cb000154819e8031b000640801a69001c38805008012290013b884d8075018016e0800607003a5c801208001b71ebc88800e279dac000a78be98001a119744003608187ed000178801208118bb001ff480160804f25016068805a0d18a400500a10e4001e0800e1d0618e8801eb5464400a20b84f8004c080570500087080369e61fc00080809f91000254801c08078ad00c15c8020080136d00e6a4803c961544000a4f97d0000275eb84004e743b900012443a0400341f563c003e01ee48001e080118d01daac800631286001b6a998740160432024007808380ed00021c80e6028ca8033408001cd080025703e85101e27634440172080059f003948803cddaf300042080474b0016d4802a080125f1cd8388008,
  0x80e58b000d5480360808af500104881ae14dbdc032a8e798804681740a8000e08207cd00019480060832693000050802236d86c00920445e800040800239080078b008c41000608003a900e13c801e08028670072d8801e361c440020080067f9b24d4800c080045500a1bc8024706bec001e08008f9b266a0801802e25000880801835005460804403bd38002a744bcc000c5b306c00340d800c00320800985003ce0810e08024dd0234d4801817d01c005e0800cb90817f88278080051100dfd8805e13161c001e08009c79662108042087622b0000e4802c8301c40096073af8042a01aeec010a080010105348080f4080115f026b08804e080aabf0035f4800c080033d007d4c8050050c9c002407059400460fa9b00062080241700274480340801e890010a480080805347000934804606a668002a0801bd7002b5c802a100001768f70080600800233a18d40808c,
  0x800565ddc6c0811808023830a3b9083620394340084080373f03ec74802a052d90004e08006d9433c1c801e080e1830020a880040cc27000ba08020a1001f2c815c02223c0078080040900521480180802c810b997c80b0580d3c004c0946d2500000c80420802135000ac8800e082a1e500007c801e08004c7014dd0805408019a31007f880ea52195c012a269b2002d0080005908001c9102c01007805b770008008001cd00c4d0800c2f9ba8006c08021c7077da0807808014bd00121080063386fc0042ba58600004080064739c7f88038080aced000668804820bb68004e01f0f4008425929400300271dc007808fc09d00001480720d0240005e08016db00dcec805a08001e7020970802c24f6280084020a50002e07461c000c05ea64008408008a50a8d5c805a01bcc0003808fedd9000050804608046030003fc8032031f6000183ec5d00036,
  0x8010730028ec80e01ab0f4001e08167110003c880240822ae9000d9080107dea100086158f44003a080080f3a6ad0802420926800060800a6f010884807205cbc8007202a234000c08000df0162b4808c08095e900021480ee08003cb0ae31880266eaf140192217648007008d3de90000488024ab92d000660af1c4001e09c7c801b617d84c002607403000ac600d38000208000a707e29c80e41c3b1c01602cffac030c08009ef45afd48006080b051000a3880324ccbd40034080b05300021c80c87de3e4002208014d50156d8800608000d301476c80080814cfb00010c802420027c0226080004f0668b8800e080c29f00148480062761f0002e080009702bfd480202715a4003a08016a9006ae0805c08002950096b88100082b6b1000228803e4f34a400040805e490008dc8030081af650000cc80389ab11c02c886b26c0002,
  0x82e1ef0007548064b4fad400f214cd28004e0abfc40100081633300036c801e0846ecd000120802422f3f8002612eb7c001e0800047080006d2d6791011a59f45c005808007db00240c801803798c003c6b38bc009601bd98001409fee1100001081840800abd10222881923f4254037a83d7f0001c6df3f800c808013df00147880820800cf75c475c8068074134001c025fec0024c8cb14001a2aaac000220800ab5aef1bc80320800fad0251f880e808000950433c8802a4f36a400260801159006dd8818a1470240122080004f08000530ddd7100a6080021d080045500fce5002008035b70019ac826408044f9000bd4807e080002f080006130250102464e94e40060022b040040b490cc00060800cbb00b0e8801a10c0f4001c080986b000b1c800c0910f3b000054812c0eae1c000e10db30004c400cf8003004561800260800f4f004574834c,
  0x5c7c9000a208000c50d0e9c8020084f9a9000074807608003370127e08026080068500ab7c804008025cd0a526480143f28b40112080264b055c388218468e9802bc0801e17099f6081ca058edc006c1e305c004008050a1018c3c804208079a3002df0800c0804faf000c1880325de084002407966400282d73bc01320afba800260803367002b4c802a149f68005808001f70790c8802009c1e800180ca4a800720800b6500148480d208011e7155210801629c16c029008072cd005a8c83ba0805fc5021670807c0488b8000c1708e000a209a294300000c80020c9e980040020e98000c080009708003770783c1002c080a2f700d6e8802e08026cb0a4c0480900800191011a84801e080161500d170804e0800e270d494c80244c18ec00360298e0013802fe5000067aae04002c08150790033148006080118309b00080160828ad500024c80301db53c0008,
  0x80136900f12c800208039dd017038800c1ea7000088080739f000c3080260d214c006625f0a8001608087a101455c8030080020b0e60dc8002080038b0063c88010047bc800740801c2700d7c080541a03480048712d98000a0e2d4c010408001f70107fc800a1304e800080801b7f0175d88046058c74002c1548ec000c17125c000601c0c000781337b000340395b8001e58787401d40800869005d0c82e882dea4005a08000ad074700801438b89801200e98a8034e01b4dc00969d1f50005e17178c004e0801a031810c880080800dff0303e88022d1b314004809e4b2500000c8014080015b0800503024d050078033ddc001c0806109009c24801408005990e18a48030095ca490000148016080da5d00039080244bbc580006080637f007254801a0800eef01c31880408808a800141bef20008208000710297cc8006,
  0x6f8a4007809aa5c000a1c3ea8000e82321c00ba08d30eb000068807e07bcdc001e662240000c402ed80010be64b8016e05fa0c00c60827d3900006080f008013df001d408344042f3801ea5ccb440006080095500dde880500b5fa1700000880280802aeb000f18803890053800180678e800060802f29005bcc801c0800ceb003474800e0803509002fc880120804ce1000424803401aa9c001208001f70246a8805c080141b30b680815a0800c6101c38c81760804ed70008e0801c20ef68000e5f164c00a00820239000144802c080364f019f4c8070080214900396c8002059110000c040a08000a0695ac002c08002e74e7304802434e55c002e080038f080045d004d5900aa0a303830000148316ba9d98024c03189000060800d85043cbc8326080208900b1f8804e0802f41014cfc80463ec910009808001c11cbe208048080020900da90803a,
  0x217078001e080066501174c801c02ec8c000218cb30000c0c5c98001c058200005c08066b90035a8801603768c035c0800eed000ee483760800049183fa8800202194c0024080089b0c74bc800c08070870056cc80300803a6301049c8010180002f10a04c804e0945d99000018808a1b222c003c08005f3011bd480200534d4004208022bd14019880049166e000260805f090003d4803a080074b022da080244bea78000e080175d001844804c162a8c000e0801e070aaa8880420d757c009a0802113008a908086081e29f0002b4813c0801ac9017ba4801a0811489000bc8804c02f1c000d20801a2f0039e484da0800773084d988042080068500333c816208008cb907ce080de01a09400745203dc001c07b21c00a2080034732eb008002080c32500791c807e04c000001e0800551003c7c800c50120c001e0e5d300022080076d045774804a0815fd70009f88006,
  0x77ae400c280c108003c0800061080011b07360100601aa940005201c9bc01e20825063000e98808a08001510b4e24837e080669b000db88010080007f0390a880025a9d9c00168c9d48000e50c5ac002e9138000036080035f03360c802403bb5c009608006850029a0807e08000832c865c809e0800fef3dfc78803c0bcdd0026e5fd9e400e0248a3400220805c6f0182708014095938004c0800d4f59e5308030109650002699cd3400525d5580007e0ed45c00480800355088eb4803e08074890162e8801c37d340009819efd0004e0952591000014800406f60c0038080008914e1b4831e531ac00466080322900123c806c0801c09000ffc8056080034700817080060800c89020144804c02b494000c0808cdd00135c801a04aa8000400800119036c00807808001a5ab2730807a08005cf009bfc8100034cec008a028a880020,
  0x23c8f4004806b5e400960801a9300822885201108f800780ec11800060801d2306690c80060800191080037100cde100960800a810023f480ba052bc0000822a59000182b178000060805ca701382c807808062db01c1b4801608004a32a9e2880020811e930001e480960801bd10183b8802e08002950254c48018080015d00fc2480148ef3fc01660800f4d02c628803c0800ed148ae90805c0800a310281788058080059f0165a88002080240b040514808a08002dd08007bb006b31005e09d3fa100000c800e0800241186d1880d808d034900008882bc08013ed0ed0f085068a94540028025cec000e06d238003c0800083051dc0803a0800b2d0021e4803e8ee490001c081ed8d00067880327fda34000a08095b7002220800c08a3157000048801e080adcb00039c8054080044900d2fc8002080792500e56080467d8674002c3eed5c013c085ccd500003c805c08080c9003ab480160508e0000605fd84006c,
  0x5cd28000a69765c0044080062b0093c4802a387818002a08009d901031c839a0cd1a002a8080059301d0f0810e047eac003a080201b06dd4080080800dc70c39b080ac963c180156175cec006eca2f50002e08000df080020b03f17500320801ca5017e3080280820b4b0003c0801209db9c002a080064d01e258802608060bf0086d480161691d000360801115044b2c801e0472c800620801915000a1c800a08070bb0003f080122012640096296d00002a082a7c00620801a230d3b588054058b40018c028528046c69ae300012080006108000a303924d007a080751f0009c88048027988000a08014710372fc802605262800820801d5d003f54800c080008907565480060800d8d0299a0800c020ec8001a05d0ec000c0801c1900d0fc8066263dd00048080025905aee08300081a53d000160801c08002ab04e7c88036054f6c0018080337f0007d48014,
  0x80101f0082e08014081a1070009b8802808d078001a1ef17c0012080330004208000c508000e3383ffd00b82c9bd40078080052701095c80020810d270013d88160ca9d58014c080512300bcf08076167f3400780828dab00036c80146c2cec00120635d8001208058c7003c5c8046083101b000108801e080d1e3000804805a08018ad15b808802a1d3a6c001408039250463ac803c0809d5b006644801e08052c30003988142174d44002408004cf134844801e0802f6f0006308006186d8c000e0806b2300e7e880400802f2702f8f881380793c80512080033d73ef3480841cfaa40018080d6e100016c809a080015d031ff882281dcaa8001223073c00265c1b38002a0818d4500037c804e0800e5702c3a880180800cbb212e7880760802d1d000fcc80420800c5b006c18806027b0e800060816f6900065480021b78e8004c4338f00074083e2f9000188801c08003d700eaf080bc,
  0xbc46c009608122e70002d080c27e204400c4080028103d6bc802a412b300038197c0000360dee0c000c0802485005434801c0800e5912e7b480920806191000560806408006bb00271880b0032678007602919c001a0800833001e0880481f5428003408003a1506be0803c051e58001e19a5bc00ce27edd005b808001372f7160801c4d7858002004c1c801000803be1002c288014080009708000c50201810016166b2400840ee6d4001402ce1c000a1b7e30006606a9a40008080eb31002e9c80248ce544004008000c508c82c805c0ce0df300000480c481773400c004029c00aa08234170001d8801620b08c003608a91ed0000c0802c08001e70a76088058605388008a06a6a4002008005f300b2fc800a08035bd013470803e080f96d000724801208000f106833080b2080162503312c813a0847180244080009508000a703cbd10318,
  0xd35540102084e58f000060823008009254e5800802a124e7c006c0802285054c34829a0884347000020810e08001c9012dc48010080247f000dd480124cd0400020347b00002208016e500e10c80b00807c1b01570c823e08063d9000360804a0804b250051ec8034080263b04be4c802a0815001001c50805a0800edb278d54802a081f2dd0005b8806e041e0c0042080185506b558805e0800ab50031d48042080f115000258803295ae5c0058091df4002a080016f310380801e0805c75000bf48062132c800052bfe53c01ee080011906e90080a808531710000b0819c080018501d658821808002e304d968801801f4980004080048b005a90800c088aa31000078803e15736c001008b3ec00208b6b0400180800ed5009be4802e08026650064508270065df003de0834a65000054805402cba4003e08c667f00005080ac5a4698003204ab0400060802197004c48803c89615000ca,
  0x22ba00002825adf000e0073b500136080b8af000ccc82b8080024b06651c808c5083f4032e0227a001da080f9a900033c8068080d84d005ddc8094154e24003233e230001e988c940046080035909481880320821e7500008c8066233d98005a2119b4002e0805d79000f18800e70a854002807cb84001a0812efb000158803c13da70000c085915b00002880280314e800261e7d440024cbe0fc00640806d0d001bcc810414a45401440cccd400be141060011c48e9f800b20812f7900099c8086075208009c08004eb1480c0814e0800223006b4c83980837e5f00004c802408002f900a21c8022af6278000649fb240048046ee4001a4c0dc8000408003b300cf90810e94caac001e0802ec3012e2880063ce4240036080035f0084c080b669166400e421d99c0024082354500086c8070,
  0x9345002b4043b98001808029bf02a4288012080569b02896480d87c7404002e08002f50580f8800e048cbc001084990c004e09eb5000420806085003ce4801a8d492800180fef0800b81e0648009808007c300f298803a4827b4001a0800a1f0026808004081e8b300013880245b1bb000320b537c002208638a100004881521bc074000a1df1f0003e549f44009c12a4b403d008099af001164802c0d63dc002a082cd6d0001908258be1fe00148126810008c2ce588002e0800e7d00c0fc803c59e8fc00a808029a1019c74805ad724a00030080904f00474080304f46a0002416aa48004408000e908001f707e6510006023644001659c748004a21391c00d208003fd065aa08060080892d001d60802808000fb177ff0802c74e04800401e1698000e08013d92a368c804c0464dc0002,
  0x800347013a6080220800d87003294804e0800dcd00138080620800a9711dba48018081b3ad0016fc803a0800137080015b01342901ce01db44008c08013eb009794842a56dc900068747c40004e02ff5c001205a280000a08009a302b764806e2dbb30001c08035330017b88032084afc0024080008908002570b5f850004080186700b9f480ae080010f08001150f13f9008a13dc4c014c01aa1c001c0802ccb0012fc803e0801c190076a8801208012c1012d04806c0839ee30002a4808808017a5075c8480c60800257007a1081d45e396800e6080065b079b44801c0801843009864803608030910005b88080085e080012121ef40042049fd0001e08022390758ec800699923800340800029080031324d4a1004808089c30001b0802c08002e700fb08805208019fd000924822e08038cf047f288024083bf3b000090802688b644005a0b5550007e080a56d0055c4807008045770008ac81440223a40134080015110451c824a,
  0x8047a50005e480820808c47000d688032484da40058256c140036156ca8002c2090500036629a3400160800407007d8880140381b00040080080f00273080240802cad08065880060800bb70b67248078261aec00783d8dbc0014bfb724002a0801e2f03b960805a046894001eab0b5001b4082b9810000a8805408012af00372080060f2a24001808110c900471c804e080068504c0688050ca2da8004e0800cf70011d480222dc9780020266318060c0837d0b000250803a07efcc00200882489000074800a080460300a5a8802608002b3080036d01b2ed003c080015d0a96b4800a08199e50002d0804a08026c900070c80d00af7ac000c04cfd4007224b6a00042a27d6400260800611017db080e8271d4000065e3c7400300800d0300591c800202ac10010208218990000a4816c06f54c018c18b88c002a0d4aa80014,
  0x37e55400900c20b40004080006507b54c802008001f3080030501f7bd0006080022d045b0080824bdd7c005008006fb011f6c80c01bfb3c01b4055164001801a82c00200f9b24004c0371f4006208086d10006e880180807f5b00b848800c08a4ff30000e0800608035090092a48030d39dbc00c4125394001292bf98002412ba0001a0025cc0008a05291c0238080002508002812b30a50296080fa6d0003d0801c10a56800264201dc002e08030bf000750806c080026b0c8b98802a0805dd7018474800602e158002c080b6a5000160801808017a524b090807208007cd40bcc4806a08077f9001db8809c606d8000060801d4b006234804a0800de7002f60800603ae1c004631666800da75f82400d81561b400ee980c580032049904006602120800600801b65034c888058253e18029008035ef0041d883fc080023900abb08012,
  0x9c56ac0096088fc801b6034d64015c080238f0008c480aa0c9f10001608009fd0d45bc809eb77318001ea8ded40078497c2c002a110af8003c04f790019e08265eb0000f4821c120694004e0800a9f01490080120802327005564805a090e4800ea7b4514004c086224300003c8012081959d000a08804208184130007ec803c0e6d54004a08016b5002b28806a9c51240030081244500036c80120800259177c30805008006fd0bb03080589dbd2002d208004b126ea44803656ad70001008032ed001590801e04761c005002ab5c003608000e508001eb027a290054292c40009a08009591a7b648026080102b001540800418b6e8005408003df0166508036241e840014186eb4003a078e88019e6175a4005014e2c4001808001df0ab2bc804001bd4402760af4d002e208026ad009a748020081394f003c44800c,
  0x801cf300132c803c08005b34acc6480a808004b1006954800c3f827400f60801d3f038478802008142870013288198041168011a08003f501333c802a0d96900028072780007e08b2cc002a080041b004170800c0803ee1000828800e4884a400220805bfd0153a880a208446a50000e4801802fc0400383b6e94000a081e9c70000c08060076200020c0ead8802c208020650286a48032080073700280080942e1808002a08002952592fc80ae080018503136880440801f7b00bf20826e91067400140cf2cc0010080303b005dfc8014037f6400340bae7c01742c7114001a08000c506a9f0801208133cd0003c4810608002696fbee0803208026b302914480162c5a70004204308c00201b21dc0004080055100cf248006026a48000e0923840006080f121002ad0801208761b700007c805a08df2800720808bd5001a248006083ae4d0000e8809a,
  0x32dcc059c01e04401ce08013eb089788800c08009ef0023b0808a0ae84400404423ec00605d3144003208008f90052a880041350300044080089b628948800c0476b00022084e38300006c80420810111000228801e06ad34000608025430023a0806607686c002408001cf00e96480148ee6ec00840ebd5c004e14de000016582fb400140801dc5003c8c80303ff9dc002a080064900b9c8803605cb04006408054490009b48108080263f01043481500c018c005408286870006e4823a081e92f000a9880420647ac04ca080006d080079d03b5610004050dd8001a08004bd2cf164803643f8e8003c30a1c0006408006530eb51880060ea63c00784b16bc00201773bc000609bf2a50000108024080095500fdb8802204026c005c21af84001e0426d00004d013e8004a05816c00e804e7140018,
  0x80092b004544802a088d8450000a0800a08025cd004614803c0800aab00300c80320246d0000a022254005a47fce800140800a491ec580803608ace530000ac800408013430015fc80420812f2b002c288062082b897000184803419dcf400300800101018dd4801e080051b4c4f4080f0080052701dbe0802408000830269e881ee03d684042a087044100013881f4116c80001e0802c93005fec806605c468002ab2a7f40034080417700b424800e086e53f0000e0800a070d1c000629e980000ec1b184002a08ad4bf00005080040801b9107cc98805a080fc6d0036b4801ad854a0004813f3100016080094300240c80380531ec005e06dfc80038079748000a27bd0c004e0831f0d000288800e08010030eaacc8046293310000c080635f000a9880bc0844ae90003a0806a02ffc400d4080b11f000ab480120857857000040804608144ad00015c80e00804e95000c2c80dc,
  0x3b0fc00960800ce314924880ac080021d0069c08068080047f011290807c0809fc1000498803e0807f33002fa48018082ea0300007c802e08012470a47f0802605a41c0012080489b001b8085f20945b4000c020f4c00303984fc006215cb60004e08000c1052dbc800c04f09c003c080157f1aa78480280801afb0470f480140812b110005148004080042700b67c80e40812f91002e4480140800acf036f148024081dd77000134801808000b5263f3c80120801df90fcff880fa0801e4f001284800e08005b309c1b8804e297c44000a11dc4800421ab41c001a080e0d5001a3080040802a83022fc8807a08018df0a79a480480c2944010c080044900c9cc81e8690c0401da01a67800ac05a51001fa0800233a10b6c800c08782401d493ad3c00040800329004a6480060804bbf00e718806c052a10001e08004cf14898c8014398ddc002809b42f500000c800c023e740008,
  0x7d3c8004e45607400fc090b0c0112146fa003b608000e90ff59c82b2332bd0007808005d11afe6080ac08000a3d9d4d8805a08003fb00594c800c081b14b0001148048084126f00027c800808001a3034d5c800a112db80066080c1bd00377480a4bf0f740046080013d09caf8802a080ecbf002364801e08002f5522b28808048f9e800521000035ae6ec48014080094d00742c802a052df80078081e2d1000098800c08b63001ae08002cf0e409c80380815d4900010485c8080028702349c802c080036d01773480720814345000bc88078080abfb00c51880a603e31c001208003470b6358802a131e2c002c03c50c000a08026c3061158800608001a31e561c80361a1900005a88a6c40056034220004e080032910c9dc802876f0a400bc0813d3300105480167701300002062e7c000608011ef288700803c43c448000c0800c410208308070080004906c8708026,
  0x801a170025ec802407926c004a08005cb02c42880ac0800043080008b5fe65101340307e802440800a63083700804a08006fb008c4480344129bc0024080cd49000b7c812606dad0035c0723e80040591be800560805c0b02b67c804008789fd000084803204e1180010080026b0dfb788026251bdc003a08006650bbb48801e081bfd10014648032ce2d18000a08032cb0005dc80320801f39006ef080220874ce100002480680804bad00034480a202f69800700802d65000828828a080040f0058dc80dc41f214018e0800d4f0dc190812453e2a8006201c6240004080673f008bbc802608056ad001cd08118080016715ba0081342258f8000a01ab44001208000c708001393dae21002c812a280034080006d080013d036a210018d2a3b0009629e584002408006df0422dc808c08004eb0074b4805e029d78009c151050000e086b7a300002c80600802e97004f6c800a080023308002690105010014,
  0x153dbc000e28f3b800280979933000018802c08001d348e9c08060311980003609fb0c0016080fe9f00025880480805cc900040880bc13042000be25c9d401ee080317300f42881660250d4034a08003f108007cf005639004c08008e900c5d080e61fda4c00342fe944000808001f301b7248012086818004639d41c005a0800b5d003708801e080149f00446480aa03ae980084081108700217080044c0b18002c080b2c30001d0802206bd2400020800b470014f8804c08018b300249080300800a97009570831a08018fd02419c801c08009e393b034800e08000670352488096261adc013c833d6c03480bf43c013e08549af0000a8801a14f8c4008a0fa030004208019931594fc800407bc54009c0804c67022f44800e7df750006002eb10003c02ad580006033254004e080018d08003b30186b10042080221b010064805e3e24100006,
  0x3a2680016bfe0ec003c10a79c0096080010d018438800808108ad000358802808003f102b668801427e9f0002a1faf84002e080876b00762080361c37c4025411957c0246146b40002a0802be7001394802208be12900001880422b6eb4003608022850055f88056083d003000044804e01a5f0006608004a30045ac80580808021002304800c080ff9d00051c80381192340066081fa000a2080011b02848c80225da78800688031c800161b7af400080800209096af4810c0283d4022a0800e8f017f608024082ef3d0006b8801c080006108003fb025321002a033b1c00fc099fb404a4587ab4004457c61c002a0800aab00c2b080648b9908015c50a6f0000c080363700778880441f54d0001e05255c002a080009d2b4a808004ac2b88001a080ecf500094c8052080354100642080020803bc300190c804208002e3023708800a,
  0x802753002abc80d207212800821fa07c02100809ac7001fbc81560800eb75668c8804a08032d1000b24807e08000358074d881240801607000f6083781169d000500800257054d30801814c4a0001814e37000460805bb100165c807208064ab00b280802003b5c0000a01fd94002604d020000a54adf40060083464f00009c805608046df017c6080300800281097c0080060801ac9003d9c80720804639015f10800a081756d0004d4803808003290195ec80180800de703b12c813801ed5403c419ee4c0014077cd4007031ba1400360f897000329985340072c8f1e8000c8842300058080c047002fa080860b2f9403cc0819d2900095c801c54f15c00329af1e0003c080078b046dc8801e0d273c0016809f4000385c6a70001609358c300002480240d806c0006080204d004950801a01d11400900352cc008a,
  0x84b9770000b480304717a4000c3bc70c0090080531d000abc80080937eed00001c801c074ff4002a0800e59001ce081ec08008ef001c6880c2039e840006d0c478003c08012af043640800472e9b8004803cac8000c8d82500014080a0fd0071a880820a13ac003c0808105016b3c809c08016f9000aa4801a317a80001208449bf00011c806a080cc4100082880ba080139d1d6bd4843e0800241035958800e08037030010e480e408085e100d36c803001bbd4004e160178000c080006d084b20806408004fd003e58800c0b58c0030e0800dd301d4dc80960800329bfa1b881300801aab005bc88002c4e6f4000c0800f07002d1c801e227e400024081c1350000b880360623b4003041ecf4002a1bac18002e60468c002408024cd00429c807e08000ef54ea4880666aca4c002a0814167001e48812c30684000740801139031498801e082668f00062c8078,
  0x3f695c01080800139027dc48010087150f00003c80087a8a740046340e300078080416b010440802408001d3293f28809c080006d029040800e0fdef4001008000a71db9ec804e0269280042049e84002413662c00900457ec001e08012df0410408062058514000a0b6478008a080017b020b5c802a069a800002080387100b974802e080860f0001e0806815e99001c21e0c0401960800bb90268e081b00800df3063cc0801408a6399000098803408004933b4db08018080042704578080200803ec9003d40800a5c2bb4004e034050000c4e7a2800208485e8002a02706400400805b49000ad4835c0c5481700000481d2727ae8010a087db2500017c804801f30400100800e6b027b9480a4744404002408059030005fc81564472a8001c080012503531080c008001e707b1b080320800481617dbc8054364a2c01260801e71000ff88052,
  0x1078540018036dcc05563d00e0032465ba28002408006d9750b70800e080332b009ee4800a0800805953d60804a0cc23a7000004801866055c000c2be25c007e08000e90f0b688030056368001608033a106ed0c800808058bd002b7c80280c0534000208005db08f048803c08009250640a080460800427009eac8032776690001c080128f01b5e88078080359b0006a880500801a210066288060331c78002408009ef0029e0805e13a244001808031090097bc801e2abda8000e861ee4001e080375d002860800cb3b2e8000a0800a21a33f4480740f8cb40012b8eec800240800fef0c40a0802e08000df33309c80860800b032e44688030080008308f068804e08007db0bb51c80485499ec001608000a7060c0081e81ba0700178080023b08002950153c100f20804b07003a0c801808075f5000d54807e499670003608001df59956c80b8080015d4fc134810430b42c0228,
  0x287698007609a29c00540800d8d06e0c4800808002f50beec481182acb6400124aac0000cc086f7510001388014160ac0006008002cf02f780804c0808ee70004c880300b3a48007813b5b800ba08000490800071052c2d001e01f308001e12a73400960800b6532238080480800b150658b080b603fb2c004e080045500552880d609d652500000c80800800b230015bc80ee03cd20033808001d301b3d0800403e628001e08002f5029b74800208f6319000028801e0804a6b001dec802a08011a1001b38800c2ace00028e0803fad00484c822c0803e0f000b9480740800251aa657c8022080062b0623a08018080139f01e5d0801e08cbcd500002480ec039af4001874fc9c00401069bc0062080043f007c88800408292c3000060800e56fa440022159fc0001e1e9d740060050c0400f008001f308003a9038a6d007808539090000cc802c70381c0006202c70002a,
  0x8038050005ac80140806695007fc4806c032a8c001c0806e89010e24800e99d7000030082cc2f000be0800c0433e800782c17880076189c3c001408014d50ae7f48054661cfc002416b9bc001c080032901f0148018020004001a01f25800a608028510c4074801eba8af0009208044ad037eec812a475c0800180806ac9002b68811a01b4ec007809fb7c001224468000300809185009420807a05ffe401e008008c30036d482e002771400500896a630000ec800c214b34001c08000b51e018c80360801c3313659080440801393005668806417d9000224080130d20306880f601dc6c0012080035f0091d88058080025101141880440801d39027a908180080074b003ad08006082d9550005e480340800c2508f64c804808137470000fc80201d6a74000a03a9c802120beae4003a080001d080004f1198810012a58cdc001e0812d2d0001e08014,
  0x36130004608003fd0302ac803c066264009808856db0000748010080038b11d294806208007610e7d58804202c33c003001ceac0016083a11b00004880306f45a8007808040bd002868804e0d364400c00809247001944861808000c508003a10821650282abfb88005418e460003847a83000404fa2b0000e091439b00002c801e08004b16984c8800c16a9800072081579900108480106bab4c004408006170032a480a606be38001a080094901d854803c33784c001008055e7000d5c8032080100f014a288016080207702418c80060f8dc0002c08027af036a48801e076954003018275c0058cdb5640020080227f00ad5c805e173be00126a8a38c003e053ea8002a2f392c00240803847000c648018046f2400061ba100006a30632402ca0800fef0018a88146052dec038808001bb00cd5c800202efb80052,
  0x80c031002f808018036370002808003b9006300803208003c700536c8058083c8950005f481fa081f65b000638801008104bd000108801425799000d008004cf32b47080fc08244f3000d08801208005a701877483da935fc0000a080b3c500939c803c080100f00134481aa90e8200024aa21e8000e0803a63008924803c0ab74c001e09e8a8b000008801015e7a8002a02b89c002031e54400229ad730003e080121d051d24803601b0e8001002c2680020082a28f0002988030824a88003016a2180042080066500affc80760b7018003211cf14007e080033d2f0d0881e00800a9f003e38806a0850f0300009c80540800107026ae480921e17a8020808002bd0800419005269023008000c708002a1019c4902520e27e40010bd6174004208000832396a0802a45fd7400800801459070ef48022312be800680801f9d00087880060a2a6400280804e9500843c8026,
  0x14762400a4089ca0f0000c4824c135d6c053e0402a80152081ddd100008c800a08005c9212fa0802008011d7081fe0802e630534000ca67afc000206e768000c080065b0415708004080187707c728800e0805d6700342480dc743bec000c024c54001208000ef0d6458800c204de000600801e89000d20801e0dcd34001e08649db0000788014127b400048c4f6f000a89ad6200016080283f03012c8026366a7800120810133000b6c804c080163d0278048054760e0c0536080abf100032880de0803bd7032cfc80c408012230015548140c21a3c0072485ed00054039848000408007610147c0803e084ecdd0001ac804208000df04a240804078bac0001a3040e40064080e2af00468c805a28ce9000121122fc002a0824337000078801408003971d40708016076464000808014bd007ae4801695e1b8003c0800a630216f08008,
  0x802507001ff880723aa4b4005a07f0500060080b8670005708006080ef2f00650480540c1efc010208003e5606618805622499c000a100001308000a397dce900182fbc380080080128f091a7880e40809f9100efe080245806480022080850d000f0c801e080080f003df880a20800805001c5c806e08009eb12f77880b20826dbf0001748092bd94f0021603c61c029e0825d800480a5168001e3337a4000c08005fb3c90e48030080376100209480907f835400c608a14530000188014080006b1a7550800a0800db726f01c80c60800071080018d105db1000c41ee18008401dbb0000808f1e0001c15ac98001208077ef00b214802a079950005c080022d009898801e0801a05000efc80101d9d0c000208000f106bbe880c0080033515c5f880300810f69000b1880220800dfd1ab974801a0800025069a00801e084eb9b0000dc800465d60c005608085b700e51080a82174c00046,
  0x8027530029b0803608016c3004ffc804618e418006c080005308002230585c10080080014b00bec080de0803b390399a4815c073cac05e20bba68005459b2e00048172cd000047c267800060bf8ec00201483c4001624f5d0001a080010f096fdc800401da3c00cc2e9404001808014e700321c80064aa840009008001fd012420803c0828e050004c88006080088301509c80780852e4002a01e9d8001208208210001ec80060801541010f98801208083690009548032d97b600010080a27d000180803608007c91f58f4806608052c3007ed8801eb1119400247221e4003008003cb3908348006142608003c4e37e000440800d21001a08810604cf5c00da45a0e8001e0801b4f00cbbc801c080017b07f5e4813a08008cb6766d0824c08010f348e7c881f20802b7b00c09480d208015cd004d308004a0ef48004a837934004c0806d3f000504805a,
  0x800f4f00a3ac801c5802540462033b5800f8080c5410019b8803c14b03000d81157e0009c080c70d0007a8817e0800623025b5480060815f9100036080720813b1f001bcc80c60800f470496b080fc0276a8000208018c70078c480420800ad9249410806426c5c8000e9f295c0042080033b055ac8801c08007f70029708002080ae9b00bfa48028bea76c000208002950525288048165ea8003c080293f001cf080360807b010005448010080f6dd00027c80383b2d74003003ac6c0042097af00154080305b000768851c080177b001350802a080c211008a54802c131b4c0022407100007aa20ab4000417fa6c000208000130800191a0b401008a107dbc006a18739800140801aad001550800a081857b0026dc80267f5c70001c08000595fe7b8806c13638000480800251054e708002432f34007808001cf00fdcc8006080289700dff0800a03210c00e6,
  0xcdc6e40010080074b031ca480300805c3900fe7c800c55698c0002080404501253080640800053080009707192900e608011150313f48334171e6402960239c802166e258c00c0080a4cb008d7c805e077fa0001208361db000114801e080137b1af1c0804e080013908004a902385d0002080028d076d60807008008830695408050080009d08db6080a010ba20001a0801f750bce94801e14d610000a171f9c001408028510012ac8022083214d00009080143a29680004096fc0001a0ce5e40088082396b0001a48134057c7c031c182d3c048804e22c006c0800a135beae4805208192e5001fb080080e7bc000120811dad000104800a349428005a16a4cc000c0802e57033984800808fe94001608002a102e2008024ab85980066865434004a089ffb300005880a00805b0f00d5d8800e7df45c001008004ff0918b4800606dfb00020025730004e,
  0x6941400320bb1b0004c080048b0dbdf88080a2ea380072049724001c113154008608a36eb0000b0801c080139f043fc880f60807f8d0001ec82cc08025b1008e248094085c581000054830e01ded000b87fffe00042038cf4007e080003b089b20807a038a7400161b8ac000420801e8f0158c4808cd388bc0064080aee90013ec800e08013ed0074c0800608185b10003ac806c1f919c00340800223026d54809e0858f8000620a13c005408d4cc002e1558680018a505e8003204c5640004080065309f30c8038606ca4007e3f4ea000be08006cd0800727003fb50006081205b000d988806080e7c0012742b98000a02205c00380818683000b44803608000a703f3f88006080095f00202480520807883002b98803203a9940030080195100cb748018026f6c003002d6040028080dc9900198c800c08003739980948020,
  0x937d80112095c3400e00cbe84024a05dd2000f013884000443e48c802280806c8301d16882680800cf103b8f8800c1ad300003808079d900d270800408082150003d8802610000ef08c4ec800a0801c8b0811c8801e0d81bc003601f980006209564930000348046080cf370001b08008080003d080005912b1a100301adac000041c39f8006608004070e7cb4816e08004bd009e708078033ae0003c01a65800140800b3f00488080e4080052f00c0b880040804dcf00057080440800061d7def8803608008bd01885482340e272404fc080011b057474812c08032a700bfac801a0810061000b9080540829c7b0004588004080163300222080020801a2323887c80180861f5b000034800414a5f4001e7a34a8007804dfb8000c0824ac10005a080020800bdd0275cc8010080062fcdb51c80564c8bb0006008007b50043d0804808003d700e18080100800751007f20804208009492179a480b4,
  0x8023b1002bd8801e08c6fb500002c80100800a67025efc801a08101ab00561880282768e8003c2a4b30000e08654cb00004c807e08002f54a4368804e075b540036081fde3000df080f0080114504c430809c09f93800a601d97c003608003010b304080246f8568015e7b352400400800f0d00969c8018369eac007a0801367414bf8807e6de85400189c9ac402f20800119010b1880aa08008dd0b5ba4802a0239600004080396b002ad88024080051116ca10800c0806997007ed8803c19f080001e037d1c00020801229013f40802408001f3ad9a58832e09c37ab00000c80e4aff0a400121af31000a20c47f400020810283004318800623b2ac00460802b550011d080f002481000300801f91009270801409a048004608361450006fc8002080006d08001a50f048900120ba21400a205f870000c080ea6d00023880060b3c140066032c8000b4,
  0x1f5e10013208067850005dc806e02b57000845035880318080c94100161881a217c394000208006df014f90800a08003350cb2ec807211fe080078080020b17d3488018ca4a48008c0919c000600c9b00008eb1b7b4008008002f9080064d00598d00160800043080033b0e9a49000255e23c00120731900064080b30900016880bc0231b0027008021f10008b0802e08010790099cc802a16e540002a04956c0030022ac40078089385300003c801e08011fb1dd4e0802c0504b8000a0575c400140bab74013008012fd008bd4803e846d900184080234503a48881320274a400920800a61001720805e49ca7c0042080078b0122a0800836667000240801f1b04b3f88022080044f00d6a4807e086caf100010880500800d01008998808a0cadee300000480ac68ec2c002c08031c703c91c8178037efc0306080f3d1001398803208015830e7efc801e,
  0x80024b0f96f08030080026b230f1080020929955000014804608006f75e12808008081c3930017508004080019900c708801e080db6700359480148a20bc00600800ac1001b34801e080142f001c888060023948000ad5f93c000e0805e2101221880640801e4f006510801a086c217000044802878bf34002608030a906f380831e0800ce505f71c834841738c02c408086390023fc80640818e4b000d14806e080017b018b48804c45e8b0000e0800829069d7c8016080275300241880300808945005f588006080060d1b039c805623a410000a03096c004e08001510800599010621006e0812761000acc800a7be070000208c1da700008c8004080568d00a2fc8030ae88440078080037708003970092c500265d2938008a080b893008d8c801608001670173b880a80814a01000eb880140801acf0014b08040080063d0034b080321e0e6c003404fb54000e0867f6f00017880648cf9a0002c08059890028e8808a0800cbb002fbc8022,
  0x80adf900143c800408acfc000e02699000340800f290065b8803e080023900b69c8034080312109ec7c80120f7ce0002a08002ab01fe54801808006d963492c80c804800400162545e00036330fe400aa08000ad01bf2080188a605000100808819010b9080f0083092900015080d8080c3cb00258083e62d6b2c01ea202b6000c00800557003de0808c08014cb0094e8801602ae1c00020800dd308d4e880b801af5800a208065fb0017ac803c08004190102fc80fe0807969000830800a087f5fb0000548014317c44001c08008151b9d5c80060800d0103c57080200bcc50004e0800683034c348010038244000e6ef738007803ec980042477acc0054096f5c01cc0800bfb01cc5c8632080006b26a94080180809b8d000a10803c0d2b4800346a1a30001808024cb005d0080560ec2340040087245b000024801208006fb00c9f0809c08042730017b88084,
  0x509dfc006c08008ad17b61480080800bdd02534c807e0802e2d028448801008000e5033a68803e20b98403700802429005544807a8882a800ae05d5a40052066738001e080370302e914803647ed40001208044f90003e480141996c40070bbb9240036620b6800ae080468102478c8008080ab7300535c8018028e4400060800d3f0e600080a80805dfd00b0b0802e1a95ec0042080100f014910801e080f7090001a48156049698003c08019b500201080200801e2f008030804208010a50021ac80480f1f0c008e080003b0800283049801001208144e90028448078080045d99b34c800208020ef15a678804c31a3d0003c08027af070e1880b615a5d4024c037244051c5b5afc0036ac56d0002e0800b2d010b84801eb208780038085acb9000128802e0800c411229c4806808019810206a48018081b6af000bfc818c01ea34002e08081df000618802ab3367c0008,
  0x801c19001620801e080026b07fdac805a08023c9005df080d439b278001608088910018e4804e07cb000020087ffe1000040815c080062f004a38813e158fe40064022adc000c0dc80c00682a67f40010081ed67000384804a1f2a18005467fb800046080890b0006b4801e03f2b8001468e33000343cf8e8003c234330002a08ab985000024800c0ac498b00000c80ba0802b2704083081f40815fcb0001b884e003c1a8000608001d303b0cc80541225e4006a0343e0003009edc000c608016e102655c805a0800071039300804808005270a39b08042b5c4c40054085a51b00018c801208000a302f7608036080674501ade480180836fef000054804208008f50132008032082922b0000ac805a08031ff000538801e088bcab00004480d60812b110003008024080e08f0002e8802405bb3000724dee2400080815b570001dc801e092440001c0800b110287588066,
  0x9d7f5c008e5868780036080b66f00045c800e043fc00024080f7550014f8801008003a1474af88018080744101b0d8801e0807e550013a4802c01d3cc00104890fc001a080206506a340802208214e500015c807a08b67e5000028803a01d88c000e052e38020e13b1bc039e23cf6001440851ce900012880c40805aa1001530804e0800373047f9480620808fab00659081b6080031387458c80a014b9d4002a0804be30202b0800e080074b00412c80220802beb018c308006080025708003d701fd350006080122b277c988026862c240046c935a000320c3c640004da412c0002080ac45001210800a0279cc00380a19851000014808250a348000e0801c4b0037fc82ca080366d00518885e2080c65500028480040891c2700008480360804787017d008012b8734c002a0800f3101621880300863f77000078803c051630001808172e500018080440811c5d001ad88030036998001c,
  0x8220a5001190806c2a36e8052e0807e9b0015ec808208045490005e8806e14674c00060804f090002f080060800c0b0ed5e480701971e400080803fcd006c34803408072cb00ebec80260d5340002a02377c00160818a490002408024080177b002e68802a62dffc001e0924d800381534b8037e1a23c4001c30195c000c0800301026ed48012080115f4bca08808c0800029181af080040809d31006d6880f6080014b04b0b4814008022e502abd48366085f35d0001908076a1346c00681eeecc00120800355d28570807c08089ef01375880080800989004838800a0314c40096031db8001a0810ff700069480640800827003b04800e08ebd000300996100022024eac002432b20c00540cfe94002608001cf04081080581013a000088f35700022193dac0008084fb290001f4814e083fe7d000060812c01bd68011c8ea4500036,
  0x6722f0001008002779f3d508014314098001c08001510233d080fc08010510018d880300800a9342eaa8801e0f13a4000208005290047688040080015b00bc5880140800f4d005cb0802e0802cdb004e0c80120800989002b50803c0802d610010f8807208016d3000abc8132081ed0000c0813ba9000258801801e8b801020801cf901221c815c285a8c00a40919b1300004480be09064b9000048815808017e901ac1881683ab7a800ac08018070b33d080c81c7e60005208000e3392b7480f208003d1009e38806c8c45c0007008007ed0461a08036080002b0ed4bc800e080512301acf8802a082a0c000a023a3000062c0ed4002c080046300ff1c806c877f840012080022d03313080280bc3400012036c24000c03b844001e080047f68e4588270209058007473a500013008000f17800608006da1c54003002dc3c002c080059f6ff67c803a08000ad145ed8802c,
  0x5ad0680006066eac0044080153700205480100e92a4002c080010d080035b0110750070080fd7b00039c805609fec0002a08018b3009bcc80600800dbd049bd48196080164f294d8080680835a230002f0807e026b3c01844739dc0032100000b080006ba42959007e08007bb05680c8066bd2680046e0806ae7000c5c80e401a31400460859689000090804e02d474002005bf9400785492fc0088080619100284480860f6d18002808455890003188006576d44001808041350030e4800cab1d34003008007451743e48032c9c10000e4080009702cee8804e21421c0088080092f0a715480ba082aaaf0000788002080060d75d01c813c08008ad3a92cc80182fe5e4009608030ef0006c08012080610900210c800844800c00d23d09d802340f880002d642cb1400cc0802d1f0613c48082155e68007894c698000208027c500843481aa0de4900090,
  0xa9ecc00de09afb000120833a0d000084803208026ad004ef880b4080015100dd2080ae083e6bf000074802405051c002a080038b01eb6881fc08005c9011eb080f28370d400a20804f8101e098803c0801a2d004c30801008036d100ccf080384859000006080472f00076c8012085e1d50000d0800c080013308001af1803f900a003838800080def28004208000a7080026905497d0096080023b080031d011b89004c11dd20004ead3afc00f213baa000640800c6d0246a880480804b850022c880300800599040128808c08003cb0b9b908078080a52900046080b80800511038d30807213ad54005c8b89a4004801fb2c003c08002e30095b480c61c4e4000161c5a7400660804dd7007cf883740803a51034de0834c08004a92c40a88014ce42e0006003c520008e0800c9d014064804e0804f91000c18803c0802be701ca108092cd9abc001c5b608c000c01ae5c0024082b2a9000c6c804e,
  0x800c7735d05481220881f7d000140834c0800b890248b8800e080017561ff3c800a33e62800020801d3901c9e4801c08002ab0053f4807e09bf40003604f374003e08005ad05214880467ddbc4000c8a93e4003c080097704832480088b63fc001e08008411830d0807612d59c008c02d2b400a00800dc908952c804822e87c00022fdda800a2080281301a014803c0886cc0006da7cd0000a0943a40048080135d1cb33c80ec08071fb000484801807bf1c00100808f9f002514804208007eb31ad00800808049e7043d908124079038010a097dec00b80223d4038a041370001e9dce84001202b5f000322f192c001008005db2627dc800e08006ad1f48908004af46880014096316900002080480802777022f90806c0802669033278807018acf803c6081725b0002948014080067f00242c800a080006d455b50801467d6f800ee,
  0x3cb50002a08005cb062b4c801e08000b506dba08064412698001e080074504e78c80021a5aa80010143208001862a708007e35d6b4002c06a84400285a879c000c0804b07014fac8026080ef1b00178080420807c19002c0c801608001071f257080c808001d30206c0803a0e76fc004a1241c800be05b224011402706c01620f4ef001fe08044a1007adc851c63cedc0018826d1c0038610e7c00480806b87000284800a080259f004b1880740391f0001e177994002423258c005847885400560806085000590801e24de8c000ab882400014131ea8000602290400222af318001808000a31c1928804408064010025d0803a08019150227948038763a240118a4bcec00aa0800c5b0060f8801265d8a4013c3016ec004808000652b24ec8104080127d301c7c80ae0803cbf000b08824a,
  0x8000c5331b6880a00800b9bb3059880420805b4b00ea6c803208324d70002e0804c08855a3000048802c080096b0416f0811a1ace1c02bc0d1d6c03d4080a56100035c801e08001330703a0804e17137c00ae08083ed0001e8800a031fa4001217d630003293f01c00ca080023b0e3478802a0ce4540032080046308005ab008541002201a94c005014e454002208016ed0012d880c87756e80012080217d000dac800a08502db0000f0800e080038b04a1a4805802991c00620803f5f00c9408034d191780002021724001c0e3bec00320803b710004e8807608058ab014e74814a0c901801ce03381c0026080158f002b7080783831a00012087ee8900016c8036085a0e90001d080060809efb006f14800c08016f906476c803c0800d13128414803c15bd64003a08003b95dc88880ae0b51dc0044080024b143ee4839008000834d1154815604e398003a022aac001a,
  0xafaec800420800bb7100b0c80120800e7155aa90806608004a3007884802c3642ac03b80800b6505786480f810894401d8054d44006608435730001b0802a0806971002fc4801208003cb0199688050080041b004f28809405bef000a20800e7500447c815254e3180046021d2c00180803f91057a74800e08014b7009d708046080ae9d00093c80f0076a94001a09128f10000108018794de0005408042cb008a5880240d62b0002e1aafb40120081ef8900018c8008080015db9484481da0800683005ad080d80815dd90019a080d036e6400014166aa8043e080c767006254803008059ff004c6c800ab73a98003816c648003408001252557b0805a08008511b9dec804e46ef00003c56be48008c01a75000cc08123eb00144880ee0e0844000804217c00520809635009678808c08004c7042e508070080074b036990800c08005bf01a89880540b295000a4,
  0xa0408300000c80f8aef43c03120800f0b0ff598800a14e20c0018131844005a72d4d003804c1e7000060800c830023ec801c096a4401c210c068004e080026926e4f4800c08029ed00087c80141a2edc001c9866c40008080232f0007b4804808000ef02ff44800a080085d008520805408a826b0000d8804a0800ce3002a8c804c08003d701eeac80b49a7844005a08018670016b08008080bf93004ae0802808008c303da1080da1844e4005a083d380096080433300ee0c80361e7f90027608024bb0012f482ce0802b4b00f768803c44d51000380a6fa000e249185c000808026b30423bc8012080606b008548801c086df0007a080043f06278c805a4fd96800e89c8dd80044448c70002808003a911f3a0800ec9f32c0012080031d00e6208010080004708001510e88c1002cc54e48000a080300d023a9c800c0800b3f00ba24800808050450002d4806a,
  0xb3748003208d22400160800c250573d8804a098e1c007c3bd0cc000ca9ef24003c08fae8f00002480b412d0d40044080013d080039701cf6d003cabccf40006080010101256880acaa57d00062080d6030021948114596cb4001e02b49800069981bc00340811aa1001014806c08013df00c8dc803e0800161020d40802a080016701706c800a088de170000d880bc0214a0022808002dd18dd908150085016b0000508384044278001c080058162adb0807e08073e700024c80182526240054082192f0002dc801e08005fb84e760802408023bf0079c8803804299800223b3a0c002a085a42d0000f08030061230004267773c00620450e80034044c400122081def10001fc809608003c7009cd0806a09d29c002a0868c7d00019880060801e4d00876c8018080fe1d000f848074445cf40036080db43000508800612a0f4004697ed800042,
  0x80215f006558802a08015cd0065c4804e08005cf03d788800810c1380072080166d1543b4801e03d07800100218b8004e0800c77501654803e063a1000161fdb2c000c3a11e4001e1642500080962ff000ac08019fd01c66881aa080095f007ddc805009c79ff0000148012100003d080005327fa410004c42a38005a289824022e080019100e718806c0800edb00405080fe0801e95000ed4800c080b8a50001dc80c413941c037490835c006c0810c81001ea4801606cd98001a0813589000104803608055c901133880608ffc78001c7186b0001a2f46f400365e0df000460801d5303656480b67f71c8000416b270003c0803b23066ac88072080111500360c809211c9b000600800095080014b032c3100780a5be0011801bf300080788b7000820922a4000208006070048f8803a32793c00d210d25005c4089b25b0000188030,
  0x804d1b01fd1c804a080396b000508808e080675100066c800e1bfd10000408106c9002628803c041e500008080232907fe40814a0816ac30007e4817208000a308001cf0f35e90500060ce80048181e980070080125317e99880cc0804d65000cc08014021448005204bf3c0020036c34005a080007f01e800807608b09bf00003c80680448640042d16b4000700800cf116e060801a4b66dc00be081e77f001890803c0802c2f005868804a0800b9b00ed048010081295b0019d480184ce4d400209ced9400b230c57000020800fd300104c805e08005b3741e708048080234509e8e0809e081d3770001ac80fc08001df1ed7b480ac081890d000bc4808c0ec36c012c9784f403b208032c9003d8080a4080017b08001910e0f09002e08070f900ecac804a0804c01001288806c50285000e4080b7a90003388064080149917952080d408024170d6da880e408000c50186d08016080044f0323ac80c608011690083e88018,
  0x802c8700aaf081900fa050047c0f9ba800340800959003750802c0800c9503440880220800161063b7c800608003b337669880543c4e000050513fe000101ae2c0005609a3059000014808e0800fd30041e8800c0801475115020802c08001df019e68800604ac6c00060813e01000cd0801e0806b1100049c8078217d840004c516b400600806a67010b6c804a08001c1011408809c0806c67000eb080348b81f801b0048f78010208001f301e414809609265d500001880a20800035071154808c086405b000044802256d738003251a28c003c9c264400540800a6706e68484c6c60828001a044084001e9af2b8001c08c16f300006080140800745076df88040d74be80002080016f0800425009ea5007806b894000a08002e701137080800811d25000610805a0361c400302853ac00300800ec3001ba48124082ab530001a480260806fcd002c98800608003e54f67548040,
  0x83a64b0002fc802e0802eb108da08802008177010002f880841874b000c40809103000288823408009ad7e150080060acd5b300000c805a08012c1000e40802c08015bb01748880480805441035ee8803a12de8400380800e59002ad4809621b888007c08003290484b08110196f70004208116b300178480480810d9300092c804808003550de394801c042e4c00c0459b7c002c080044303d7a480360807e7d00149081600800107444750819a49e20c016c084fa4b0002c480c8080015b36136c823a089534b00004080de08027af03014c8016080040f81a698802a3224dc000e03e7980016080017b0c7434801206b298003c0809e2700126080600802cb3016020807477cd3800d208077cf0143fc808e30d8a800267e63dc00de09f798100001080469e3e2c001208014cb15db00802a38ba4c00420800a7b004a588056080951700346480720b1c265000008807c08076db0002a08102080451100cabc80e6,
  0x1fd2000040800679061ea8803c080033b419fa0800e13d95c00460805a67018c78803e0803c6500131c81ae02c160009c08114f5004b7881380337380026080138b1ba864801841a3a4006a0804e2b00c28880980466e8001201ae3c003608004cf3a84b8807e0800ce300571c822e080792b000b5080cc34409800100804681000828802c0800119025a008012080da0b000b2c8034080085d03b73c807e0800cbb0b3ef8804a0577fc004c08514db00027c823608007b504e62080360c2b1c002e4860d800fe0800955052dcc80461b5910003eb3e214003a082b17d0002a080420806ae1005dcc803cbe023c005009891400047da084001a01b578002e080008308000a704cf2d00440800071080026b0f4db5005a081b4b7000c7080dc080280d00c018802408042dd000630801252c2b40012080052f017778807205f52c002408004eb03258c80487c3d1c0138148cbc0314,
  0xafca0c00e208008210125e8802ac23d9c00140800bcf001544800c1afa4c00a00810b890044c482880725ac00d89a6e54049e08001b1017ef8812c08008dd0495c0802602b4d4000608003fb44a998804c083b0170002d0802a0805e1300048c80020c7748001826cc4800340277e0003e081bd79000764806c08015650027ec80182bdb0c000a080034703790880540801367002820807a3dd3e400402eed74000e09b3b05000010800a02250c00b008000a3080015104e245009c380a04001e080047f11b9a881f201a3a400068b4fa806c63d6b4c002a08001330449a88028080038b009a38801e0ac224001e080017b030ed0800c08002c5040a58801e08034450016ec80020807d9f0067a880282970d8001a156a94000a080007f228c6080de0822bd9000084802a0741f0004208005f300a2e480a46670cc003c7ad814002e07fe900068,
  0x8013bb0132fc81a005a7fc00fa032bb0000208bc66b000014804692298000020800355088d5c800a080194500bfe88006080d6c300069c80740807ef1014074808849e864019808005ab03e66480a408061c700289480300800025077a74816808000a301f6e48048080060d09d084800a0800029064c68803c08010872060a0801a0228c400166237c000660806efb00ca74805630cab803b2081447f00072c82f6080ee09000128801c080ed650030c0801e08001a503d02c800e08088370106b8802201fe0c001806729c00020810bd700215080400800af1195750804acf08bc005205e7580338126418000c4bc710004808001d31aba60802a023e3c00060800287022c40802808023d50397b0801808005d10a9440806ea487a40012049640002a080729b0013cc802e080004908e710804470c5b80016080041900549c80681818bc000a036e2800e40802795013d108002,
  0x80c71b001b5480a80808c8f001254800c08000e908005f301bf3d001a080040f032320808e0338940014110974002425a5cc003404cfa4004a08034550337288018a748c8002403f6a0000a0800eed021dbc807e080254f004830805a4d4f54000e0941c0005a04dc6c002208004eb035b9880383e44a8001e0873ec00121fa7680030088f35d0000c8803c2946e0000a04d88c000804848400781e7c6401b433522c019a08014990b891080d20802ccb006d1c8012080009701d848853801c7b80020befe3800308d405800340800a750084308014350368000c993ad0000a08006c50f90fc80140800f25003de480880802e330010bc801e2deb98000221eef4005a070df0002203e3f4001a32fbb8007c503c40000608000a32a590480782c6a3c0014099736b00001481da0339f80292,
  0x80bd1d001e9880ba08002a1080058f010c0d006408001852675dc80020800a75018598800c089ed710000408024080b3cb002dc8812a1494e400e0255574001c0f021c024c56df6c0002050690003c03a048004814bd98000c08092c300aab08028080061f193c20800602de4c000cc7ddcc0042054c78000c023be00080083b7110000e0809cbdc14800600bc9a8008406ec200508d307700008bcaa4000723aa504002e0806e29001b00804a08004094342b4801284fd28005208002e704cdac8030100cd4000c0266f4004e20b2f0002608137e70000f4800c08028970217dc802a084748003408001df11505080060800c6d00425480680890c2300002c80122570f000d0032730002c080560f0009e88060080006b24ef78c00c07606000e208007ed001c8c8068080028d703ed480ca115c9800ae2794ec06f0,
  0x3fae5c000a021d800044025dd800482118e800040827d2d0000608036080232f00078c80020800b9b08d2b080540801ab102bd988018080bd9d001e588016088b04b00006c8012080dc31003eb8801262d75c005a08004c1010b30803e08091bd0010dc801e080030536ced880280805b97000df880120800251027eac800208003b903ea40805245b6dc004a0804e3700b098840608000c708003d7025825000e08020e3001420800a08034630192cc802ab1e6880024080d99f006db0802604158400f0046aa40042081c69d00040080640801a2305a858804208004cd33462c802a22c7a001d6a90db4000a0725a0001462f678002a2b2b0c0028080051501b57c81c28619f0015c08f9fc7000018801a1c855c0016080006d0949f880180805e2700508880183e85d8001a0800a1302e7a480ea081dda10000d0819008004c70e0df08278080006508000c51bf1c1003684bddc001001a874000e,
  0x804859003f2c80660801db7061ee0801e0806521001004800a0719d00012c8d0cc00e0080008903706c8016b3be0000680820f5f000470802408414e5000478814e24d97400060800dcd18a2c0807e08002950190148002861340004c0803dc10009188072477d8c04880337f4034e09ef09d000008807c080125307e7e0809c08178f10011e8800208001b115bb8480160800b1574233880060802333000864800c0212dc004403101c0042247a7800060d40e40040080033b00827480561aad1000040abac8003c080139f017a3080600809247004650800c51bb68000808021c100b1f8803c0813c3900023080280800a310db7e08012835254006e08079ff014ba080220805ced0006b4802a08003df5e61588008080348100aa6880f0231ff8001c0800061080030502ac6100780800287080033700c211006208073df00082c83b2080017b0162a880cc08004bdbff0d080745c8108036671b57c00b4,
  0x3bacc0026080f56b001028800602bdec001e080286700242080180a5650001008f166f000030808423377800a4081df99000340806a080004908004fd04e715006619932001b84a44f0016e08000df05db4484961f699800bc0800c4100b450804e085257f000194807e0800449005d388072080183b000cc4802415bdd4000a080155f09acc88042112e0c000c16e0fc00620810b55000668805408007db002ab0804c366618003c081070f0003c0804a0ca5c400040365dc00064a77f80014080016100f71080a60804325000f3c80680805fd500773c806c42242c0048081af6500186480220800eed1fc3388086080041900fbe481b608006df040c9080e8178b600008184ed0003cb89868000a08087a1006cfc8458084a7070000ec805a080083f00cfe080d02f5bc00032081a2510019dc80181c30c4000a080aa3900c9a880360d4cf4001e7757d00122,
  0xc412e40036082a24b000448801e0800607009f34808e27420000080354b0001e080568d0019f4801008020c3011c94801a0800fb510b9e080dc08017f51d161880140800119013d80872606764c001e2d31d8003a0803e870006b480180801bbf029a6c8002103f300010080316d027e708048080090501aca08042080014b080016100cf8500243ce91c007408000a79d1e1c80280b37540030080034707c8cc802a081933f0019c8805c08016f9001f3080a0064c500030080194907bed08026080204d00727c8060080f75100014c805e08035510007388018080018d0220c8801208087c7002c4c80020804f3f0159d08058100000b08000979548410044080011b00cc68807e080a72300288480960802e070537b0821a080a28300180c82e20857d6700016880860aa0fc005e08029830b8b90805a04812c01d617a19000540d1cd800341225e0022e0da244001a0801b7f0017f0800605b8f40022080001f08001eb73a1010006,
  0x80364d0010b080060800fd3578a0c80ae15cdc8003603f8c400021e4c88005e0800b897e4a7c800c080da9f002bd4804808314fb000054800206ee900024080003b080006d0737a900180f6ef801c0080011b29fb38807e19f68c0434080139101e3f480c40409d4008008028d90032bc801608000290ca9e080120a07dc003608070190019b08008080085115ff40804e0805b3d0010ac8024a3877c00120aff58004208062d7000fc480820826f51000f90800e081d5030001e48012080044908d1308004065418005434cbc0002c24a7f8006a164c9400600f9fb40176080016fadcdf881260801607000efc8352080010f0800455012c1902f408019fd16f11080680800fa1003c40809408040f70025f8804a0d4dd40004080061f00507c800c1c3734000808032ed00d24c800a080021d398f4080e608002f504a89c803c1e865c000c080152b0327bc8058081424b0008f4802a3229e0000e,
  0x80004911bcb482348237ec017286a750006806b480000a03fdbc000e080092f0ffb30801c080022302f058802a0800eed08199c800c0805e3101bd5c801208000898109a8801e0ae4a4046208bc0f300004880144aa4a000180800107019010802208023d5031644801e080058f00a1708014080103d005c68805809fb28006608006a10bb0d48050cef9ec00343b59440036080009d08000a30280f9001808b091b0000a881fa0857b7b0000d480460803d43003078801a0801949000bb4800608122ab000398803c1df6f0004e0801b3b063bfc804008006f102b1f480f60809d55000b88801a690694001c080055100d314802401a0ac00c204b49000460b45ac02cc080098f0a33948282667f880084081ac0030a3e018400320496d8002a01d264000a1291e000061864a4005c029cd4001208037f30049d88028080bdeb000798801e080102100a0a4801e,
  0x3031a40006080a5a900b2e080323edb3c003460a89c004a08374000182b26d000041ce3d8004403890000a80802b27004a3080240809199005df8810c64d790002604702c00700800d69008d8483301c9cbc024e05da88002e0800679164f4c8042082bad10007088062d3021c00d6021af800300800e6b35a1388030080122301909880680250480016b2089c006c350a24025e357c48000c08012413b1870804a0801d710062a480240809a55000604802a0800053080029304dfc100060804d9500e5048036096238003009424b70000288012080af570004b480ba080074b002950815036d85004300806695000ab08044036d58003a0800aa9074c7c80240d2ffc0042057648000e0801795163f34803a43ea380006386b2c003c08001af0e65d480380a204c009c09093b70000148090087891d00004c80302cfd8c0198,
  0xb407e0012e308fcc02948ee89c03c45fb26c00a808019db0f4fd4804287264000680672100006081449d00022480160800125080028700ecb9002001aa280088117a980020080033d25b9088016080594b011d6c8032247388006402dab000b00800c07726bf08022,
]

theorem S0 : RSFrame.seg 52999899000000 52999899997396 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554140445404055150004105104015514541145400010144101014015151410145501410105544100510105004144401040010004504544551100014140044415005144104105150514155140440114511101054540545004155550145155104105154441155004044144045014505055010141005504141544504154115055144401045400055544144545111015540145005515045114505154105041150141115015115150100404504105510145154004104540141505105050454141445515045504100054515145454514155510055554505515510451554554555505005554445515515505554554514515555554545515415555555555545555145555555555555515555555554545555555555555555555555545555455555555554555545555555155155555155555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999898991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52999899000000 52999900000000 52999899997396 0x410400000110500114000114100000414410014410104104000000110004010004104000504104100004554140445404055150004105104015514541145400010144101014015151410145501410105544100510105004144401040010004504544551100014140044415005144104105150514155140440114511101054540545004155550145155104105154441155004044144045014505055010141005504141544504154115055144401045400055544144545111015540145005515045114505154105041150141115015115150100404504105510145154004104540141505105050454141445515045504100054515145454514155510055554505515510451554554555505005554445515515505554554514515555554545515415555555555545555145555555555555515555555554545555555555555555555555545555455555555554555545555555155155555155555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999899 * 1000000 ≤ n → n < 52999900 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999899000000 52999898991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999899 <= b) (hhi : b < 52999900) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999899 52999900 RSData.cov b hb hlo hhi
