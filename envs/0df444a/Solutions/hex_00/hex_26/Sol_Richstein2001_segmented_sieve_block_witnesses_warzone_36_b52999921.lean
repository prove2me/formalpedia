-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999921
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:33.371762+00:00
-- url     : https://prove2.me/submissions/e68a0b9e-965b-46c2-a8f9-fbd42691257d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999921. Every even n in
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
  0x8000ad017590802808005e700558080427f76dc004e0571e0000c16c8a8003c080004707daf0816a08654fb0000c480c036178c001c0804eb300867c803001b4a40036081577b0005e8807413d7b0008e0214ec003001c854009e3736580028080044f05aaf88006080316d0057b480242efb6c0036080052f00a5d88056080f30500166c823408458930000ec836a08002e71a562080b602132c007008ac15d000084819a5296a000c00804faf01b320803a08229c70004a4805a0800971022ae8803017af4800620c3bce9000004801608582110000788008080a4ef008d288052080032b0062ac806c0827dab0001148032609dd80034080019901ca708050080010f038ef08046d772c40050220f24007c02a0fc001a080061105c55880580801567000e58800e080a6c100029c802e08001fd233af0801423d92800520800f4700740480185c94e400ae08006551302789610,
  0x800305008cf8804c7cc170006e5c74c400180800b8d00653c802a080f8270001108004031368002a07290c0012080036d1134f080a2038e8c0014b52b2402a00813ba9000374803c3e311400161d3b80004408041f9031e688448092be3f0000188014080a5df000ec0802808001b114919080540804e79021168802a7158b4001e086cd4900019880c808022910c1f8881d20800a63002a6c803227f9200028a26750001e08049e702d6cc802c080824f003ac48036080010d3120d08046037644004808013d504545c80c608074e10024a8814a08001990800335033c250014080229f09353c801e08056e700205080281a2260004805811000320a39e4005a08008db02db6880540645d000360890131000074800a4a16f0002a01e3fc01b20801c3d01a3c882ac0801079004c00807e08695a10001248310080151700bf64802c080058f170a7c804207dc98000408004bd0054008098,
  0x8000e5054de4805e0591a800a8080d891005058801e0800e214c9584800c272724001409897401360803b7b026fd0800606840c001e08001518574d882000d89e8030a080008b0800397030805016a080dbcb000da0803008001330ebf00804e08018b305c3748006080632f0009c88040082505500022880d808089ef00040880140a2a0000f09e55a0001c0802185001b7880440627a000160aaea4005006113c000601c5c8003608017b900506c801c0802d890007bc80b40803761000654804808046790016148080090e75b000014800408042f1000abc804e08000c7079e1880324e11a400a208daa5b000020804c95fcb80030116b08001a03af4c00581369bc059c081ed63000b44800c0814c4500085c8022085721d0001b0800e4c0a24000608007c979df9881186751c8002c08be5b3000080827cb3001800e213c194000c080b37d00332480240800259006084800e,
  0x823cf50000f0809008000c1080021d042a510012080024105a174809c9d1634002c5ca784006c0804d650183bc809a080033d0124b08006080070903ec4c8018080015b01a8d480720800c919bb4d080420800b8d01a454802c08001af2a09dc80285c5a64000e023b28003a0806fd300fd5c800e080a283008fd880a80804b7700059881d8085776300004883380b1c28045c08027530bd250804e08ed18500001c805208006474b9ff0802c08014450023a8800a0808e630013a4807e030d38002c080116f007d3080a27bdf5400160803103008b20800cd36c080014031760000a089c6af00005480120707e8007ec71c4c000e51df700076080679101e47480202fdd6400060824be70004488016030b4c0018534624000e080010f0e12e08018097d7af000010803c08009a3014ff880640d80f0015c080064985e8288050080349d007468801804b6e800280806aa3017418804459039000c6,
  0x1e12b400080dbe1400ca08000a3024a5080920801c4b009074805e08049030021f0812c08021b5028308816e080a88f00c68480800802e5b02ae14801e1cf3c0011e1ed734004208000470f8e80803e080035b017f748066289288001c0803d21008100804208018df1036ec80023466d8001c080015b080025900ccc1000208036cd040f24802a080187101df9880880872fd1000048808c080033b072ac0822208028030687dc8022080368b0402d88078121ba8024e080154912a57482d6080015101640080d810000655c2150804008176e30007b0809c0807faf0031388002022ad4000a0801a2d065e80800608005db01cecc802a080011b5ed3a0801e4988c4008c083f87500026c800a40ce78000e86274400b20803d03062358801e08031ed01973480660805921000330801e0309cc01220800cf1057dd0829a08084af0006a4805aa4b208008a080003b080041903d3ad03660801df90104988078229fd800220809e870005f48012,
  0x803631003968819008009eb004458818c08001a300e6a080da5a0b14026e0800d210037508048022a400030080047f03f660801e08001990e775c80120800e5910d280802c2da88800108069880048255288002a0800269031df480320802905000ac080706890a000505aebc0007608006ad00b40c801a3645a003522f63ac000e0800359014da0801c0804b6500d36880328c4d1c0018074b9c0022080014b010890801808000a3137b2081e80df250013e08005bf020aa4835e139f98005a0800cfb0164f480540806b2300036c808c57ddec000608024b5011d28804e03ab2c000604d830004608004c7317d5480a873c0740002568a900004080222b002ad8809c08000f109057080360800e9b00309c802c082705f00019c808883a3b402540801619000ed48030083052700004c80340800a8100a6ec8030080232f03bf648038c13e4c00640385740060,
  0x81384300324c802428341c001e6d9ea8001408066cd00041080220800bcb12a8fc8032040318001e08070190002d4800a0987601000018801abad984003c0800be1071a34800a02c17800620240bc002a08a5c00070080094902d72080d80800281410fd080c208019c700482c81020800a7f00318880660353ec007608012cd2cf1f080087d342000040800305045ac8806c17ca0002a631d19c00360211f8002a0538d4026a08014450020a080f80800a39091ff0818408108eb001e48801e091a0400061399e00030080073716d58080080802275056630800a080067f01728c800208005510703588024080052f10477080221011240014080b15b000c04800608040b70023188142dd3844006208008cb0294d0800402ce0800bc080476f00113081740800bb90051f8804c7008900014080428300e788812c080089b0062f080780802335005b6080102a30c00014,
  0xd9fd0000f0074860001608290990001d4808a080e6ad0001e0805a08002e3aef09c801872ddac00080800b5717b324800a0ed2e8008c080062300b3c08010080d8f5002d60806627117c001e08003f104e4f88014080013908002bd032411001802c2c0016201b524032418d48402b2080a28b001c30801c0802e5704ec78803c0800137041be0802008003290a7f20817a08000670800607029ded00e4bcd2a400100800d1301a19c803008006c500219c80060804c4b013ed88002044624005208001e7080040f02ecb100061ca4fc0014080d28300011c80169a1cd0005a0cf15c00208256d400164c6050000608cab4001850d504003c08082cf00a6bc804e081f99f0017a080bc03efa801a80800b470023b880ae05c16c001a13bce80082080326f002754800608016eb000ac8805ca43c0005461303ac01187d1e7c000855f744002808092ab00729c8054,
  0x6fc84001412f2b4008208003ad027e70805a080180700102c8014c3d44400a806a60400f0513e2401bc0807cdb0005d481c02cd594001e08233ff0002d0803208023c90015a48030107e0c007c0284ac00626d41b002d40800e9b009e58812603bff4007208047dd000888806214684c013608066e3007e18800e03a9240046104a600032680edc001008000df02010c800e08039b301ba0080541cc3b800284ff45801c4639980000c2f7db800060802c2f00054480369b1c50000c2bd768004611ad2c001808004695abf34819208000f10215e883ce0800a1f00b30c808a029378002e0803d91004af48078080f2b900051c802408016e500329481400748cc001c08059db00222c804850d7a4000810000432f474c801e08001a301cee0802a080dbeb00047c8030080013304f8d4806c22da94011207a1f00038,
  0x118be80012080ae6700094c800a080098f06e640801e0801fb504ebc4801408001b708002cf0143fd012407ce6c002a080090744a9c0800e08001190347a480be08083a700ad2880740800c73023540809c3f5138001808026ef006d7880063c0fdc00cc080329f01f114804c080800f0031ec8002d537b8001c24c660000c08001cf113dd88044080013d80c8c0801c01b8e800200880f03000028805403fc20004e0802fcf03a93c804c08007610a05e48068b3fffc004c0804d0f001d7c801808015cd12bae4802a1809000044080378d0254a88076088875900003c80140804a45016d3c803a08002b3006c9081fe087b15d00009c870208001f79b04f080963e3a9c00020800f674ae540802410c1d8001e0821f7300008c800a178338000e0bd4b5700000480120801f970013e880c02585d8002202ebfc00320313400024026df8006420bfb000308afab0005608003711dc0fc8034,
  0x80281f000638803408000a301a55080fe0dec940052081a93f00069080e003e5f0029208003a9003d5c8020588074001c036804001e06b9e800260800e6b00125c800a08000430e0538808c0804fbb03db80801613298400060800c3105dbb88006080317f0021e48018ce78ac00562492e0002e08010695307b48026080144d25cfa8803c07ba40002e503d0c00ce05eb28004608004ff00d7dc84dc0259b4004009071400061a1c780044082069b0000d0802a0800e350034dc8040082e82b00008480320bb8f803527310c4003e0861c19000028802a08273e30002b480a204d000005806df50005c2bc35800c41000071171e70800808021b5017f008022100000b8fd30c803c1d56ec0008080fa5b0022c480120810489000770800a869e8c000207ef68001608153af0000cc801a081245b0000f880f40a1a300156080035901313485c6,
  0xce38380002afa65c0082080055160fd50875608006d900adc480de04efd8002c87c0500004048ac8001408082fd000220800c0800b93024ae880220d3bcc005408032150017648024080078b6c74f4801404cc7c00880800a3101cfbc8008db3b24002449d0e40034144f240044082ea710001b480d803c224004e21eea800100a89d800502b5898003408001250535208026082f9ff000a0480a208012fd07eb30815605492c002e052a88019208005ab00486c817c67cdd4022e0805e13000bb0801808418cd0002e0802e0801e3d0544bc80560804c3301f4a8824a58409400ea08019310d9b308036b5a2bc002c08471c700013c8016080092f003cc080a808eee4f000030801401cb58002408037a9000580801608000bf0c563480aa080023b00a000803a059514003e21593001560802635002aec81660801b5506aab88122092e73b00001480de,
  0x80624b0002cc805402b48c00426e918000422efc34000403a8fc001809db6c002c0807dcb003704802a080bc450003b8801c08008e16c4aa082ea06ddd4001899f4f4012404b894003608399230003d880740800ce325d9c08042097d240022080ad65000198802c0806d0f008ba0802808001250c2490800c0800209026c28802a38613c006e7b870800065530f4002208128d5000108854e08112e500107c800a0d342800c8ba704800e8afa23800e601b22c000a0800f4303b0b88050114d48004823c5480060080020b00732880c0082daf70002c880100800305c9cb58800c080015b493c2080122e9d04002a115698003c29b35000fc08053f3011028802608189050002e4813001a4cc000e30fc7000040db6a800380803833023c988042080008302d9048054089f1430000ac80240816ac300011c806a0800049080015103ec11000c,
  0xffe90002a047474000608d6d0000a0800557003084800808231a300092c80181c4e64002e046680003e0803037025954801c0801d09006e7c800c068e5c006208508f90000708004080206500d8a8800208011451b12f480420801a7b0019a080de081e58f000de48058080015b048e04828a080669700032083de06854c00541d435c0022080039700acc881c8062148003601f584000208002e7006568802a0802f09004384800c032cd400283394440012080078b4fac8880260526ac003605a9e000040801367025b78805411a9f00078da550000620801c7305ccec8004065ebc004408002510566d4803a01ab080026030fc400221118e8015c10df10049a080074b0049b4805e08004b101ce0080200826e3d0003408036a8035c037c0cba0c00c2081f369000e08800408010f30ebad0803c093768003648d98c0020,
  0xa827c00020807f6100034080728a3334002a080009708001150246f9000408076f1006600800608000b39e3a54804a080017b545a2080b80800e5d1b123080240939780008083b7d7000068804e080002f080026b06c3a5002a08008e9003008802a49c1fc00d208007e17538308010080040f059010871011b0f002d408004cd003258800c0481500018081089d004c808032c6b9ec00280d32cc0006082d3230000c08044080317f006e1880100800c83263358802408008a53cdef0800808087dd008140801208004d501502c800a0802e39005028802a08002ab1b09e4801208002b300ed3080261249fc0018067474002a080102b003140801e08002d70c3ff4802408c375100001480580e44ec0042080ca73000a9880860816b1f00059c809043b6ac002e200000741790081ee080c4f10001648316080026901dc8882882170c802940800fbb04d940800c1cec78001e08001370800199036b4d00024cea88005a7de2340012,
  0x80166d014370800e080079f125b6c801e08117670004e880940d869005f6084a8730000448228cd4d1c0016080276d00064880020818f5500047c806427e604001a091ac80036080e81900045480e208048cd003138804a52d2240028826c1400420483f0000205acd4005a08000ef040898806a0800af301e54c800e08408b30002d880f001f078002e11d60c002a080edf7000ca8802604a9b400660800edb016580800404c968001808041bf0024a8801a0822b9d0000ec800a080029300a800801e0dff440042080bafd0003c080de0810c1f005004801eadfa18001e080090500621c805a081c933001db88114080016108006790184510644922078001e08007b50262ac80940801b31025b84803002adec005c10c91c00540801591085ff481a208003716f5ac0806c075eb8002a10554c009e0800869001ce8804002fcb80008080de5900074880063c8474007c,
  0x808eaf0006ac800c080044317375c80300814a1700275c80060a423b900000884780800cb5015fd8843a083336700088480e801e114000215a010002808001fd0107a0800809361000304071d0008e0803b7b00d5cc80124adb70002a34a3040008080136d06d31c8052212268007808019c700127880260845a0700015480160801ca5011640800208012c103862c8028080035b01ae2c800616c1a0001808009e30ef370800e298d5c004008214e500069c800229df50002408011a5003818807c080063d01a670803008004fd04947080b008029e90c721080721310ec007e08076b5012f10853e08979c014408004c71f90d4824c2e49340008080004708003b9053175003c697954007202afe800220800359351bc4801e0803eff000b28802c36cdf0001e0802429001e44800a08001e7059e8080423218dc000e0800cf11b1a60802e9f543c00360e020800b6080042501847c802e,
  0x38e62800600feee8005e7727940032081f1410002688010080aac5000168800e0806d6102044480be0800059090810807208229970000e480923429c8002808039dd0007988090080a4cb0004c88032080819d00021480ae4f1c6800ac04674005641a4eb8003806f518001e0802e03019d8480120b87a800060295dc004063ab84007415e78c002e01a568014c0810957002140802866ec10017a03b484005a0804e5f0147a8800c08006230c3f3080020ea9940018024e84002e029ca0000e1be58400464a4738005a03831c001e0801e490d5df8802c08005a7175b5080060806439023ef48018b3773c001641fa48001e37d58c002c0f5e5400220800449bc53b080380801c190143808024080094d166a08803c082be6b000bc0801e080491f01c3dc803066a6b4002e084d8990003d88002080046900544c806c,
  0x910df1000024807233775801ac01e7d000480f3ce000821ca04c01b6057f30058a0800b9982fc84801008440bd00008480320a0be8001e080619d000f2c802808026b31037ac805440350c00684a91a4000a080008358ff80801e75e544006c2169fc001848636c00320c16a8008a08020ab05671c80100800b6f001404803c0800509005fac801a080082705a368802408026ad0013108064080029521a63880c60800c9d201204805008024d701d32c80e8080003d4d2e8480182850840036080047f0af17080020822f8700060480041a0484003619b0d8000c09f240003008014cb08b2608020080015d0bf4a0801c1191d80002097ccf5000014808a080271900265080cc089a5e900006884f6876eac003808001912051e48004023b8c004e02a828033c936e40009c085436d000138801e080a5fb0033e4800e080d7b3000a70801e080e8ed006d048006,
  0x1ba8c000c0332ac009007c5cc004238658000660800b8d0eb1dc8042080179f04f530806808013eb00a6a08028081125500045080b604915c03e4060af40184080a8b50069cc8054080993b001ac4801208001bb08001fd047dd9003008961e100004880480800025968a488020a3ef38000c0800115012dc0800a0810763002dfc808014c3bc00460b0b20000208540e500002c801208003a18e1758801208072fd000244800408256c7000444808a1703e803f0080aefd003c7881980832b03000498818c080002f076ad080260800ae70fe2e4800c0800cf1002dac800605c62000182160d0004608936b90000fc826c02c4940022082222500010880540bda20007408146c5000658800c0801af303a520804810d410002a0924b9700001c806cd53214004e080022d01bff8800a1d68d4003608062fb01612880360802fed001764805007c3cc00161d4cf000020a7e9c0010,
  0x8603050000348060081b99b0000c4801e07c0a800048b9aa00024080258100c048802c080439300ba8081840bbc3800a2080759100fd14805c10c74400128adda8000c0280c0001c08032990017288038080456102328880480921ee9000028802872d878004e08cdb400200803f7d003854800c0803d7500af9c804c080725500386480020800a85113c08802a10574c007e0800aed6638f8800ab13c3c0108080220f09642c805a082c8d9000300801407e5a80046873cfc002031ed4c0042b831980438080025f51ce08837201b6ec001e11fae8006c080371b02b1608054027b98007802fc48002808003cb06bef8801e0837e6100072c8008080a22300e5cc80760800e2f092400800c527a180008889168003a08012b514ada4801808006796105248042080033509d23080141e0178019c06e190007201c9ec000e13acb0000a,
  0x843d8900007880140800071049a2080a20867d4003a02b458003c2de3d0000e021eb400220822b1f00039080560808c89000f94800608010a300372880342e8c30006e08c9e1b00007c804e0800a9f089af8809a1fb7bc003c081da23001854805a08004d5010ff880a42a5ab0007208023ef00812c807608007614c2840801208000b517547c807e0800371004b60805a08005e7007764826a02a3a800063c1d340096080006b0800083044d61048e71caec000a0d4af00014710cf800061142d4001808003ad21c0f4804608003293fccc0807497cd180016080009501ee1c807e0809d2d007950804a12dcf400600801ab9155534803403c6cc000208001cd00e0f0810e06ef24000a08023450147c08048080549d0074d080060801bc516416c80140802273007a6c805a739fd8015c08225550010d083ac085104300019881e623c4fc018c0800265080037100d5fd008a08009fd484440800e,
  0x566ea001540800eed00526882540802fed00299080c00617f00006080057700947c80180804061004afc8006083d427000098802209b75400120802807009060805408001b7010f088036024cb4000c606c9c005a0811ed9002d0080c808008cb0025d080947b3e88004264836c003c0800d2d00ad9481220805d3d0076d8837809bbd802b0080254f07c5d8800c08350e7000060807801c53000240bf358000c08001eb7dded0800c081c9af0007388012147ef400083687f4006a17c250006c080a729003e28802070d768005a15fd040082080017f06042080fed0131401e468fd3c00b007e244003c3628e400040d2ccc00621c2028000a03ef1c003008001af04aae482780804223001004805a5e16e0017422c19800de08821b700011c803a09f8b8004e0801837116124804827e04c006c2c4c3c001e,
  0x8049450079a0805a0802c93000fac80180d311400a6590f700030aad150003e09c5d4004c0294b40048080010108002090144cd001208003cb8395c8808009c11850000088028080042507ced8805a125d8400240804fcf0081cc80960802159091d1080bc080a4ed002c4881ce3c372402ac08188a700061c81c2a1cae000a20854a610001548052080033b0062288056afadbc001608001af151260801208108d9003744800c04df9400960800269062598805446377000680818fad0002c0816e08003c708480c80540818707000acc802a4fd468003408001c1013800801e1f6d1c000c08000e906d02c80240a2d14001260a740000623eaac00080a4ffc000601b598002e08000df6dbf2480180800679047e7480360a6020000c0951897000018803c083316f000750800808016a92517808034734e3800240644100108080025109bac0809008099e50019e081a0,
  0x80b4f70049848046080064d8f6f10801e1303bc00260842180022080312d01f08c80b008009fd0314bc806a1c2b1001dc08001af018358817a082ffab00012480420802821010300809c0805e310004d8804608000590800199047a55002604c9300072080bb4b00016c80480804679002b9480580d2c84004e0800b93074e50818e08080770004f480ea08044bd001240808a381cc400045a1fec00600802e07000564802a08164a700039080660800dc71bb43c80d20800923b390a081024f2dbc00a802385c011a01bc48015c0c62a0003e08098e300272c803408004274349948006080068551f090800808119050000e0806406fa98002c3233c0008451e36800b81b5b38006e085191300002c80481519f4000c0822c550000d480487f65ec0082080017502cfd080a403447801320b7e45d000004804e0802e9300ebe88016080aa5d00455481520adba8001201b18400ea,
  0x800089044f708048080085109ff0080200806b87001b408108080014b8d0530805e03edfc014c080008b08002650a0c85001208119750001a880308720a80004080d7110006f0803606eb5c00ea1293300066080199900228c86a4080e045002e4c803076f3c400100800599010b24800e063fe0002846fad0008a08001d3020ea48036080009d8ad35080080802dc5031a00800c08004fd3b3bb880360ef8c40018081972900011c804e27f010003608014a1098b648022080102101bc00801e085bfc10002dc819a080074f25d15080de1e1f7c0022d4e17000320802a6501a09c800a0bd2e80074080019982ef1080180803bf5019100806c547f28020a0b4634011e0809eb3000618812e03c944006a080013300ef5881145f4780000e08017c90188fc80fa37fe30003e04bab4003067e23c00660c8168002808281e100016880440800617013c7080aca12db8006e,
  0x43b578000402cb800068080ca69000130802e26544c00b0081d36b000fec805808051cb02b20c80140800397635c848016c99630017a1bdd1c006e0800a9f0041e0803c0800821043b2880120800239042e8c81ba0803cd1001e30800c08006110d597880560800161c6b90c809638f860014a0800ad90aafb48054b1c32c02b0084cb7f0000cc8042080386f0090008098080d0a30066d080180941e3b000020806a0813ccd00300c80840813171001df480e49743ac013e0800a1fd003808068080b107006410809c0800e5d0044d880169cce1c0008bba1940004080045500b55c805a08068bd002280803c0800f4f12eec88050080098f003538805208009771f4fc480f802aba400fc04141401e69d3cd00082456b7c00ea08ec861000048809e080098512b75c80ee08064670005a081040801b3101cb8881021a6b54000a0823e8b000600809001cce00084080007f0800101215359001801f0f8000c,
  0x4046bc0078080118d004d54803c8aead4000a08006790632d08006080282100150c8006843cd800b4080030101041080d810ffe0003c08004070a5ac880080804bad014a8880ac0800dc926688080361dc91c001e107f280060080201b00d72880720a0c1401200311c4001e0473e8001408215ad0001d080e4100010f017bd8806c099a10010805b12000b208020b100120c82160804fff009870801808004e10059a083ea0b859c000808000fb0800611013b1d0018080018d03c3f480105323a40098252d940054083ff5f000094800608005cb037a788012745a0c002e0803cdf000b5880aa0820d110000ac801c084a9590000848006086154d0001b080501e8b700034080146b0118c8800e0f680c0030039284004e08018b9075a3080160868c8d00015c80b609ff69100000880423d99240018080052f02257c8076031f9800f0080de2900064880382518d80060,
  0x800e8765c7e8804208006a30034c4800a0802ab90705c0804a231c440040d061c4003c08074e10006e480aa0c6260002a08061b500785c83b408a89c0028025bcc00120ea330009008005e700789080180802bbd0cd3e0800e08006c5aa57ec802829e11c024c12492c018608020c5007710811c49ae28011e045eac001224d6980050081a6c90000f8800608077350008148012082235b0008d8802e02f28c00de0275100014c767a8004e08004a30d78f4804008008530195848056318ce000520804bbf00d0d4815c080094f00c9e480480c2664001212a47000360800095080064901b75d0020809bcc019e09f238005a0813ceb00088c801e08000ef0216f8806608240e900015480580808843008f648002081e6e30013d8804808058a300143881320800407176ef4847a08007eb003790801c087460b0000a8809204fb7c001841b3b4001c0f0a140020,
  0x92d59d00000c803e111d7800300802f0500053882fe06c54c02e4080a3f10001b4802a0809aff001e508018086f8000643e356800120815b0b00015c811008138470000d482520802777000a908024080568900fec8805808343d900040880500e4938002e096084001e1679a000a2080b05300030c8002025028001e074794002803561c00566408e0001e2320dc001034d6c401080800dd501ab2c807a14adc000548eea28000a6e10fc003c0801499039f9c80720805f2701789880380a8287100000881dad6e244033a08001372216d0801eb4498c0012afa490002608004c7107084800a01b03004a00801dc518c8f0801c0658c8000801ddf8000c08004630053f0801c080051101ff6880080808f4500947880240800161040b2080a01cffe000360800d3d00242480540699b400964a3a6000383e16d0012c,
  0x800f5926a0e8804008005d501d8388024278760008a080207d000fcc80b60800b3f0031608036080038b01e29c801007d514002a0800ddb03ac80801ad50fa407320aa61802285ce708001602b26c00260c5ce0001e080227503a98480347aabc4001203be68002602f1ac0028080018d080025f00f745001203a1e8003c08001f3184c20801e080c5a100294c80180803c1f04f56c806e0801c1900398880120638e4001655e438005c08017c9195a9080760800407c9696c8030080118d007b8480080800985711fac80e208009050457b08222080134302225480f00802cdb004bb4808c728ef400e808004cf00512484704402fc00220806305000d80805a0abf9c00320800ffd005008801c0b5770007a080004f0563fc804203b728006a0808ce300894c805a41829000140608a80004110400001a0c438400643fd8b40008635c5c0028,
  0x802a65000ef48002080163d0073d08046181fec00ce081576d000e38801e0da3a4009408000df08004eb03d7dd002a01e690003c0985f8001e080062f228e04c090114d44004402101400a20289700010080657d011a30801448a5f80028080a4ad000168803604f83c00080801993001684803005819c004604c770000c083074f0000a8802608005b3b55964805808fc361000054809008001c900c12c8050dde90c01c003672c00aa080010d080025f03b129000a0800e5703942c800c0802159000b348416080092f00b7d083521c7904001a08002d7012478800a0801b4f006bdc80240800af30038f4801451b5e400301475fc006a62094000904f40a0001e0ac2b3d00000c800208023530735a080340803ea1028908803c080568d020700804828977000260b83c6b0000048024080cf9d0031ac801e2aafa000640800dcd25d83880060800a49080d84801a452a680078,
  0x802363000fa481183b90f400d4081a0a7001a1481a204cc80000c7055e80078672d380038066d780034080041b0082208012b5746c00140c676400280801afb005b2c8012080243d002ca08002080103d013bdc800a34384800901b9e880008080214f0fe758801c080008b0800095030a2100503d2d40000a0498cc008008058c10069ec804c08015d7025b9c802c082cd9d000a3480b8ae8e5c009c080011b0d3fbc848e08054f700fb0880541fc5d000ac080003b08000b3102d69000291ec5c002e0800d2b30b4d8801a0801b31055084812a1e2130013203608400200805273006f2c800c08000ef079a9c801005a0fc00b01086bc004208021af03fa70803a02118c0006080049d00597080540efb980018080016f8cfd18800c3fcea0000e0800095964e44802a08004eb01513080b80800071a17000804408164e7002858834601d31c000210f73803ca,
  0x800f07087d08802405ad20000c08008153b7198808408016d9004080801e0a5ffc001424d994002208034ff02a4f880061be934004408538a300016c801c0c07740014db534400040800a3d033c24805a08019a9016b18810ab3bfdc03ae7aac2800160801609000a2c800604f3800050080183b032e608052080070915a8548006043bf00014bce9280046070944007e10a580003608180170002ac80c048f6fc008627e848003002be8800a20ce854011808836f50000548060080008b0fac4482f6080fd5500018880846adb0000400f3780001208c7bfb000084811a0856a910001c88008080078d436e38835a02fe040040080b2690028ec800e0804dcf001dc8801608023ef001194807a08002f90937e8800a0f8274002ab9f94000320802ee700059c80280814a950002348018080004308000a308fc7d000218dfa800900825b31000068804e,
  0x10000470330908360192b10001408a7c1100006880a002fd1800fe08041cb00a2a48028080098f2349cc8014d20fd40036083392f0001a88010080204d0a11488002083f57b000104803c081c40f00033480c0220ce40012080048b058598804808116ab0038d8802a0801d390008748006080094930d658804e01b214006a08005cb01b0188398083e3390005a8802802b308001808017c901cf68802c06b2c0003008068d1001d60800c0d5ce8001c08024790130b0804e66bd3c004a0275200058080016f00e970807a0804f8101b59c803a08000e503d42880022669bc00300fd28c001879f2140024080c2a7000c94801c05de7c00060cb538008a082f04700009c82b80800dff03c2648020080094f001d74800cbf5d840016080009d01dbe0800e08035990006c480ac080026b080044301505500f203c15801aa08008e900e804822204e170003c07aa6800186c32f80010,
  0x8023f30ff02c803408000e906273c802a080025f0503d08008113140000c09d208002a08324c50003dc80b808001bb14714480060800ae70676c8803205a59c003a0800649089a0080240800c250042d8822808005930076988126021474003208002e71226c8803c1e0440006008001e7009880800c080112d008bb8804c085f16b0001b080ea080512300888c800808031450042048036080080504058080220412d400b0080f08f00013c801865eaa4045608102830008008010d4a5a000624e3c2c0042039668007c08042890017a08066080092399399c8072027f9000780800161038700805608004d500743c8054080560f0008b48018080035513af2c803c028cc4001208006bb00a960801c115ba8002408000e908002390214e103a81ab3500036094b54003008007bb00d8fc800208004496553c080400801c2704e24080022998340058092e64700000c806008e4fbf00002480e40c54fc008a,
  0x2a78000ce0814be1000164814a1f663002a40aab68003e13f9540016080151105982080080800265ced4d08070080c3250036f080440829101000358803408001c1023e80801808006850484b080028510ec000a080e68f001068800c080a18d000a208012084694b0000b4800205754801ba0800c9d0272dc8014635bc4030008016190018048064080007108003b902b7ad001e0a9ba8004e0800665002c4c806e080095519bfe0809a11a75c0012080016703a518804e0801ecb0007bc8008080186709e18c80d8080ba53000664804e0461f0000c0800e7d0665d883a01a3bf80014086210002408039a1000478802a08007ed81c43c800a08029f3004920806e0801b3b018d9480120800be900e8a0805208003e524e49c8012199ae800060800b7b00b4fc80120807d3b004698801ac6b7bc002e08067810004c881fed83e1c034e174e40004e6c53940084874ca400020800b6f0092488006,
  0x8f18bc000a211128002a028e54005c08084a900029c8018b6ed44001602df00003c080013908004b101df89002a7cddfc00060803ad5028f38802462622000b004cb80003a0800fad0021cc800c0801aad022a4c8008080618b00259c80dc080220303039c80c00848dc00140821a91000b2c80a0080002f08000ada6bd8d004a8b52500088066c60000e0bd2617000004827a080034702d33081460801c190aa0d4833a08057c500e1f080623a17c400a60f5880000e087f4c002a028af000660804609003184800688b908007e080125f028ad48054029ce400048528c4001a01b388002e080307904c74c806008000c549e1d4800c08049b5004bcc809874b504001c080120d004e9c809c08091f900fbac83da0803497003c108040b83f5000060487d40050081039900172c80120803cdf003f808060080031324ac408016080696b011ea480322877b00058,
  0x8dbd00050080091d01a630800c08447800240800061080020b1877f1003caf4cf8011e0c35f4002408001d3012da4802a09dc200026081f98b00170c8016c1a5c8000c0800e3512a410808008001cd008b9080a80801c4b008c00801e080732b0013c480661b21e8003002c76800ae08003050049dc805a0800a9932d218803a080024b16ccd4803206d07001ba01f314010a5af938000c06a1b000120812bbd000bcc82ca544768045c08019930092e08016753fcc000c08002e315bc1c8024080d34b000bf4800c035a54000208006470a5448802e08000c7079a0480de0820b6f0002a0801277b26c002a08296a7000288807831e288000c0be4a00062080f99d001d14800a09bb9b1000018801a026cbc001009b1b400540804297004a34801a161d380010080016f06dd58803c01cd40003c0802db5009a38801808078830004f8807e080031d0a71848050,
  0x8043eb00f9ac804201e0b80018036bf800280800049080004f0c0a6900420842aa30000848014049e7c0040081304500053480120802159001d88800204042c00fa022350005a080374f000fe4803808001510c3c7480160800c9d08f8e0805a08024190014dc80620803215002c48816c080009d0800139048ab1000c0d76e80024080051516c2908062080c88d0037cc82da08003131509d88194080011521155081ea272d54009e080021d03d180805e08057b500d7c4802408a636300003c81ac4e80e4002a177910001801ba60000408004e1509e6880500291e8008401bcb0005814c7c000420805dd700d29c806008003fb093c24802a225288001246b0540044041b94018c08004190257bc8202d78260003808099af0022d080d00803e2f010fb08056ba1084000408106d900026480260a6810001c080083f4042f8806008005110800649003d090324b9463000c0080025108005c900b31100f0,
  0x804d1b0042b8800c0e4140001009b5e000200b6c60000a080016700ac44803ececa1000520801c4b00b6f480680801c2d0110d4805e080763f005b2080b00d6b40004c080110b0013f8805a3554dc006e08008f90036c880f0080978700030884c09f8c880012080018d01341c804a0805dc7000400804608ba1c002601a51800480f03b800b4082209f0005b081d464593801180806d93007c388008080451304776880220810f7900185480660801c550082f8807408002392d2d508064028398002a07c014004201cb30002a05724c00300800223125c4c801416bdc400cc08121210001e4806a0a2e58025408057d300e14082e00800455027600800c3a1418000208000c11bdd5480883622d4002608040250008a88018cbcf68002408083d500dff0801e039c2c001e08003ad0f5188806608585410000dc820810bb34000806f83c0018,
  0x166284000288cef8006c0704800018176d10001208f3a4005408b9a5b00009480300ccbec000a08000df021c90801e080059536861c808c08001d30121f480124a2b5800180cd3a8003c22aed0001e08000ad03e0ec809403fccc005a08037d5006bb8804e080094f074ff480c008cd36d00002481a42225c401f208e8f0014a080bfe300191483200996ec00540800d81135944801e08079af000e9880180bea38006008027d1006c3880243b4ca0003ac96c3c000c08006df002b5c800e0c2c9800420d087c002a08150610000e0806408032d1000a688020217b9800ae081477900059c809c080016f08003f104472d004608fd78003608001d300e70c800640188000680f2a10008208219a100024c81b004149c000e08120170039108094036c7801aa08082610013d4805abac000035cdba318013008016390048188008,
  0x8016450073c8804a0cd9e5b000004800a08001330984608074080010f08002a5057aa9001c0806157000e40806e080062f01348c8006048cf8019621cb7c00d208023dd0d3ba880da0810e530002148018080223900a10c800a080035900ce708030080f7910000f0809003b910007e085d32b00003c80020800335915c50801e02870c005208517a900009080c20800377011adc801e0d573000220801273004cbc8096a189800344ad3cf80004356910000c08b968008a0800bcf84243c80020802519087c40804c09a3f8002c1cdf30008208006f703b72480800805f99002a4c8114080013d01ca2c819c080076d00594c8036080030108005fb00cf010026080cc59000754801e0283b800d008006ad20221880680802ac5000598800a080246b0394ec8108682efc016e0800eb102d2e88032c4e50c00c6211cd8000c0223000006080052f09257c801c1b8a8401460800b3f042a10827a0800cb3004ddc80f0,
  0xdd65c0028283cbc006c0800eb7005fdc808a080059303894080022343bc001e500c80008e08007454a2d0480500e758c001e2ffd38004208012c1048d0c801e50dbc8004008206710000d881829862ac0252277d200034160c08001e3fc4bc000e0800a990426e08006164084002208af90011cd7a148004c05ea4000320803ae50005e480d20808eb10003c8833008000a70180e88054080043f03b750802a3b6794000a08030590135d88018080aabf00ad588024080002906ced080d40829f8d00009880280807a2d0013c8804e6852cc00260803d19001ab0802e08eee4002408025970815c480ae080059f7755308006080037703528c801e080017f17aa988014080109303a4808028086334d0000f0804e263fdc003c037b84005408008bf059a3c830e08066d10008a8809c6771e00034090c8fb000048814610e344000a08013370038288048,
  0x318f000541bda88003e25a65c0040080d75700110480b00806b1100044c8046883740027e08a439b0000c480960801a3f05fe28816221646c01f0080075501eb4c801a08a3a030000408006083eb1f0004c4808402162c00460800a8b0a7a608008080055d05a55080660854ded0003648058080044303f174801808010a300285c806e0a77b8001c0803bf5014df0803c0800b7b6f9b58806c338100000e4d1d84001002880c00300801faf086afc80780802b330188c480ea0803335002e2081560be46400260809ebf00e61880b40803d9d0154408160080036d652680808a0c0b4c003e060e30007e2b75dc005208019450028b08026070f1c016c08ed1c01b80803d4302bc7c81d208003d11eb388810808005090078d8800e0803a2700212c809a080f2db000948801e4b89ac0014080bdbb004c4c80246c3de4006a08006230dfe7880562f7e8400180800d2d1425ac8030,
  0x1fe228003808206630002188232080061107acc4810e038fb8012c7e0360002a0f450c0020080006b0ead3c802841e374001a2e0a68001c08007f7010cb0811a0800d6917daa481200802777004044801a507ec80018175a1800220800925051e1c80060809bcf000e588032081708700010c80220a4dc0001a84586c000c084ec0d0002bc803c0cd834005a080003b839e8880ca2660940062119bd00430080464500351080320300c4005227feb800fe9ca534000c5f161c00c60803afd003ff8805e08006d36875dc80d40d429400b808000c702906481940279c40024085b98100002c802e0821ae50000a8805a094acbb00000c801808043f901422c800e0c10780064b11680005004eb20000c081e07f00008880040800d3d31014081740802065084558807a12a144004e080267b00c3c88004c1224000140846ce50000988064,
  0x80022d0dab20800208006cd031d44800a08003015c2e48803c061530000eb85a84000a08037a90008a08060080041901e960806c2c5a5800061bd5fc001e0771c000301bdf20002a0802e0700261c802408013ff062bec80ea2921700092b6b00c001c0805d5b0004d4802a0802027076d4080180bcfd0001e10ccbc00381f8754008208000c7022920801e21a764000c81a53c00420801fff0007388048085d797000078805c080028711e4c0866a08084af000c2481b808dd19d00004c8090080d01f007d9c8016080010d0b5d10803227fed400220836b710000d8805049a1e8002e08014bd09c0cc8048036f540014080096b04510c802a08003f10218008024051fb80016080631d02172c802a085bb790001f8806025de38003e0401ec00282443ec003208072f5017f68801c0800557005370806c08182b7000138806002e5480042080120d06255c8066,
  0x804c1b0005a08026080040708007130051ed0066080817d0001b880300803e090049888078297a8800607955980150080042d0617d8817a080177715731c80040805419001cbc8006081027d000330806808022e100d54080b43d113800b2080111500111c80fe08c1cf300003880220803dc10006b480367d0268006019d9e80018085b93d000048803c08037f701f6208012080670301a34c800c06f15c0048080008b24663c840a08034af003580831215b69c002e080358101d10080020873855000194802464055c00220802ea502d6f0805a0273cc007e170640003e0805a7f00cf1c8016080001f077d18806e080fc790002ec805208003550cddb8800e1e77a4000605ee50004c08004cd009df8801e080313900189c80260f37d000a008023bf0093f080665dbed4003c0804f0701377c800208090b9003a2880060803b23010abc804c0803d73002f7c808602eeb8004c080063d004680805401ccf8003c,
  0x80103d00175481960800f59002a6080b40800b1b0b34d8803e021ebc00182df31c008203af3800ba080681700065480ae830958018e034b7c0378080024181ffc48012080032b005a58801057e9e800442452a000103774c0005407a20800080800b7b7ed5888012166e4c005e08000df0104b8801e07341c001e08525bb000150802601bcc4005e08072550096a880680802abb001b68802e18e78400260896f6b0000b0824006ba700070080cf9d002df081380254a0007a026e040088080006d08000a3124e55003c080092b0c80dc80120804ec10036c080360800ddb00491480500c9fd99000004801602c508006008004fd0342d88174080ab89001320801a081c8c500013c80660804c3300046080ac044118006c604f50002c08081190012f8800a0803b030055d4803008363790000cc80c008024f7013a048164080067f00544c803c08025ab0012348082080e6630041a081e0,
  0x9d19f400360660d80008089eb80012080163300685480406c0d74003e02fb28002208004bd1d654480361047d8003c0800515b6bef080300554100020042e9000640617b800602bf6080002216a240052080183b00c240808c22a06801e6080014b08002b306221d0096080061111d4908126d793a4053a0680b0006416b8b8008c080ba7d009bf080180f3aa0002208000b504083c80360800f4300ad10801203df2c00122d21a8002ace8e8400e40805e1300135c805408001b70783cc80120815e510007808072080160f034c14801202d1080008182e28002808193bd00052880da0ae92c002a0840bcb00005080a0020a30001808002bd51ed6080800800097080035b048ca1001e0361f4002808567fd0002f48030d0fb9c000c049bcc00420800185198258800c080047f3ac500804e08051250004a480360800c89003a3881d6,
  0x8001010391bc803808052c300c22c8004afb45c01281a6edc02acaba204002808019a3001c748014035824004839816400040803127000abc8042076ce0003008002e7098280805c0803b7b0005d88042080008b01fa2c80788290c4001614ee780026080277300ab2c805802ea6400062785200014081c38009c18e840002208005e7002de4801208002bd612dc8806633db840036beb42000cc08003551715b8803008009e30502088036080032b0162b48054080015d08008c300c7d500420800851003e108038cf86e000b209ae6c003e08000e308003fd04cf41032408019c704ee388126080eac70023ec800a0222a80402098aaef00000c80329dd030003a081a6a100039c801208017f5181cf880cc080062b005100804e020acc00320801b73000e00808e0861d5300006c804e12ce58000208004cd00577c80101f271400141dac7c0058080a8d7000234803c,
  0x336f400ac080860f004c2c800808024cd03d304802a08009851616b0803619d72c007e0800edb003278807c19f950008c0800989014978805805dcd8001408011592b6cc080c4080103f092808808608002812705fc80304eceec02b2082ad2b00048881440800425080051500376100c401b55800782ff148005a3b98a400320be87000b40800f0b005a2880540807b7700074080280801f9d00141080080817cdb0002e080161079c400505ea23c00280805723000c9c80c6081119700049880260559c4005e08006f70076b0804402079800fa9d18d4007e25f4880162080070900228c80de1f22b8004e083825d00006c84a4943dc4001258941000560801a35238d8480360807cf7003838802e0800115d1af5480080800293080f5480de0801c33001e108024080006508000df0bd629002808004550070088062080ec5d003eb4801e088dc8b000098801834f888000601d7740004,
  0xc55fd8004833c2f80042080396b02669c803c080c38300661c80222344c8001a0809151004b8c80940800397014cc4805a0800e871f53a8803c08008711807b0801e080155f0010ec80020830f8f000050801e01b54400ca08101ff00198081328db754005408163c7000f54847c08006413e3e2481a837e2940026087c685000020804c3f8ad8002408040a301230080120800de70179ac808c1c70fc0012080024b080028d007761001c02c98800140916f2d000040805e9d9e24005a03bc10014608dc74002408009d9358ccc802208f20800741845b000180800ec3015e20804008044db000ba0804e25245c000296fb80006608c51d300002c80c4087543d00003c803c08015c50670d484100801af300ac9480400800b6f0019a4820408000831e62ac8138cbf7840006406c500024160db8001403f1a00024080011500d3188022080031d00bd0c80429c98700062,
  0x801b590020ac8044080bacb00015480ee2ebde000ea7b36fc004208013d50356b8802c08247c10003d0804e080080f00841c800cad76ac002a091108008a0581e405c80805827001b9c80980405dc00781a789c00be24bc58001e080832d009e7c80e405d8dc000208018070c96e0804e0807357002e0c800608322970000f8802e85b9e4002608003b93239f080060f239c0048083bbd300008c800408231250003b48026bbb4600088196e90001408079cd0022288024080f4a900056080100801a11000f008032082834000a0800c0731f7b880de0ad4fc008a08014750181c883ce11452403a2080038bb981a881cc0806727000240800e55bc4c0066d667a80004050f10001a08bfd73000014800438c5ec000608008ad00c288804e16d3f4001a4184980010080006708004ff0424c9000808259ff000818805a083d5c000c0886e4002a,
  0x800151038080803602acf4004814d9bc00ae0a050800460842bab0001d4801e037ce0002c080305b000ff88144084f89700008081a201af7c00de0a1e8001d43fe5f8037a061c2400fa080006b07a850802c080017b08007b500cae90058080158f19e8e8803c0801d410125d0800c5e6c680008c65d58000c08004e1040c3081000802a6b00069080023857ec00160800083080033503180100268fd5ec00240800a3169d8ac80640816cbb00087c804a02645000a208dd30f00001c807205639802f201a45401d4ca6d0404100666ac001822c534000608007cf0fe600803c0250a8000c08027550212b08034080015d018be88006080230305094c8012080008b08000c71657f9001ab740b4001c08020ed00773480440b953c00dc023244000c0800287080030503153d0024aac6dc00aa329fa800040800e210092d08002080193300181c80760811f59000180801e,
  0x8000650800335026ad900aa46b934001c081143d000474800c0a0f7400260390580066080007f03cea4801219acf8002a06dd3c000a12225000600818c6b000b708032057d04001806bd1c00b408007450d22848118080002b080006788b96d04e208032b304c300801e6acb04005208039cd0052e080360a13dc00d432f564005a09f4e8003c08001191670608018020410000a04508400f6080277700069080300e6850000e04ad5c0028080518f00447c800c08000c1080044f031cd50038615c4c0018067c0402620803857015138808628a644016ed229800190053760026c036f9800b20817ff900009c80120483000002063004001c080015107c5248036607608006e4fecec0028080df33000dbc809c0800a990068c4800801c52c002e16b76800420272f40030dc407c000e26dd280084,
  0x460c8002005cbb8001008045ad03eef8805676b824000608002332eb800809408002cf00c2e88002080551b000cbc80723fa2700094080018d00e5f881b03e91d8001e51ac140008080137b0030dc800c0800883001b3480360804b59003b18800a0a890c002431b2c400ec043e04008a01cf90056a08015c10985fc813e080040907f00080160821d6700009c804a08002571fe5c0800408002ab95a9d8803c0800c77190d408014408728009408690df0000f080180800509012b4080542386f800020807151003df4804e0e7d78004002830800085f3b88002808556ed00007880120801867154fbc805a0e3340014a02ca540092084e643000058815c86735001245c7d6801440800fa10d230082040800b5700bc2880c60806689000da480800800eb70085848082080dcb70019c880c8080f209001b58801235e84c001e08ab180016080214107c2cc802a,
  0x9437c00220920a7b000018801a6e977c002812f00c0036083922d0000488072606204003c042c6c003e0815dd900104080a20655fc00dc080055716674c803c01c254005a09fa0e1000018812c2166c0000c080006708004fd052909017663d07c0394080136d01ae4480080801c8b144d548058b75bec003608001b1080028d0478f90014085d4a5000040803a109a4c00145798fc001c08016af2711f4809e086f50006a03237c000e77a1c0004006cb4000260816e41000c94803c0b9fb400a80801241001b2c809c08148f3001f3480f408002570681fc811008ec279000014802808af8400c0200ba4001408186830000d48048080b8eb00038c8082738420016e57e2d403562b038800b8047a78002a080264b05ea4c806207d2700028080023b080041b0084010002087a2db00008c802a08025ab0968a880100800139ab4908800c08008332a4590812c,
  0x8ee6af00003484a208019930351d8828a048ddc001208457f30001608040080141b016c2080020800095080010f0204d5000404be7c002a025f80006c47188800680803bff000538800c08a7f15000040806c849598018c080099b1dc0308006074f0c007e081028f000d48800c619e700010080055d00897080320815e1b0006d48070080023b08002ef03b395001e143430002c08023ad116a58801c0800779050b8080144f50b800de080599f00118483520800abdb00028800e8d2edc00340807ed3002454800e08005ab227d08808208003594e7f5c807e080166905db88804a7d266400240d393c00524b1458007416cbd00354b392280028b806c8007a08624b500004c803c34279c00160816efd000ba0802608000bf557744804c401e8c000c01f914005a080035f5169908012080215b0f02ac80a445170c003005990c01920801a890043c080060cae340174,
  0x3b070002008003cb00a1b082b60d5d5c00c828efac0078056ecc000c0801b7f0098bc801608258d9000120801a081d74700007c8052080047f0044e880d408002e70800529008561003c0800a3d0986a880427ded9c007e08082cf000838805810ae08002a0806d0d0099b4804a080326f032330808e0800f070031ec805a0803bb7001680805408005d5004bd880b40810805002f10801e08496c001a03070000180526d000120805c89000d9c80521a4dc800420d364400f00881cd300003c80f22d994001ec080068331ddf880f00800a57065f78820205886c004208000e5080020b11fb81403c595368001a080023901070c803c8ae06c00180b870c007c0800ceb008094801494aaf400b813919401b00800b8d002a2480421bd39800c8082daf30005c8802808005810280c8800c08001cd0800251021cc1004408249fb000ed880482e63b8001c080097132e29080020758a40048,
  0x80a31f004824800e1e7f48001625887c004a08006d9015ae880480804cf1005398803608030cb0769cc8018089e3400420b1fb800e4c6919000ac09448801ac4000002c7c4c6c00c22ba88010e211ce4000408058ab0078cc80140689e40024080597500142c8046080118d00c9a880143582a000880802f57001b30801203381c000210bc88003003a2880006396ecc00180800f25002d1c8006a88d400004d5727800b01484c8006a080076d011d3c804e089ceed0000188132bdb4840122254bc0009408005ad042528c02a080cab500660c84521a3ba000480a662f3000010801c08007cf04918880a408191b9000610809c08014e30b55b8800a08a264003c08003a900b61c81020800371012588808608006cd0804dc802a30ff58003c0802d6500c91080368f8634000a0819b79002010800c08023530235c8803e0800827134d5c8046,
  0x8000e90373f4802a0801607001270802a03e63c00300805cc9009b8c8034453e4c002608306fd0005c880040804fbb0085e08068080013908007db00b8f100acac70880054d16d9001aa080010103cbf482f01d17f400d808013d50fe104801007cd7c004e02db10003808000e50c1600800c080020b080041b010839002202bcd400f60801c4b000ca88014067570002a080323500640c80fab8d298004408001af08003f1013241008a2833c40282094138001656fd6c0060080003b08004fd08e1c5000e659de0004608173170005ac800808016f910d6b480340d1ae4002401b21c010808017bf00324c80620e308000d0080159b0a2ba083720888edf00003c8008034fb4000a080913300c588803608003050065dc811a0800ab5008a788012080253d0062f4801a1459a00028080079f0dcbf08092080eea3002dbc803008006831fd8ac8172080dc9f007338808008017e1016c88805e080006d03cf0c8234,
  0x2dac38001401ca9000780800e1d004be0800621826c00700800e35005c1c80021d4b30004808e37c70000208018080037100d0d08040080006114ac9080da080077902489c81620817e310001e8802228acac0002080006d026930805a7ae34c0018077a2c0018a4b354001808003fd05569c800a0801b2f01315883140800683667d308054080062f7df888801808059b1003f58800a1d324400666c6678006208083a700920c8052b8bff002165df4ec00128e25400008080015b0292708012afbcec000a080016708001b100a3690050080006b1bd388c0ca616c14032a067c500020132910002a053c84003a0803b0304f15880320800b890e5684800a549ab0000607a3c4000e08003b900e93880240807993001000802408023f3002f38809411637004d40bc7a8003605b71c00560d48100024306ba800541c1a20001e,
  0x554f68000c08071c3000230800a08d7d4004e080011b048d208038a902100022080ed3d0018b48006080071f0757e08036080010f02109c80420b68b00014083834d000058806a02d56400140813b8900015480820801253236748800e08000971fa5c48040080007f12fe7c805a0803145054558800c051ea0003e196bf4004e54e09800ca046f44017c0801a7d000bd480300801b9100bfcc813608093b50035708078055500033c0800f070e05c880020b9744000c06a544001608020ff004bc080fe08058c70073fc809a080a91b00513080f6080062b33af448174066d8c0020080425502741c804c38019c003ed9a828002a161114006c09ab14003096c04c001e08024d700632081060801e1700b16c824c080283100330c803c082589500009c80140a32a4000608005f30466f0806c01f1380006039934001604344000680903cff000010801c,
  0x81500b002b14804805030400080800151010d2c80340800edb422cac806860fe540028080089b003a14802c73a71404e00809bb700ffdc800c08037d500076480880264fc004805fab4002a0808ce30055f88042037f5c00a208007db0d23c08008080022d7e28f080400803037006930806c0800af1970ba880320288ac00222b8e10003c27925800600800071039558800e026b1c0022080008b1444388078080915100649880540b2c80008c08052c90077988042080aea700032c80041ded1c002494e6cc003e08c75af000028803a14ea64005408000c508000e340ef55007803cd8c0012080048b0182b88026dbe0a4000408102f5000684804e082a743000ac881580802f2700da088040080033b008928807e08a0c4b00005480e002c00c028e080169f020bd0843e077cec00160800a49081df8803c82cad000360801aad19190480120800d3f6a71c0807e0803ba50326c4806e,
  0x274e800280805d17009768802c0801633024ce0801008001bbb070c080324dddfc001e08247310000a0802829af90003c08001750800233011d7900ae6a274400ce8c1c20009423d55800f608b103100006c8060030da400d415c4ac01840800013217c44802c044704020e08072430008e8818e080566b0039ec80be082a4ed00009080242f1348002408034690486c080bc19ef08007204fcfc003c08003e502cec480340805da30053648008080102b00b3b4802e0800acf0080888068344908004e0842fe30002e4804008070f9002c64808608021af0020e0804c08002c508002f500d2d9003008039fb003768814c0800b5765b09081f8495c2000a0033c6000fc080038f0048a880360a683fd00000c807230fb28019a522c44007226e400008258bf3c0020080c18b00299c805e08000df071a00802a0809025006b1c80200805f5701a984813e08e91e300005080780eba000016,
  0x804a8f00629480608e9f44014c09a4f29000014808a080bb97007c18803c2047f00018111a400016059c640008137b34025e0a4d6804001f8528003008000ad0800167094f99003c08037010006908066091d64000801aa7c003c76253c0034024abc00a808000530b384480080a4e4c003401babc00020802e1f00450880b20800b1500747c8030080003b0b3ba4805016ed3400a208001c10097408040080047f0045c080600802923000780804a0800e6b0c28f4801c0456cc00304719540012080139d02a9f08098c28d0000fc080079d00e42881720804c1b004644803e08004e18d0cc880c60812f910004b48328a58cdc021e295df0006a177d8c00564959b0001808018130bae2080048a8988001a4504c4000403fd5c00c013d9ac005a0809c2300253880240801741005be080540802429002808801a87b734001e,
  0x800b7b001a74802410a4bc000a0800dc7005358814c08002810207108202c99e34022e0405900026080021d432c7c80345a05ac00020800b93b0b7488046c76ac4007208005db007c08801a0806317000bbc80240831f610001f4802a049e28012c3af3c000280899f83000030800673c254002c029aac000c0681bc0010080080537ae74806e13ddc800580c7bd8014c01bdf0005e35cae4000e0802ee700144880480321b8006408013af24900080320800119080038b038f2d006608003471057d08058083743f0001e080de0805219013b9c8032156400035211e6a4031801a1b40006080002b08000a7ac54e100360813bdf00053480141586ec002e08066010020d0803e04ac8400300387d4001e0812b810014c8800408091db0079b0810208021e9000da4800201cad800760807de900023480500801a5100efa48030d4e14400de080060708006230041e10046,
  0x81a47f000144804808014b700297c800e1ba070007608000c701305c80020820c0001814a1d000181b83e0001c0e599800180807ea70014888008cd0aa8004c19cf500024080015108002e70103f9007808008e1002268804e0801e4904ae7482ee42786000263cdfac004601a568000e0419140054080046900f28c80100805cd1000b34805666e01800900804735008858809c0800eb14a6aa0803032a880001002dba000120802d4301538480bc4e884c000a02c970000808c9d870000208060080130d001a608042150c5c05bc58c8540002080008b03aca0c0281cb5100030b0b6500018080107300fc00803e0c77ec001c148e0c01b608009eb0212a0804e080028d06d284801a097005d00001081e40802eb106490880547acd6000120800fd90c114c806e080122935f2a0801c080023315dea880020800de701237c800c080477d00039480b4,
  0x217344005a08002390597608048059f1001160806b8900028c800408132b500054c803e080260b10b920806402923800420bacfc002c0849c6f000184803a0835f8f0000a8803e1f29f4003617e5a0003636b9cc004e084dc03000398807830b30805e00801d9f001e48800e83d734004608012b901e6c0802c5d89f8001653be24008a0800097081b88809c7bced001a0080006d080009503de7101445ddfe8000608003f500749c801e0801ad701c120800427e658005033ca7800100800043080004f03b6e9002c0800577006c40801008017c9031aa080368197a4000e45a288000a08050ed023ea480b40e808c003c080e1b50008dc81160802e930020a8801c038ac0007e08001cd08001f30760bd000607be5800305f58d8003213e574005a02fb40014a0800ac1003cbc81f60800d21006540856c2d60f800061f288c002e0800b892bae808012,
  0x80071f31deb0801e080043f6b39dc807808036af034b6c8002080078b04508080400dfb00007a0e6ce40004093cf6700000c8050d227a40018080025707ec44802803b85c002408065b90007ec801a080040f1b2d0880400800359088398802c08006490047b0805202367c003c06e3ac000208faa1500001080420ef824002e080031d067bf08036080023b44106c802a030cf000440800c6100a538800c06725000640a831800e4080004336762080f2080445300035c803606a990080802e2c00018080314b014fd0800e0803e400043bd8ac00120804505005e38806232e4ec0024080086900509c801244085800240910a4f0000108010080622101eed080440492980024138820004c4581a8000e0800c8300136c802a081939700110880720c6e0c00180452740022080169700360080083e71f0002208005cb12fdec804a080f94f0043b88082,
  0x8033b90088808006080575f02862c8032080035b04b9b0800c03eb58001e024b74003a0f05280032080548f025ae480407118f4001a080038b08006470072b10034080393d0004c88032066874005a064970002408099f1000e98807cac15b0003e0c23d400460800aa900df08828a092bf1b00003480ea08002d7080032b00548100d6274e24002608f606b0000288438116f98005408000b303de10804608013ed033a8c809cdad0540008080591b000fbc804806a07c003a2e4dd8003c03a560000e082d845000124801005720400380800a8b00b134805408c1ac005e083bbe7000510802442acc8003c080028d00d5f0800608002a1080058100f415004423f3ec00160801337006750800805ae800052097418100000c803202d428001c0e0940008a17622c003008080ab000234843408e008900001c854a0807105000570802c290a9800600800b570f26188004,
  0x80075704a65c800c037f3c001c56283c00540476dc002608007cf003d18805e38846401161dc8a00114080069d00398880a67c13dc03503e0aa40084184484001c0802abb008484809c080aed1009e7c807e0805111010db880360545dc00f20cca8800040815c8b0000c0801a595de4005e08024cd007f5080420ce3c4002a080566b001d5881b60801fbb04392c8014796c9c00300824d070009ac802e48c0a800380283e8001c0801471010f80803c0800095090288803e04bb2c00660800137031640808808000f111ca30800625ca04002608000490800251118889408241135400500800a3ddd4374817205d81002e208002f902493c81c26b0c8802ca08000df1d502c801a7c6b40001824ff50007e08005bf057e2c803c080079d02eaa480180e776c007ecca330001204682c000a080d4f90003a8804a0800e5d01060c8052,
  0xf84540018029a6c00360800a3900ae18805a0800419080044300f5f5004208002696b61008020080017f6a52c080d034bae0000208010b100286480340803383054d7480020800287272e70804086487000140800aed074a08802a0864763000104804003f7ec0068080bc030043fc80c40805c750118ec82f606aeb0003a2982cc0036262950006c080081500e11880260800503005e4c800402b40400500991b400220800a85007200800c0530e800d2080236310737c801e087c913000078819a080fe930010cc83be08002811667b880140800977285770804608015c500ba24802a0800653a10e5080180800cc72f08e0800e03362c0004027c9c00300803c43028c448014080657d00251c80c0b133f40024080be5b0003dc8018080dff3004c34803a0b0ec800d40800da30e1b6080fc08027550006e880ee08000b3027e4c808a2e7b38005c121dc0001e08007d3824374808e0942e2f000018800e,
  0x807c810002e480167cb6d8001208000e502ae7c804e01f90800d40803571030b60802a0800de71ecacc801208006d308007370034a9003c080dd3500023080220596040054080871d0003e4801a08009890067f0801c0801499004a58802a080479901698c808a11aab00098080581500038083b406f2680096707b9c00060876ca9000020806a025d9402ca0b107800840676b00048080055d04d9a08122afd30c000608016190106708016080025900756c803209d300001c0803b45049ed880843933c000120eb7dc001403c9a4001608043b503f5e8800206535c004e08076b5007058806c080aac9004d50800a080abbb00041480500800565394a84811a080092b086768834631998c009c061d7c00269c446803b89c5ef80012080151f001d34801a081c26700071080060804ed70008bc800a144450000e080222b0028948006080238f02d5a880041c02c000f6,
  0x803e0f0016e8803640e614001601ba8000481f33b0003e080785900128c80220808f9901317081f4083396100008881c805c4c8003c0205c0000a0804f090014ac801827e664003cb2dae40084080cc590006548014080269f01d204801637ada800440800bdd00686080464a469c0054092d0cd00000c82124b88480396080042706812c805a1312280012ca52240022027f00005a081a3570015848038081905100152c803aa698d800a208007518c931c800c080e16d000774805a0805dad001f38800c0800e2f176dc0800e0808f8d006ac480107c5e9400180802683001404800c08008e1004fec80aa080072701e6b8805e0801169367f4480b00818d3d001fcc8094083d1a7000534800608001bb08008db00b269005608003a11f09dc801c08001196500648054080201d001e6c809e32ff5002dc0806ac100114882a05d10480046080349d000ccc806808063770004ac803402f0940050,
  0x101274001e080067f6e6f4080020805afd003c3480280803d7305fa0c8006d4c8e000060808c9900060c8036ca9638002a080298f002184805a08000df7fbde0c1940800b5d00ad78801c080004f20280080144c9aa8007e4b54f400220d4718001e0808c53006954800c0800199639abc804e01e408012c0804a1d0189f082d20801ecb18a264835a01b06800be0811e3d000b1c801a01f088006008001fd03d358804208006bb245194805808310c0018080489b00090c801e6c41b800300201480018081eab50000a8801e0fb2a400442793bc003c089101f00007c8006080006702b37080401cf77000600800655010dd080d40805c4b016dc8804608000951e0744804e08013ed00270080722028fc004808004e100b6dc80260803daf00a24080240800dcd5c2b6880060b8fd5300000483d2059b180226028ca40014080179b003ea4804cb9c124002a0511080068,
  0x4dd910001808016bd149000804c080928d00b748808c08000a331aa10803456fd1800080802947022268800408000f1b88390800e080277702398481080800b6f02aac4804cd8672c00380801f97111f4484c8080265300064c800a0800347005658802a107bec000808010730023fc80360fafd800e80800fd3326b38809e08035810019348088083794300018c800e0443b000840869df30002188028027318001e08012c1021954803806ab1c001e0805293000f50803408008e101f39880aa08021d702a16482080800dfd0594548030bf2c1400260b51b7b00000880360801655060224803a4c07e800122a6aec0024080007f0800125621e4d005408003f100429c80060800139080015b02806900123900840024026bbc00980800ec30c53b4827068da64031208045c7000f2881c00939ce7000018805c08024bb016c60802808001cf08001df016531004455ff1800360803ffd00fa24801e281e6000a8032a50000a,
  0x7f980005c15a28803e4100003b08000435f000100c00227800318080038b02cb108024157a48001c05d450003e08a73c002208010f30aa0108008080010f080016701970100c409aa58300001880180481f8001e06e55c007e08054e9004950802a08032d10007bc802a0482e80042080056500579c8036324be80020081489f0001488100026ef8010e0800c318d183c811c0802a6b01000c8006080135d022f88801c36b3a00018080002b10d430802a0ac1d4f00000c8056080892300497080180522400162296ccc0460083235f00066c809627a5900048081ff39000f00802a277bb40026080042d003b608058080106900117080cc080011903058880140801faf001cf0802e0820c09000e7c800e08003f508006fb0070d900a80c4928008204cb6c027608004c11811b880146aaf90005208002f9946404802008140590012a4805a069058000a0a1226f00000c800e0806c910217d8800c,
  0x81de4b000bf48014080022d00c9a4805205f868001e07446c00500c653d700000480e42d95ec007c9262d4014008043b50031ac8040061734001a1334f80022080061f02232c800613453800380800da3014e88803a02a21c0014080043f0437e4801804fd740012080857b00426880ee080122b020394817c0d396c005a02c5d0001e08040db0565e4800a080016701122081b20806f0d001c2482581be09c01de08df90000c08018b9071bc88012080d4c5000294805408051f70097bc80060fd02000020800a2104742c80125c14a8000438ac30003c0d6ff800ae0802aeb0111e481be0834b650000e080040800e4b0343f8800c0807cdb00258080541ae54800fe080511100b3848006107290006a080074b61bf0c80de0588c00008080143b0212f080581ea38000b4080163d075e588002080002508004ff17d9dd00280800265074bbc808a240e100018,
  0x270e5c00b831a8ec002408022a3119784800c080efc50019a480300880a400140808fb300dd2c801608b43c70000c080560800ffd0050a4804606a3c8007803700801ce0803c53001f2c816208d5e8009c069780007808001af12471080300802e0d01e3f0801408005ad0788188040080427d04a5f8800c080060702bcb0836208004250800511004de50078087604002a08014e30018988006486794006a23d6180042080261507d0dc805008012c1001004801808000c108001a50674ed001c0686c40038d9dbac011a0800a3903e0088064080285d0022b08020082fccb0008b0803008005274a8a308138385a8001c80675b000820832d0d00078c81400803833003cd480105606c40012080005910d0b8804e08519fd00012c80020363c8003a080ba61001734802a08002cf017640801e0efeec0008080eab900024480161f03c8008c0362f0004607f86c05ba080afa30035908016,
  0xb8eff0002008000fb2ea0f0806c0800b7b003088801e289f7c002a19a638005408007eb008f80818603408401e408005fb55baec8134077bdc01ae08091bd000ca8807808008f90034f8802a0bfa9c0020a1decc00120800fb300d6c081ba0eecd400560802e7f0015e080280801a0310d010801408015cd04d918800c08de9000600800e9b2498308052b573f4002a080d9ff003ca88048024768009294bbb400dc08006fd00911480180800a4900dcec8012d71498000c080232f001500808a08001610216b4801e080391d001b90800c0691380074d648900090163c70041a080f88d00527c82b808000e904072c803a0802033016638808605740c004c0fefac002a08003b9080044300d9810026081703500040c8036080033b015da8804c0fced0000c08001a3076f9880326b2394001c7fce9c000607e990001802d840000c06bd780032,
  0xcb622800120800709002fe480342f44a401520817ad30001b8819e080006108004cf047c9d00a60809e170021c080bc09c621f00000880460802e0105135481a007c30c0040405474003e0801085002080803608007ed0e1bd48006081289b000ed880520805d55010a1c804408243cd000064807608150f1002f10802c02435800280800517007248800c08251db000630803608037610012b4802008017b9000e74800ad647f0060608003972785d480c009bb94500000c80060812f350007088014122f50001c0801709002388802c080595d0003a0800c5bb6580006630b8c002a03f02800a820271800780e1b68006c080445904f9308024080098f01668880ae080159700145c802203fd38012c0b25f000a8080010d10e0008062136b4c000cbaae14008a08004072896308066080011b08001bb1bdd5d00a070f5e4002c03d60400400802bbd00735c8078021a74000e080015d0e41a08028,
  0x578318002e08031a9009fcc805a080ea5f002658816808036af000cd880a40e46500076021b4c00320326e0001c080046300cb88803843f08800d00800d2b002dd880260800727c34dbc80404d445c001a0937d8007808000e579d30882ca3dbbe401da0807b710002e0806a08011450023ac803c0814dbf002ff480120819c25000cf0814068cb700136080006d08002cf0224950008081451b00071c802a0800fa71962a08030081975f000280808206299400ea0841f570003d880740800c89040240801c972fd80084080017f4e4f80801812f9f00086080c9110002b4800c0797d400be080321700fa5081708897f0017e08004e183e97482e402ce84000c194e040052098d3000060800347081f9c803c087d14d00003c801408009fd00f80c808e09c8b800060800cbb0f0a2c80920802e5b001d0880120800dd30016fc806a07f7a0020a08001a3131fdc8080082315f0001c480ea,
  0x820ad300022880600962e8002c5493500384058ec8001c0821623000c30805a05715c00180801139200f04800e354b5000540806bef00bcf8801c080041b076a7080de0204e40038080051b0193cc8040046fd4026a08118e5004a10802a08062db01be64802408002c50a3ac48020163b2c0030080d4ab000d9482fe0817bcf0016988008080037100fd1880300c221800406db978000e080035f033904802a01a2e8000c646ac0006a08041930043a48006084711f00006080b0080015d04d300807c083523d0000d881c807e3d8003e0800ce34eb5848024080a4cb0096ac80721fc910001e080127900236c803a035ca0023c54581800ee0800773019b548020150344004c08022e100072c806e060b4800c408000a7051e10803c1e2a18002c08409510000408112020d8400e6080028305c630808ab8649c01180806c730004ec8030080151f005cc4804a,
  0x800251062400802012afc000160800a3900564c801e080020b0181988038080922100d0d880722f73ac00a22de540002e080003d080015b62da2d00c60800f59026d48806e01a78c01cc08044450086348002663e6000160800757003c9c8110052acc0090034ba403420b6a100136081cfc000808000e302bd548022080ea43000cf0808a0816abd00078c80bc080033701471c80467b75780050151c8801980cc668001e081985f00016480166e96a000300a1a00000c08000f117806880620de8fc0172027540003208057e50007f480280817489000354802c0fadec015a0ee38000141912180028081f90d00013881086886f80032d4702c002a0800527601fc08058735750001458c958004e0816d710002bc8090080013d1e7eac81a205527800380808b5d002f3880e205a48c001a038900008a09a480500001c8022,
  0x8be0c001e1185000048080010f923730824208005150bcf8481723766f801761c5d9401800802eb1002b4c80c408d114012c023574003848ff1c003608033fd027260800a0814d71000234802c08007611cf58c8082de01b0000c0801693008598804a08032d1005734802208010c1001200805c08009a31122b8804e0fdef4001e0a0fd89000010800a040c14001a069ae800a0080037303a4e88008057688004c13cbc001860800c6d005cdc81a4587634001e468f300516088854d00003c81da821b50000e0800ed101126c803c3661ac002408003b31decfc8024081b4f100100480281a80ec000e88c9c00018082eaa700007080180816ab90001a08024080176301316880400801ca5016e48801a1feb74002e0802d1d003a68806c082e3ed000210802619922c002a0800821012350800c0a5e3370000088040359dd8001a0801d630009348022,
  0x832da300010080ca080019907d04c8258149afc01220b3ba8033a36045c019808002f9080031d01077d00060801edd03ba4880120803001008d0c80140803419006e2c80ac0833b690003e4801a080003d105e5080c639d57c0060795b2400181d5e8c00663c827800485e6768000a082122900096c809c08005290211d48002029c9800520816d2700027c804408fee3700001480660802a83023390835e08395fb00005480680800e170014bc80ae02d6c8005a080ece9001abc80c008077410051ec803a03d740007a080fa6d0055ac8148080048b00408c817c080023908003f1012a65008a08001990b38d0802208013d5001ee4802417a00c010889c3f400420801c3d0aa550801e08029f3023c94800c272b7400320de118000c23dec0002208003f50ed29480021f84e8017e08336400020800c95081518803613481c009601dfe0000666c5a400400801f01002f34800c,
  0x808207008778800c097b60005601f9cc007e0805411000368805e09fff3f00000c8042080325d001128801e5c8074007e020d00001408005f3009a8880220887aab00009c803c08007ed0118d4804a08275230009f8801608000f1080010f37e72d004806fccc003c180000b2bcfbc80080800e7105961480c008071fb00031c801e080046907f2c88024049e40005201f3ec00080f68fc00660251c0010c0800061052f3881a6080fed70015f484c80801237000fd481c208005991af6388004030540000ea46d8c0016043758005a080ab5b0013a48044083e25d0001c480420807bb3003488800c02dbe00016727a1c000208002e312e7d08022082464300080480382b9b7400360a67b0008402af5800820803bf5034b84804a08008410060d0804609492d900000c8026a91d88000a08069c10180fc800c3048cc003608111eb000240802ca82cd80034cca8000080,
  0x2283c40022080013701b5e8802a08350450007448002187b700034080025f2d310880d245438c009c08007130148d480da030bc8002a22be24003a068af0001a2776cc00400816b49002874805a08012370164888002186dac02f27656c000aa080481300199c83820808119012e88807408002ef00da80805e04cadc004211214000180803a1f00045080d25f26a4000804f31c001e080082900442080cc08100a50014488046080671f00b7b4801209d75800660801ae300941480387eda2400cc080049309410c801e0e07380054080eb9d00206080229ac08c001208003b395d55880180800209015d088044080003d08000a303eb01000aa5dbb4001e08000d30c7ef080a212f1bc005a08003a904573880260844dc04260802fdd00ad60849208049d3017a64801061766400120800aab051ee88002533c5c000c84d27c00460800409033f30806c,
  0x80a2c50009248104080008b9f44448004081d7f100036c807e0f66a80014080014b18817080580800f2561adc080c808581f90002b08150020a50001008011a109baf0804e080004308000610bf5bd00360a76b800120801d9f009a74807808041650003fc8050415294000a08006ad002ee0809008008270a2f00801a01b29c000c088fac012a079fe00384782c88000208018d90066dc804608018eb000d3880780807d3900238881381e0a3800d808011c312ec88806e0793c40004071724005084228400760800685010fc8802604fdbc0072082fdcb00005881de08090170017dc80600a4a6b100000c801a0800c91001468801208127610007ac803c0808b93001b5c800608a46f9000040801e052bbc003608630e3000178800c0800029080026b2d8e0101860800869004f348004100008312a8e480cc04209c03c008212650001ec808430e7fc00e60802af10c410081084690d0000c0990980036,
  0xbc241c0036080326f0006f0804e11826c00da08000b30ce1a0824a1aec5c00c20a56ebb000008862408001df041c80815ca13bd8000c08fe30002808000d3033ae0802a080a8c100174c80500801253015844802e08038710408f08006aa89d40008032da4002e08c097f0000188002080057751bef4800a2c44800012032ae400180800067028ddc8002bea998004c7dd390001e08026cb000e4c80c83b33b4001608203b3000c18802a16346400f80802a6d00056c8192080109314eeb0800408046b100193880900764b80012080009503b934802a08006f7013ef08080080f9770025d083005a0a9003ac08039010027a880240850fad000090804e055d6400380807277006cbc80280800d2104692c804808013af1325f4800c0800a490803ac802a08063c10005b8801a0a89bc000c7d33ec002e0801997041850802a59ce8c00080800d2b04832c80060800277160280802e,
  0x8033470053848094080f2ef0044f48060080074b0026c480420800c3164921880c2021a4c00420801843007df0804608007d307b4bc803208000e9080020905dca100720657940046080119b02fbb08074080819b00098880660835d6100019480100a94f5300000c800e04f0c0001e0800c070022ac80420800eed003880805a3cdbdc000a03d9980006080025f00968481a06f9c94012602c3e000a608000d3080013903a32d0032081162900037085822443fc005e087930002c08003376efd38800638545c002208039eb027438805c08132a1002350801608000e908402480024a2be0006a0800851006f548018080040f22d13c808a04978800b45833200012519b7c001806bbec001e0810349000ed0800808214450001008024baa138006a34b8c4004208002333b286080aa08248d10005148022080009d0800191074e09009608006491153ec80d80a54ec00080804e350025f480220800e3b06c648807e,
  0x800a672ee3f080bc080501b003b788012080010d08002e701543d00d2298ab001ae0d104c001e18000070800049620599001e081598f000384805c12742c0006080e521000e488096111e3c00040803379032cf4812e0d328800b8067338010808a38eb00001882960895c2d00001c80720961e80010089b5b700001880240800185080035500eb51005c01ec9800240800c731e89b0800408630af000048808405a8a0003808018fd0039d0805e0a89c2100000c80621b1d3000060337dc00e20800a8500d4a08030080bc99001980801a080648d0022348010080657100d164801a33de9800d24b45ec01906bfdb400e60800f2501d03880760801b3b007c8c807408022bd032cfc803608011f506168880061ff5ac00ae019fc00048080076d01f9f08004080023304ba98801e08834400c6ad5320000c2a862801145e48e004da10000b305cb2c81020805e5700f708800e028d9c0024,
  0x8cf94008023a78400109702b40090239cac003039cf9c000e08038d50023b08058080008b326340809c081a543000138801e117f6c049408003f101b724802a080684d002fb0801002f07000424827fc004e08233270002708020080783500649080100800347bbb1b0800e08028df008d7481260801ba70db9388090043ac8016016d1d8012209da4db00001c8018080a021000164800a081f363000120808c597a78002408004a902d800812608005d1263434801804f51c00160812805000648801e41d2040014080621700531480400802047020a24802a08033ad001fe0800e06e4dc04d40800b1105cc24802a080012508001910ba809006a082d59900006c802a2d4ce00008080024b0084b080b82e8ae00006096d84900000c8032080002b284770800cd19048002208009ad00606c8086174958002213296c001e08023ef08e6088014099f69d00002080760775740072,
  0x80037100846c803e0cf6d0001008001a300b37080144112c800a08cbea800c2080007108000b56be2c5000a0800a8b00e670801a0f890c001e08001190499008028082170000208000c5080014b198b9d001e0800751032b908018080229d0025c0801cd1e8d8005c0c8530001c10001d308f2388032080ce47008dec80a8080055700475480160800a1327da28802614af14001e0801a05002210802a0b70ec00240822a2f000a848048080006708003050b37a5055808699cb000034827609bd4db000008803408002e7053e8080320536ec003408ddadf000024801408018c702bc04800a08041110354188008a5af280022081437b000dec80120800293b2620080fc08005570051d88036080045d91a91c800201b6e8000c080b747008180804c048c18000c08068690136508078058b60005a08080f50006cc80481222ec005a0809241005e98801e08000f17acff48006080c7fd0004e080380a0d17f0000108028175c20005a,
  0x80366b001d68802e08000c5019884805a08007bb28f0c8800c05b530001408023f3009ae8803a47159400aa0801a870011808030080139f007d6081bc080521b00e8b880160809d3d00018c803c08000bf0ac8848180080430700894c8032137560006408006cd00283880181be628007408000a3080017f2fe3c1003c0800f530063e880840805a17009ec082a6080128f0115c4800a08001d30292e080481b783000fc9d4e680242032744006c33a9cc000a0800d2b0028f8805605c5c4000608010af005d70816234003c005e0808095000d508068080da3f001fa0801008027c1000fc0803c08cef8001e080312d000f5480240f42fc003608019310055388002048904001808138cd001a1480102379cc00440803e230003dc800408009f50119dc802a080328d001ce080500802273021380800a0808b5d0005f4807e01e870007808007550034808726080a69300021c8234080253105fc04800e03b9500052,
  0xa4ff4001a0f26200028080594500069080121f03bc0042080110500202880e424762000240800511248a18805608005e745bd6480060800685428ba0810e080025f08002cf0074cd007209ff20001c08006a1006a98801e080424305424c8042080f911000b58803c24fb10000e446c1400c0273b9c009a0803cb50133e0810e08435d1000054800c08000e363e034805a08022210dc1b88050080029508002e700b249000c070b8000300805d0500082080220812b99001344804e08001fd194ac0804e0800b5d004fec803c080092f03a0d480d408075bb0004cc819c02b8e4017c04ab040036d65298002a4a5f4c003005372c0052080021d022dd0804a080008308000b301ba3d001c418704006c0800133c3b3c4815e080214901f09080de080118300b704801008bfd89000054808408328a50000b4802a023bf8004e08200b3000834808a080277f0030d88126343bb401880bdf5c00cc08088190069ec825e,
  0x305f940072080013910f410808a71891400260800e2760fcd08016080007f4383fc804a037e500102080023b008294815008019b100670482fa0801ecb00098881ce2eb154003a2613a8001408000250f4600808e0832ad10000e4801e0802d490889f8801a107744004c023a8401400801b31014f24806008019db008a5c802853c4240036080236b03f96080420800dd300cb3480360ac4d0002408005a7005028803628f25400c8080059305114c8004cd3074005a150a500042082214d00045c804e0800ddb0560d080b60803fad02d31480c60800595004258830408000c108001610c7d11021208012b9037bec803608089510001c0805e13cb2400080800f4d021d54800a28c26000304c440000860800a6304843480a80802669018c7c8034151f5c00200805c77000e8c801008001b700d674804808001af08001b100b2750006080024b165cc0804208017c9003864803808004eb00be3c80400b097c003c,
  0x8006798b6cf8800e1e5e3c00a808047a5004f54807e080010f0800161013851013c08012c10713e88528299fe8001a2a48c4003624f6e80022080210d00494480d8063dec00121ed47000120800e9502e2fc804a7a0018006a0828c8b0000b4807822c824000816cb94002e0800943004c988026080037357613c804c08000df03d9ec81460e4ab800e4b213b0005808053150003c080500555a0000c080526d00090882e212a8f4058208003550481c08004081a1970000a880180823080038080079f0022e8800408003cb0156908006082255f00011480060800265054678801e080095f016a9480180543fc001ea782900038440de000280b73900030088772d000030802a0800cfb0d7f64806c03f504003cbc409c002a080023b0070f880aa0800fd32c842c8016080085301ae0880203cec080036084330700016c800a08028750005b8805a08000e320b1ac8078,
  0x27138001a08021dd0343dc80360802c5905c8b880280a5678001a02218c000acf5490003c08004ff01fe78803008080ad003df8809009e74802fa080033b02229c81161366d80174082292d0000d080dc059dd8011c0800d0355a74081ba080c37f00111c80621bab0800a037f7b8003208883670000ec80040800f4d00180c80080802a5f0011bc801e082fc5d0005f0805808024af0f13e080e00800977005120800a0803cd100045c800608047cb02040080a408001070b6b28804c0740a0013808018a701059083c808050fb0066e0800c0800065034468805808b56d90000a880741be33000180262c00034082d98b000708802a080003d1c28f4800208001fd0f1d808040080d74d0063008024080073701390880960a13e1500000c806206221800161b207c001492cdd400b2d63230018e84f8b4000408020c5004104802601ade0004e0926517000014801c964494002a,
  0x80006b524e00809a08000c534ded4806c021b3400c608b206300007880980694e8025edbff44035408079a3001edc80460801471003228804e162744000e031570001c2b8978002602ca5c016c01d724007a1cbd40006008008c3468980800408001cd074c588030080049d24d398800c4af700004408008050a955880ba0804eb3000cf4823e2a18d8004408000e30800617017c010046085a7bb0000b48030ae675c00180ccb4c0038081b5ef00025c8082080072700da108188ca77e000c0080062b006fa082c803aa10002614d9d400060809b510005188052080041911709c81f2080040f01e210802a0b0c34003c0800e5705c904800c08675ad000054804408051250046b4801208076730017e08016080f2ed000474805c080d655007dec80bedd028001e208004c711647c809c080028105891c8070790fd4004e0801fa504ce7880260c9a340024080028712e14c8046,
  0x80187d06fbac8072081c8710000908036479e8c003e0829cf500009880100823b2d000bb88048aea6f8007420bc700046ad1da4005a16f8300018080120d00b2e08044080156b014398800c08005170137c0800c0800bf500e73880100800053080010f0c82090008080ce0b0029f8805457df70006a080f79100141c8006080046324efd0800e070b1c000408000e3063cfc8038080007f0b2d248060b20f24009a7e9b2802007977280508550e4800900bedb8002a08086d1003cfc80960acc6800180800b1b1cd6e880b6083ba9d000064806627055000121daefc0022080175d0027a88008080d7fb00054880060800503c7c19c8024080051100482c800408223870008dc8006081643f000270801a080076d77590c80160216f0000c081c48010e08000ef0800607017665006208002594c8b6880ac08000fb019d408006459f8400020967a25000010802a01cce400fa0804c8d0007c88074,
  0x800d8b001ea0801cd3cd580084083ccb90001e0804a2a7b4c00ae08014e727d1b0807c23c8980062025c4c00a00230dc000e052da800282448a8000e27820c000c0806c9101520c813008004cd0f1b3c859c080595d0146a4802808c972b00003c8044080047f00bb54801008ec440006032c580068471898001e0b0204008a09f5a8002e0806ccb00654c802a08000f10142f8807808081c7008688803e100001d94d2548082d1ef38008008046d300075880404c2a080036c4643400aa11919800600a0710700000881140800dab02c29080fc0385780052080067f0035c4801a20abc0011a60bd34049e08002c50069b0804c0801ec1092658801208034d3003f548006228c1800ea134454000e4e90c8008e085a94002606d750000a08002e706774c80667a2110006c080064703c37880300826347000d988072,
  0xc303fc0018080008b08003370260050062058f3000061a7a3c0042080059303ed20806acd9fec0192032bf800f2069eb4008873797c000c0edd5c001a08b05250000588010084ae3d00004880060800013080002b5d9bad00202cdfc40096029b10006c41241801d404df9004aa080146b00d61c806cd8d27c007c15597c0018090855300002480420801a6b000f48800e081076300023c801008013870031d48008066fec001c080594b01cc1480660bbc0800240800ae7792960807a0800199080028d033bbd0046086a0ff0001e080860e0b7c010208044090262d080300801f01129cb080520d97ac0008083a43900006480460804bd9008f70801804c2000072cdf40400f023c9dc016e0800d85019b608140080006d08002230a59a1009a02840404a6554a20002408044650014388010080044515ee38802a0804a5d02730c8006080169f0013c8803211ed44002a,
  0x8066cd0224008012080786d0018ec80340804a810008948012080101f20f850813e10d9c40024d67c1c0090023544001e0801de1036d5080420d5324001a1d7bf8001c02e440000c01e348001205f7cc003601cd58016808f8aaf00001880920800bf500efcc800a2d921000360800119011fac804208002f900efa0803e68987c000c080114500131c80100806da5000b1c801e080274d00111080500b99f00046322a4c00020803e0f003e80801c082ab0b000108801409e06000360a2e9c002815f5c4003e08001bb0658e88078190538003c08001393a858082a60800c110014cc81c21f765000ca08006ad00465c831a08017bf02dec8800a02bc740006059e380012080017f02eee4801408211af00025c80100800095080051b039da5000c080723b00065481ec080c8cf00063c807479f084002233bf400030262e6000180800ffd015f308006,
  0x24b08008a0b389c003651afd8007029a768011c0487c000064c70a4009a0cd980000608007e1006d1480182d777c00d4080bf0b0002bc805808004bd101e448174087d1ad0000b481e208025d9000bc08010080263f0025e0809827e6b0002208222e90001448008080716900050c802a080254f000bc8802208000c1027b04834e0802cdb001d5880cc080031d053370800601aea400383fbbb400cc0800647002704803c08ab5400360741e800400800c250648d88012080083300288c805a0802063005280809e080112d2ae86480660800bcf003278805a08001d30d58a480b21a3fa0002c2f3698004c095a30003c951d3800740804c57002fb0803636dd6c01ce080517900179880c6080daf5006094803c0805db900082480101f73ac00063d7a4800320aaa140030020bdc062e080029508004d50125e900020801459004ea4803a01a7c00020,
  0x800425237318800e0814ea50003ec803c0801f39056dd480d859e0dc00f60ad908003a0814cfb000b1c801e0805bfd0268f880960800869061254809025269c000608011f502c7f0802a070f44002c02a034002e107b3802c06f98c8002816d268003083f2c80014080076d01bcd0810023b6500020080009708000b306ef51000408000a308000a70f8ad9001a04658c001e0800b11050bb8801c081393f0002a0800e022e9401cc0801db3026dfc808a467d78019808001b7040938802c0830671000070800a080bc77000684804209c91800740bcc900054088069f00005881ceb629fc0012080356f068468802807a778000c04c680001808022b7000f3080300817945000b70817c1046f800c408002a1033990807a08014cb002fbc805ad968b8007c0d53300012b173d4005c0801a2d00fe0c810c080011537ef0c821e0663e0001c080017f0400088008,
  0x4c0188000e0800ae713a06c8016080064901c5c080265c0b9c000654eb180010100000d080013946f1b9003008000a70369188006087ffbb00006c8030084a58b000114800208001510511288058080045d2f86f88014080187f00502080600800185080024102672102f808005e70614d0839808013df002840807008042dd045ba0806e08022a3004a248048080df1f0014e4801c1800007c3da34803608005155781f080320364b400220802b4b00472880f01edf38000c39837000c2056cb4001e09cbf0002e029004000e0802c8100668880540801d5d1b6650800408056170019f8806c080081579383080a80808441004020803608156470008dc804408016eb001f04809a0a6ae8000e0cabdc00cc08f604d00004c83c6080286700320881bc03b840000cda787800882000013337f988072080af5d0049ec80060843649000078801e03fa5c00a20e74980002080107904d104806008001f319e7f48028052d640036,
  0x422208001a04daf4001222708000100800fd9069660809c065da8000e08001750d4344804811a56c005e112d40006e08001d3008324800401c104005001a95c00280810061000a5c817c1cdc9c006010000650940948064080034700453c8054054a2c009272d2a0006a7fd2440068020c8c00d0080222500171c81045c8cfc02e604f848011607f40c004252cb88013c08000f102cca0801226ec8c001e092700007405ee38001649b9840018080080f003eac80380800b65004c048054c851740082080062b0092a0801a42b2c4006408e37a300003c800811ca1400707e20ac0110075d540136b6aee8008c22235002d025dcb000d21b2d6401ce03e2900036088532b00004480a022cd34001e080078d002c588024094b000024379a880018,
  0x802fa50073a081120806ef900b54481d408004c126be6c800c080013d080017b093a2d0014080cf6500028c800601d3a8001224ae940042080044300812080040800c5f011ce8805008003d70d8118807008001e70800209035fe90030080033b66dd88803e96341c006608004e13629b0801e029bdc00dc0800e3500a7dc804e080016f01806083de0800ae50070bc8002842e6004ce080388f01a7bc80164bd2a8007208194690008f4804a080139d1020e0804e093ae130000148018c600f4001c082dd1500060c80260800aed0356b0801e047af40016d263a80006080eccf000d448014080751f00082c808208024f7070a1080a43bd998001008049030003788014225620000a0800d4f00621c801a0801af30343a8803008154b7001ac8800a08021b50041f48062058de000120800a7f001fac80a00800c2f07770c803e57df00008e3a811401d6020258012a24659400f0080380b000474832a08000670800115461311006c,
  0x80039703076480160800097080027712b749002a0810e47003c0c80262ffc78004c2c9fa00018087c13f0000308008081e7150000a0805408051f70006f88030db7aa80028080017b187c08803e08019ed1b922480b205f538003e03ae3400a60801d710079e0800c08001fd14e668803008290bf000ca880500fea8802e61ab584000c08005cb003d5c802608165b90000e8815a080a7ab001b8480b008018fd24f5b48064087b76f00018c800807520c012c24c724017e0855b230002e8807405d9d000e80560a0006c080555b0072d8817607a75c001e0fe12000461da5ac0092031c9000540800d4f010d18806a080156b007cec800208004c7204710806c081d34b0002f8801c083e20000ec9baf4000a080dfb7006990805016cb70001c080115f016a5881a6244d3c01782330dc0054117ffc02b2084df510001b0805c0816ab1001d188022080017501824c807a,
  0x8055e7008b9c800a04a3580080a4f6180046080191b0093248038069994001008144850006cc807830959400aa08044ab000488808208023ad03d11c81701a89540072080122b015ad0816608000b3017a84817a08024f50149d08014080210d00c4e8806408004d507e7e0801a3ed124007e57d2d0009099f7d0001e4fac7400360807271000358802e0400d4018c0800821192b34802a0800161080018500dfe1027c12db480018baded8003801cdd8000c0339500018046400003008001390183e080820d326c005608003a108ff5080d82c8fc0001808000a7060c10802808004490bb2c0802c08c4c8b00005881060840e4f0002ac80c208543d7000038817e0800ae7ae14c482a210e6f8001c0800757006f608078692b500014242498001208002dd00a85c825c080166f01374c809c0800151080016701c9bd017c0800071031934800412225c001a099700001e,
  0x3905e800560a816c0006080033501d92080760802a6505a9b4805a49e180003208003e59775f480a20b9ed800120838825000254802a06a72000541b7b8800820801a7b00969c82525aebb001e6cd25f400420800a853555c0808c1f1cd8005a080051700dffc801c084459f00006c80429d78c80014080358f01021080601503b00016180000bbf478c821265ba0002c4080f11b000de8800c080010d3f03a08034081280b000d08801407ba90001808053ab002ae08004080090504c998805a099574500000c805c073ae4006a08000d301b0a8800c080403f0018c08012165c24002c4132540018ccdb8c00aed5a23804d80a1fe800b00800761072278800a08006f700333c802c08032ed0019cc80a2253918001002ce980048080025700661880480802965002a78800e0a09940018080179f0876d48028080040902b53c8006085c3350000308002,
  0xc2238001e08003b303bf04805c1d4eb4002e0801b2f0d900880120861aa10000fc80ae0800d2d704628807408001af0daad082be10741c013608006f704c7e880680be888000408000e309c750801e0801cf9126dd48084088056700003c81760800277030d6081720803631005db4806c0800bcb140574807408137c30005ec807ea1ad00000a03b8d40008080d94f0008bc80120718b8001c0803d75000a80812810d210005e05190c0020080a6f100175c801c080102b00dfec81bc54d194025e0801871005d18800e5041e400b441b58c001268a6a0000c0800dff00314880160801091001b0c802601f430044e033cb400609c507c001408042cb00314c802a080f0a9004898800c08202bb0006a0800a0800f6703bdcc80260a1b40003a080076d02ab34805c7ae65400280800745004ddc8014080116900232c808803cda4001a080152b039ce8801e07e1c40022,
  0x29d1801ca080020b01feac80a82649a401841d3f64004a08d7e3f000038802a2c8294022e0827ef500021880a608062d7000c848018069b1c008c0801faf00491c807004fb8400420800a8b00ab90806e0255bc00221cd25002880801c091079a08006081c97f0000848032081bd5d000470800a057804004a0800dcd237838802e080159101a6f48050080ec51001f94803442884400ea081088b000450806e1bf48400760800557014658813e04d904005c531b9c002a091ac000ba08bd44019c083b7400ec11715402221eb09800dc0800fd341cf4080f80802b270017f080420e0b4c00160800199795ae0802c10bda8003a0ca4ac004408018c1206b4c805208004ff0050b88042716e8c00660802681004b78814cddb4c000d81ccbd00048080008b08002d703f98101120ec0c4001e081f4350002a08060061620000c,
  0x8025f901a9b4801e080026b9c15088004080018508004e1023f71001e0800259005ebc804e082d5800060cd3140038044b3400763e73f000085d2d2000a0083ef2d0001e0802c6682280040841338007497d660007e030e4400580802e2501ebdc803c080035508007b50073750068080629b000db4803c0800ce500e5948106032628003223ed8c068208003f5007080812008002570060c080901c5960000c278bf800140800049046ca08024080016f08002b300a989000a12726c001e08002590c95b88080080834d0003b8801e080050b1922cc80240819c25000874803c080238f002a8c800674c5c000044bc25800080756c800be0e68ec00381525dc00060805383000530802277a00c000601d820004408002ab080033d00be1900123039dc003a52d940006e1824a40010027444003801e1f400e4081de8d001754805add83780010,
  0x8001a319d0ac803e1ff468002a08042830211f4806a02dc3000780837f4f0001e08032086129d00008c80762232f00066080b4b500272480bc17fb040016081dd610010e0801e0802267001a7c801208000673201c08104080044f08004cd003fc9000408000291996b0802628f474003c0801367001324800c37d014004c080059303a65c806804c5740184080176306a0a480e608028510120e881b60c3f6fd00000482b20800bcf7aa1a8805408018fd0018e0812a1ed9bc001208016af012fd8802008f72800160c95ac007e08000ad080015d020f41003ccec028000e088934d000094801e0802ae3000fb080c40800bcb0da0b880020804c2101366481c62904d800ba08006d90b51948012392340003608027c5001584800808625400c60a12d8005e02a18c00b609653530000108184080067f01c4b880060ac7a6100000c80babbf90803380800d0f0059788142080739f00d6ec802c08019810013548024,
  0x80032b01915480360800ffb064fd080a802f2c0050808003354d067081620d47b400500801d990b18bc801830b404002408004cd00406c80961fd0c800220d79dc00480800bb7517b2480300895b6d0000e4803808006b9004ec48012080008308000df060be1000a49245c00d201ea680002510544002408018c702dd0c80d60801a1703e070816408003b3006ab880520802e85035b5c809e08009fd00e5888022080211302756480424fb3c001880800b6f021eb080120802f6f0043e480ea141c8800d80801e8f04cdd881f208001a300ee3c806a0812931000150811c149db800f00803037001268803699215c004c08001df01e084801e0800eb7005178804808001c925b228806208009f504defc800423f31c005a0bf5c8002608de35b00001480665b381000340803f67000af8816408017e10181a0848a13a61c017c40d2b400060800b11005098803405f0a0006e08035170019b48028,
  0x11143c002880b41c0012080004f15b670802c2f7e18002808000130bd5e88006144eac000c080e39f000f54802407c014001ac89c780040020808008675e8ac006a0b0b98000c01a310005c0800107080042d00fb4900d0080068301b378813a0d310c005e08055e7002628802a080159700b16c8008083143b0008548016080100f02c178808001a8780010081c7fb0004f8800608003cb12762c802a08003e51bc888807408043370096108010084b323000210800e1f0b640034080244302cf4c837a03108803b8090f381000018802a08106750001ec801204f5f0004807b7200092606ea4004e1f3160000c02e888000a24974400b4083df5d00003c806c082a30700039c802c2bbc740024063f8c000a3608400084aa4d08002a0827bbd00018c801a0825c63000110809608003350106cc80605afa0c002208003770136808002,
  0x8005cf010a28801e084ea1f00006c803608000e50800115041d01000611670c001803a68c000c08187b70009cc802c080782b0031ac80040800dcd006444805c04248400100246e4003c0704040036080022393e5b0805608000a308006850268f5007c0806e2901d7848036049f80009826f57001560c627f7000004817e0800377026ce8804a026a04019202b75001560806c77019d7481ec0802f2700055c804c080207700e9ac8012055590002a083d9e70000b4801e2b07a002822a305400080cb2640040080457f0004bc8006080476f000780800c08033d302c38880662da464009e08043e70120a0803008000d3080017b02e40100344e00a8005a33588c007a30e470001e080153d01dcec80400810399001aac81760802e2501251880300636c801742a1d00017a984eb400342a2d24001208019930ee98080261c1ecc001602f508008c0796d00606,
  0x8369290000648064080042726ad2c802c08012bf3442f4803c78d6fc002408ba38900008c8022080aa71000678801a0800f470a4f7480523e5fb0001a100074f0024dc802801c2cc0014237a04001018a35c00740808e75001a2c801608011050015308002083eb870000d4804608035b7000600803c08027b90025988096617f6402180800509094354827008010c90b95c4837e080094f004370814401b4e80016080ce7b005c4c80560802e3700dcf080d60b9b4400180802ff500a704800e080164529c3d880582115d800360801d95029124800e08027350029c0800408e11850000488030036a38000c08002330f06c08008080b5df00127080300e6630004008011fb028d1080140a4c2c500000880640800d3d83f2e08030080074f2d6900806208c8315000044827c048dfc02f4080183b00aa8c83de08001a305122080de03adec009c026b0c0022091ade5000048803008011270018d880020803e770013b4802e,
  0x801e8f00cd8080c008000976c5700800c0804c2103d8a8802a0800305006ce48026080158f0028e8806008009a30cbf688048083bbfd000118805a45775c00585d057c00480801a6b0f9984801408045ef01025c80460b883000260805ae50014e4809c084371b00007c80ee029d300048080004f08000c11a79610060080006704cfe0831408005d50620d8814e080fa9900264c80322be548020801e6480140080097701bab8804c3144f0000c0803c65009b2880c839e6f800161dae64003e08003294ab700803c084578700044881300807e010007688038080120d003118800603bdbc002208326b70000488062080105101709c80285335d400380800e2100b09c801608024b5001ab88030082bb6b0001988042080016139080481be089c2170000c882b2080078d034544800a080074b0ed4e0802a080094f02af2480021e443800100800c5f00ef8882840806e750023e0818a0800295137634828e080d44b003e10802a1c92fc0038,
  0x800d2b009c0c83001456ec004e0800371019b90802c080017f041e28806462d3f0002c998218000c08024f50074e0802a0802fcf0005e4806006e61400040815835002ebc8078a11d2c00a24fe3f0000e414ae4008207119001100406f00250087f20d000090803ed5916c0030323734010c08006df002db483920802029006638804c27e700005008004fd0046a0805a6d2a0400c0100004f2a652c80600800dbd07ea0c800c0abf7c003a0217e0002a64d82c003c05bb6c00323cfcd000180800115065080807c082ada30000d880060826245000fcc809c1c7c1c000c023664007a08045a3000838804e081afed0000c4802e080095904cd40802a080c95f00099c805408382330000e482d8022d5c02a00801ea10031e48294080d315001a3c802e0800ae5001590803012ce70003202345c000a383b08002a090301300003c8012,
  0x6a170002c8344a800ac01c4a0026c0894121000058801c0807895000450803c080024185df888056d34b94007e080b40b000430804c32e1280134095b9001ea3850bc003215d898009008001af00e018801c0809acf00186080200800a9900602080120802ba500080c8030086eb400880800eef08493c806808005b308b06c809a080065b006d08800807b59800ca0800fb3072c0c83e45b569c005a0805fc500211880020b6f6c00220800dbd00342080b0115d00002221c174007e080033d13434083360800565012144801e241068003e08005a7005a1c804e08008210044008030105fe000300808ab3000f4080c4081e9a900010880c808004c10472a880060a0b6c7000014804863a8ec0010080013308002570352a50002020738002208011450111cc800e0986080018086c1cf000158801c080038f072ba08062083d073000094805e08006f707a0a0807a0331840190,
  0xc32d0900000480c00892afb00002c83a00aa09400240803275001884800e0833cf10000b88042080094925b78480220320400024099858007a08066b900c2ec80488a3b3c005808002e70ffa8c801e1c24380008080da1d000db8802e097efc001a06fe7800b40803bc300d480803a080063d004a7c81461e4e80014a3ac32401180800f590ff954801a0e7ec80004080004f0a218080720801079005664802a07ed3800020800101080055700ebc5000a03e1900014027298005a0801df900185c802804134c00300800f43000fb480f00801471007ddc800208006bb09c74080a208048a10035b480a80800dab3f430c810602d7e00030023f4001ac4dbb38010e0801e01001784811808008331665fc801417596c00284828bc005c42ffbc004c34c824018017a84c00060821a4b00076880c201f384007e06a53800480809037009a888094,
  0x80006b073b24808612bd100154080035f72bfb881b6080302308558481444088f40014080a18d00098c80ba084591d0000c880182de188004608040250004a4806e080001f080059508a88143ca337bcc00120800dfd2d8478803e08030ef017f2c800644e940000a08005fb07ddfc808c08527050001cc8028081707700012c803008aeb9f00006c806004bf0c00261276a8004202075c000a0e3dc00038083b4290000d08108080142f0cc34080f00234a0028206ca8400540800223461a94814808019fd003d448050080083f45bc7480640800ce5001c14804408067450009748070725f7c000c3440ac0036846330002408001fd1785488036b016540006081fb7d000270806202592400460800e8f004bc0801e025644007847e7f400620bba3002ec08064c1000288806e0803661000ac4806a0800065d9d4488050084e4f7000038801e07de0c0028d5557400f8,
  0x80a553000d5c80b60800e75539bf080580803a51003de082a20802527047d0480fa82e048001e265e840024080850d0007bc802608069e500afd8801808041ab0008c8801e04831c042a08060d901ad1881c2080055156e0ec80481c9fbc004a0cf1d000066ec83c0004080760300914480680800dc70448248040dc0404003208001df01a908802872d848005c0cf820001202158c0012080152511b1388064080076100bc7080c00b0370034a0384ec013208001250800161027e99003031e7d8018a08c1e4f000024814608a208300006880040801b7f16ad30802a0800c6d02e7dc801a82502801ec0872e7d000070800a3932dc0002080006702e0d88010080108704a718806608082b50003b480420800c31003a68804a08001510800529016ce5006a0803f0d041c40801a0800a990017e480b837cc8c00020ec9780090080157d008878806a056b440036080018508001df0369d9002c22be200082,
  0x801279065d908090080b4c70001b08086083ad75000044816808ad8d30000c4809c02f8cc0016080028d2c4b1080480800443028bc0800808390d700005080a808004cf04fd608004086eb2d0001c8809610f71c01f4080028100686c817a9df5d0030608052ab00789480ae080015b080025700ca790004c046e0006608004b10ee5e480060854235000078800cb81d90003e080033d00b69c800a081ab0100012080680b9ef000280800071b59740801e0a1c4c003608006a1217c68803808060ad00cd88800c5e3990006408027730028c8802008009854782e880581b1f9800c0039e88002408000fb20dbd0807e087cdd700005480060801bef0315d880660800259080067900ac750026895b7003c0080023b11e6d08148633ba000200279200144080d265001d7880760805527020b1480260831819000460807201bf4c002e080fa0d00096080180803fd302589080180812ae7000240801422cc1800163602040078,
  0x803fbf04a82c808c0bdfbc00463c64f8000603f714002a57bfb8006c080044f091320803eabc4fc012402052c00aa08007450794a880180824b6b000c6881ae0bd5f4014050cfcc0088080030500f594809e08e5451000010807008e770004e0805e2d000264808a085e5a70001e0800c08013df070c08802a04d8a40042029130005c01e388006c080004982db60801c08028df0015a880140801d71006dc0807e3af34c00ee0804db10003d8800c080017f02583080600802831000c3080c0080044502a4b0806e96395c012a040ce000b608009a300f0bc81060812ee700046880322ed35c007207dea00024080217d0060e880f057743802c408016390454f0808e080357100398480300800b5d001704803e7bf3c8005e08099cd00027c80785b326c00aa0800bb903e6c881e001af78000408000f10800305014bb100300803ebf02e3b08048080020b0683408048,
  0xf04f8002a05073c002cc7c36400362467a0001c7c4a4800d408000e30115c0812026b6000046714f6c00c608002bd03f43880902df468024e080553d0004ac83f008005e7004fc4805eb8bd50002c235648003608037a9020e6c803a2ce098000e08699f70000ec801e080085d04cc0080b40806989000478800408e600b00003080180f0360000808008f90023f0803408008cb0633188006056ebc00248cb9a400300861cc004405e1b4004671b1a0003cc54c48011c9d2a90039c07c3e8003408004cf00627080360800115080059f0181bd008a08033a1000ed0802408000835de65880d216736401100cc59c013e0aaba800a00812983000558805608003131e2174813e08bb47100002080c40806113012a38801808014bd0103f880200800b5d0271188018080582700099880880806371004a58801a06787c005e08003c70237d8801e,
  0x8003e50112e0805008010f100aac080123fefec003c0800bb971405c801e0807e6b014308802a22a3d4001805971c0028d7673c009c0809a9d00240c81260fd1d001c4082c5d90005c8803a081dd5b00060c805002386c000a080737f0029a080500801ce100554080060800dab1071a4802e08011d102a28880020ad6e401561a0c68005e08264d70000cc8138080352d00a80c8080157d0c004c028e6c002c0f10dc00420802b9701c088804e080469d001dfc800a0800edb480c7880a81ace08002608365b700079c8016080000d11da50801808057d1022c208482021adc0060080022305db4480ae080032b02a340801808001b77892b080480801da701b2008036080067f01881480162cc0b8004e17022c002c08012df00de04803408007799e01b48170d589740028d6f2e400060808ce30090308038041660000408006110d15f8805cd1bd20001c1557780018,
  0x80657100bc00802427134800ca080010d12210c80f008066d1001cbc80f00c0834013415f3ec0012086fd8b000088800608029050009448042080064900f758801ca0ab5000c808099c7000680804804d8f001ea08006d9002e2c842e08015cd2cccc080229248dc000e08e5b67000020803c8b57d80006230174008208013af001188803608001b11c178480060601e0001808005a7002790806648687c004e0803419000738804a02177c002a093d51f0000208054086f7a300006880540800737978850801c0822f5d00007880847998300014080092f01c8c880422efb6400901d236400520800cb5002ca0807e0801d69002f9480ae08000431560d880b0080006d08c9d8805e08182e100177c801442448c007c08004fd0d0224830e5a6a90031008251a10006308030c93750014a080065b28f134801a0207e8005e08023290050ac8038080a5350077d4800c0805d9500053c8022,
  0xd29c480012084bf9d000054801208639a10000f0805408d2e3b00004880260800821007bec802813a6ac00d408178df00047c80420e4340000a08909b500003c800c08b554000818886400161b20b8002a08001df00825c8006082369300052880200a21d800120801273034c4c802a353d40008a0b24e4004014efbc001408003a92b23f4806a08032b701851080081b38e0000643fc0c001c080026b301aac80484a6a9c005408003b300453c80ae0ad2f8069c0804dfb012e708018dddd2000840800685ae3468802a080ba79006d2c8096080040f146a488020063b180012080bc5d00023c802a087101700002080063873a40018085f54006a080205f00393080087233800046052aac00020415f0003a1125e4000e08004e138f32080e20a1677300000c800e14f080004c08039af006d08803e19e40c002813e8f4000e,
  0x8009ef00a6d0801008008cb05ded080180800abd03dec0801421fed800100816ed700025880a20800a2100c4d4803c08008711ce08480080819247000154800a08000e907a41880187a407800320800905012cbc8004080a9eb00044480a42793ec00780cac3c00d00800bc33e7bdc8036080009720f56880260814563000574816006ecac00360825d2f0000c0802c080253d0d39a8807608655e100003c818e08000890282a0817205c8ec00ce080003d13fc6084d409208b70000288004081cc0d0005708062085a4270002fc804c0840f85000414802a0d7a000032080f8b700206c803408001071ceedcc01e080051500c1088006080033d0414b4800e05da900016092337f000024800e082b7ad00006880b41c27a00040084a5d5000060804808040eb00e13080320bff03d00000480240800b9b2b069c803a0800b990dbbd0800c08003df13300880a408040f70191b080a808e3843000040800a0801a05019be480e408007570041dc81700803a790213ac8646,
  0x54490004607842c00607d0514000e0b327800300803feb002d8880be022aac018608004fd008820806c08020fb00070880b60800a97043bc480061e9c5000360802225067bf480340804c1500036c800e52efa00040063d20057610fbe400680cdcdc002496391c000a1801c800c0020dd800aa0c1234300000480060846b250000f8803642ffac0024a6a3e400b820460c000c08199d500084c800808008332c909c802406d784004024512400da8f20a00018080018500b0f0802208b9ec000c042c0c00bc0d85e401060800397a96050800c283008000c3b1f600014028ce80054080b111000a308130080048b98c730832008000c196c1f081780270c0043a0806efb0015f4804e296c3000160800977006e6480180806c730003e480725b7eb0007a0a8d04002a08012bf041798800c,
  0x860ec005808001372e724482be08545750002d081920808eff00113480b408048a1000324807e099f1800382faf38002eb90d0c001e0787800002080064d00b78c8006080252705371080c00c0670003c033d8800040800161028c508012be15d4005c02b7cc00a60800be9005988803ec43e94002a0ad896300000880d00667f8014c08001cd14f9c0802412d838001e25bc14005a320d98000c0807219001af080760815d130005dc80f20818041000fe081b6080993d00107c800408002651df88c80e4080016100a4f4800c0831c2100035480441a16c402281c202c01cc0811f39001044801e08001e7080028d0428a1002602f56400580800301008c648036ddc088003077f7a8002a094a48700000c809e080b3450034488046606d2c010208000d30435a8813a05a1fc0036125998002208c4fc0066080a3c70003d8806c080121d0056708020,
  0x1b5d800120812b8100280c801002fc1c01860800ce3454218800c08024170f3a208002080040916b11c80165830b000264540dc000a0840c1f00009080080800419491240801e0809743008f84802aad9110004e08001df08002f501951500d2144a10000401c60800300800a8100c7c883e00807243002b1880040800fe90171c080240800241080026b0125b90008032d3800ba0802329000b9c804603a4b80516080d1690062ac808c030cdc000408062fb0027b480120829a37000858803066b3b8003c021a20008c0800025743fd8801e0802987008854800c0800c95056b348028080042701de448032080fbb100178080068aac24001e0800c77005eb8803c0806703004e40801e04267c003401e5640048080519700a764801408003b90075ac801e08005c9255c98808210c08c001e0801e8f138678808008db4d300002880ea081577b002f84825c53c18400480800bf504a7cc808406a6ec0044,
  0x80503500297c803001c6bc011a080187f001860828e2d4e24014608034810015688108080ac37004e58803008013af297718804e08011d1012674803a080264b019bd8800e01af140042080062f00ab08801e1ec884001eb5e8e0007801c5b0001e516fec00520802683007cb080e44e6c780018080083302716880e60816fc90019e480a008006bb00590480301c5c3c00440801a3f0a90e480106734ac00560803637001838837001e7f800189ea7f8004a080338300074c801e0813b89000ba8803c080580d0061c08048ce0db0001e0800647139304818a08008a5007ce0804e6f3654002608068c5002d28801608005cf01acdc8038080d44b00119c8060080983b0001b4816e0801f0d030ac082e2080683b000314802208053150077e8800c354f600026036f0400340802e6f0026f480360b44800078083680f000270805a080159b00c69c80aa2706e800ca88e7bc0356,
  0x253d80040030888005c2862200418086e14d00003080240801723007fc8804208006fb01c2b4801208018c1000d808024080043f0477d880180800517027e5880869dd7c4001e033c4000666dec2c005a1012c0001c0800cbb0dd358821808001911dccf8803408000a3080052903f39102421c783c0036311680001e080b08d00043c80124250e000644b8778000c08003350a8240802075be000046bb8aec001803441c001825ba2c04f81dbc14005a0808dc5001890802c49c198001e0e5064002a081996100011880180801d39001588804c08006170056408066080af570020c48050080127d0185fc803a0841eb10001e08002080004f080006105258d00304d9b1c00360a0010002e022254003eba831800120835f030005148106080007f080017b0f0589038c08001f708002c501b2b100520a8204005008003e510ef1c801208006d300d868800405aa800006,
  0x33b08013e0809aff007d5c8060083487900055482160802cad03e5608022080138708a7ec8006081b2170000908014061f28000a5bff440024081c58300063c808a08054f7002928802a12540c005a0808f230010b080623168a400e20c3a3800240e2920002602b8ac00ba080040900cbe0803413e6d800900800b93095fe88062080353b010e7c8028080048b00735c80440b3eac00460803865006bd080121b2364000c081257d00021c809808115e7000bd480580800943001f2c813e08004c1714ac8811a0800905002634811c080041b13325c80240800a39001874809608002cf24696880fc3f3b00002e058e540066089328006ed90e04001e0800b570215c080b20a84db900000c804a08073e70046a8813e026a5c01c608001a30480c08038918f7000120c706400220b80c8009c03c210002a04d9f4001208005bf0800607004759009c080202d00b1008014,
  0x83f7b10002fc81e406b2440014080244302acac8064080062314739c8092082380f000100806a0800dd53b63f480243aa73c002608002830e85c8806a69798c0008081eab1001484805a04300000660800515002c8480060807e79000ed880124d917c002e0800be11010b880360c797400deaf1b800138080b663000150815e08002410283e4838208003cb3750f080480803299008940804e034a940078080d2fd002f1c809808197bf0006dc80a608028ed0019f881ec080615b0005a0800e16c0e4001e36d47800060801cf30a3c3c80300246c4000c081d0bd00024480340b3f040008080063dc0826c80040800b8d007a0480126c25e0001aa6b0ec007c0479f4007e0b4678001843def8007e07a37c0074080fd7b000ebc856e080067f044898804208079f701827c80083d74f4004608223a5000a688018080221b01c96880800800377519cf8800c01b2e0006c,
  0x8015cd04bdd8802e08092b90009fc8032080030500b458802802821800560801e2504630c801e0803341004600803a08003f510977c801a08006410afce8804c08127bd0003c0804a9da3e4001e0800a61006470803c1926380046080da1d000204805608004279abdc0803010be20009008014331ef5c0812408009430afc3882403cdea804860818b3f0001ec800e285d30001207e914000c11534c002406965c00220ab6180008080077900f7a88018083533300006880ee6fbcdc0008080520902b37c8012932db800661d6f3c00720800445007c288022081cb070011dc800cafff1400260823ffb0006a0802e08c3c400140801f4b0049cc801c080281b0019bc809889774c006008009eb96355c805a04d800001659cd84005a08018d10d6620807a10b16400ee0803d9d000bd0801a0748dc00400802dc700192c815e026ba002e004e9600122,
  0x800241007c38803c0e3490008c08001753c41c880a801ca7800182948a8000608032a70041d4801e0800dc705795080102d79b0004208019ed013344805c12fdfc004c5c36c4002c0800125063a948052044640069008005c90040e081327fa97c00260800de700169080400808cf301029080144d04c800dc08000d309ec108056080373f03b674807082cd64000208179bf00158080600800c91003740801e448e44006608092e70005c8801c08000e308003d703ac81006608008050bb8b48044282794000c080239500328c8016080025f263208806208053810003ac8046080a91b000ac8805c40ad20001601d6f40018080611b001f44800c08003fd03dd4c8014085f3bd00010480360800a97468388805e080065500efdc839c140454002a05079000920808f3f002314803c08004c109b65482100800bb90019c481540801eef05acb4816801a3dc000c238a34001808641e7000054800e,
  0x8045bb002d148052080120d00aba880560319b40060081551100046c807c080539501c47c841c275ca4000c02d854000a0461d00048dd26e0002413d6e8004408009071f02108010085daf1000090804a056bfc000a0806f7900c8e8801801fc38002406a230001409b908001e08001bb7c3dcc80101f634400c216b2480010083301f000138804a081b1b700149c80824793d0005ad91934003608072d70008d0805c26cf08023e1d5a34001e01d340009c084cc9f000048803808007cd028b6880460818251001b6c80260800133086fc0801008005952b18e080800814a0006c0800e2f1ebe7882ac080214f000b5081b691ff4c0082080ac93000300805028c4200030141e00002aa4f89c003c0808af5000254805a3a1680002808004d5b94870809c08002810717488038055f8800940800089991fe0802408002bd090e288048,
  0x19162801920809f05005604801208005f3018210807a03657400300655ac00041d511c006e0815fc5000f888070667ed8001808002e702e36880180800eb70031f8800c080007f080065b01c6810024c5032800440246700054054fe8001205a9c4003608061b5000b78804e0800577080059f008e25006c095218b00001480361beeb80010037de80098382e280006080195126455c800a24b68800743243400012082f27b00072481aa069cb8016e50057c0300080263f10820c80460d2720008cc57c98005208006a39151d4801809a1c40050067ccc008408040b70004c482ee08013ed008a708034084348008a0800c9d0d1e5c80360dce48004a08001670505e4802e34cde800180805e27009fa8801a577094000a0de2a00018081f6f900009080ba080078b2d2e5c8012087d2610000a8801e02d4a4004e080002908000ad39c6010032,
  0x802ea50064ec80540802c3904e74480060800905002fb8805c0e132000ee08002cf032dcc831208079ff00e0a08012080022d02918480560979411000010800c080952100ad48800a16f4f4005c083071b00020c8066b1356000aed0052c0064a04874002a0801ecb0017e880d450000028d51a0c052081417d0007148312d5dd88020a08237f700006c8024377afc003e080040700b4a0801e080020b015dc4801202a40000183625d0004858edc0009008000ef01bbe08142834924005008000430800049072ac5023e0802581000a8080f04702e0003208026150016cc80040802f0507c56c80a408002a108a67c802eb90970000e0801e2b02944c8012168910007268b7a40018030184003c08001250beb8c800a0804e1d00963080720800139080020b01a4cd00080ae04c004e0800281011f6080160801a1100120c802c080121d02564c802e31a4c003f00831d0f0000608342080d53700135c8042,
  0x999ab4006a08000c1080058102356901fa092a3400a80809da9006fac816e081a9030000888018080132d001b288058080075501e9d8805408cb200012312e4c00320800a57c12f38802e080878f00a374801808002ef01356c8006080004f080006702d6c1000e23226400288bfb0c00082cbdfc00280815d2b002bd480540802479001a34801208000654a905880c801fca800be0800cfb0e0c34806614c73000cc178b7801fe3bdda4001a080004708001071126190060578078001608008bf00540c801a0800bf5005b5880c40800e27019fe0804208001d301433484b008007e107bcb48020080e7c00300802ae3047504803c6e6644004808010af018c4c801208002594bfb908018266c80005a451754000a401448006052b048011631fd74012c0c1bdc019e08015bb2b88188012080015d0706ac803a01f9e000ea0800ddb00b67c802a43ca2800323b48240004,
  0x2e09c000453205c0018da193c001413100c0006049b70000a0802c2f05853c802c0855bc00600c50140034080007f0201fc80260484d000240524a8001208050d50002d480460808c8100109880026f5f5c00aea591b8006601e9ec004808311cb0003a48258088d4a900002c830402b08c03b60801a69002a98803c320560000a7ef5dc001a08002f50056688004080028d008af0801a08006c581649c800a08003fb011508800c08005bf0632108020080201d0011f080460b954400ea0801a4d003270800e7bcf2c002a0801cf3003ce0803a095f3c700000c8030080127303f0848032080a9eb000488801c020250003e286bbc001c02903400540257640048081ddbb00095481aa080015b01e690803208757810000dc803cd56e5c002a775f00004e1c438c02aa08000a702d5d0816a086058d0000ac80240244b4000c,
  0x80559700054c809252322801200b766e500000880f60805cc900259c807c0523d4013e01e078003cae9de0001208006fb0b54f4800c08018f500828c803e0802c81002e78813c08161830016b080ec08090c500342880d6080134f00767480502f0adc002a080009d07a5a88018d4417800280800115080015102f7a9004e080179f0dc22480840800907003e7c806e080467b0004b885049ac0d001084299a0001e06e6d400100f8c7c00420984c0005608dce61000014802a0800f295a8a40803a648bc400020fbc3800641ba68000d80334b0002438fb98000805c58800780801f1b058858803008015d7010748804e080ec6f000c8c802e080051b003ab08006080185504b744801e082933900007880bc08750e5000130811208107ef0006fc813e71e530039008011c3001c50831808002ab1b4f80804e080061f047a84803008004453fc83480081d4544007808083650149848024,
  0x82c68300021080361078bc008c080877100040c80483f2e840424080009703c93c803c080259704e57c802c69af04007c0871891000024804208009550147d883ae5a23dc001212cb58005a1588140024139884000808005bf27bbc4801e080362301552080340805a3b004848801408024430008f080600802d4300bdb0802a2dc2bc00168ea3d00068080058f22fa008028080001708002bd2a18f10002080143b000f8c801e1d69b0001e0829a89000244805206f69000380800b6f0e98608034080321d01312880721b807c000e3c7cb800702f2a88002c0803607008780807e08002cf0e09d4805e080bf870001f8809e0a4c6c007e081362500199081240800ae7166278819e08000ef0bf73c80ba0800049080017f13297900020801f51002164808a080985100c080803a21e84402963d202000780805b870073f0808e090c6c004202c730000e0fcb6c004608041bd0033788006,
  0x1eab4007602e4580056082c31b0004cc814808001eb1b5a9c8146080035f32c270820808003a1005520820c1ef5980142080e7cd005de48120087a2c013408009250129448028080ab9d00981c802608c0a6300004080482000005348af080340a92d80002085c3400780800923008c448012081d7eb001bb080100dfcb00066080085300a80c80b40384b400ea08000950307f880260acbdc00940804f6702952c803e08006f700bed8800c0806fe300020082520804e2b0017b481ec0843aef000334802208017cb01c74080c2035c240016080052f00393080120409ec004203c2e8007e080074508163c8002080134f00aee8804e0800dab0028dc81ea0802e85000708803e0803cbf007a54803a081441300034880020880dcb00004c80289177e401380aa07b100000c80926f2660003a0cb9c4000c080049300657c80020800d8769eef080061c13d4000a137a30003e1f023400b2,
  0x2a691c00120802849018928804c08277d9000270801208001370eeefc80f00801115000da480a208003777d43d883aa05319401840800eef002bd4805c0803ec9009cbc800a10000715ca960805c6f93880078bcb6a8019820ebc800460800ed522d6c4805a080692f000f48803e01d6ec0064080017f0399b480427443c00048084a3b100039080020800be901fa14808a08007eb04299880e40849d5100005080120800e5700188c80700800a8b00ba5480180952ec300000c801a035a98001c081e5cb00015083840800ab501c5d882be08036ad000744800c09101ad000024801a09048ff0000208024080bc33008bb8802408019a9001630802a0809241000bbc803a08005955d1a8882b40800c952974a080300a6f40003008b4d8100002080ac08000b5094ae8811c0805ddd023c5080180800b7b004de0801808009a9114d90804640683c0002080032900dc60803a0880eab0000fc800608006fd8632e0802450fa48000e6b7a0c000c,
  0x8453d70001bc809c977ab4001808000711006d4809608027a7077fd0803e2cd454001636f708025a0853a7d00002c81660803217000af881c4080031db78a20805803bcd0002a0254dc003c0c4a4c00060801a6b028de88090080015b67b0a880260802e37019f6c8012179008007601a48400cc08041ab000ccc801408006df02a80c80a8080179b0024f481c006f69c00a408008831e4c64802408107470052dc8078083c22d00004c803602e160001c080316d00250881201d54b8011c4bb230009c08003a9004ce882460804ce1000f64804e08006f149dcb0804c2819e8008608015b501f09c80101b84fc0030080ab71000414800c023a24003c0800a5766e2ec80ba080067f00412882be080462700741c80201ea61c003008006b900b9a4801e401390019808097cd000320802211c9dc009e01df20001c087e7c3000078800c0471f000380803cdf045f20802a,
  0x80875b0077c08036080bd670039ac8016080246b084198803004c668001e01c20c00ce080003b080025f142bd1000a08027350162e4801e0c6120002c1b85b800e2174984001aa412300052080858700c78c80780b643c00082e3aec001c08ba44f0000548014058b2c004002ba940014080bf8900535480ac0806f2f004824817a080071f04465880922770940060080116300acb4803a080326b00f900801e0800eed04be7c808408077a70017948018093bc4008645a180001c0af57800620800359022bf4802a08026f5063650835408000d30331b8824424f000000283f4c4006009cd60b000014802263370800860800a3d070f648022576888002408017e91e80a0801a0b017c007c0858dff00005480924bebd000aead9e24018a08001bb08d420818e08009f705959c80407ffe3c002608000e33e6a88802408054f701613080160b09dc0030,
  0x80cf7900342081be080169f00cddc800c0803dc1000d3c8066,
]

theorem S0 : RSFrame.seg 52999921000000 52999921998100 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000114514500144544155145145055054115515105505555145551545554155555555555555555155415515555555514555155555555555555145155555555555545555555145515545555155555555555555555554555555555545515555155115555555555555555555515555555555555555515555555555554555545555555555555555555555555555555555555555555555555555555555555555555554555555555155555555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999920991808 0x0 D0 7599 = true := by decide +kernel

theorem F : RSFrame.finOK 52999921000000 52999922000000 52999921998100 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000114514500144544155145145055054115515105505555145551545554155555555555555555155415515555555514555155555555555555145155555555555545555555145515545555155555555555555555554555555555545515555155115555555555555555555515555555555555555515555555555554555545555555555555555555555555555555555555555555555555555555555555555555554555555555155555555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999921 * 1000000 ≤ n → n < 52999922 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999921000000 52999920991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999921 <= b) (hhi : b < 52999922) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999921 52999922 RSData.cov b hb hlo hhi
