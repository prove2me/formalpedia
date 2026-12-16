-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999849
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:31.066508+00:00
-- url     : https://prove2.me/submissions/0a0e666a-4637-4f8f-8709-544dd4baa55f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999849. Every even n in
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
  0x55bc0400c08107040016080132d0bf580802a080028109e67c809c0486fc003c6154a4000236cea800100751f8005a22854c003608003ad46a65880120805761000ec4803005f01c0038080056504b4ac80060802fb301155880120e75ec004008000f103bb7480b01afa74003424e85c006c080041b01f83c804a0800481047ce0800c0acfe69000008800601fb44003643b8f000582e2ae003441caf18048008068ed00039881ba081250500231c800208090310003e080048f5578001a0558bc0018080bea90018d480360801b3b0ce818801e0810c6900016c8010044874000e08001a301589080100801327007e3080320803833004fb4800408e944000c0c41dc008a08006b9028458802a080095f031a94805a0800713004b30802c0800151017af880b4080127d0f3850801008003591196708008a62be0004c0800595d5ade880540800f29284b209634,
  0x9baed90000188032080017fa68b2c802208008c3064f8080025d4e440102040d9800941086f0003e081609700038c8336235468004c29d33000321223d400049f5c9400120801d7500ccc08006080c27b0009cc804a022c60004e081f33f00017c800a481c50006c0ab0a8006808cb7d3000058802808000ad0382688060100001dd01e38801408029e9002bd080100801cc9004cb0804ab993b406ba080015b037f28801e02b00c0090826a3c00100800c918e1124802a0803857013c98801a080648d00b9e4804608001af021ca8801879e4f8004e0804897004ac480265bcb4000dc60a578003c02a6f000fc0e3b98006e0800df30acd8c804602d870000e4f85a4001c0804e5f033354801a03152800160777cc009808008270dd09c800c08001c121c454800a2306a00132080044f00cbac809e0800259114800823e0800a390a9c8c84ac,
  0x2a2c18010c209c10005c2fb7c800a2080095f006334800a08000653b99a0802602105c0192080c86b0002b0808a081fd6900008c80f4080aa590005f480323f0770031c080064108be488266125434003a080036d16aa18800608017ff019ac4800e18f730002a080810d0030dc8010080002b1bf24c8008080411100553480a00290ac002404ce240030933bdc0042080362300b4c081bc1fe408015208174bb001e14804608005fb00e26880202b9ad80010080cca700097880500802cdb08eef8800a0800bfb0018cc805c9727b400a839eaec0174080074f02141c81420329d0001a03ea8c002808004a309af8c805a0800191012078802c080006707078080280801bd104afd080440800c837711b8801c043590000c4875d8000c08013f3000cc080f60800a97072a44809c086c6af00002480f8053fec00c0080130d019f24840e29b8b001721383840042,
  0xbe4fc01323faf70000c0a1318001608014a10016ec80140800347025f048024080035f04c23480780800ac10d2604807c1303d400d80808eb100030c810453922401cc080087100855c81c4037e9402260a95f00116b29544001e08036e30005c8802208044ad00438c805a455e50001e08365590001d4804e08003a91be98880ec080028d006100800a0800dcd01824c8038080214f0012c4800a030d3800321d9794005402d3ec002a0801ad5006bf88004035d00001808227c9000cf0816e072414008c0806df700061c80f6031970005a2f856401fc080576d0052d484100807741000f1c808808000ef08003a104ac35006e0800a21007f18802e0800029091adcc01e080864d00c8a0804e15d644004a030310001c0800dfd015a68802a0226d4001a08036af00e7b08034089f5d100007880d40802c0f01d7a0801008000bf02ef80800e0800edb03d2dc80162e34880038,
  0x1a35400c00224540132bba7b002fa0865dc10000448142080b0e1000318837a0802303094f9c801c0800cb513917c802008009d906d43c808a080076d002cc8801c08002ef3445e080664f4e5c001208020ff00159080120aac4c005aa2ab18007a0454ac0004060a8c00243891cc00360ce5c8001207f4c400020803b1b00d180802208001d3d30b3c802c7594ac0066080119b01841880ea0800c73004624857c0bb58c0012104bb800040f37e000420800455038874804e080008b12f30080020dc834001808081a700e49480462bd1c0010e080015b398d9c81c80623f401b2080207d038bf0801008001c100a7d0804e080028103939c8006080e3c90002e8803c05d030000e024f1400360299380010080158f00253880020272cc00160803b8100db78802a08ba017000024801a7368b000780795e0002209586950000248014,
  0x8010791ead3481e810537c00160800161d0de50802a080074501ee1c800813c3c4005808000a3ca7ebc80020842ad30002f8801c3cba00001a0803631004174801807994c005208000b3080010d0336a9004a080024b06a19c801c080147516c9bc8110082a2710000bc802206ccd800021abf6c000a0893ca30000f08008b85860002a0803b450264bc802a84d1f8004e6c4d3c003c0800f47073d8480e8b505fc0006080006b0f2898803c1b04b000140805280054088b945000040814239b3c400d846c74c0554ba6ca4001008260cb00021c803e2b7d6800a6100003b7412f4810804218c0048be103400420809c350007088068080071f004888808a080b4bf0008b4803c08028d9000d94802e023e20000208002a5011d8c803a080fad9002fe8800e9c7dfc002a16002800420802c23088c348016021678002a080219502589c802c01accc0054,
  0x80460301989480a608012c1032e6882c6080134f0f6d3c800408003f54db92c800e08000650291c8802a1e466c0018080222b00308c802a0e7c7000340807c370002b8801a0801c81000934804008022030d1ea480ba080089b0917a0807a08000f1080016f1f273d004e0804d2700175080280289800006080074f22bbac803c080283d000ccc80ae3f2ee0006e080022302ebac80340800f0b083c34813a0801aa701c2888274080006503cc00806c080017509ce28806c03b61000320802f110005848070083e12900021c8320b84b9c002208000b3027a688008108ea80016081c4db0002f4802c2b330c009c0800fad2d0734814e08042e3004e60808c6f82d8001e0802d4302eb4c80ae2ed4b0006a0802a1d0085a4802c08054f70005a4802a08003df005ed0801c0f80b8005c058d0000e201f20c002c177754003a08000e9010890800c025908005a0708240018080112d03a7f4836208019ed00e2d083b2,
  0x776580518080038f08003b300bd0900a60800b51054054801820909400260801f1b0012708054080d27f000d7880040800827027780802c0eca2800de0811b130025cc80100801039001af4801208b0669000018803c207c30000c0800223052d28803e04a56c004e08000d308001bb093581004008000e508003d103ea01015e48c88401989910cc004208023f900101080406b8170006204fc7c017408037f1000814834808006fd002df4812014a3d4012008001b102275c800a08039e506f6c0804234b7ec001a080006d7e5c98804009dba800120c294c002409d1f4002a080011b03e14880301ecbb80066115b840008040cfc0004080d925003dd48042a73880005a02bc740114080009508001390f4c5d005608011a702cee8800c08003fb03e060806408099bf00cf78804408003cb037ff080e8080947b0057c080c6082244b00146480621dae30015090b9f001a854cd80015e,
  0x443594001208000fb02b3408018aa3f90006c0aeaf7100000880701e1998003009359c700001880d208000fb0213b4801208005b398373080182b4880000608068d701584c800849e3bc00100801b41002a54807201a2e0003c0801e4f0a38d8800e0800ce50a367c807e0800751004ed0804c0803cc7007368805624b2c405582d37f401c6990c90001210000c719323c803c2bd52c00120800017702c308068cfb540001c080017b00d36880960804a7d016f448020052fcc001203e7880034080678100d950813e080013d1707b480b40802e790004ec803066872400240800083ad8c748042080010f08001510412810014a2d07800120879e7f0000948042082bc57000590805e08000ef025944807402c0140004471c54003cd7b56c000e0800eed283210801e02e7e4000c0f6b8400cc08179f5000164806403dfbc000602f1f000320800b11002d348112,
  0x61dc000400800c7706fe40800620049c004208227cf0000f0804e020514002a080026500f3c08020080002b08002931cee01406c080e2570002a880220808edb000264802408017a5003354803c0800259020b5c80140800125c6fa34800c2cb304001608001c10411a8804e08029d701ab7483020802795000aa8840c114300018804d710002a08313750000d4801c06695400140802b99000e9c8016a6f11000260801b9d01faa4800a0805e75008070809e7a879c002e082e28b0003a8803c1253a0005047e6000024080006d15e348800c0c7760003a0805e31006414804a08af09f00005880b2085681300005480420809e230085b0805408029d5001c6880020808ce300023c8010080dc0d0004ec802c35071c008a0805aa10028e882800915ff1000018802460ee5003622df964010e0568d0002208023ad009c24801a08065ad0006988022080006b08009f5022be5401809325cf00000c809e04a12800a2,
  0x800f6b038c98802a27763c00340800119014ebc80060801e17028b9080320801a2d051e8c803a080a4b90055f8806008013ed0cb9b880ae03b2ec000c08a78fd00003c801e080010f08003ad03f8b9000c04bc90000c080012500f37880060803f4003e0809d5b0019708010080002f6bd5d0800e080b40b0045ac80660800653015ef880400801df511dcd88498090c619000018831208007c3444594801808060f501b714800e3475e8004025486800241ae9e000480809b4500f2d08084066258001a034b940048687bbc0018080a469000acc80120802f4d001c30802808009552c076080380538f00022ca8144007a04f4a8006002cdf800340818e83000bd080982ae560008a0800eb1027dac801eb0c8d0029e0811a250009fc851e038e1800c6a5850c002a69f17800121b39c40016050d18000808019a9003ea8808408106750003d0803a4bd0d4000e,
  0x80044f0259388008c6c4d8004e080047f02c2ac80460801625002f4080060b22cc00080804919001ef4800a0229b0001408018070870688028045af8001e075bdc00b004c604009c0825bc002e180a38005c097005d000010804c6f229800b60db7f407120ce298000808000530800209048569000a0803325033024804808007db2f47d480980811cbd0002a4802e08016c3138d3880060800cb93a6aac800808042e30345ec800a4f027800b001a5580190082358b000108803e906334000a1c5048001e0802acd003c3c800c079044000208001990132108018688c00004c8ea6b80032063a64009417f2bc0038407fb4009a0802ce30235f880660e7294002c0800d85008b64803c080bdcd0001ac801026e5b400ae08020ed005a608018080006b08000a3049471043a0801c73058e5c81e03822ac0096737d7000c66acbf401b6,
  0x80028d0b1bc0803a08250c0078100006d7c191c800e080047f007640801008001cd00b460802a08006f1022ca480125de688002c08002abc5d2508010080503502be90801409543800ca08003fd018aec80a2b69a3002d00d9110011408011a7002028823a080038f024c9c8146b7f0580064449ca000d20a199dd00000c802c02b7fc002408029d5001174801008000e307e6e4804a0800bfb04dc188028260508002c35300000240bf708004e092224000a089e69b000018806cdaa570008c0883cbf000028807808b29af000028812612c46c002e0afc80006806341000dc08033350035b8801a080006708001eb0f530d001608008f900ea18801a081f205000254803602786800123f13e40028080069d00288c81ec43017c03fe02a470022e033d540016a04ef80012080169f001fd4802a080018d5102d080c808014a10c31a08030080389900dcc08064,
  0x1089c800486a4618005808001eb2babc8802009151770000288046138abc0018082cd4000e90f170006006ccd0006002e4f0007208001a500b4948328023acc017c0569bc00520417c0028e08002510c135c8066416bf800cc5037c000780816fa9001410804e080092f0374ac800c08083e700ed9c806e080009d01c640806c3d73980006c50c540006080f47f003eb080042fc688005a1cbfb4006808003a9145a6c803003d39c0096081eb7d000118805437e550001c080009d652998800c0243c0008c0802ce901355881aa6520ac02169550780256103c8c01ca080de4d0010b8804e080c25d000b6c8006042740009a080055d10d874800c03a94400300801ebb0629c4801a16d260004604f4dc0018080068503240c8042080011b0111608018080139f1bcf308078550b0000060ec8d4001a,
  0x80187d0018d88018678e58012808010e700f3e88012523964005a080326b01862080fc0836e2d0006688400073a88004e0800959009a5c804403857c004608022030ebde8806c083f57b0002a0800208c384001205ddd8004c07c7a0002415970800b40a875000960805c5101a25c802a0800abd01125081b8080042d83f240802a080078b788974802e38c250001e080016f346fd480120899cd900003080180aba80008c08005dbdabb58800608028ed048a7c8052080226705e5d880020fee4c002a08035ef045da0807e081dff5000eec802a0a39d7d00001080de8964d403d018368401da080004704c800803c0801dc500dfc8801e10e3cc000e06c3d0001e0800dcd0bdb8480c48b14cc012605b2600002036efc003c55ef740102081342d000c20807017fac000de0800047049a4c803e0f6e1800400800a67036048802cc04ff00024,
  0xa97380034628170001a08012bf001324840e02a680026408005a700c41880542d4670018608000d302026c80761c2a68000c08006c518b100802643b424007e052408000ad398240024030954006e0803161012080805808006b96fa170802408077350003d8802402064000360a5d14000c02fae4000222c118000a0801e2500ebbc800c0806ca9001a1c80e40800059080026b15621d003c59a924003e3e9d700010165f30003207de9c009a26eab800060815749000ce4803285aea801420e052c02d608039fb0374b8820008019c7000de880460800b0300aa6480080812c8f003cd480180740d4001e080038b0a8950807e0800c07001ed4803408189bf0004ec80ae080636d002e508108080107b0f786080f008002e3007d4080ce08025ab00187c804e4ef848007802d688000c0800335005d808036080009508000ad04c21d003408001fd49e06c805a,
  0x96fb18001c0809f8f00c18080363985d4006c080294708da2c80f208004fd013f5881421367640026029fa800c6089905f00008c810214c4e8004001b8580062080025700a384801e086c31100002880401cfb1800302e4fb8003c0805c0b011820801a081f29b00007c80a02f9c4c00420803e23002688803008043e700097880240800125037380808ca69e0800fc393410001c9d3cc8004a116bf404e40beb0c00386dd9a4003a17bcf8001a0801fa5001ab4802e549f4800ae08060e90065dc80a859618400080813b8b0001f4801608000b508001e702e98100300801d5d004ce08078080001d234c9080680200e0000608226df00051481f6080076d005148802a039a740012080037700fab0800c08059e30013f8802c0800955943e80800609522db000034804c08001f7435c24812c0d53540026080122300225880887dd5b800680a970a10000088090,
  0x126ff8000c01cc000052080551b02bd1c807a09af28003c0f691000060802dc7048b8480480800ae7858f44804208000df03f7708004080042d00f2b8800c080597b014d3080620800c3106c6ac8012081c0fd0001b88034080085901d760800c5d9078004208b17db00003c82060b571e7000008808201cefc0248081c5d100019c843e0802335009b98801008589e7000318807808261cd0000a8801e087bdf70000cc801a0806c83000c08803611b75400040800083022014801e028ab800562a466400600806a37005f3c80526fbdd8001a0803f7900190c8022ba4590007e34c284003e5a8b88001e45f8e4006408003970a008c80981790cc014208051f70005408018049050002408000ef0c77e880300800f0b001038802408007f7013620801808000c508004c7035e5100564a33540064084f6bd00011480360800f43359a908012282d8c00860801241003aa081f8080010703131082dc,
  0x81fe5b00026080d00ddf40000e08017bf00144480d00802ee7000e7c80241618ec002c6cc394001205e240003a080277f01ce9c801e628ad0003e11632c00760fc9780002080218506f6bc805801c88402f4080703900c02480bc080136900d54c8088034d7c00d20800b2901b5a080ae09c934900000c81d402a6fc00e6084db3f000410800a021174003223c558005a08021e500eb3c803c080006115a39c802810bbac00200cdfcff00000480840265dc00040526bc001e08008dd0df5308048080004708610080c60ff75c0098080893900debc800c0800dd301267c8024c510c40010194e14000e080de4f001d98801e080044f0046c480ba0800c6108bce880f4080016f0336908312080692f00167483f001f6d400082334bc00667ccc30007e080059f01fdd4805e080015d08004d50207490026231a04001638b50000505ba3200024,
  0x8000f10e9c8c80a867e32c05520800a75016e6880480801ec50007e8800a080c0d90007ec801a0b31b0009c08070910097888004080038b016c50802008010870505f080220a13f7900000c80d208708970000488038080001f08001f31a0429003a0800e170021cc807a040150006c0800c7779df9880160800b99238fd4809008012df00464480420800139c4c27880c0080017b034d888198081eab500061880b608001857a84bc80100800595009fcc802a08341050003488018571e48009e110794002a080b87500afa88010755c8800f045049803a20832d7d00021c80c608004b109e148809c0805215024ff0806c090f02d000018801208002771124ac808a08026050145e0802c08011a5002db880520a4c71f00000c80606ec364000e080136700125880300802fe70005a8804808009f5078a8880060eea5c00300f250c003601a080010e082144004e08004930075f8805a0800dab1e89bc80720804d2f02a0108028080010d0800137014e210080,
  0x80188f003dd0804008013070138f0807e0822f210001bc808a0836c670000c08020080d181001a80800a19cc14000805bc64002ed11900001e0964bc000e08016b506ef0880780808963003b98801608005152125748102080041b00745881d40a6c2003b41f075801fe6a257c00fc0d212c000208007eb08878080605238400006080049d00980c80129b6030003002bbb0009008002ef5734708004cd92a80002a5e59c004802adc4008e08f143b000048803808a4c570000288036087b4d9000044803a0fd6980008111818003c0800095080027710fb81001e0209cc000a080013708005cb00b8b100780807b1900a8c08014080944f002d2880280800445013e48800208011150078d4803c4e775c00160800683035a608014187ac800961ffce40042080034700e588803008249f1000088800636128c0018178e94003c08265fd000fbc80420819e0d0003b080ba,
  0x80002953112882b60ae23400862cf4e002442899680032d5124c00ae240a28004c0801f0d061ec08002d4ce0c00180805dfd00a15c801c162fcc003e08009a306b5b8808829e398000c080016701d91080240802acd02c74880a2081cf69000654800c081e2a100051c810204882801040800f9500398080480803cb503419080705abf7000c83263800078080329f003a90809c08064f1005578808e0c3b4c04580d79840054080008b02e87c8052080006108001250cb341002a6baf3c001a080a2a900d2e88010080f7810001c880545aef70002a0567fc005c99865c003a08003fb388650802cbc8028000a080146b12089480ba08003a11fe690803c080023b026d18806e02487402ec081d04d001704804a08031c3000d90803002c8d000043fab780014080226303bfc0801e2f3ddc00223d2e4000020800ae5b4454c802a2a5248000c,
  0x162b54001c0cb37c001208000df730158803c02cac0005a080015b08002b300c41500740800c83005f0c8058080451300393c80020809841003e50802e080317f088dc4805408007db00c05480060801e9501ed208018086457f0000908080088bed70000708042030b54002408154d5000b14802801c9740080829b3400a2024fb000060801069003e448016080708d003858803c08013c30b9220805c66143801e008034d3001618834818fe38034608005ab13056c80140808a6d002024800608001af6b6878815a081333d000ffc809603e47800360800b11001a94805a0800fd101ec788018082b189000a0880740800eb9647a408040069fc0003008027170302a0805008018551507c0800a080010f03aaac8014020e04007608006bb006168806808010f1008de8802a080f0f7001a9c800a0800bfb1235a080242a1ea8002a061aac00a208001330e9a00820c0811069001b28805a0801537018e2481364693380098,
  0x208be8009a01b4d4037208002bd6168908020c69590000a080142f0059f4800c037704004e0804dd700247880140807f6d005900806c0a7d280052080028d019e0c80200801087014534801008201fd0000b4812208497e3000460800c080047f0038c880163ee1340036080029308004250093f1000e04dffc00be08003d7149e688020a8cf0800421fe5b400a208191ff0000d08082026814010a02757805aa081ec7f00009c80fe08048ef0004a880283dc518001404af90003c08114b900233880100805eaf0003a8804a083a46f0000bc8034080336b06d7c480500811171000db4800408007510092c48032080011b01631080960518cc0052426e40002603599c00460c1788003eb5d3bc00160800239055a408066b2d22c001e02b33800180952423000018802408035dd06d2c08072055704003e080568901d560813607d85c0476375608023a,
  0x2176e0008618d36c0006292c280232100009517c10c80da19375001c60233f401500800a3107d06481ce0804e9501f03880920801639000c7c8052084c60000808145f900013080420b012c000a04dd1800e008004ff03b0488006092b1a7000034803c1074d4002e3c0528009601aacc001808002234de9ec802c080083f0b9714802a080b2c30061d080340800c4102af1880660802285002b44801805f6c4003e080307d068470800c08028f70045f8800a0476340014d417cc006c158aec005e0878c110000488044019f400250cf91e000e4082ab3500040882a8119a88004c08002c501a19080aa5522cc00240807ced003154800a084b86f0000c0800e44a86c0006080588d003d58807c080008908001196445e10074081db21000088803a080063d4e71ac803052bf84007208001fd2a1500803808000a7080013709457100188f5d2002980809c5f00b6108074,
  0x6c9180276ddad8c02d8080028d073c0c815608116030008e080940809cbb000dc8807a633a34005ea3b318002a0802e250206ac80cc6d3dc4002c131a1c000a216090000c080017f035fe880782ef608000c080285b01daf08044a1c048000c2744b000100800065c4173080021f0004001ea763900022080024b01e63c808608028210028c08010080016746f560801a20a044003a0d87c8007a04c61c05f409d384f00001c80281e5bbc0054080250108348480c8080c80300468480041aa774000808004070dd504801c083358f00039c80ce02fa28013e034c5400a60800989463e6080920800cfb00136c80100800ed10e6fdc8002080016102ce28803a08001b720b6ec807a074bf0001c03847800360800a49003c6c80180806b0f0086f4803e080019900a960805442315800287382e8001808082f90005b88006034fec0006,
  0xa9a484011c2caafc0054080121f002114800a01c7580048080384b000708805c080001d190900807e0dcb4c005232f0a000180809409001050800e2a3b440028085d0fd0001d480060429d800120802c93003abc801e0714180048080289f0b8848803608000e507d88c802c080188f0017a48030257254005a08014750098308066078c04010010f4ac02a2083733700016080302d84800022064b24003817c80c058e08012b5002870806a083e389000534800c0800a8126b4348018080137b0075b4804e7f7d4800300803b59014a78800808c60c700003880b84636980008620368003c08001c1009fb08028080156b013ec0802c0800b9900f5388036082ad1f00010c800c06adec001c08002d70800679007825000e0e5a5000e801d1c0002408002ab0139988062c099d400240801dc50399dc80ee165510006204ae84003c03d41400d6,
  0x800bfb00ef8880140803d33006f40807ca0d6e80008ae5c3800ac0800c07a40160809601afdc0164149c5404b0084ecc00280801f7b01359c802008086c30010c4806c03cc44007208001b734dcc080760ffad400080800269028a3c803a969270002408002930e07d880c6080009d08000b5d396ed002408005d100849c80c841752c00400800e1d02964c801e0800779127c6880120800449005154802a0877629000030801eafe4bc001a0802d1f015c808024080135700a418801e0810073002e8480300809f89003184803a025f08006601c734000608000fb0d28108054ba9b28006205dbec001608af93f000018807e081f49f00008480ae0827343000060800808fd17b000050802202cf7c003008cbbc003208024dd0009588024488300006a0807bf100b2bc804e081030000c0b3988005404a07000a41cf61801d2047ab401760800025080010d61b80901de,
  0x802e07000d14802408002c500b8ec80440a4fa4006439fa5c00180800a617af40c80d27a48700066080001d08000350c04bd008c08030df003a7c84c2080382100afb8800c7304500120080813b00133080060605840064080286702f34c807805870400d8a084d4004e01c9e00012080b6e1004ca480620806c73000788800a170694009808098830009ec80460818f3b000258804e04cc8c00c210fd48001c08000590359d0800808015c5000d0080cc04a82800246250600046b65fd400486e6d9c006808af9a30000ac824c080561702e20481a208030ef079248819408008f9186490802801a160002c080016710e1e88036039e84000a080892d004338806298a3640046027ee8008602c564006008eafc1000064803a06cbe80006080618700075c804201a65801e8c44c98005a4d30a401540879e4000c0b7354001e,
  0x800283792c64803491f70402ae0437f0010608b4b5d00003c8066082bd7b0004f88312085c6bf0002ac800208000df09a15080d20800e1d04a344800c08082310027948028234da40066c888780006082c7a1000294801808006111d40b4801e02f8e00026b9ad6400d80800b8d010e5c800608006170039288040469008001a080095f1c7b84800608005d503338880944c25100078057600005a19b30c000208021d7001d388018042ff80004080065b009e10804a6fb5fc000a05da0801860805e2700a494800880686c006608000bf080031d03388100965c720c04980805ae501137481b008113510002e480cc01f034008809bf64002008001a3010534801c0800175022b3c803e185bb8001c080009d032eb0804a92650400b80e97e4004208008216fe178803609332400020e3008009419b990004a094a6c006406582c000c,
  0x365c4002c09c6a6300001c808808468400c80800fd300517c800a0800ec34ba8c0803e12a63c000c082de03000134803a149f580024080017f0a62f0809c0801db30b947880140805381012550802408008ad007e68800c31ee50001c08007554b0ac880200846d59000188806c09f5600040080010708001af011461001e08108f50005c48024080067f062214803e0241a0008a686834004e0805e21000a90814230995405c04c247c005a08002a109ac8881e008010b1042878801c08001993e7600803e1617c4004e024ab8001c08055e7022ad080180804b310004808012161e4400124d08f8000e366824005808028510010a48018025f5c00360843900020229cf0000a0800239013ac480fe080016700ce808006080472901e1f4800408000710b144480180804f6303254480600b55e4001a086e480126533a74018c1fe80c0012089004f0000408066,
  0xcb35800486d4e9800060808db5005fdc827e08006a3002660835e0ae114006608001d300dd88800801a06800545635a00046843e0400cc08105670001448024067e0c001a3c3200002a6930a400a208000c703447880120383140028080004f0302c4809e08000df3372c8822002b668000e03440c00243c07dc001063c2ac002a08025bd02a66080d223ef2c016a09e3c4d000008819608007ed00d854833e0ca580000c080057700d6588010080028329b098802c055db0008208000493af8fc808a0fe088002c0800097080014b1436810028080026b009090800e19c53400161abf080014049840000a144f24002c08024cd00477480721d9f50008808000e90800257027de10030080052900810080500816465001520803a091782f00003c815c2ce04407f808130e100045c807208003050214e0801a0c919c005a08027c50025288016,
  0x88f53700002c800608000ad08001610177c900be08000950e2c5c80689ffb6c01201ad05c026808eb24004201a98800b009008801f8064a380010025d280018083ec4b000048800808036b9006b7880122815f40004096234003008334630000848060464b74000c0805d1700dc8c80120801b0500af2080180802e6f008970804e080125300297c800e5ef2380004080103f0c795080561597cc032e080020b5304188048204b5800969d1a84000204f3e80010081b181000108801a0801f7b04f2c4824a5b9c800008083182f0005308040080632f000570807e080154926d63c80180831d4500024c814008000b384f50c8010080555b0023c4805609db8cb000008802408fe743000050807802bfc0000a150a2c0080187f94002863dc8c02720811821002c78801c552cc0002607c90c004608098f50007088044073ee00018080033773bf7080dc,
  0xe091800780821a3f0000e881620b6164013808006fb02075c80a808006170d61d480060800a3900f0f880ba0853f1500005c800408011a7007eb480c045afec002037090c00282098bc006e080033b00bd20802808008f91f3d10801a08042dd0007dc801044999400d8080078d22b4ec805c0805083000914805808604a900003c80480818eab00009c8092207d1000be080a39f007c2c805a0800167018c00818805f4100030087650001608000bf0175d48036099d24f000018807e0811939000fb4804e083482f000120802a08009c7492c6c81ca082528b0006c8849c0800185080048b0108c1001a03a454001e08024790037108076080002f094ca480782a1a04008c0b5634004808015910df06c80400803f4100f90c8002502fa8001c10001251302f0805408069d30031f8803830ad78003408463450000f08090086c1c1000030800e2ca45400100804ac303e2a48024080063dc32e2c802c080022301738c8168,
  0x8000d31e68c4807a086bb2700004080101b59a00048080024b6cdef080723e5d1c002440644c003c080013d05b5cc800e0379700042080269b00878c8058080993d00915c803e0803ebf0028a080d008021d702700080e60809bcb005f54806a1cf9200096080541902dcb4816e722bf8002c083c2ef0001008030040de00012083ae1900071c801c04ec5400480e372404b2080047f0fd2d080e2377d54002c22942c003402a444004a3ef8b80018080106900a838800a0800b5d001c44805a0800ce508b140803c08609170001c880440803e110010408030080052f002de0802208008e900561c80500836545000304802804be34003c083ca2500005480380ea0ac004204304000067f09540052080031d109b3080561ffd6c001e0800397046bf8c0467b37ec00b6243a10000a60857405000564140004080189d0014c480300806155006e7c8056,
  0x9528c000208000c108001b10398c9000a62b0ec003c080179b001e3c8054083600d0001ec808a084cce700006080060b6dcc0074080038f00ae0480605024a401025adfb8007208017b90023ec804608037d500d7b8804ed5dd4c0002232f8800120a093cf000014803c06d90c001c0473ac004a080856d003e90800a08003a101bc8480aa021bc8001c0a23f003d40fffc802b2080121f01b454800a08059e900e1f080480811015002ca08014080045500522880ba15fa84001e0800bfb00684880060800bc303f8b480a6038c7000204c7dd0002808006a1005d608006081a3cb00015c8020080091d17983c80220800f53003450803c080003b06bad880080a0efd300000880600805fc50164a880180800a9f0037b881fc033ea000e0267920020808003e5088a7080062097840156092a7a700001880500b1755d000008801e080a32b0005cc833607e6b0001808002f90061608016,
  0x7b34c00724cb0b8002adcbb140076ae94c8001a588a8400b40e8e14007c0801b550aef6c803c0800e87035a9c806003759c0002081e2d10000c88016106584001e717f30003e18ea74003a080121f08004080b00815e3b0000e0831208007737fcaa480fa08010bb006ee880e608407c90000ac816c57b424029a180000b2137b080680802c23008ba080a0358b60004a631094003a080009508001fd01abf9003e0814243001f4c80640825f930001748032085391b0001308016083561b0000548042081e45d000f0080020a682c000c81967c001008006070c4be480020801bd90091408010080690b0139e0803208062530048ec80160fcf30006c08054610119888048082deef00016880da02575c0180080410b00097c82d60800241074fd884ba08023090052d4801a07f160000a086eebb0000fc8018086304000205cf08002803130800120809a57000444803c,
  0x800257031124802422cc0400785cf1c400100800b11005c1c803208003c700587080220807d450002048042080005306d0388078053ef8001805f8f8006008017a50016f881ca90413c02980f4dac01e00803413001e6c80b008000ad30e41c804808009a3001d748036085189500003880060852640078080ed5b0002bc805809eae3500000c803608001a50c735080784da36000f011e380015617bbcc002c092f0b3000044806008001f702a58c80060802abb09fb50805e0802149002b8c80865ff878000a0847d6b0000cc8020945d04002a08003550816408006030c44004c080134f000fcc818c080065309090c802008022bd001ed4859808038e100087c80121d08b0000608096fd001a4c805c205094006409fc54003208001a500dc008018020c5000300800d137611108066080127920104c8012080005908000dfde0e810016080151105703c804a0800b23003dc0801608128d7000dd48044,
  0x2f4180014080015d080046300b4a100660223fc019608000b508001f3056a4903da0801655038044801e18395800221ca874000c08067bd000d5c803e044aa0002a0800565025a0c8012c7b6e80006080388f00c6dc8004080035b019c148014080006102a82480120810d3f00039880520804c57000f54812208001a3a3ec2080760802fdd000a14803c080050b006324805c081cd9b0009448030080191b080d04828e68b6a80024032500000a08007b50f1194801e0f0870021c08010a30c4e78801408fb90b0000508022034f5c001a9ebee800580856ad30002b880780366d802ae080e4a9000bb480d6080006b053a90806e0805c39020b0480180b8aa2d00000480700835099000264801a385130001c403638003e0801c2d00080c806c0801aab00374c807e3fc06801c606657c00180800e755b071c8002080150b19293880180800371016108805a08007e1515a6481860894c80082234e940014,
  0x999618001a0800a13004b5c804c072534000e080050900344080280800a2162feb0802c08071f5001328801c066c60003e08428400ca080683b004e30802c04e3f8002a067b7400840224cc0052080085f00ed78800e413024000a0801aff00190880240804207001f80803008b81ed000060804e2120640026084f1bf0000b88010080273708e158806808052e500116880d22bd5ac05400800ce5002704810c062a840012080017b0db138807e08002a5080046300ed850018080f7f1003fe48020080105100206c807008001c92186f48008a8faac001eaf75300004080c5a10004f880180804ed7000b8880c818a238000a0b3d84005c0801ac9000c94801e08006d304808080962d611c0036029d68003a080534103501c80e4b9e95c01403f104c005a0801343065338805801a4d8006608029d50dbf248026080089f01a4b08018036680018c0800ffb03e8888070,
  0x8052a5001c60800608000b33f0fc48046028f6800804055f8007609ea840068080206302bf7c80ba21e4b800900800be900236880f68e790c056e0801d350a70d0819206227400600801e2f06f4748032080325d0004b8800a080094900357c803608001d301b888800c0fd950003c0b6118001e151ee4000e0250c000660201340012d7a4d00046272ebc0068b7b53c001612b028005a1602cc003c08000b3080025f11546500120af15800420800cc70b4b34805c0803bd100517c801e080077900370080120a570400420802f05000698806c13a08000480800137047e30805808003f100ffc0803007e72000a80b4e7000e608083dd0009ac8060080391d053cd4818c08002f5017a34828e0803517022190824c081f6250002d880640803aa9000810801e0812c2f00141c802408001258f097c807226245800a80800b1b04e8b8802a566fc4001e,
  0x454914003cd59b4c000c080661d00039c83da4b7df0012053d05001680800455122120800a2648940024b1c4a4004294bd80005a08b15d700003c804a021a18000a081e3a9000c54804a6cfd7000349c8538002a0ab116700000c802a080017b0136808012081d58100084c803ed2362000040593b800360683dc00020800dd3001af880880543a8000c081f6ed000240801e080029306636c80200c0f28500000480780a48ac001008000a702f97c80305789340122080107b001ff0810008005b300639081da08001f30308c480380800c2f0bc05480580802cdb0006b480840802c0f060e7c808a045ea0019853e17000f20800a39002164801203fe0800cc053dd000ee080549d008acc801e083054b0001c88050080019901ee18807801f9b801660801a17006dec802a080417b002178801e0817a0100054c802608002ab084d0080220801edd0008c4800e,
  0x8008830040c8802621e774000a08043c700070880500805b490002a8800c6ae4900166080004705cf1c80149b2bac002a0806dcd00aa38800c08365f3000130808a080251302a3d4802a08f1615000038802212bbbc00360803d9101d568801a2723cc000a080545f022110802c242018000a04f9a4005a0800347045390801e080142102121c808c57618400100aa227500000c80380449140100080154902925c801e0800301029e508030080a300158080067f03f880820417193802703331d80312083c4030001ac806608008e92e407880040d51e00030020dc0001208077ef0003fc803c02673c0054083b33300063c80180809af30024fc80320800773222128800c70a030001e0801d6901061c800a080004908004bd05be01009608035e700a80c800815a2f400a608000e9299c88804e8c5ee400080803ae500ddcc801e08013492154d0805e0aa8fc900000c804404193c01cc,
  0x895db8007ed643f400f003e10c005c080335f00214c801e08007e1d1dda881482025d803ec08020b903b7a082680801b5501c2f080360ad25c001e0802dc70005b880260c0ce0d000004801009d5b4003e080260509484080280800137080022304029100aa08044650024f4803c0808131001234806c9ea65c00182f036c006402499c0164080015d016334806a08fdf3f0000188030089804d000048801e0e9ab4000c080355100081c802c234dcc001608007731f4a00802603533c00100800b230014f48044082388d0000ac806c08be3f100001480120814b8500139080100800977007bf0803808001cf64898080760801e0b0921cc807e034ea800260801bc500542c808202ec380008080085901c408804062f9b800560278bc03cc08001993feaac80160831a63000738802c080006702a7f080be0811c7700015c842e0485c8006001c7a8002e080107b494274801e3f0840000c,
  0xe2178010829690802bc7173f00044083a1930005c880480802821092668804c0809d01001bc0800608002c5009ad480382cfc2c000a08006490064508018080011b46860080740800709003bd880e80800be90e527882be0800aab30398480320824a51000fb88010080cf3b0020588020080042d005998801208030d7017f84807606e658002408072c7004b3080141920880076080042509203480306172a4005a080c4c9000528804432810003ba01c45c001c080014b1353e4807808beeaf00003c806808008e97153b4808801d9340098080425b02fc54806c08176f500026c80583ef304001834e5dc009208014b70032a8802e0801ff301590c802c0800ceb01213c813208029e300056080780801c9901acb081fe081ca690019fc80408c91e400240ddebc0032080b90300099880281d9208013a0800a21027adc80c0c4a7d4002807bffc003c0c5cc400361d1b70003c,
  0x80811d00036080144f2d7800c6080013d3e730480340801c1300c1a4807e080d4dd00016880720804b430140f481aa0c72900048080125300480080384600d000161e2db4004a1a7c70001008004692139f0809e01dec401e60800e59560618802e795504003c0800b511fef3c82ac08017332a3ad481d00806ffd0009bc80180bafff1000004801e102530004c08020270012d88018039df80014071a8000700844e1f00006080260801d990012dc800c027dfc001e080058f137300806008082f100fdc0803a0810e6500015c81fa0804553010358819e01a45c001008033ad0062c4805408000ad08001cd063cfd002a080013d116e8080304c59600024080298f0c07c8806eb4988401988de93c01c0080015d04b5dc80664df28000320803ba700592c80a0083b5c00420800617bc6478801a083fbc00d828e40c003a0800bfb573600805a033ad4002a08e4b80080,
  0xe5074021c08000c571a1ec800208232e7000da8800a08004d503531c802a084648f0000c0800e6cfa54006453b6d400020800bfb001d38825cb5026001983133b001e60800e0900168c8002343820004e14a61c001e3972c8005a0805bf301f12c80425f9690009a08007ed4e4c5c805608002a1007250801e041054000654b8480022080150b02c79c805a08237970006f08074080b9150007a88052081ebe9000114802003356c01082fb39c00ac08000e301ffa4808002063c001608007cf005550802c70a708004009dc22d000018807a08112e50019dc81bc7fe5fc01da0800e7503ae2880b40cec50019e03e38401d4163c9400640801d1b08f0ac8030080024108002cf00c00d0024c50eec001808000590667d4802a0808bff0027d8803c080019106342080300800ae506fd80803c080043f0705488084080007f08000c5ce8b010054080ed550002b8801a08006110113148022,
  0x9591d00010080003b080043f03e431005008195bb00241080120800a81004ab4802a0b6ab8007e08b37c500008c80ca080017b067f088368081cf01000098805a080036d542bcc82340804b3b0004cc802804ddcc004203d908003c08004ff021810802c080253100b618804025858800a8080096b031038804a08003df022da480280a57b2100000c803c0800c9501b18c8012195e5800c01ac5f8005acd51ec002c273ab400541c135c001c082c97d0001a480c808d9dc02320802267002628827c08037c9007110804a0801ebb152654801e0800bcb09cac080300802bcd01e0a0803a1100ac00360ee500003e10000d304f874804e057478035a08001e7026cb4802804653c000e080064d149cd88010080003d08000b50630d9002608040eb0019fc801038bc2c0014083c7a5000124801c200ab4003064a7e4001409a0615000014800a08000652592c080120802e850661a4808c9527bc0250,
  0x141880003a08049970097a480121734a800243044a0005608046d3001edc801608d5e230000188024d94280000c081196b00052880660dfeb4004851342c01d00621640190086794f0000fc801801cc2c003e0800101060620814e02f1b4000c080ab0d00a80c808a083a9b1000408819208010e701442481400b3dbc029e080375d02c088803c080139316d280803e30731c000c322de4001c086967300006c800208001e7bcb730803008002830265f0801608b1f40080293be4001e59fb48007e3266140046033c60008646f15c005a0821c2b0002e0831c080018d01087880b4b5d7000006082626d0001748062080cea70079f0800a02c46c002a0802b270029588050081c14b0017f88078081a69f000278802408003730d68d080e83220e000300801369012840805408033250184c88044102310021c080a98b00029880100800ddb2d6e888014,
  0x803e0f0042d4802e01d1a8001e3b3964003808001b101f1bc807c0800f431048a480ec08001f308d25c8046191c70001e639f0c017a02c940023a0267e400ea0800ffd01693880320805f9900fafc806008000530b59e481ba0398a0023a1067c400fc2335140014a4b894000c44631400225ffc70001a08069c500127c80180802d9d008d1480042683d4003e08008bf02ac98804e06f28c00101849ec0054081c64500041480562747d800100800259819108803806ae280018083071b0000888046099e7c00a8080259301e3b48026022790010e08003f12789cc8426863278005a0809c01000224803c0ae55c004c0806dc300033c81220831a770001a080fc3227d8000c08006412b9f7080b2080047f8bfa4c8084088108f00002480080942cc300001481b082fdb400160551e8000608005c903f534800805df140036,
  0x8be30400280800fe922734c80320663500046083f6fd00012c801873746c0008287d04003a021cf000840312a800140e08a0003a0801fbb0a1a54801417ee040030081543f00023c80880400a40032b298100010a41c3000180ea2a0012c0814801002658805408010851a4420809c05f3b80024080007f08001fd057c61005405a468001209bace100000c8024080524b002484804a0801625001318802e08017950199148750080002b073cbc80023429c8003408074890003f0804a1916840006081ca15001c908006077eac00160803ed70003a8805a02da44007403c40c00160800e3b01f950801208057af00125480540c4aac005c0cd9b400363a718000402e5f00001a44be6400a608002691813808018080007f06fc30803c0808a85000498809220c26c022e20b91800066421f400045e4bd40038,
  0x80221b003d488006313864001c0800b3f1a0fac802a0ad9d000080811fe3000400802a4310fc007025ab740030080b1a900210c803cdaad2c006601a5980750b6b1e800120349ec00780800e9b00270c800608395ff000048807a064ec4001608004c701e5b88030080023317d4c880123fac7400200800d8101688c803ad249b0003208009a3016eac8018080051501acec801e17e4c00168654250002e080222100a9bc801e35cf88003e08dd191000014802a0804a39000bc8800c081a3b9000610801e080800f00020c801208009c798ba90800c08bc3e7000038800424fd5000180801f0f002f408044576868001e08000a717569c801e080f455000140800475f528019e03239400d408008270304e4826a08009850443808114080142f00be1882047cf7900252080048b04249480420802b7b0a6dd8800c08177df001550801c0800fbb14fc5880300800cb9622968807a,
  0x80cf6100329881cc05a2a000c6080025f00cc2484a608000f101ae78803408004550460e0808a0801525300ffc801e08030670006908020080566b003d10804208053b9002c14802a08189c1000118802a024ebc00061554580016080240b003cb4805008156bb00314c801808000a708000ef017ec500180801dd70d210c805409f494001608015c50058c8804a08001c1142f348070080bc41000834801e1039980036031d040012080008b0479b8802608004b1009ac48036080038b40c120802408d33ed0000288126080082300a43c802e17ab1001620802be7098c348018121764002008075a10027ec8028081a740002080051b003c9880764c2e9401b6080010101d0d080fe080c40100014c83300803a6300d60480ea080118d001160806608064db0183ec801c0803b0304a46c803c08016ed025284802a086d0f900003080ae08025970cf234810a4906a000600805ca70073a0803a080071308007cf002c1d005408128bf000cfc80d40800cb90023fc805a,
  0x2eda00036080059f00f864806e0811227000178807e0a010c00460800935018cf080240800d3d3f63a8800801f058007008280c70009d8800253d404008e08000710800329061b7900441417900042080a3db00074c802808153c50033fc8002a9427800667e1064003401e414001408008f504f15480e208002a10a0668830c080120d00d3e085b408000fb08001850100b90004080e8a90023d0805413b5b80014080004714c2a0801e08009e301143480360e8ee8000a080210d016a04806208007d311de6080120803f0d00416c80400559bc002a01ebe800aa08009892925ec801c0810f3300018c8012081b0b3000438805008014cb100298803008000c505c24880160800be9029a54800865f7dc0040162c3c003808003dfa980048022027e580060268c680036a38f240062080017b0691b880340802653003f90802006629000720275a4011e305e500162080207d010974804a,
  0x80767300e100800815a0300028131e20000c083a18003608363790000548036034f5000d20800ed501bda480680800d3d0019ac80280837e05000534800c6980f4009c0ad91c016203a7b8008ab4cc8402d019380c007e0d9e7801440801181499e6083900803bc303fa808014b3aa1800065ac56c003c26b04c002a080025912d280800c8a147800286c718800360382ec00020819c130000c8803a410f4c0056080e005002d88801208337870000d4800a081ade3000750803c080083300af088008087d93500011880b2080016f017dfc8086080022d4211c8804845c41800220800e1d0b96c4802c080071f04f0b4800608013d5075220804223809400368c5a9000900800af3004af0840e5da7140070082181700009c825a19d92000dc03e988000e04ed8400343197dc00c608000ef1819688090790548000c,
  0x8010f30016ec82d61c36680042d9899c000208095f9010df0801c08003e502b45880360806949000cfc80089c986c000c090a3d700002c80600804735000c44809008045c70017b4808827117c004a0801e13001120800a09a795900000c803209c4580022080044300bae4800e0801b9d0009c8801625bbf4000608000611111b080780801d710794a08030102cc0006e027fbc002a66c0b0008e080036d08cf7c80740c9d1c025e021e90050a0329a4007e080555100f8c08004080008908000bf028069001a080d0c1000a64802808179e3000ce4802c0800161080028308988500600803c1700d7148022080e62900076880562fc3440030080d6c300703c806a0915480014231290002e08aad40072395f10001e32681400060801dd7001428803608001fd71d33c8024080010f059e5c801e033b5800125e2e3400d2213870002a0801bf700182480086dbefc0016,
  0x803929004de8808c093f20001c08011f500118884b62a74f4013a080052f007718801e08006410babcc803a08033c10018d880e0021b48000a081172f0001ec8032080637f0011e0807e2e7d2c000a080febd0002d0800e0800cf1022994800a0804a570347a08092596a64006c7aee94002e0802fcf001e188096080058f168abc80920885bcb000028816c391ce000680800d55002dd08022080dc85000b4c803e08216310000b080120801ca301d2b4803a0804261010f6880500831ff70000c8801e41102c00460800043139c50803c0ed198005a590574019e4038480078d08348007e080275300e1b482e40813c69000b548004080aceb0021cc80aa08018fd0009f8806c085c389000100804605b5b4010a36d6600118080073702343081b8140740005a0801cb7000a7c801809855400341561a400500801de1004d24802808001a3018e4c801208019fd056ca08014085d869000148824a,
  0x35dcc007809156b500003c80aecfd0b000cc0e1648000212370c001c0800bf524f17480207a452c001c28d6040014080ec7b0001e480101897d400ec080f25f0009c4801c08002813d521c8002080548f007fa8802802e428002c0808d010004008024165c3801540be4100020080276b0053b082fe08a8ac00c806fb74005a080002b43ce1080360811129004fcc801c080100f00111c804e08072f500e73080ce916d2c039c08002a100f944800428713c00304d2d940122080014b01441080d20802fb300b64480220800d8b022ab88012084b1af00015c8012080b2150001e080080800a63962810806401bc78001a080058108ba6c801805ff54002e0801a23000888803608001b108004fd01c3ed005423fea4004e0350e80050080055d037a7880400728280030097ccf500001881fa08003052025948130aa187c001e0800293044538801e08048a10006fc802a,
  0x80022d0c79e0802008bd5f50000a080300801949000b00801e084bda500004c80340800067311f6480266e72f0008e080081501cf5c800814b24c009a080241700075080085f46a000040801a2d002868801e24a524003c080036d068694806808021490030c4809008121d900011c80f6080241903ee78802e031194002c0804d050352cc8252081cfbd0006508456074b84013840b124002e0800edb057828801208003a100a9a4806637a208002604f1cc0028084a1e9000324802a1279380080098ba800281b952800140802da1000560802210c35c007a394348007808657d1000038803a06e7cc00020de740000a08001c9273aec805a080043f12b5988036343b84007808001cd00b13c800208003d133fba8801c08030a90007e0806e0806887003cbc81ba08002950179d08062404c44004608001df016ec080ced32b0c000a08006fd0027f081b630d31402c4,
  0x84fe8f0001b082780801c2701d4e08004091d19d0000188002039b84002205e590009c080871f00070880140895d000640800b5700142880a408062950259a0801208024af004fac804c080011b02ab4c8156080028d46eee8801e0822f07000ce480e00807f630003c4802408038cf02443c8012080b107006790805a163afc0216080115900b8f082686f0960009808000f10eab50801c084d61d00004881820801bf706d444811e0324d800cc1372e0000808034e10028d0800608002b327add4800c081d2cf0001f48036081c4bf00038080420aeca4000a0f241800900800175080017b10c069005454c8a000501b268000187a65d0007069549000aa04297400c41f179c002a08001c13e6f40803e143f4400426007c0023408188a700090880ee01d88c006c0816d17001c5c805a08289cd0000f081e20800f0751066481de080137b003ed080780800599306600800e080006503680c8022,
  0x8006070122b880560240a40018080170f1f6cfc801c0800139409d94804408284d70001048034b118e40012252c90000808001fd080040702956100100800e710414008024037fc800440b14f00010080020b3dd3708072084c94f00006c8020080433701016c808a2e5d18007c01f1a0006c080249b095bc880720806fbb00063c84b80c849cf0000048016080881b0008b8801a080669700085c80540803b9b007394841408092870021a4804208004813b6b00805e1bad1c000e0804b65006848803a0e36ac00440806191000a54800a08012370010c8803c080007127a7a08014034f480010b7802800260e00540010078204003c0800dd3007e6c8006057408005608000c1080015d03382500040801fe700f144801808001df0e8e8480ba2e58d0003005c610005604b63402f802877c002c881bdc007e05e540016008001e7058200801208003370f8d9c804848b99400de,
  0x80383503030c803c080009702910c802c080477d0071bc802208005f306b1d8803808007eb029878803c029ba0002a08004a92366448052b2285800200605d800603dc6880064080251901d6a0801e10cdf402c4080006d080031d034fa500c804042c0082080a11100580882184d36f800949ad91002460801d350035c4805615cb3800040a52700140097410f00001080cc058078001e080392900089c80100862ec00560862743000190801808021af01672080a80801607000bf0806408002090c6f78801a2df74c002e472d5800180815a0d001c08800c041eb0001208005bf0cd4dc804a08001391178688024aa9450009002ea3002a00807957000df080a608001eb00af8c840a0802e19005f30803a0800e1d04cecc802a0643380026080111500650c80e8080236300171c80180800059c5eac480ba080047f005328803651413400b010b08c0010080c88f00021c8072,
  0x14bb70000602265400180802a97002a74801c08002f9143c64806e8ad9000030080c92f00482080e80800029080003522713100a2080079d14816480081490ec0016113b50002608001cd029edc8630090d4c002888c7c4001207a4f00012324984003014d42c0002094cb630000288052c24b1c001e0f77b800f222fb1c0270026a44002244d3c00078cd57b0001e029fdc0006908898000c08004cd007710801e933b04002a027a20002608005e7176b6480284aed7c003e0a7fccb00000880b4080028748d360800c092698006c94ee500106080022d08005d500eba500ba0802add000c30813808009070199808038080068501e5308048080184900758080e808001d3080082700a711049208008dbc540e481c80485dc002a08e0f800028d3d4c0012080f96d000280803634dc54007e0a8bd800121b3cd4004c,
  0x8127b7000bd4802e080004f5b33688054080a5dd0002a080146e102801b002a448016c029a00028e69df74001e0806a4b0079c88020722c6800060802173002d8c807c0800a7b00528c8026083857b000158810e8489440034080061f06f15c80263f68d8001608012bf00108c80c8080010dcba2a480d833b6fc001cc4efe400b0080025702f614805a0807033000fd0806a04d9f40098083c8410005e4804e080143b00d7508040080d1950003f0805a08000d346efe4801a02aaa800362a8134005e08027550281a080dec687fc00a408007f700352c800459109c02cc0805db9000704833c081217500016c800655eb48005408093b500a970802808006fb006b40802a080cad900240c800608101c9001c20808604d4d4000a080098593b7c08216084ebd100008481380863dc300021c80260801d69190ef880180e3ab8005a0804f4900ab948030090ee090000148076cfd158002c,
  0x80bcab00549c801e080004305550080500e326000120803b7b0008a4805a080020b08004c100a29900182fe7d8003a080a9a30005648008084dc750002cc804608016f900fe28800c0800067085890804a0423bc004c01a2d400c208004d51d24808030069f20001c08001fd04e138801201a4fc006e0800a3d01ad988052037a64002a080658f00123083c04192b000aa080092f074d14804e08000950800137095d81002808000bf080020b0d5931000c080026b06e92881460336d402680800be902b9ec81dca0733c001c16bc9c00360c5a600044b68c58005a355a0c002808000c101b60c8012080078b00d650801a0b9afe700000480120802593000bd8800c08013df2699c080240800cb30011a88022080006d080008305177500440802f450062b4803a08037750017e8803008009ad030588803808008f50038c8840208cd1c900008c800c5e8e5c001c288da4001e0810da7002aa8803602cf1c00060880e0003e,
  0x802ec1001fe08068c7b1300028088b3310000c080380234b00012674c840034080337f0014dc80a40800c11142d44803654a570006402d37800ba023ae4000808007cd004dd480480a8adc001e048bf80010083aff300052880201d0d9800a008f42eb0000188048080188500d15880e008017f303666881800805ea5006128815c0800c0b00b95080b4023848034846cf580108080443f00c74880760807dad00557480260805cc9002f30800a0724d4000844234c00400802b130016a480060ebf20001a068e54003a0807d0300d2188006024204001e080024b055e30803824c3800012084ef5b00004481240801d21004cd4805607ae180016080404301dd8480120800e21063588800c0800ed50a560080564492fc0064080833f00027c8084080035f01f20c8158138dac0562048930021e5df8140022371cd0002408001f303bce88006,
  0x80004f080007f2d4bf1001e62a444001897533c011c15e36c000c08010031cf19c80280800649187be48086030ad8006a083f7c009e035738002808001a30cf7988002742d2c005a1908200084083e31b000158805808043af0008e880c0080017f1d6f88841a0830e230001bc83bc080a427001114806a080010d08001af06d789009c08021dd01167080500808c99000eb0801208021a100836c8004301a7c000808000650893b480b2023d3000240fb1180014080467b00cf408072081b4a30003ec800c0242fc0040080079d008c04801a080134f1d15508094080ef450002b8803e080a7ab001054803608001617d4a0080280800089b81d90800e080097700662c80640493140090080629f018654807808165e500057c805652883002d40fa8a8040809f288007e0800f4704976480440800b11134ce4802a025580009a080368f009a448006080038f758640800e03872c00c604b2d8001c,
  0x8073c1000f408012921ee4002408e44400340e80bc00303f5c1c00060cbd0000120b5b3c00b44d1b040096284ef8000802186800180801877007348802e0817dfd002544806201cbf8001606eeec02700800a9300345c8212081c6750008c8804e06bd5c0100d33eb400500502b400107294140234656ff40126081fb3d000fa88050afff48002a081a93f00151c80c408000c7090e3480028ccc08003c01a41000060801ef700088c801e080038b080045d00a9190042081907b0003a4801e080006508001eb2fc0c9001e0858af9000214801001d75400180800c89008e5c8024895e54000806947c01240940e6900003c80b60554f000a008005d10143d081e80812c13000a0082140801bd700a90880b00800f47291ae8803c080009d23380080a0082d94d00024081940801d9f16fb68813c1cf6e0000c68f1780012080080f088314802a,
  0x350e9c002e1b3318008408006df100d1080080807e2f00068080ca4088dc006608008a50089a08008080f911001c708036092b3c000408005d100c1a480540841dd30000e4801e1ec88800020808f83001dd4800617937800462fc1b40104286ff4004e6cbde8007c0800a2130df80801a080a5d3006754804008078d90002dc800c080004783060480120800d0f4ccf5080080800029082280801e0800f4f0017fc80964af58800d6cfa3bc001202e27800660800907691254801210c9c8006e050c14000c083248500010c80180823f6f000ff480780800c250a9784800c046294007c0802d61001d0481ac082b1110000d4809608004cd424a3083a8436d6000cc6649d8013857e6c801128e94040038bab52400100858b6700003c803c08009590078b48018092ff490000248030759b34005a0800107725e388030324c18003c08012bf00f2d08068,
  0x82c8c30005808360080015b04b4c080280801d41004770807457818800340ae4200020080013903d4e08046080178d0016a48002080a3a5002590800407255800180800e090046f88050080009d02c758800cb0c32000101692c0002c06e2e800040800d1f001f20812203e2fc0004080010d0339cc800c2b6a7c00780801c8d015a5c85a601f2c00134179bd802320800209048e04800e1a45f8003a0807d3900c80480ce04c0e80004147fc000140800373049e98804e080387d017ad4803a049c680024080007123de4080440295e8006a08001e7037ca480380a65bc00945170140012080004f269c888014172280004008000c5c82b008038253a50005e08240fd0006e4801e08007d303d2a8803c85cce000300808ec7003e4080d8cba81006a408002f51574c8800601cf9c002803ec64003c05820c0056080085f298358802a,
  0x82672b000084809c081144900017480a2080ca69001fe080080885d0002e0826eaf00009c801a074cc0000cb54878004808001e70c2c988012252cac038ea36968025403893001440a90a8001236e32c007c081ccd50009fc807e080028318aa10802c08057d10013b88046080014b053244807e08024df086b5081340800925297808804c6e2b900024080010d463ea88032073e74008a08005514d84508048080018d7adbe080ac0800e3b0193f8807e67dc7c000c18e7b400182c844c004a1fc030001001a07000182444a0003e54b38400400da97c003c0804bb30007a4807e2672d0015c0818eb70005b8803c64734000362591c40030080185500c1d480267c3d18015403b28001a61dd8b4002a080059f736960800c080975b0045b8803c0802d1f00a4f0807e144434001ccef01c00b608069170002308198,
  0x8015f700af5c800c81ce3400c80af7240018080161b06e7d480dc01a82c001808009432824ec818808000e506961c80825d48900042026bec01740801d89141f3c806e192ed800060802e19056a7483ee538b0001dc0805209001f18803c0835b27000370800a088233700003c804808075f501a244804821e25c0032080232900114880040808c0b009db0800e082520d00056c806c080d495000604805409293a300001c80040800a6f0a074c80500801615003c44805e929bb00038081b395000440806608000d344ac6480ac059f64009c080003b080009505c85d00c00802ab900d41c8126068c88002466e8b0006217cc0c01f0080092b49623c809c02054400504ac0cc003006ec14003408003f14293fc808008010931aef248006066200006a081c583000384803e64a590001c263fb8003c080001f396c00805008079070017208078080008b3f33b0809608000e50134fc8034,
  0x665640008c0802e850035f8801008000590800133148129000c08074410002d0806608029c300081c803208394b10001c08042080abd30013f480163295b0000e0801af305ca2c805a08019811e5540800603ada400480806817008bb48060b107ac00160844d85000168801e076e6c0080080e42b00254c801804f8dc00480b64ac004028a31c0020080010d051fa480787287c400460b6d000080157a00017404fa38015c08c0527000020846231b53c00460802ec302e5908170080136d01cf1080fc08006b90480f880220800d21005bbc807809ec0f100000c801806bcf4000c2e73040030080e75500165c80920832647000088801e091ff8700004c80041955c400180808207000354802a0800b9900baf080541a09b8003c0800095080009d039511001e6f1c8c0042aeed3000184d2fe000020806c7700035c8022090404d00001880720801e13003d148006080038b0049f88012,
  0x800b890039e0865808005b34ca9108024c6406800ba080056500e7cc80021142f0002e01ebc4002a345300003cad4738000e08113cf000b448004080ed6b0001ec800209e66000341068180008172d48005e080597500e10c80621f7e28000c080da090004f080dc0801ec1001ed880261aa85c00309a306c000a080004f0fc8288014080028d00b090800c08000fb06a6b881cc080283d03c600827208008ef00725c83b80801c2b0057e48026080010f08001150f1961004603c63c005c08006791751248156be9f70001256ad2400340800599007ac480120b1e40001e0801f0d1638848014080037102b5d4801808056b1006b84800a794598006c108fc00006080dca90004a480244d5434002604f4e000ee0802ddf017d5480aa07a2100040080574d0003908006080135d000dd480260800347017108801e08009f70072ac806a082036500010883f00408d80474,
  0x80064d00edd880e02de04800600833175000238803c0800af3046bd080640813b2f0001988048270c18000264579c0024214c9400460800095a0dd00801808350510003308032080127311926481f016aa5402280d0944008c0f41b4005808146b70000cc803e0804b6d00048880521eae840002a5b110002e0801de111baac80440802cff027d5480ac031d1c05160810edd0001988026080035b19d32c801e080002f0fa5a0804804eb300006570554003c096f0a900001c80222f04a800420804faf01b3e48086082a2590003888084d29e3000280802225002ca0800e0800059067fb4800608004bd20a0c8803c08025f900068080040801c090033d88006081dc410001148012082737300010880120d596c00020a2b6000641de03800c008002e3080048b00d2a900fe08986470000748042080121f0019e88022080352d0006fc800e8fc2d8002a0801369044744809ad66ad00128,
  0x7f444001207a060000c08004b10fef08801005a8e8001208012af090c9c80140804c1b00b15c802e080d00004a086f8ff00007480700801ead1168a4807808006d970119c80e080f9240042082441500048880780804613007be8806408000f1080019128eba10062080425b00dc4c800a48b118006e0d1104000c080077300229c804e0800a6f006a488070080003b080011b1e1c99000808004c70258e8802808f72bb000018806e10123c003c089b45500001c8088080071f13431c80742e5bbc0136080086900924081bcad31d8016208003a10089048018901404000c0800e2103da1c81a005eed402f8081177d0003fc80024a3858000c0956ea7000010801c260c88005c2e0580009408383f50002b88078080452b0083588032080357107595c80844755bc003c01a9fc00ae0891b0d00005880360800bdd051574800a0802b99001cc880260801b9d04a0ec805e08009a3d2342080441536e80178,
  0x8001af00d9b08212088ba1d00007480a0082a3470002dc800e080ce510001d08024080175d00b8b880783f5f1800045148900024197c280032082ba5d000bbc80cc02662c00de08022a306bab080423ec34400221168f80078080210d015228801a340b5c00520418e0008a080e48f0001a4810808026ad0aa9f4807e1fba80021c08006472cbb18833e08ee37b000064802a39138800580815d130003488198080016f2fb6688056080c27d00013c8006080003510eaa0800408000250800397097e1900560800175080061f00dd2d000a080032b08003cb0135d9000211b544001c08049e700ea9c80263633b0001008041210182108062065b5400100810a4b00024c8066080443f014dc080aa01a0cc00160802db504bcc080200807bf1000d00804e0806a7500189480160800a7b013c98841469e85003fe080050312ebac8004317c040032080a597000b7880060801ae3001d9c8016080014b08002230e92b100aa42362c000c,
  0x36c31000349c2d7801fab3da9c004808051d3004b1480048a29ac00b408040b70412a4806cda1d5c00d208002a5040ae8800c0a8ae0001408119050005a88018080004f08001b10443c9003608093e5002c6c807602b6b000ea080020b00732c802c5956ac05281baa3c000c67276c0054084ca8300022c801e129f2800243bf150002808049370010e0804e3d53fc00388308840006080096b02efb8801e06692c001c0807ef1001e84800e063d8800b2080303704554c837801a37c00740d1834000402f43c00188ebeac007a08000e3180ad08042d940cc0036080062f003ee0802e0800119333ccc801e08006d371a408803c5527b0000808009d90a0e4080040827dab000a988026080d9510003d480220800b292a01c880923ea18400121391e000160ecff40018080ca8d00810c82060801de10444e8802e0a728a300000c8096,
  0x80149f1c9c4480540802b270017c48024b61fcc006e172720004608007b502163c800e0a5a88005208000131813d4802a02bf80000651f834008608004bd48dc28803002fa080078636848001e0801087026df4803c080125f0849f480349eb04400a837a76c00f808084230005ec820a082f0e700020880e408008bf00b6208394080016100f01880140a305c1000010805a0245d4001202c098000a0800223080032900a14d003028f6a4002a0665700012081c5bf000384800816bb84005e07e600002004814000c61121cc00b409ae8c011e03a83000b012a9f00028080008302ffa0800612bde4002a0801aff16b180803008003a900c120820008038ff0224608106647d54003801b4f4025608001fd104d7880aa0806d93009f148060119e6c0040052eb4005a0801e8f001d70807e0803023019cec804a05f3600048,
  0x800dbd0073d0802a07fa6c003c08003a10682cc803c08020fb05972c800a080009d6fb5f880200c7a68006008018a710c6a8803c01f0c0007c080121f00e658803808053230015388096080b3f900475c807e0800049037d908636028a54026a0802db3022e10804e08026d50054c4801208030cb02605080360801ff3000cc48042b768c00022036c84007e080026b02b0808006080a3b700042c80120264f000420800fa301c34480aa08125b90027b8802e08009eb1356fc809666e5b000120802b970015b4803c0ec1240038b2cbc4006a05cf10002682a09c008446091c0058082e5cd0004148006080022d1c1a00803609a458100000c801208024f5002df0801ebaa20c006e04eae800520d0254008c0f08a40624080bbb1000c2c81ae08001cd080028d016db900060800049585f0c8084083114d000084805c039ee4004212f7280028a436e800143ac8700022,
  0x80a9fd00ade880c60ab102f00000c838a08000e92051b883424adf0c003208006bb0042808006da1e9c006008038530011bc800a08001392e9aa0810862451000241666380008080116f3053d8800c080269b0802a0804008c60a30000608062081631b0010dc80dc080521b0296c4806240e52000480306500060080980b0002508132080006108001cf0c40fd006c02e6b4000607f2b8001608027770f9f9c800e024c80002e10944c0084019f44007a7fe6e80010085120f00007886720c266400c024d82400740800b65139474803c5f929c00060800bb90034d880ae02df44000c080010d083fa4802a080006b3e88b08016c744fc006c2fb95c00060803ed700c5a080140802ecd00a14880180800419029318800608018b908a33480040841aef0000e48114080630d018ce480363c3ba0005607f6b4000a080cd81000120801a080095928a414800a080226700079880a4,
  0x80701901e66c803e0869be300002880820800f0d021ffc80183000003ca15ccc00e775018003602161c00160f70b00150030750031808025730b88c080c608e0440356754c7800ee0801337236db48014415d3c003008011c500472c803a15c8d0003808000ad08000e50820c10042080431f000424804008200b10011f4800e0801ab10722608006687394004008068c500042c80aa080047f00ac40800c08005db003188800a08004bd008ebc800c11c6ac01100267bc001e0803e65001c6081b6080080506ed94807008002f90de1bc807e08111730017e88032080b7c100035c802a039aa0008e089886100006c80327a82a000220831cc30001bc804204a1a8009e5b3d0c003c080654d003e9c800a08003711a8ef0808c08007e10163188082083b4b900006c8026119ab800045dd6e0003206eb9c001c08019ab12372c8042080003d0800071044401006806a150002a0801cc901082c806a,
  0x14ee340568080227f0c0f54803825fae40012037b500072080170f00146c801c08029830536c48008100849100021480100801163001f448032080410b001d8080120317fc004c3ac854009008032150231fc8012080006d07968080900248a00008412150001e0821211000134802e08009713ec20880d406bcb00004250128001e0e76cc004a082946d000148800a02eb54005c0800883463ebc80fa080132d003b8881104c1cc8006a0800b7b00b94c821208fb1e50000208528080a153000b50802e0801d9509fcfc808073867c00300805f47007ae480780415b4002a050f30001620d15c0068080085d001abc80043e544c000c0faca4001808000c715c0e4801e0807e7d007ba8800e08012530e1bbc801e84fdd0000a08054fd0021b48008dd20340022080063d019a58801ec121bc001e1be7f0001e01a76c001e080319f000a388072,
  0xb609640024027b1c000e23de98002e1b2e8c002a080002910000470bfbf900260808b93010de4800608072d90123808060082b40000a03276c005a082218d0000788020080dc8031e3c90c4019208058c7000ba88318080160f000a5880100801a2d17bc68804802f9e8004208043cf002844800624bb08000e3ca0fc0016080005308007cf02b3e1005a080147523409c8026080290301e3a08022054edc007a080184d1835d880a0080139109b658806808003550d553880040801d710009f081c2a1f5d402cc08010c9037f34803c01b8440004081bd9d0002f480481758fc0032780a4000420d3e640016080121d006cf0807e0803c1f008c1c801a8c71a0003c08002651e36088004082e9310000608024abdcf8002c080080f16d540807c01fde802f608038e300bf2c80dc0810d230005dc800c475254005608001750800511024aa1001e2d958c000608011ab0259e88042,
  0x80014b014db4801a0853263000350807623e644001a080035b2205d0800c080015b0e9db8808e08016cf1fe8c4801a085ce800040c91200006080802300450c805608004c71dfcf8809408000a720fc40802a56b7640030262134018e0a5f500540165cd00030216cd0001008126530023d0801a6cb4ec001021f5340054080485500b334803c0809715002f34801808039fb001d1c80063e46c000300800dbd0d9e6080063cf2f400200803c85027de4800a049980001e0224ac000e080af75000158809c087a405000050800c8cd08800a614790c000c08060cd002904803008029e9008fdc805490ba6c000c03594c001408150c10000f48030080d8cd00039480287547c4013408008150abe3c871e819c18018c083dec50000c08024049218001405a950003008029e3021fb0800c080e3fb000218804c080032b00e4c0800e08147c700088c801c,
  0x8b873401200b24e40186084921300020880cc0ca330024403ac9800540a09800078080363700813080b013aa70018c162128017e08011d70079bc808408007e1145c8c800e862d080066080031301381c800a0800a93027d08803008008bf67c6c8801e2c1a74002a0806f1100c198807208275d500060c801a1fad1000b20805b0f01892480060807027000ae0808cce525800180800397079238827c059fe000a0080004303ea60800608043eb00515480020800b4700335081a208088cf00030c813e08000e5593d30800608013ff1243d480144ce8cc003008079ff006e6c80120273580016080521900039c80560f55c0000a080076d096204802c02569c00102121fc00720800049142830806e08063d9000b6c80ac08001750588fc838009508e100001480e4045e74003c080059f0ecfec8054080327b04851481b0119d640064bb53240018080003d0b7144803c,
  0x801d9504a1f48082adc0e8009202b72c00a208009590ed67080723c2534000a08016f92a7cf880420800bb900a104801208063b30015f0800c08000430899b880120813faf0000cc800cb87e14007a0a166bb000008801613919400140800923025844801c080008b080014b024e7d009c0810ec1000444809c08059b300696c8176078220007008006071719c0803e07adc4001008000c130e934807802037c007a0802ea50440c086cc0800de5012cc8803a0871d400380440bc0072ac1320006a080127d00abe4804e668070000608002ef021ef4803e080609d009e48800a080041b94ca64800e090d449000038808208006a3187e548072081ab9f000210805a03408c000e0805b49005f80801008001a508005c90181e100a49b3fc800100804045001638801e08180a30027b480500802add0067b480340800dfd274e6c8018081ab810008f4807208003fd013fe080180803cdf0003f080060807b550001ec80540252b40014,
  0x586f8003e02c36c0016080120d007c80802428c938002a0803bd1001fa4800ccb9754002608005d10089808028372f30002a73d67c001e08045ef001e60801a0c2d2c0088081ecbf00014480923e037802fa7724fc04ba0800295007b90801e080100300471c80140f383c0006082cd9d0006a080460801c2d0065c480060800d0f02d5e880240807dbf001680801e0801a87008c64800e081e18004008000e5016578800c7ac97000440a941800dc08005f3003a5080380801615000ca0801008016c3032dc08018080060d16d2b080b0267730001836e8000036098d5c0022529a10004e3b4ad400020800a93195c10804c08038ff005e68805c080887b0015e08046080293f05d69c813408a0e7d00001c80fc0e53e400fa0807a1b0007808170080307101f6608402080a97f00275c807808905c500001c800a1a1d6800320805cdd0185cc80400800e173e2f44802c,
  0x800529016e548012031f50000608128e10000e48006080014b07e2e880980298a80012080c06500517c800a058e300020d4059000f00804ccd030d30806c33669802260800fe900c60c80d403383c011e0804c730006788384080015116068080501d4a600004080002f08000d32c5b1900840802eb1045ff080e41719a800a801c09800183e6388004e080128f0c7f8c8002080260b006a48801e0254b400100800a3d011094800e093a7490000108054088b88002a05cbfc001208003c701c0f08066175e44016c080008b020ab480e6060020003608012d1003ab4804808004c70036ec80a00826b5700012c800808008e101573c81f8041a2c001c080430f00495c80b6085026f000100804e0800b47001e14830008009f50127c4810e08004bd12b408800408011ef045540802a01e36c001a5428d800160801a8902421c80300800125084e7c805c0212e4008220b8300024,
  0x50c06001ea080036d08331c805c0800bfb0fed1c8048083dd40058059b140032080503f0374b08016092ad05000024801e080048185c3f880083c5938006cca456000480803b2101379080163e71bc00121bbe80001207d484000c0810f030034bc80480800d03007d04801a08030fd002980800c0807973011198807008003712e237880060801877005cc48020080747b004eac80223503880006081120d00012c800c06ce4c00a2029f7000c80802b1305c50080100f5fa00002292aa40016682350002ca3701800b80801253015c18810a08019a90008cc83b8080008399447c80c0080011b020e8c8066081a42b001f9883260800607003ebc801c08057a900ecdc80383d2b0c000408000a708001251b072d007212556800021d6ccc0078080236300736c80ae08003b3066608800c029db0000a4fd5bc0012278b08004871de28000c0800af30cbe50804e,
  0x8001f757c98c801008021dd0021e480d81db91400ba0fa32001a60809b9f00b2e4819201f0d000408915100020080010f025850803c81c24800300800647007d488022038ea4007e08034ff0211688020080006508000ef90b7f9001608000c108001156147e5003c080cc19000e1c800608006d90042a880140801b3b0022008028026190006802db60000c074a28006c0813621001990864601eedc008608012c1007268808e08194c3000114803608001cd0800233008731000c0830d1f000168808c08001bb2a346080820800c61048774810e08028db01248080c20719540024080146f02b96c802212f630001a080017b0e6c6c806408175e100030c802c08026c9030314802405d7b4005408040db002f2480460800e090022208060349fe000800206e0000a83cb4400060800ac10069c08044b895b8002e2feac4008c18db4c015a080028308003fd020131004a0800709022e04843e1060000090,
  0x8002ab0085c080c6060ecc004c047274001a51c6380078c43da8002208005a71141148036052278000e0800ad90092e48006080059f01cbe080220377f400f623d210004206bebc00080804c990028f480169bb4d0000608001b10281f481260538f8007408000c108004b102927100120800d030a4a348702036298004ca05570002c0802beb00c668800a0800727092e74800833c73c000c1c55ec002808030b901b0248066080775f00a0808018033ed0000e3ab43c002809153ed000024805c080042d01dc9c8018080fbb10030ec806446b36c000c08009a39cf5f4800c08049e5000a2c8050065674006c2d959c018404578c0002080ba25001b8080340800d8102b998803c08002f506ff60809808023ad0008f0801c31d448004e4ba08c003208046c9000a28814e3281ac03e6260ab000301a9d700046080428902f88c8020,
  0x63d50002607027400160801a6b0047e88084b7c030004208004bd010a04802015a64c00ac0800097080033503243d004a081fd27000080800c080007f08004e102cee9001c5c1c30000e08067ab0004cc80640825079000f2480c60818d6d0003c0827e097d54017208004190685e081be24112c017208003553fc18081a00800067a10a40802a07c784002402bcfc0006043438000a092b61700000c8182080044317f980801e080102b00a834803a0801c4f177750800c1dc83800120816d2900252c802c08017b918deac800c29eb74004057396c002a08006ad002c10800208002f91e7eac80760800acf00fd208068238690008808002e3076980801209b32e100000c803208001c100c57881420800a8b001a0482280800337038a6c82f00d123c0028094e59b00000c8042080002908003730e1ff1009e06646c00d8031f94001c08006d300243c80060800a1302a0c0808c08089b9006088804608290cf000324812e,
  0x80009705d4488010089b080030080f827000d088050080118d0012688052080ddcb00044480540876657000054808c08002dd02d73c816008a240700003c837a08450d10003208048042cb0003c0a4ab8002818a098000c0801a35010170801e048894001e08042c50052c88054080033503e01080180800d4f013260800608013d5008c348018080db73000594803808000d320893c80660c50a801c608000493cb244816208000bf09c258801e08257630000e48002081c1b7000c588046080169301287c8032080c7730096c8801e080222505279c80120800053319d988042573e0c0010067f5c006c0800d55003b94801e8e9dd001ce29c73c002652f0d8004803644800160e2cec005c08083b90007fc800a0804d33007aa080060222cc000208011fb00fa308102188314010c0a06740362080b05300521083240802e0d00d8f8805230000030800061a6f505400e08136490025d88006098b41d0000148016,
  0x26428c00584be4fc00206c42140190082c8c90002c4807a52b23000280801a690f2ac080440f500800305a39f8000c08001b1173fc0808879f6b000480800f7f2927a0809007f20000320802f41000f1c806428f2cc001a08017b300a0a086340b70a8002cbc50a0004808003fb2a8bd0804208000614231b480463c12c0009e080139103bc148006052d9800d668fd840020080cc4100049c80300822d410008e4807c7642a400a2080346908c2508032d8bf840006448400003008024050075a080840801da7001388800c080042d064d80806c0800dd3003ef880180a0658001279a92c00823150f0002a08101ff00207c80260800aed09845080dc2ec848000c080008b1fcfe0805a0800b51519ccc80380802851067e1c80481d39b40010080599f0278f4805408003fb013d4c8038080095500c2cc828e0800acf08ead88222ab8b24001e,
  0x80f155003bec80160810a8003008158e10007f8821c08229210003c0828e1257e400c8524d1c009438cd840080283a0c02143e4d440242178040000c080dc61006808807801bd580006af40b400360834025000340803a4da06c007a051e18001227d864000c1c0e7c001042573c001853cfc4002a0807dad002178805003b0180126080074b0bc8b4819c04d274004e4995d8001e0ab04d700000c807e080005308001252e3801001a080783d00085c809008002c5019aec805a08043a50023d8805a01ad2c00120802ab903706080240837421000068806a08020470066cc8252082e64f000120803c75c8b803bc080002f57dc70805408002d726060880240806dcd002480800651ed5c000c0801fd3004154804edbd940000a08001750c47ac80260870997000020802a080071f0073b480168302e000140801bbf00a3a880881d7828004a,
  0xb3400010a040e74000c08039bb0099d4801c087893100011481c817f66401a005f99c008e08000c7022f5080320b993c1000004811e08b94bb000030807a080aee90001cc8004080122900186c80623608500042080b6b300103480e2080d2350001f8818c0429f0000298c0a400125b79f80004080031d005940802c09c483900000880660804fff01b6ac80dc0802ba50016bc815208008bdba7e40800a08002517b16d480480802e2d00210c81702b8124002ed63aa001f408000e3080050303bff901023b07d400120800a7f0025d0805e080468b03b8ec80601b132c00b608011270055d8806a0801813008094801a125360006008033a1065720802201f92c00360800469009390803e0344cc005a0328c00004080153d0094c880384fb7a800181d8088003a41cb8c014a03a1d0005c083c5210001e880dc58f6e000780c8490004e0803aa500090c8008,
  0x80064712179c80fc0422d4034208c77150000808042080090545919c8028080a493007e5480308b896c00660b0b80004a0ca6b401ea080f11b0001f880620805e2102a0c4801e08000a7215b78806408016f901bb10800c08be92b0000188024a1bcb0002a060ffc00aa0551f8001008011a51c042880200e085800360802ea5000934828008049e100168c80140b4eb4003a080064700c7e0813802073000cc9972d80032080028d01525481600800ceb011f1c8068080051500dcc4832a09912a30000108028080006d080028d049bc1002623e97c00820801c5502adb080aa90ba3400a8460e4c008e206c1000080808ba900bc208034069a980048080061747a7688012031554019a306b3001cc08023d50228d8800208308ab0005fc801c0807db70067ec8026090f10001c0801b050283f8807e8ca7d40096082eafb0005108006080002551525c808c0a285510000148016,
  0x49c758000208001af021e74804860f944006c02629c00340809f05001b2480083b6284000a08002cf1129b0808a082e039000b7c806605d630002608080f5008944800c0801639000aac805209509a10000188012c4c6bc000608014e70e2ea880d808002810442f886ea080014b12af8c80bc0800b5706b5fc80a208004430d86888006225344000428bad4005a415ad00006067d04001e08001370272b8806ecb19d40064080009d04fac4805a08001392c9d90802a0800313009174801201b918005c08509e9000040802a3118e4003057feb40006080091d01f00080701ddc60005c08014bd003128809c080214900215080840bb2880028080e7910026e8801e08037a3000d5c803e080396b0004a08136040fbc001a080004720d680801e18bf7400480800083053174800412516c005008034a50124248004080033b00540c8078045bc400360806b41000c488056,
  0x3057c005a0a32a800b6cd78fc0178080058101c67482e4682b940198080205f02ab4483841481a4001001c734001a0801471025738801e0805e3900314c8034080006703c09c802605048800160993c8d00000c807402fd5c001608008ad83aa688032081cd29000d0c80520b0370005a08001b7036dd4800c080007f08000e905690500180800eed0772ec8006053da8000e0802f83013fcc800a080040f0294a880143e9210000677cb64004208bb09d0000a0802236701400800802cef016f9c802e0804de100b70080980802f57009010801cbb25b800720802b6d07541480d803054c025a0802983002f30843008004cd1bc57081dc1aa0f800c02e5a18003427c030001408015110187a8801e080028108008230069050016080374f0018c080ba080614b00030c801e0813d470002d08008665e0000100801b591aa660801408001c10258b88006996fc400281553c4005a,
  0x801a21006330801a08002d70216ec80120fcb68000c08001d301b1c0813e16b724004c24012c0116080063d0d540081980810d1b0004108340032bb0003c49b258001a08004190063dc80701d51dc000208008db00cd408024d22f9801e483a3f000b008066070007f08066080038b0e978c808e0816ec10005888038080334100ab08800608030a900079c808828206c00120800ceb020748802a0801faf0e865c802c0399640072cc7f7800a00439080060093b52f00001880060c966c001e0800c419967e0806885073000ea08003590093c48286080217d001890815e08009c738801c80e404353401660268e001da08006df2a0aec80360b04c00038080085d77eeb080100805989000c30803216bb9c00840803a27003844805a080268300c970801e0805c7d014a948006080a40f000b08809a2484b4001a081a0b90002608022054e64003c028ee4003c,
  0x80123700100c80409f69fc0086083705d000748800a01c4c4002604fcb8000401f2f000ba30a05c0068080051714302c819ebe14d001e6080f44b00268c816608003b3031c3880380803c89006b388010080dc49003b58805a0886a400ec229ffc007201de18031c230dc0001e08003fb07eb948014082060f0008d480d2080527303536880340bd6300116090e1e1000014800c0bd695b000004808805eb24003614e7d000260aefec001c3d2a1400ae08126d70006308020081277900011080400802cb7002a9080200f86b0006440c9c800aa08c4c4025208003290fbfb0803c08002a50b7d88800408077d50016b0802ab14b6c012e0801c4f1d08c0805208057c5000d4480c602d6f00060080ba61000d5082cc0291b8016c066ae0001a083738d00023c806a0800f53013c688018418cf800180804ccd005bc8801402c0300010,
  0x80079fb41af480720801b2f0028208150081a4b30003c081bc08201950000d8822eda7b3400bc08002593b6f14801608019b505b578800204290400d208006830389208064080292100661881f80d6db8000c10001f7009c9080261fada40006084954f0001e8801008176b9001248803e080240500546480100800a39001ddc8014311674005a475a2000523882cc002c91af44000408009a903fe4c821c04da8400200810e2b0019b480e401a1d4040c56510400261b3308001c2f2b00003c080083f002f5880320800d1300751c800c04e79c001c2969f40084177eac00200801871003d34807808b37cd00001c81840800a5702ce7480d402c3cc00400cd92c000e0803cbf0015b0803408001b700b688811c08004450038508016080017f0f2b5c8002066c8000b208008e96d68fc80c60800b51002370800e080090500293c806008002f903ce0c80a20801d710700d08036,
  0x1e59440010b2149c00c011b50c00263ee19000ac080006d4a959880544776f000ba080458f0006cc80c2080d355000218800405dab00068780e00001e0802a7300182c800c07b074005408011a7001274805a080102b4f9ab0853408019ab00480882108c6c3800188867a8000c08040b7000580802e3eea04001e49e918001e0847a5b00003c800c08916fd0000e4800c0800bb95fd9848080aa3e4c008a0801bd101ed48805e080696b004a64803c08009ad0027b4804a080dd17001de0809a03b4cc0002150218006a08003710084e480300803e330030248006080076101e6d88006080075100792c8026b964700018835d2000660800cb516085c800408043370076bc80020800cb9037bb8808214634c012213e98000220a403400600800d790886bc802a0801ec70f99a88074378040011a07482400160851a0002450f628002a,
  0x1cdc8002a082b11d0008a4806c0816a2d00091c8006080082100b3c08064044a1800920809b7700a22c8772085bcf10000f0801e0800047307e9c808c3f0d0400580805fa100041480020805dc1003d1880040800281080029500cae100680803e41012fd0801e08047c3011ad48016022b78008401bd200014080015d08002590105290024080147501819080180800aab650c8080480800623002b1080040800e1d0010088042080245f000f848060080009708000bf28161d003e220b98000c0845fd10000b0805a4cda1c0040150174004812186c00860800043080006b6c004102ce08024cb08f60482a8080c173000704806a01cc8000380231d0015a080249b0007bc802c080055d191e04805e080c7bd001ae8801a05744c012a0800035080006516a7c1013e3adbbc000c0802fa50111cc80560801dc5015080800c264d28003c080064d0749f08046043c7400367e8d48001a080509f00c83c803a050fd0003219d3fc0018,
  0xa3170000180804b59000390803e080d247001ae48388110d6c005c0b467c003408023590164c480a2080016704c020809e02607400340bd6cc000608092bf0002d080620236fc0072080283d0650f8802808009c701ca2880204f60b800420800d210418fc800c2820d4000a0800fa309c348808c038b7000be091e529000024823a080008b080009d0cc6c10042038bd40020084917d0003d4803a0800199741a688020082d0a70000c8801c08000c10800161090ed1000646739400448b68dc000608018ad04aa7080ba080cd310029ec80060800115010e50805408091f10011c880f008003d737a3788130080a9a3001398803c08001397ddc90800e081833b001b7480120803143017e30803004de3000fc76d33800cc864620009a09a60e300000c8072080006d0575e8817008023290220d880460818daf0000b48026ce2a50004ccc0ca8001208083a700b9048038044c0c001e0356680018,
  0x429b4002a1e2ad80006188934003c080049311124c805a080188f0d9aa0802a08016330109148008cce62c003c06fe54001655d4a8004e6dd484000642e2b00008075820004c080652f0046f880060978540042080032b03793880120800409010bcc809608052a5000738802c08363010000b080f6150e9c002a0800d8b011530800408002ef004e188018100000d9602e8804a08000711777dc801c8fbd94001208024bb00064880ae04b54c005a3bef080074ac84d00178080032915924080420801a2f000ec4802a03421802400cc5e8002a081b99b001eb4806e080279d00a5288022080037700566480500801727000f44813e0802a5501491880ca080016f09f3b48036080227301819880480800067a86a3882de080010701409c80240803bb70005b4802a0d5b30000c0818fdf00033880120802665004e8c80dc08013af0e8e6c80240800259140754802c08000b51d722c802e,
  0x800c770cebbc808012a8ac01140916a4900001c813e0b27b000782e2940007008136f9003d2080360801e010c5dfc805c022894011a280b88006019137801a408006b9081d008082080099b393dbc800c0806e33002ae480781cfb2400fc06d8b400200801f7b003224801c05052c00240c45b4005a08041210207788216080098f00186c816e080001719b780c0480219300036134e8c006008029e300f0b4801e05a70800542ffa6000361f4f04009c020964004a080fccd0006f880160f51cc00020801231002338803008006cd00b888809004df7800540800e6b07487080480800e5900e24080700801d89020e20803c1f3668002008000d30800125103839051c26071002dc080071f676528801e08016090131d480e20800355011aa8803c08114610003c080b603e39c001c19d4e400180802fe7000504804e0804289001e3080060209dc000c,
  0x8000e5052b54800e08003d1437f48807e08d4ec100001c8088080d77b00099c811a080c09100097883320800a7f112b6480b208003776212d083b024467000c066c67000420838f7d0001f4805808050350008f4800e080060d011d80806009cbc0003c4b4c48007808002d70c4648804808008cb223e68801c05bcb00018080ed59000ae0805608036ad01f0b4801e0729580004080069d031ad0806017367000020817beb001144800a3c54d800362e8e640078d544dc00240801915000b7c80800810ff7000d648082080015b0135f083cc081ca71000168805c9c12a003b215c92400ae07ede000140815f43001138804e08e1e05000014803004fbd4004c319164001e0394380012080017f00a8b4801e0800f29007278808408002770e3e808014080120d0027b8805408004ff00c230806615eb7c003408013f90063cc809e080022305c6c0805405dc6800b208017b30041ac8030,
  0x80060d5ba68c8036080def5000130802808000610d03208050340fc000162691540068083e4e90000d480b802c03400f008001bb08004b1016d35007a080012508001c9109d8100e42bb0e8003a07c344007a85649001787e9f6001f401a48800045fce500056315dac001e038348002e080064d010164804e7a091000320800fbb004544802a075c58001c082491f001020800608006a10089dc80360806fb5005688808c3dee30011a080087100f6c481da029578006408000bf08000ef0944a1002405a5e80018080af99002f28803608040f90548dc802608001750543d082a60800e1702d47c804808186d900010482a60285e8022249aadc000a08016f700de90801808000c101a280800e0b9c3c00660805293005e588076554d3c00300805f3b002b5c80da0800da30060c880162e3a4c001208000fb46e2888020080161b001928801c080582b000930803c54c1380042,
  0x3ff408000e08f16cd00004c80ae8d5e10005a23452c0018082f7cb000364801e08008590156108010080a693008850806008091f90113108050080360502e150807e080429700062c8052c881d00006080444b00908480d4129ea4005ab299b8005a0a111c008a08005cf01b040802e1f9044001a080036dbdb87080040688980006086706300003c80124158a8000c0801ddb00276080300800e4b0010808078080022d01983080c204a5cc001006630c002a08000d30423d8808c0800623019280810c57c318003219b5bc002e08951490000a8801a080022300e204803a080045574a600803c080685d00e8388018080096b0276a882064ab3ac01b0083524300072481ec01a3e4005a080eb8500026080460be6bc001205bbf000c008000bf235a708018080047f127b00800c30f9a80036d328dc003208006a1003ff880c408005f3d4715082580800049080011b1784a10062,
  0x15c43403464776d8009630e1fc000e85e0a000400468600090022e00002609194c019008005db00ede4802638c948002207110c001a08003ad013fd080520852b4005a080015105467880aa1f6f9400a2080074f00dd60801e0811fcf001a848078080217303e434801208005e706c250800408057230084188018080150b006708818c0811c3b003b408120092700003c08018fd0031c8805608c2ac005e08001a308003550407a101fa02d32c01da080abc100432881422263ec0150080019106abe48012082689100051080560804c21003454806c23fd04001c080139f0152ac805ca6fd0c001208003df014938805208005e706f47480240802e0d02c184800e0809deb00067080280800ce30060c080020800a3d0026b48024d0b40c007250dbf0001001a130033cb863c8002ab5aa540008027e6c008833df4401342d406403fa,
  0x29d65c00f0624dc4000608018b303b1c88076080c64f000534805a08000c508000e508fce90078038f280056080030501e19480c608009051e6da08064a52808018e238e44023e8c6c40008604e6640006080179b0ea27880060804ecd0003ac8028080e161000834800e08059f3000310802e080011500fa14801e08005ab016a5880c008001610bf448809808016c3001a78806c0946f000fc0a22505000008824408006c506acb081260801b4f05edc48002083c30b00014080ae02066c00040800f6b2a6aa4801408023e30396bc80463f76f800240800065025e60811c25362800343ea6c00096576d2c018e04f34801bc08005db005600803c08002dd020d088024091f5c300004080040800233020868801a7928fc00bedac8c8001a5149dc001c08010f30015e4802a08005175616a8804e0800f4d0229ec802429fab400960c17580002afd32c00ee17a46801b2,
  0x153870001e08003b900f2dc81228f749000f6054f74031807a7ac00280800d692c35a480b00809b2f000c7c8006096e1800d0029988004e080106942f84c815608001c953e4d080140800bb911f528803c8354b000880800167a566c08036299bec000c064b0c00085ea444001608000a31bba00803c025218009610ccbc001a0801a0300435880040830bf900006080440804219000818808454eb3000460800b998e92b4822e77ff280326cfc494002e080013300cf00805624da74005e0801b471572d8819801daa80044080052f027a608036082637b0000f480400299040038080150b2155b48030080f3d1001bc480760800be1019b188002d8829c00300800577005dac804608000df08001070217c90020082f063000068800a1c599c00c6080186700d548803c023370000e04427c029a3cf46000b4080c91f0002f8801609316dd00000c805c,
  0x6934c003a080082302071880020bfc24000a0a1880004e080074b16908c808a08ceb00002a6f994039463ba2400e0259b74020802b6a40012080282105d9308054b04dc800560803bd7025094802808530a100003c80aec847500014162e68001863fdd800645474d0003801b820001c08002f901f368805608006530057ec800c01fc0c00346798540042a2760801080d5498018e066f1c010e080127308a7f08046080b58700155481a6080307900f728811a08000c1047bc482ac08122c90004f480400b622c000608004bd00570080382cb450004e76f3fc00100586bc005a0a5420001808004eb07173080aa46d984001e0458e000882e64d0000c08008715ae8f8802aa9d2bc0006080015d0673388048019ed8000e621f0400820852c9f0000d88026089596900005c8016,
  0x1d6880014065a70001808362ff0003e0803a5326a4022861250400320ed958001c33144000027e352c0042080044f08da28801802f168000608000a7043d9c8028043fa40056077800010208022750015dc800a080139f0013688008adc1b800341f155000080801517002120802a0801d9916c78480480807d7500f614805e0483c001a60800d8100c184818a080024bb09e20804a6d641400063979400004080088308b51882760800bcb420d5c81800801a17000a5c80300521ac02be09ad1000080731e0001202965c00dc0808fb90008dc800e180d28000c080b54b0043f0802e08004930111848036080013dd57e7880443b88800024689e4800169c363c00260804bd901a0c0801e03724c01560887f17000028807603122401760802c9302d40081c808018431a7e9081140801b2300812880060802e7f08ee048018,
  0x73e38001c3344a00048061170006c0512b8002c030ce0002408070330005f880460817acd0022bc80729bec08003c14e410006208001c9027d6c80040802ba300075c8042080001708004d517cbe100a8138bd0000c10e168000e2ad28c0064b7075c006c081028f0009e48006080013958ce3080184bdbc0014662497400e25f2fb00134b05768012a084db4900012c814408021490f22bc804a4781080070371568003cbdb64000e40808bf700f01882361e80e40226083fab70000c0801a068fec000c086d20700005c80100801f85001a34800207a990000408014b70091f8805aab656400ba08082330009608020a47ce0003a08001510300fc8014094a395000014804808032b70792a48024080eed50008a4819c0800a6f0016bc832a0695a000260807f150014e48028080d9f7000f24807223a72002303bb10000c4,
  0x7c7b9000760802665001644801e080008b08002651d56c9001202e80c008608010730033c8800c0800685597980805a080f7f10063ac805803935404103aa1ac026a020cd8003a261ad40048080bec00860819775000728806a0c29ac017a08000a77d9df0812219ed34000408084f7000fe4802a080122b0132f0800808000ef021d60805808019c700d6b0800e2e033c002838b1f40014080a3af000824802e08001bb01e000803e080582d027f34803c080811d0130ac801c08c58c00140809e870008fc80220800b030c99d880060441240002044d88008e0800af379404c8054080051b005cdc80de0306d8003c08007e183a720803208074b7001c84800a087375900007880a21e36e40260080007104e46c801634111800500546f8005a11a8bc005805cdb4013a0801cb701b4c081aa08003d700490c819e5861b0015c02a568001c0804d83000b408014,
  0x8020650cfdb880242982d000180823e270003808102080dd3900017c868a08010f1510538807c3710700014142678002808ffbff0000188020080eb3f001a18805e0801dd704c22480120814077000228800c69d140001e080044523a5948050b6dbec000a080aed1001a70813a081b59f000404803408001c1111ad4800c080d8fb000534804e08221bd0003c0802a01e05400604abd94000c08cb32300003c8066080f22300013880060800a7b001ee480026e7b48001e0802f0500080c801608000e90d8ed08042080004908003fb03c93d00980209a4009a08014e7000b5880440f2f6000f60e3fd4020228f770063840000027eca40c01c0703f80026080017b08001990879ed00360800f47019e70800a14730c004439b89c0034667944009208001df00e128804608304cd00012c8020081cb9b00007c8030080ca75000154801c0262d4000208b8800028080010d01d01080180807e2b0081008008,
  0x804229004d048008076d6c00603d3e640046082624300042080600800d1f0283e0804a080059302c3d4800a080a52b0002b8800e080386f00cdcc802804425c011611cce000120a3cac0064b53e6c0002080006d041ff0801c0800e57200358805c0801e950992008048082b5ef00013080340803db50049688104042500002e02100c00207587a4001008013eb0063cc80a27fad00000215157c00a202574801000803ffd001ab8805408003fb00765087b80800bb93fd5e0800408011c30020b88018080163d07f2488002080028d161ee48028b11584001408111d30001cc80480806779006cdc801608024670170d0804a1b781400100866c410001148060080023b0165e48048b52f54000c35306400360812f91000198803272bd04002e01ab38001e251e8c001e0801a23024210802408c07bd0000788002080015d080040700dbbd002e419bf800600802923000eb88008,
  0x28cc48000465262000d41e0d78002419339000040803c970004c88038080016f3a3b58801c1c7f400018b67f90005a2342dc0042695748000c08005e7026340805408000830464b880363ab39c005a08372eb000048800208202bb000adc801c48633c01761b40d000c01be890009c407d38041420f8300108080815f0005e0819e168b840070024e04004e6958c8004e080319901f4648276080001708003e5431ca100200805b97000ca0803a0842f2f00003c80120801c2b0109f8801808001cf02c6888014040fd0001001d730000c0801d090183a8805c0808159000880802e080253d00ad648014030514001e0803b2d01dd40800a21edcc00420804c010095e880120800fef02d57c808a0803121000c3081400800fe91b17f080902548f000540294680096081dc5d00091c85fe080263f038e8080242f4258000e08004cd049fb48070,
  0x4420c0064080700f0069cc8054080e4b5005f1c8024080074b002d0c806008000b50ac56c80301ce87c003208044ab00035080100807655007d7080121caacc00382ea6d4052208036310658a8817a0803071000c94801c0800959002514821201d318000406d26000480841b00060cfc150000c02200800300800641023c58802a0f7df40012080004f08003cb06c2a100080800cb90080f0800c0801445000ed8801e080071301122480360802ba9003190804008010fd003510800608050fb00dca4801e088493500010880240800655077100805c084aa61000088804ca2d0b0003c0801b3700e3e880480805e31003d68806e08185170001048036189ce0003c0acd48003a76d4fc001408018fd06c4ac801008001512f703c805a248a18003e08038a7008584803a02cbf8000208043a9005b0480d028508404c4270ba401f6420f900030080038b01fa70800c080016700ccd88008,
  0x8012c100db9080480811bdf001fe0804401a21800ba080006b026fcc80400801ae3001404800c02e02c000208001b101cf8880b4050a2000060802c2f0005d480dc39372c00983367c400120801ec70de6c8801e020df40028080575f003594801e080003b07f5c080500802e97000ee0804208655790001b4801e026c200010080224b001a408050081dacb001ae08162032cfc007c145e0c02840802c17001424801608001bb0f14d0808a08004ff00411c800c0813cc00240901e0d00003c800808093d7010384802208009d95d670880c00296880042080146f00137480084501c40088d8054c022a043e5002bc0b96e800f20949e4001608003d12709d8803c085803f000090805c0808ab300d64880121d05840142080002b08000e90765f100560802429003fd48034080d12f0020ac80c808d40fb000034820a080ac63001ee8803c0800ae50c1820804e01c97c000a7a13f00002,
  0x80098f0a690c80227a3ac0002a080d82b004bb48048b594f400140808e1f002b24800a0e1ea005fc0804a23036968805e0814b790031d480480800851015b94800c0801b6b01794c800c0800407017c4c802c03435400100800a1f00daf4801e08009ef003f18803073f278000808001a303d92880821ae2e400e408014e700135c801e08000e50800269064081005097aa20001006e940005a11c58c01ca37d7b8004e08016b5000ba4801e0722e00004bf719800e40806a3d00051080744312a800400800f6b001b4880080232a8001e0210d400641b25ec003608000830800469070ab9007205de4c001a0800427021fd080d8124c6000de6014e40010080a8a900a254803c01e3e40048932484001e080002b168f0080120264cc002a52e01801fe37f71c00e608095bd006a4084d208001f3018ec4800608016ed05bef080260801537003dfc800a,
  0x801df500361880540266a00042040df40024080a80b007c748012080052f02c8b0803c78d1280050080213500bbe880420816c370004848006080245f09ebd88004080023904c140801a080457d001dec801c3b9f9400726993f000bc3477b801a21533b4029a08006b91468808036a0dacc0020080a6df00035c800401b534000608003ad9054c080326ed3040066081e21b0004d0857a0800f470b02a4800e0805aef000e8080601e8cc0003c08093970033c8801008087a90004388012080e72f00018c8020080013d00c56c801299ffa00018080020b1f2f1080ba0800cf100d27c80400232ec002a0801e4f0047e8805a0851647000114809c083735d0000b480de0dc98000303f4260001e08005b305de1c80080801cb70009dc8018080c2e3003ea480101f4a0c00e6229fb8015008172810000f8801c1dd1e00002a329f4009a99a5180048080003b08002dd0c4429004a,
  0x7d2268000a11f52c000608000e3cda3e8803c7e6a80000c09b868001e0800c610df9148024080125f15de24804202eaa000240dccf8005493fc30004208003f5583a7c800c60864c0030080085f190f14808408079cd011394801208033d300fca880800800a6f00867880960c6efc0072080080f019ef880a0081dab30002e8803c09e88000061cd8a4001808002ef0791c4805a08011c50033f0805c08008c302025880040808f59004ef08002080017b02a56c8072080336b002d58800a0805df1009f6c82c61aa27801da0484b400160806157008a48804e09221a7000024800c2cd6fc0030163c8c001e0833df3000048801a42bad400460805449006be880180809fa300ae78800203eecc001c0a175401dc14606c01444cfb0400460e8e6000540e3b68001ecde414003243806800d0d2697800120eb29c0006,
  0xa36bc00660685b0005a01b7ec00a40804f6d010f3c807e08584450000c88232043a7c00600800f2500234c851e0801709000c888018083e96b000238800c027670002e08003a907416c803007e8940072b27070001a080f1fd0005fc80420800db7093958805a094f3c0010379bb40062078a40004c08000c5015408803208017b90068e4801c0cd044003824299c005208004ff013c68803c08021f1007f8080960801ecb007bfc8020a19aec005808028510445d48020218bc400ac0800eb701134c8038080001f24f6948052085c5190001988002189a94004c083008f0005dc800c0810a0f0001148042081b9eb001f80802c0817cdd001f78801e080ce0b0014ec808a080183500b9788282256e0406481abbd400309a7384004c080003b08004a3073cd50026080013329e10080340811eab0002e88054080834d000570800e01db24002a0801b7303a780800a02639400aa,
  0x815c410001c8808a0800bfb0053ac8068082e1b900028c80be082758f0000a88218055988006c080f175004fa082ac0804d510016b880482292680022080020b0117fc80920801795000a9080220800425073764800c566c4c00080a3b7c0064087e04002451231c00240800b6503cce480120801d4b0153a8807e0801b3b0866c480420999a800300275b8003e63d42c003001ab7c009a08007eb33f228837a03f76c00a00802b990325a4806c0806b0f00ac44806c0869fa1000024801404ca0c0024080175d0034dc80100802b1300065480ae0800529254aa8802c042f5000340815c0d001518804e163a3401760800161080082700ff2101ba93ae3c0218074c0c00367080700040089fe450000908002082409d0006a4803008199cf000cc4800a15dfc80096053d9c005408005990139ec80300800d030023dc8026047c68003c224420007e080013d0863fc8004,
  0x256008005a080b9dd0002c4802a100001751d6508048118440001208003970161ac80960a0f5000c20803c650004e4804088992c0032559ca800460cae84003c083de5b0002048078031c4400020800ffd029ef0804008e7d000441b15f8017808007550088988018093f4800c00d16b801c80214f8004a0489ac00640802f270025748086080018d8c1d7080ba0819457001b74824093c31c01361a7ed0002a080565f0004a4803297d198008208004e104197c806608021a1004158808c0804f250007f0804e030254006608000f11a360881d41107e0004e0c24d4002208003e5011e80804202d2940018092e37500000c8018044004002c14852c0034095a40b00000c802408004a3036eac801e656e68003c08011c30014a08018080098f00219080a8080ca550013208026d98f1400e801ce84017c110fb40082,
  0x80115900a03c80540214540046080017f3b43d881460869445000064801c5ff0c400320873279000040802408097d9000998802e080017508001eb01b3b5012202a3c800e8080006d08004930466c90044080001d0fc58080e414b5980024080309100355080be442efc0008062e7c004c080c1330004bc80b00819d2700083c8154080024b21291c81320800029080009521fde100c2081364300113c801028b6e401a608099bf006050803c08023f3075608822c96f420009808001191ac11080c0043d90006a096877900000c800c0801c2714b0a4803c020c4c002a09e1a800122a81cc005008c77bf00001480b4080008908000a725123d0084080553d000cac807613a358003c080044f026ca0803008033a100264080f2080113905ea74806c03913c00ae0302180034080020b09e7c0805a76fca4000608004b104f3808224082109700050882280800a131da2688090080d1e30043b8807608accf700002480120800d8d002b988030,
  0x8050ed000f24804e0822a1b0000d880a808007c3030a98801415df10001c14989800180802683008e6880140800685005660802e01afdc0002046a0000a2080017501a6548024080163900acb4801e20e118003608004ff04bed48030da1cf401da080046904c118839615ca6401180334bc000c080011503657c80548355b4005a0245280138080005904e4f880206236d80010080715900907880b40800e090014708050a2fbb0003408001df31d6e88054080213503b70080320808e15001c24800608049df011b70803c0b786800762f82fc001413dbf4000608000e30385a88006080232f000eec801e08007e10106d080280709e000320804fdb007f94801e10d740006427bf28001e080004f08000a7a5e57502460220500404080201b00174880640804b1f0140a08026705304001e5f3ba8003414ac30007808001017f3c80802608378bf0001ac800c,
  0x800709367dc8805a0af8040084a012ac001802fbe400ba08058f100db88800a0803cf70204548078bd1d340428096b9a900001c800a080fe4b000240800e04958c006a140a30003091ef300080053b10003008003df01def082460800455008ffc812c130754001e080042700bef0807c08d54c700001880420e112c008a0e88600128080032b0060b080220801f9902c79c8024416dcc0014889d44000a0800985003be8802612fdc400161f4d30003219d1a400640809b1d0003e480260b9eb800a6242394018c08006850372fc80a80803b7b00338480f81858e400942d0234037e08005cf6e8d10803c080089f9e9808800c55a880004208007d31000a4808c49de64002a082d5950000708070080109103d4708236080282101d77c80a20805617007000800c0417680006081f37b00026c80840800d210fb45c807834d2fc0070,
  0x802875008ea4801e4201380060037f680008744d780010d2a878003c0800bdd0020a080e60801021000fbc80100803533022284807e083248500007880080803b450047a880041beee000c0080007109eb20802c340858002e0ec97c002601ada0025017ab400092080062307bfd480760802719016ef0800c080098f65fce88036020ebc000e41a0b0002857504000b0080f3410003a080780800d8b003fb0808a164d2c003008000df01ce448046d011f0000808125d70012a084de0cedfc003c08040450443ac80960800175bcda80801435ce48002e029b44003e316a80000609037bf00002c80246fb48c003c08019c70030ec805801ade40062427340002808000350f78f0804408202fd00009881c8080c197005d38807808082fd00aaf880b212c414010e08019a3016518800229cbac000a0811171004890808a060f0c001a,
  0x80006502a008802a080dde9000acc80300800445004b648012080220f00d67080700800277007170804a06812c059e081762d0026a0803208000950800115057005003a08000296f646880328e9c3400120801aab1f6240801e120fbc005208000c1962b2080140e0f38008a5ad3c40028b04cfc00fc0800b2300c0e482120800ceb42b288805208000b308003cb01b27d001a082d2510001a0802408004271458f88132072704002a0280600052082a1970000fc80ae080136700a1a080060800907001bfc812608005fb150828800e02a95c003c032f2400fa063180014c1985c80100080149f0fcdc880d2080032b007e54805008a46c0066435fc8001e08401e300005c8028081cc25000444801a02cc38000627a4ec002814640c003c080037100b934807810776c001a080044300a0a0810e080617900bcd4829208030950053a081c401c688006c080d73f001e8080b45b1ca8000a,
  0x26273000ca0a1b90900000c81e2079fa8014a0801a7b1132cc816208005f3166a0081b40809b930006d881280800bdd04355880ae08036ad00281c80220e863800240a34a00074080615500f2088058082b7cf0005e880d208058c101e5f4800e08018c700d5b8802e08002d7017c1c8018080035f01356c800608030a300f7b0802a0800e4b0087b4800c0801505000cfc801408002410073c4804202ec8800e80802b5505fc58816a080260f042b3c809c6ad2b400220804291000ee88006156dbc008608009a96f36208172080006b0466bc84f8085be4005682b220000c4658f8003c1c3cd0006408016ed018f788080089dbd3000028803006a858006a0800347005f34806008a488100003c802c07a194004c080065b02646c8032080134900910080180800241112d50801e0800925001bd48018446d8c000608002f5008c48804c029f400008080004708aeb080700803e0f056310800c61fa280008,
  0x81d5db001140800607aa6c000e1c75d80058817cc800320804541044f44801c3e3c1c003c14d624023ca262e40012082e3800045e8f900008080bd35001c60802a2164cc006a0800a97285bb880140800053045650808e23dc6c007e26b1580164216c10001e06f9c4004608002ab0276a88036080040903decc80920800a6f05e408801e08014d5020a6480062b6d30003a09714c00d85c7ef40096073980027e460cb4025e8f60480048407ba8000abae1cc002008004a9007f54800acdf830006e26921c00ac08000c70a2714801e1024e0002421d6f8016808006110098588096189d2c0026080e6ab00013080040800329030258807408000431d7520805235ceec0032d47628003c08002ef6159e08012af4af4011e080201b15c300801233c654005c01c45400ba,
  0x410b4002a080026508002c50197510010176610000e4feba4009c15e7dc000a080069d00295880200800b8d0026988036683d0400182c5a14001e1230500084080387d01394881208eb538003408022f708fca08156095f7c011a025a4000260800a1f001c548082080d5c1000510800c080076d002e38800e08001af0092fc800c087c4dd00008c8066978f6800f60806d610017a480f0081500100067482be03b83001ea3b651400087c3cb4001627588000a808038cf03021080a40603c8000a0800a6f07161c803e1ee3480010080009709a3f88014033ef0003a08024f702a3cc800c0487740066080009d75b50881a60805cf900095c8028080187703a0ec81ee025b400040081b3ad000cc080620800c830065cc802804a7cc004a080042d04f568815c08024d70017e0840c1d01d8008c08036f7023710810008028510011708074082a3a90002a88004,
  0x805f5d005a98803a081434b00036c803026befc000803547c009008002cf0c6c94801c0810259005244835402c27401982d90240020090b0c0006b03158001e080b4490041bc805208069f7015108802c08005c914c560807e08008e91ed0ac80ac1a7744031201be5801bc73923000260801d41000f14801202f8c0002408013ed0d62988004080070910bff0801a08047a5000b8c804e0833aa30002e0800610180400062adef8003608fb34001804c12c000639cfe00096080195b00cdf4801e49fbc8000a9b8d4c009c080c3e900024c80143c68e4010008020650582b4812608000d3549fd882e261ba2c00124e741000480803f6701d1c0801412f2680028d14fa800320803c7100781c805a0801127007390801e29eb4c019012729c022e0807705000438814408014e30030f0801422cb98002827b178001a,
  0x85e8bf0000b4808608bfb80042080023b08002c501dd450012c538000042080094d1ac774803c20d254002e08060bf00034880263d0dd40004139b540084081171d00027c808a08006790b72e8801a0f3cbc00041e11c40006081dd6b0001b082760f55440180080246b0d15a4814a774c30002408015bb000b5880b4086fa330000c080383bc6b00018d77fe000968d2e04002e080156b007c08800603933c0014080071377dd64803c32963c000c0801aad002584808a080033b088cc081740edcc80226080232701f77c80120801faf145de8809808eca800b4032990003a080b0ed00021c808008164710009bc8196217e9001be080032b24a5f480d00800c83033a7480380c53ec001008000b30454d48012080038b02f2e080540801d350ac158802a14a9e40152086e4a9000040800c081e29f000da88010080023b0800295019849001e080030502970c803606d3200014,
  0x800b47001f5c83ec080be2100034c818c08002efbf6c3c811a3fd1f8015c04762000160800125133bfc80320800623496330801608017bf1d016c805a1f503000261a7b9c003016864c00064a19b800be045144000608003f52000d0801e0801b250aaeec806c01d9640024080010f052f8c8018080b9ad0010bc80480803e2f0012fc80029ade700042080c06d00163480c408021d7001ddc801a04759000f0079450042408003a9024f18806c0800a391fcdd08006080122b097bb48024080033d00b8748078080d247003cb4836802a6ec008e08012b5004f2080261cb274006608002a50556d880062027a40004154524003c092634003208002ef0def9880062fe1bc004e08002332256b0802e36dd1c002c950c14002801b2f4001a08000c7581f4880ee1d598c0128080136904ca74805219b88802c00599c8011e08163c003c,
  0x60f89401be080aa8300154081628bc9e40022023e08005408c6569000030802408050fb019b488006029ab40068667274001e084f2e90000d0802e080016701e9cc806c08aa54900006c800615d1d000560806c190037e481b608347d100024880e208015c5014394804a08004a903c080801ca6876800146cf3e0013095c940008c11076800a6080023b016ecc81742fef4402b80d802401625994c00006080014b040e3c802c0d193c001c080076100972c806e08070c70002f880ae0e788c01500809d2700b054803c08001150bd59c80403b93940014080a5c100649c800a05ffe800420802bbd00369c800208005270af07080061fec8c0024d0471c00107b4ecc00540c8004003608015f705f868817c08013430064d08024026e8800240801a87000a00801e4bb20c00b208008db3d19a0806611e4dc004a080010f682f008022,
  0xbe148009c020ba0009408196b70002288008080012501af688018312808000607565c003c01e33400ea0802345000860807808037df0015708010dbd710015e0234c400f00800b4700e434803008218e7000094800a08002f5010c808018080017f00c9f08042080abfb0001748060080566b02a4d4808625a600021c06bf9800400801981021cd880840897c670000c08116080c8950001e48172080102119539080f61ca8d4008627f4b800705248680006039b34005008003c701304c8070a95cb4004e080001708002930a3a71000e8d766400960814cfb000a88802208196ab0001d48036082c03f0001f880aa080160f00301c80165d3c1801462dcb5c00640919ec02a26c8da0001c8217d8002608028df003ee48072316538001e1a2e7401902b4b2c00b00d28d4000a08034ff000438808c678b3001420467dc0048,
  0xa1d440006080044300fde8801c436350001e0800b1b1a5704802a08000b509024084140809ab7003e2881d6148924013e087830001c080f01f0007f8803c3f1ec000620574b4000c084a02f0001548106080006555bee880b6080425300ed74800a080321d009ca8800e0818415001fc4806617a070002805a1e0002aa11504003008723d700003c818091ff2c000e080e70001846dd2000940699d8002006db68003a080158f23a83480265f63a8001008001fd008e38806c425d00038a1226dc02ae0804609001550814a316504005a0815dfd0000b88024b4f500001603dc8c0048056664000e0800d4f001768802208089cf00435c801417a74c0006080245f004df080100801ae3005790801408002b3006f0880540802e070007c08004080060d74c8f881f4080062fbac1d0807628bb94000e099bf8000a08006f79330e4800e,
  0x8011390ff4688020080026954b948803a08002f5589be48048080008b080019904164d001e08042850004f8803c080040f005d9080b00803c11003110804e032954009c0e21cc00280bb4ac00ba5ef5d80026088d7c900002c806603a16000a80201500016085a9f700003c802608011d708ab98800405fb500048080267b05acc080568b01b4008e08069b300022882b208002e7a622f4805011f25400603d5164053808008153d5dbc8018080229f027bc4808c045cdc000a080025100adb8801a16cd0c004008446270001ec8002080014b483370803408048a1001548801e08004a301e5948008091c1c500001480760806377025950801e08003b3011ed480e04c5604006c03cc44000a0800089028c08804a0801537096964803a080048101866081b80dc3d00012082473d0002bc800408167d700129c8038056c5c001e080172300edf880ac77eb000032062e0c006c9e965c0018,
  0x44f5800900802029005a48804a0cc0fa50000048028082148d0000cc80240801ea100834c801e080003d0800493074281006e082ce0f0004dc8054086312700007c804c080976f00077480480800df3009b64803008035e7005cc4800c031c2c001802dfcc003208013070184b8809a082af430002f480544401fc00960802f110adf4080aa0801105013d3c806008269b1000b84838a080026b5b2e4881620805bb10173d4804608015c11214b8805c0b99b00018080022db958a0802e08002a10dc6a4803608daf800380fd778000a206fac00780801afb000d5c8018061dac002408008711f4dfc8032090f38001e673e6400161502a0001208000e50620ac817c0280b401920810a6f0002e081602ec0e0020c0806f4d011728801e08008cb1e58f48046080059962a300801e0820555000594800c75a7c40090080a247002f64802408004ff05f67c804e15b6b8009208023c900271480d808013d5007f1c8016,
  0x800ad9010e2880520a037400626cdae00154080080f001e78802c0800de52dc9a0808a04e3dc01d80801faf17f9f4822e08031b1002dc0805024b0e0004e080c15b000c948054a8f394045c08026c90521d48004080101f1f602c80120800455004ab8800203aeac000a0800119ba76e0801808981c1000030801e325284005472dd9400300aeccc002607322000042c4168004e080085f03d374808a05d73800140a72c0008ec15354006e0800fa3000f28803602d364007244030800480800a6f5abf18800a080406d00cef4800e01caf8012a1529dc00b0d356ac02bec08938034802df2801c2024f04002208000fb050490806c08092d500df6880120801d35012b4c80483c37d4000805b2ac004658e918004a0805975002c3c8076180000d3d2948802406bac000140857480064111c300024,
  0x809b930001f481661f1e0800723bdc6c034a8a0220007c080052911cb08801a08092210027a4802e67f728000867b2f8003c08088a500fe3080700800251bd0150801e0801669006b9480c82ecc3c004e08006d3003b4880349b4f60001812ddd00014067f58001c0bead0000247914c00280f2e440014051e740010080ced700012c8012080900700ee508014055138003403750000e0080138100ca4081965a5c9403683c93c402e008b4e9300006c81bc4c035c0024aa7f84003c0800907056b8c802c080eac00525e79d0002603a514000a2e6290001209879c00140802eeb01e2bc803c0687040012080010d08001990e91e90004213300002608000bf0800101522b8d001e183b98004e08016130056748042080044900963880c4080004322b4b0804a402b9c0024063524004e080060d2123088048,
  0xc28144000c0e7eb4012a08000f1080051b02f68901260c1be4032601d260021408002bd025f08815e0823fc90002bc803004ed0c00040914ac0030080210d08acb48002080f5fb000290803a0f67d400440800685064714807008001b73f4e548144100003b49e7d4801808125990035f480022840d8005e01cc5c0014029d8c003c0829611000cf4800608000470c391080280800e270c5b2080140801d7d003a48801808115a9000218801c0802a97014610801a6aecf401d808ac5d300003c827e08002c5495fd08010d3719000380842ad90000a08040048ae000ec4e65d800ac08020ab02c67080780c8700026c0c8558001e080099b016504804e0255d0000a082ca25000b04800c0800ae51456d4807e080b7d3000198812c349bf0000202c25400ae080127900fdf080e2080095f1c49f480980e02c40048080022d01e02c802417e184000408003730114e481dc,
  0x80a9df007fa881ce081aa730003a4809c17446c0048141e3c00300808ec70012dc8016080004908003cb082cf9000e0800e2700555480043c38ac000608002f91926d88012080018508001fd0494dd00f20509e000100800ed107080080140b4a7800303ad038005e03150c003039006c0014083921700035c8064080017f08001bb08988d004e080947b00fd50801e0826e75000324801e086828d000048809c0800517080d60809002a600004a08015cd0035b4837816c72c00220805c0b00031881c20b12040092080017b20dd70806c9a0318006a0800d790046bc801808147e3002c1c800c03c3fc000c08007f7007c44806627826800c808017c9003ff881180800883a4548880300803b71000648803201a314004e1665e8008e62cbbc00060ff21000060235ec001e08468e5000048802408003a900c4e0800e08004cf014e9480040913cbf000024802a08001a5008c28802a068d240038,
  0x85f01d000084800808009d900c5ec8024080062302a6bc80480800755064f3c809a080365302e8a8822a09391a500001c802202121000140800107080046300e1b9004e05431c019005984400c0022e9c01520800c73002828826e2dd1f4005608004a9003760800a597aec000c08001d30df05c801408011a500e074805e087d68f00003080260801c2b076424801219a32000180817eaf000290804e081466b000664800a08023a704d28080420800f070346bc8068080a4e100106c828261b3e80208209f880056082cfcf0000648172080008b03af9880a22a77940024100000b9632ac802a0800239077268803c28d430000228dc5c00460af7a0013808004630065d0805601c69c001205efa001ce1e53d4004e081e575000238806404d0a000320e80fc002808060f5009714803e080300d001db0801245db9400340800089080014b048abd00b607d2e8025e086138b0001dc811a,
  0x83a9e40086080e129001e80802402094800600800269006068803a01ebdc001e092d0b100001880540802615002be0800c080016107e348802c08000890800115050c510016445a34006c08018df001aac801408009fd024754803c2776fc006008041bf0278148036085e2f70001a081cea807dc02a02da7fc00129df8a000120f9d4c001608000fb01f95080180e8fe0005a080109107532480b021de6400040800d5505520c80500800f3149c0fc802e0800a9904d5088084082a2090006c080060487140056080406d001bc8805802d798023c069860010c409758002aa5d37400c208029a104f43080400800fd106831080d808006b9044f4080ce0800805367ae48196235a2800ae4af424024c3775d400480a4013300000c8008080065b031b448076080705100a668800e080017500f28480400800049050a84801e0800cf1030d2080025f5244006c081967b00182c8010,
  0x800fd90f44bc8088080a93700371480140662240202299d7800b408015b5001200809c08018d700133880c20802965000acc807e0800c0b002eb880400410e800140805e13011e6080041d2e18008c08001e7034b80800c080233501385881b00800d8b01499880dc080040f009cf0803023d750003c0800bf512c528808a083a3c000208000710341208036080274d0007c4807e0802bcd002cd8814840ba680290042628001015a518003e080116f00a6b4803a0801ab902ce988014039530006cba138800709b6748001e0800a8101cc8c824e208280000a385644000c08000675634b4801e0800d130015d880240803127054ff08014080f6350005a88024080227f021920803c083f9e50000388006080029500eeac801608006c503f15081400800a67b0ebd0807663a4ac01520803d73000da081ba0807be9017e448368085c2090000f48084398084001e0eb3d8002808001b1122e68801e,
  0x84220b00017c8048080241900829c800a08000bf08001bb0bd9d9006e05614c00d2071a6801ba0801591000c9c812c08025070d7f9480ec0461cc000ac478e0004408061800420801a2105a4848006c540b800040808189006d8080180800e210236708020051ef0008e02da5c003808013c3004cfc801e0919803000038807e0801ae300182c808a9927e8026208000f10800251014c4d03e60800d21010298803008001610110988072080743f003dfc800a08005ad04e030804429fe28001c08078610002108014080346901833882e6080009d4146b4805c080c5fb00202c8046024078006026a348003808098cf009818800a65a3cc004e9817f800200801c2d002d5880060c619c002205f4a8003806ede800160808b0700809480bacebc9800fc0800f4d036f60842808006a361cf70803608029d5002534802a2df0500102028d2400b807e3fc003c9f4cd40020,
  0x21796c005e06b20800080801e3d01d21881cc0802383046e60800808008a5014470801808056e7006320804e080006b08000d305cddd015c082ee1d0000ac807201b388007008071e1000498804a86339c00b8cfc1a401a001cbac00103de3cc003601aaa80054080623b000b10809c080004f080007103aab901320267fc02ac3ccd44001402fc0c0006080035b0644488006a2a5bc005a08111790006b88142080022d08003fd00caa50066080065b4b37088030030bb8001a080454900065c8048a9d4f400161282c8006008000b502a138800208003d10d53f48186080348b00e308809a024ce4008a08005170061b080aa0800f5300d1d4800c0831271000554803c1e336400180d0c9401e4080036d0121d4817a08036f700b9a08014080846500390880344461900008080002f08000e50bc201007c58ad78001a08000bf299f8c8066459ff80096356624000a08011630fa9988026,
  0x804d8d01294881920802cb302010c80020634a0001c0b6058000208000e501459c80d801d7c4000a0a0c2000200800e5d0e1320805a08009d94794c480121e0c980090cb2b080016080017536cb04803c080051700a4ac802416ee64009808013eb0051dc8292080eaeb0047b881f808006850023b8803c080017b03bb80804a0e84840006083e60b0003e0801208000fb222fdc800a022f08000208000e93bac6480460800a63003348800e080166f0113d4802408012290010948054195cf4019c089a5bb00003c81f2080059fc15bd0800e08067310014fc80a808685af00006480340eaef4007a6ffa28002201d0340038019ef40018,
]

theorem S0 : RSFrame.seg 52999849000000 52999849997896 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010114514100515515415554545555010155554514555515555554545555504540554555554055155545555155555555555555515515555155555555555155555555555555155545555555555555555555555555555555155555555555545514555555555515555555515555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555554555555555555555555555555545555545555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999848991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52999849000000 52999850000000 52999849997896 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010114514100515515415554545555010155554514555515555554545555504540554555554055155545555155555555555555515515555155555555555155555555555555155545555555555555555555555555555555155555555555545514555555555515555555515555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555554555555555555555555555555545555545555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999849 * 1000000 ≤ n → n < 52999850 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999849000000 52999848991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999849 <= b) (hhi : b < 52999850) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999849 52999850 RSData.cov b hb hlo hhi
