-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999961
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:20.79705+00:00
-- url     : https://prove2.me/submissions/014f5a25-39e8-431f-a453-fef9106b45da

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999961. Every even n in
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
  0x80011908001bb06d03d0016840030000808020ff03c560803c086a571000128802408018d90256a08010024cc0006601b4440030a77d4400480800c071de65c803208021f501d2a0802808014590160b0801e038bd400f204a63000360b177c004c08067e5000edc80622aef480114101b4001ba02e37405c02a18ec00e436743c00180329cc0046080fa0d000cd88036080092300200480500800f0b003cac80162e86f0002a6b4474001208005ad02758880a24e822c00440803ae102e4b4801206a538000410e0600078087bffd000090800608078a10002dc801a08596f900025080280edba0001203ed9c00780811651000e04802a080058f0063488024621e70003208009a3013ed48004080023b074fdc8014710d44005a0806421000ef8801c2e8090004e1000047080006d04428d001247b0b0002a18f63c006e08077ad0002809604,
  0x802a97000af4801201e818004223d7c4007e01ffd8007c08001eb0800347008641005439aed80024080671f002af0801a08018b901b62c809c31dabc005e097cc8001a03a5ac00301c160c004c08000c708007ed01c19500540800eb10023ac801809eb8c03daa985f0007c2e39c801980800b1190a5d881580806ceb0035f8809608004a905856481540814c39000f2480ec0370dc004808697130001848030080040707e3c4801608ac2a7000030800608012b300315c801ad011100040047430003804306000060800641022e34801c08004c1035b14803c08060bb002124802c08002f91354f4801602316000380800097d3b170801608002810221948006202ff8003e0268040046083a9390002d080da120f4c02e00823647000da4829a08eff802d00274980014087b9d700014080180800581026e7080b2081c0030000cc8062080aceb000398805808003d102ec08806e,
  0x22a880002080043f00a094803c02ad1c002402c15c005e0e0e08001408000bf15037080641d7948000c08091f100021080620800ed5001064800a080227301c78881380835bf70006a880380810f610054888190073c08043201d52c015c16a1e4001a08011630fc358805201bfe4011a645f30005c0225680040080048104456881280804e67027d88800408002a1059700802c0801d7d004c28801c045c90000e3ba20c002408367030007e4803c080132715bddc8012ade8700036023f54001e1216b80046080007113fa7c854281a058004208007c90098b481ea87e9a000600803f3b00ea60802a7deddc003818be840022088d9790000d8806c08004ff023dc080360805d13008ba4807e08051f50012488084025d7000120800fe901d40c800837267400060665b0001808010c12cbd6080101eb1c00030069ae00002,
  0xbec02c00300828007000294800e0ad175d000008805e0a5d8c004808004253f3c848002047d9800a2080c07d001c3c801e0800067057ad8807608a41df00002480a202c2c8003808011a1044278833c14d740018c080f2ef005af8806aa2bfac00c82dbdc4021408008bd01f7c48048080419304a67c803c5a5124002608127fd000cc880340810f0d001e608008080201d002db0804e27e76400ae8fd3e8005808000a70800151351f79002a08001010bc3dc8012090f90003e03061c018c0620fc005e0a6f2000300800a6f295380808a0805341006aa48044ba6164001ea8f7d80046080023b009e7c838a0802cb301d118822a0812d7300011c800a08032b30688208006031d3400060801b050027d880f03c47b800502a4fb80064080158f0ce7c0803e0802bf3035ddc80602e777c001e0800167080038f01e3c900d80809953008fc880940814563000d50803e08001eb22516c802e,
  0x80065b01035880780248480004080011508edd0802608001df063d6c800a080006704911084ee08005811a060c803026c21c0016721008004808004cf134e38803c10000474a26e080140800241106fe8802408004a93155b0800a08001b7080028d07c2cd00fc0801639011004807a05e810011476d5b800760eef2c001a083fbe1000128800419d9a000363cc44400142f6a6400960540e0005208140750008f4809206cd18001808000a305d1e880120a05a4000a080095f647e50808408007130037f880bc080006d0d2490804ca9243800560841ccf00010c8030036ff40046080089b09384084ac0931a8001002b9680006272a54002c288b5c00420460a0014808017e1009cf08366080107900987c80aa1561100078080a74d00c5c0800a0994a6100002480180802bbd000b4c80b49dba4400320d0cd000120800679194aec800cc452240028,
  0x31be4c0096c1b240000e49a54c03000bc6caf00000480a201eb600028786cf0003808363590000a08048080b11100017082b83724a0023425646800821a13fc0008034a440040080514900087c8006080028100caf8806c0803b890005408006080076d1f3c5c801208004bd058e90809e080013300c79c806408003d7170c64800c080b33f0002f48030080061f011ae4810e080015b02677880320214e400220332d00042180000b3821c4800e0a94b0000a06edcc0018071e8c0020084ddc000c02d1c4011808070ab001fd4804408012b528427c80b805034c0018063d5c001e05ef800056769214002e080051101150880840802b33039bd08030080acab005cd0801e08008299d66ec8014b206c4000a2144b8002a025d4c00a2080001d08001e7987f0100260818e63001c4c813e08002e71f5298800a08004eb003bc480020e5b20009c,
  0x80222b008854803c02821c0016080148d002ce880440291d00040080142f027bd080ba20000073e32448026c8a170001010ba50000808005d5003500801c080d655000ca8805a0809c2f001cd4800c0802921004c8c80d40801867000d94805a080179b02f36082020800d8d0055a48036276990000c074c880024056130011a0800161030384807401ca3c001608000e90306d8806287d9fc009c0854c1900019c81ae1213b001940740f80004082330b00030080920801145005c5c806a0c7068005405fca0006808011ef001eb0813ebf6c74001208009e305251080180808159002d40803008376030000a080360801a2f0b7c048022cd0710005401ad18009809dec8010008000670a0668805c0801115011f2080a008000fb12dda0803008163c900258080500800b47b0ca20801808102bf00107080820749040024046a640002083e5150005e080160928a40024,
  0x8001cf0800455014cd1000e0809fa300c4ac802808029a700ca8c800e0beda800181ad9c8003a100039703ad048002024760006008071d10007a080240799d80004056b50003808000c707d4a08022a1b44c001496244c007008000c1080041b02529d00f20a147000100d5270005a0802c9301c6a480500816e2b000a9480e8139aac005492a71400140804d590007ac804e8b66000060080f4750002c080b40818a4f000158802a0442dc0126081564f0008d885f803163800600dc098000e0805cbd01d42c8010ac097400660800cb504a88080025eb84400760877b1b0000f0801808019971498e0809e06eef4007e1d202800d6082608100063c801208005a705467880268a586400460802fab000a80802001d74000a80d39100010080f49900273080120803a670009548012080d5fb000348811608144c100043480ae080010704040081f208007ed001f7c83c0,
  0xf051001d6992a0401fc080037702909481860826ef10000c080140809af300c118800c080014b0800313015c810004080038f08007f7003f1900500800281080050b008ab9000c08027a70008c080640809809001428800e0801d41001ea4804608001c1029610800e057664000c08001f70f49fc800a029ec8004e170094000c03da7c019228425004342ae8b8008408019b10547408040081c489000240803025ea200048080032b062eb080800800d1f62dad0802a07fa0c0042080035f01c778805e08001f30d2624810202cec8015c08002d7765c0080180807e7d012510807408003c71c4738800c05baf0002a08037df057a84802e080199300492080689b1bb000040801231000dc880060805f5700050480260803c89001f30807e0f5cec0042080100f3409108064080023300d00880420800d1337eccc804a3c87d00058a86ae0000208006fb0259fc879e0802f0b00e5a08012080051b0a30b480702ad2fc0006,
  0x1bffc0012bb3b18001408001af080028d00b811006408016cf0009d8800c841bf0004e080003b42893480267ebea8003608311bf0005cc80420bc06800ac08000bf080018d012de1001e0800af30d884c8008080978700235c8048d5343c004e9d38b8003c2af5f00016905d6c006c080009d15b42480f20801a69000ed8801c13293001f40800cbb0cced8807e0ee63c02800802e9d066bf48062080229d005b28804c0873e850000308018083bae300006080aa0804d9b00219480ee080008308000c7b1c6f101e2080af33000ae4810e0809f77004690803a5a8034004e08000c1026a00802437a688000e080327700740c800673b61000d203998c004e08c388700007080281143000038077030009a043dac003c0871edb0000248042080160f04002080380831a750004f080580c9e4001a008001c9b620008108211ff00214080057703e74880240a1b80005a08029d5067c1480ae,
  0x8aba97000018804e08275b100039c8006080f1150020108018075ae0001e04fddc003808004d51a78e4807c080a99300045c83f20286a80034080009d0800355022b31000e08033d300190c8018731f5c001c0309e4002c808ce4003c0801ee3001eec8004333ef4005a940fe000480806a750020d080e008003770cd99081e608017272408ec8034080cf9b0022bc80ec0980240150080010f025564819e0699f8004c32e89000080313c000060383140028d691640054a591d4000c3e8f74006c0315b400060801ac90009c080600800d550217808108042ff0006e04ad2c02089c80f400200987b55000014801e08ad2e5000028800a0b1e7c007208004b10103508050080024107c9f0801c080024b009e58825e080665b000684831208008c301a3b880da5c31bc001c0dc08c007803582c00860800af1005c50801008003cb004bf0802a,
  0x804e8b00346c801e0812f830029e08054080d463007838802408520e7000050807c0801999005148800808066d10005388066d54c04008a0804339027c58805a030d9c001208005030095b0801808002bd0649408024027b780028080007108001fd01fab900020800c830507ac801e05072800580800061033c48800808003290438688126cfb144001c01edd4001808337c007e0800af1009498802c0800acf00a9a080240816a6b000488808a0809829008f8c80fc080569b006c5c82820800e1d012b68811a080ae05001f0c8072080652f000790800a081c393000bac8036080043f004ad08006080336701806c800c08075f500038480265937400084080667d00a708812c08b78ab0000a08030101380009a0a12cb300000c801a08092f300041880160d06ec006c088042900006c807e080227f03307880120809bf90009fc80fc080ea89002c04806208028750c084880a8021ea8003c080031d008e3082e86ea3a000dc08016e1006a388078,
  0x80f937001fd48006080003d080010d16c7b90032c713d40018083084d00004c8058080057704bbc480024fb080005e02400c006e40d978002e08097cd00ae3c804a0425c800220801b41000c3c8006080319903c648805c08004270037f080e808017090038a0816e6e1d5c0804087a1c70001a4800e080554f000620800a0801b8300089480061da6000008297d10000a0803b210007d48042087e5800180802f7d004ff880140801d1b002900808e0800097235d348026080346900068880160800ed50a9fec80020b3eced000008800601a3fc00064e3a70001c080047f00a9088002057a54005a09838d500002080060801a3f001d74809a901c200014080015b080025f030339006c08008ef420a608030080f1a5000140805409ea3800ae0802e7900130c800608006d301b610806c082208500054880a64cb09c02ca0863089000198843804d17800660802669043f74808a08189b30000a8801e01c83c0008,
  0x6b6664005a0800b930436c881500806a3d001788800c080004304a5b080e08ec73000a0027a50008c95f638012aaede3c01e89f5f2400dc0284c40036080fcfb001dd0805a037074001847ad1400140842fb900004c8006081228d002f688006080e84f00024484000809e0b00a0bc805408022390398c481560802b7b032208801208003f10d383c80029b0050005a08000ad080011925f01d004e0823729000080800a4c45bc000e265f30001e01d9540034080f68900033c80ba080578902cda880200863869000148800618557c007e0800e75005950803c3e3fa800ea083d53d00005c807c2b1d9c026c0802af109280480c0081c30f00065c802e032a7800f2083403300066483360800043080006b0a36490042169cfc003a13b8d000600800761ac62908012080024b04dbec80020b8d3800420b6b340076714528001464dfb0001e080019104d23c8010,
  0x4e364004c02256c000651d15800ccdc5bd0001a192dfc034c05db3401a00801319003874814486b48c0006086090004601c8b40006084552d000258800208017d506c184802412e89400465fbaa000060fa0a4001208012b33eca90808c13a6f8004808011f522cc58822c080000b08000f11f671100fc464b08006e09c40c00300900b1100001480a008e855900003c801208000a308003770259c90042084da230002ac8024032d8400023552e80046026664002608006b908e490803a03d854007208086b70005b880147c7a7000c6080c9d9002d6481620805d950041e0807c0330a8002408001b108003f101296102de0bf65c000c0e6e2400520804bbf0010c880d8538818044c080305501d4a0801e0804bdd001714802a08018c112b8d080189099200082080025900a854800625daf000082a8180000c080169f016cd88016,
  0x23940000608011ef2ebe4c802c080065300e3ec805a0804a45004198801012dd2800ea0807dbd00248480aa087376900002080e2081aa5b0007ec8074080091d668aa480420804c3300df70809608f1bc7000064828804db3c017e1db848002cb94760012c0424d80036080872f00811c8004aa0de400421a4ab0003601a1b4008a04191000cc082e1ff0001c8804401a150006008015cd008d1080643df008000208157a50010548036080b6b10002388028055e4800607d6b080018080056508890880f8063e1800762d32dc01f20800755073d28812608003a904b9fc832cc44d94004c0c79d400840813b4900045c80260800977424bb8801c080079d049e90806e2e157c005a080fc4f0014e0801ebdeaf400ae2782a8002898167800aa0805a4d026b54810008013d5008e2c806e0809f7d0005088054088021b0000e080340800d4f0059588026,
  0x8026c307a92880bc080108510586080225a2d0c00ea1df7d805a0080194500b8f882ac1dc610000c10f128000608004eb6e966480260814953000200800c080cd6700287880640861c190001e0804e0802665001df480380845ec001e3af32800721068c4002a1848e0005e0555cc000803d7a40078333d7c00120823b7b001040800c01b93800300c8fc80004234fc0000e080066507dd94808e08015f712d60881342caca0013c09a8ba70000188062080084101b6bc806c0803c1100f85c805e3e9f70004a0805cdd00738480240803f0d0075ac802e0800125017fe884c4080163d02cc90817408007bb04d8a88082080094f00804c80261b3898000a0800989020db48018d559ac005407a52c0036046380003c08005cf003f188002683d7c00400802e19004f1480b4080c32500051c801408043a500065c800609bc78001e08029030e1f348076,
  0xa57b3f00001080460800e57008a3c843e080871d000eb880960277ec006e080127d00772080760804ce1002ab4801e0218580038085f44300023880602145380022080107b015f3c80e008006c5023b3480a8080aea70001f48012080a9df0003d0809a2e6194004420ac4c0030100534002a0801fd3002c6080ac080a6250001f8809615851400c81bb4a4000a03b0280024080009dd184108042080040f08e4348012043038003208015111b9e6c840e0812a4f000118836008001d30fae28802409c040001c081ad590010f880420b1d2c00ba0800059044d90802c081959d001ee8801c5a498000060801ab100a614804808011690049d48036092058008605cf0c000404290c006c494d3c000c032e8c0006420a08009619e8dc00320817f350008f88010039438007e1102ec006208002cf00f2d880540340f0004893e8400094,
  0x30000037673588002b92f9400ac089b3c900009c804e080229f00fff0803e0345dc00060801c99003bf880c40274800146081ae67000a3c800408007dba9011c8024080006703e724804805e7dc001a08014a10549a080640815bdb0010088054020b50004414601801800816bcd00029883e2080050b080065500393d0042281b200018080025fb48af0800c01d26800302faa380020641ab8000a80a8f400da082036b000110800408003b90ac6388042042a74004808672b500012c8032082b59100019080be080007105b5cc802621f5080024084d0c50001a0802208017d506ffb4807a080004705ccd88066084820900004480940802597000744803604b318001a081a8630002bc801ea84aa801a418ad300064082cf7d000258822a60411400041e438c003201c328001e0800b9b002614800c0803f7d00490c800a080b047005820809608005bf01c5fc8036080594d01a5f8802c,
  0x2069d0004e056eec006008041ab001e6c8074080982f001ff480d0087fea10000548018170bbc00320e3888004e080685700e344805a080071f00ab68800a0801645000b7c8066392bf800140daae00010080001f0dc380803c0ec2c800a40273400100080038b00a7408036080738d00212481c40800655003b5c80400813f07001efc806608001e701ab808002080128f0d7c8c802802ca6c00c808002e7007c84818405e86c003608000b305b2d880540802a650a9f80800e1ae42c006032d1ac00400803a1500117c8030081434b001a048030c511440042110820002c08030ef000ec8822c045e10037a0801f51013bac81785e077c001454c7ac003a08000e308001b102d571000e0803c6b03e66c801236b050006c0804165005df880040802573003c9080201518d0006a0803599000ec480120804e170217388014082b14d000950801e080296500109480d60801f670070688060,
  0x1d9dec005203b0e80018080013726f5088006049344001408024670124b4803601faa800166f8f4c000c080050301ed74800208011c5001480801808016d9005c50800a080035f0cdf44807a0223a803ae0800e3503350c802a0a209800100800eed07ca88802c081275b000ee080305182c0000a10002590262bc8038081410d00280480880507840032914a28004608009c700c32480ce0910a000b808067c1003c30818e08000e3080052901e45500ee092478001e0809b2f00021c8012858918007a0800419006a04801c09ecb1d00000c800c08000430b3844802608004cd003d28819c080010d05a8708012112c5c000c46cbfc00720800e2f0076b0806205bb2c01e6080d537002d20824008000a7d455a080640801bef004c38807201e45c003893198400060800125c3ad48800a08012b50083f4802a080a28300189080d81cab20014008707f900002081aa080055768d40c802e,
  0x837ead000154802a0800cf70054a080280801d5d000e70806608001f708294480601ca6c4005c080100305d88c80ee0815b41000a50803c08037a90009d881083c33780078080754d00a0f8803008005ad05c95880080800cf1036b78800c0800b2900ad308052c1c29c00e408024af00405c821208160570024a082da0805cd7021aec82361a26000028080082116005080380800a610290c080246bb4f800d0135d680002080085d020f6c8030084c0f300022480480935bc018008016bd0147ec80880804b5900120c8012236d90001e0800fd313d1548018080103d1c4b8c80120800d4f6868208014080bfdd007d78801208003770081048064080340f0013d480d4080199703be3480bec831d8002608176c00160804d1b004fb0800808005d10166608040452be0028803c8700002080648d0005bc80ba8f3e5801362e50e4031208161f90003a8811408000890445208044c6a268006008017b9008b78804e,
  0x27060000c0b9f88000208359400122629a0003a08001010800185014dfd000c073ecc0060080092f00285c800e0811a730006c8807074fe98001e04665c004a0b1f6db0000088004080007f080067903018101c20adc0400120812a85000168803608000952cc124802608024050009e0803c0dfb68003a0245040494080048b05aa1c811e4aad5001740803e7705647880b6090c1c006435de1c00060df968000e08122d500160c80240adfec000c1563640012080358d003c588018578d68008a306fec004025941c00d8086ebb700003c8068083e785000044802492ab44004008015bb0047ac802c083b74700023c803c02041c004c08091450001ec821c0803ab701b6248374080033d09a76c827a562f80003208001eb09a7bc80e45a503c001e037618000c080002908000971339010012080438d01f66c80160801517066f908080080069d314750801e,
  0x8001e700a0c880660692c4004e0800599021de0800208005ad01865c801e78176000340808df70017288008080051500c658805208010a5003e7c800804321400123d1e90001e26b894005208000471c0350805c08026350035c8803c08013450d60c0803608009ad043bbc805a080259f100f6083660e1fbc03f6b2eb0800100800223016848806604fe84000c2f39dc00c8080353b00518c810e02693800ac04b4e0001a121d6c001e085effd0002308048311ba0000a08026f5001e24801e1015500012090803b00003c80540704c4004eba29280006080286100410480180821c0b0014ac801e2f6d30002608136b10025e4830a0803d430009908092080103919309c8060080179b00116c81c608008270c9d20824e0910cc001008005779fc0cc803c02cb8c00020885f31000148804c080085f010110800208039a700295481260801b65000d4081e608009a30726dc800a,
  0x8000ad03adfc8024a342ac001e08041770049308094080095900dc688008080778100192880040df8f0001e080026b006ccc800624e2f800801298380060080305b0034e880280800b99765a0880960801d99002a9c8038027a24008416e9d400240800737032524802a08005275a629880465b773c021c080f02b0001a4844608000e9455ea880900800c2f03f1b8825008001cd04c428802c0801c73002bd08022064dc4000250ead800660800da302e13c80162524b000620811f63000dcc804e080346d044a70814208001331238dc8008bce2c40028080003b08001375b2805000cc64b24006e08b51ed0000388010567a38000e08005bf34366c8042080ad5d00051880cc0ee0a000120808df500085c8004080c99d0054fc801e0807ba100b358821602094c01ec3472a4018608060bb0004388102080052f02184c818c125b14006ebe09f0004c08734800448a02b00124,
  0x8bb9000b00801f9902887080ca0800cb90f01d480020a7e78001c2abfa000e41c4e68002c21b5c0003c34b5c8021c0800257080026b015f1104ba2e29240074080099b02ff4481600815c310002ac80120800427b17bf080140808e8d01083880546f03800036086d49900007c8010026ab40024080011500d14c801208002c508005d1007f39003e080f0f100035c800a8ae9b80012044154005c073c1c005408cb29d000074803a08000b30675008002080c1810009bc807e08000ef59f6008064080026b08004b100ccd9003c0803eff007440807a0800c910090ac80346ef484010e080062f0049c88032080843b000614879c11a5ac0056080095f162d00801e08006f76f58b4807008002ef20bc8c8044080cdd30007fc80340801145008a0c802c080356f008ac480300e512c00067dff3000485fef60003a08001c9322494800c080112700335480b4080751f005eec806276f2e80004080067f0061208056,
  0xe83f8006608000e3080017b010cd501766236c00472080017f02652c80c8080028104900480060800067080015d1a1d41002a05ee34003008008ef0742e480240802fb300638c80040800125080025f0d293d004a080e585007348800c080833f000590800408000a7032778802a080024b006c8480c8080119b01eab4802808005290470048036080017b03dc3880c208086cf0009bc811a080298f00091080780aeec000a00819c13000f0080a283324400d808021c70356f4802c0332ec003a080034700c6c084b208035410016c480460a5d50002675b44400120800641002f2080b4384d18002e08380530001148090552f0c0032080709100e5b8804c080166f02af0080080800edb0017f0804808470b100016080283e3a3000320801c09048b3c8040080433700cec48050080570b01810c81bc0800bfb004f1c8048081a2a300016c80720260e0000a08002e3011ed480021800025381e68803a0d81d400201b5a1c00040801993000c84801e,
  0x801e4d0707288024080009708000e30cdaa1002a13f10400e60e5340024c03bc1800042a2ca00576080327500e6f480b608001a37016a88006080006108001f304711d003608001eb0191f0807217a76c00541f40ec001c08000b509b94c8102080007f08005810372d900146741a0003c082d0c500006880408a96d8000c26349000360801b9100a52480240804f2d0015b48024389154000e0800611171548801e5fd754001018252c002adb6378005c01b41000409e99d0000e0bbfc6900000483dc080e3630023648014220f2400160b3f28003003b628000c0802c3502d210800c0dae6800ae096f47b00000c80689afa5401180801253013adc802041abd40168605c2c002e431f700036080002f080027709d075006c0822ad700011481049b6ecc0010039e1c003e0801db3130b2880122fca640042085148500004080580802d4d000570818c,
  0x19e1c000a5de0e8004e0800133c94f8c80128ba29800ba080b11d00399c80181621bc00060801d8701ccf8805a06249c002401fc5c003208000e33436b8811808006cd055ed880488fbe18010e030cfc0008080118d0099ac8036649000002404e8180016080195101e93c8084080c551004134801a081209b0004108018080040f5ab9208076ba92ac004208008410046b0806e0801085001084802e0262980026698e84002e9395100014080161907b938808202f30401d004b22c002a08079cf000530805e02675406ba08001af017e80804408010b10c1ac88004080001d0b367080380800e9500508080420a34d4003a0770e8003e01ca4400180800dc700254c80460802983012210805a08020b9000abc800e0800e4b0a1480800608098bf000a84802405fa040006030160002a0e69a4004602bec00006037b0c0006,
  0x1db9000542a416800340800b1b00894080240803cdf0025f8801408000493d8fb080480dfb40003c048128000c046e70001e567b3c005e08071830003188002080507700f8d4800402e3a4001a3c0cf800460337d4007208000679a3248801a080040701408c804804984c005208007ed1661a0819434bad8004201db6c000a08385490000608108d916d0056640a2cc000c24a034001c0800eb100b16c804a080d661000860803608017a5005bfc80d201e530005e3087e400120816ec10006908030035af0002408020ef02e63880140800dbd39dae081fe080247f00e03c8036080098502ade8800a08001c943bce4803cb1641400420800ab500dde88068c081280072080c3bf0009148010098705b000024802a0800cc721ad40801202b6140006a0b57000320a24b4004e08003fd66401081c2080c20500019484ce087ecb9000070805a,
  0x43eb04002c08001eb080033500af050028d22d9c000c0d2bdc000e110e2800ac0801df91b50d08018054de00060083f4330001e0804aacf54c01da080675b00047880729d12f403000800c9d00745482280813c7b00074c819c0540e4001e08000e5619410806e080103f002be4800a069240000e990e0c00700809a7f00c51c800c080085d001e6c80440816ac3000794804608005b325ad78800808004cf2513d880220800017080020b0c19750044250184002808009a30024cc8066927ba0001e080017f035f648014482c0c002e0813af5002ca0800638157c0038081f5e90001cc8052bd7ec000ec02fc980124483d2000268e47440604080075107d8a4800e0823cb90000b0803a01f4dc002c9d1fa40036b2f2e800060800151081f04805e08002b318d1d0801e08001d339a08c80c22a4210006c08050fb001b08804856b868007e0804fff02971c801e,
  0x80059544cb2c800e080317302c9308022457ddc007808006f1094d6480060d329000320ecb0c00242095cc0018113894007e0801763039c3880b20800d1f00654c80ba080006508000c1333001012208032cb003664811803c77400140800e17010bf480182bb99400be080303b00e4d88050cfb6780126080051b0106348132080266500c0b8846c03d770002c07439800105d07c8003219549c00043bcd5400180870b230000248018038244003e503bf000240800455cf8cf880300e14280028140c28003c080074f052320801e2ed4cc002408046250018cc80f801ac3c003008000df080044f015ff500a20804c4b000ae8810e08004d500757c8214080189b0411b481aa080067f94773080f208000c1020284800a08005d11903688174ac7850001e08001f708003fb00adc50006080019101e52880c00801c4b020088807408012bf0039a080720800f5b0dca44802a0735f80112,
  0x5a2f40006020e20002c0802ac5013af880280801dc5004de8802408001af04ec908038083727f0000808042080034720e9b484a80994837000024802a68c8f803c64e2ba4001e5464b00054a514b8000829b1a8004e3843ac00220296e80056528bcc00ac3af0bc002a080013312b460801409902800960802a5f0040948042080060d046208800408002b305a240800e05fcb40022238fe00006080026940f74c802c925e5c007e080099b3910008096080035b0094b480241cc7b4001e080421900a8b08046022d640008080b449000dc4801208015d701bcb080460800e7500164480840800a6703bc648050091706100002c801008005c93529a4808c7039340348089eb1b00001c824a08012b30e1300824c0801039001cf88084923d6000180800d210035d08020080594d0004108054533948007270ff7c001608021b50016f8800e0f91840088,
  0x80006503c1e0800e084c2eb00013c8004082529b00069c8042080010708001b100e2c900903285a800ce0840c0f00011c801275360802462f941c047408017f300118c811e51f5b8001408000530da5c0803a080025908880c8024080038b00aa4c801485c06c00248c5c6c000408011c300b79c80360337e000500804d51016400804c0800649008748805a08077050020348030081a2510002dc8024094b12300000c80ce080635f015970813e423a7c00b40f865c0070a10c940036080006d8270408014085bc9f00024880220802f0b074c7c812086757c00c0080031300993c819a08077ef0003e081c008001b12356e0824e08007c30e5de480a2080015b08001eb00d5810060133b40000c0804e1d0023c8801c092478100003080060d64dc001875d374008405139c00020800949081898807008059db005fe8803c080008b080026503c09100863366bc00dc08000b503f4ec80180bd56400380cd2f40040,
  0x38d54005a8b90f8011408002b300861081101a0b7001d80ab480000e08092a10005cc80060802e330374c880420800a8b06430c8202250ef0017c080042d00f53880ae6bd20c000a15ee6800320bc6840040080017b04a85c803808006bb033cc480240805c290006c4801c080040f109764800c111b04004a084d26300003880340bbf80013e080a937002d6c806886a92c00a80a5eec008a02663000d20800d2b002d4480220530b8017a05f8d40072080018d01a5b08158080689f0024a0818c0809749000628802e0b1a44000c020d840024083e2f90001448054081be9900095481102a14ec01aa2ebe9000d20800cc70073b480467e57c0003c0809f77000348802a08000e3514f4480740805e2701680480341e2094004a2e5f100040438210002a026e44004a06e098002e6980ac008c080aba700067c800a,
  0x8052930099c081e8091601d0000108018080343704ad40820a08078d300034c8042080631d003ea881e03e1818022e9015f4002208c09bf0000188012080008b02d744804808006ad0335dc8002080006db2a530800a08003df02610c802410b0e4004e0800c5f00277880900800eef0541988048065808004e0801fbb08628c801e08000a7080028713c651002008027c50007f0801e0804ea100061c800604116801420800e0960357c83180ce72400da0802c390526a0803a08007270800815002635004ebf8110005a0e3f4c03360801c810031b0805c0407f8006008018d1001a38802a080083f006be4805a08006530e40708022081714d0001d4804a409e28000612610c00c4080063d2029d4800c08001df080020b00840d003804102c0018516014001210be18000467d7600026055b4400460d7268008005c788005408000670bfba080a808004bd00bed080060800c830b0cec80340800049233dcc8018,
  0x867745000064801208006470071188018c6a28800e2093da4000e0808eab0022b8836c17fce00004089dd8002a080def50050c4806808015370f3b2c80ba0d3780021ca0353801fe042bec00d015045c00300800025079f2c8032080019900c8c8805e0800a8b07923c80183560dc010e2a41a0001e0800277035a3c800c080041b0056f48012080d199003438800c1ed2f0001e08095f900173480501ecc4c008402ddf4004e0808d2300023080c008006070f0e5080160807f31004f2c8042370320003008003f1003b40802417b8480030080119b212238802608010850017fc814264bf7801a40a2780000c0852a290001f88014084c2ad0000408060045880002a21db5c0070080d53500026480d80807a4b0007bc801405dee40082d4e9500162080003508001cf05e0d5001808035d5029274801a08019931786b88022c416040014081f23d0002b4808e,
  0x6990bc00420800577231f688030080204d0013288046080025f08002ab00816d001e0fa4700014d0515800240821bb3000ee080060801a2d03c7e48012080166d00adf0801e09407c007c2e5d2c029a0836b8100004881fa0264c4023a239fe0002808005d5235c5080120800a6329c6648038080738d0048ec80060b6050000606c91c005208008bf55ce00801a08003fd0800611005c0d00fc0811f750005b480129e87900016080024b02754c8008112ffc008810b12c0036080047f728928802a080017b01e21c81027e9de0012e080048b0783d4806409845400301e54b4007a0861177000208812a744e1c005408001af1fcefc820a080021d02e84881e091744802600d7968002a0800a7b17e784802e080062f04a4488014d86bc0000a08531a300003c8012080044f04b678806601f20c0026080152900d4b0801e5ae50400640939b400062c09a0001a,
  0x2569a40002084417f0004e880a60813553002274801e080002b059100800c08001bb109158802a08086ef000444803009678c0024080276d010d64800c037974005a03cd20042e0dd46402be40a93800e4080a97f001b808036096723700001c801e5cd0b800240800b230313d0802a08002d7019aa4802e08007eb02d720801e080ba0d00255c80480810fb5000f3c80140315c4000a080022d1ab0f8801408001f702ff3080280801ca30036608066064b6c00a80800905010824800e268b28006008002830ac0a8803608006a303d624809a033738001808000e5080015b0a510900120800bcf13509c80480805c3900159c80120800161014dc0806c0834a890003d8802c08009fd0049f081360801ecb02edf4807477615c01543fb52c031208003355dc39080ba08000df03d98c810e036ba00158080758b00229080220806d0d01dba48020cebb340016080130702778080d2080fde5004aac80fc08fc3290000248014,
  0x37b140022080214901ca5880b40803c7100d320825a08112a5001964800a0840651000348802081c898002a5bb13c00186c052c007e08008230d2f88802e66824400fc10fd0404f408007bb01f14480281ae17c002c0800e5d171154801074ed34002008cda3500004480520b8b9000960809bb100060c80720ec6a0000e0cc97c008412c29c002e132360006c0801d7b008aa880360889aeb0000248198080056500369c80180800083080044301d275000e0801c13001120802a080010d1c730c8046d1ed4000620d0874000c043d8c001209022d100004080462f031c000c080037102ab3480a408072ef0007b480ae0d628804c8052bc8005a10395400ac0800757004794803216a908016e2d161c009a137f88000e0802b6f01051c80821b75a800f2bba8dc002a0802c5700f71080640841495000558801a08016f7053ccc8004,
  0x8389a1000054801a28ae2800580ce808000215b11c0046080e5070003d8806808002e305fd58800608013c3006b0c80360800a610023e0805408097390055188048087cb8001c0806d7b013b90804808000253b8860803608004ff003504800c0c9b1c0062080023900d1c880c080e2880058080015d013ba8801a0bf68400220804ce7001830800e091a6c0034080993d007674800e080349d06e1d080221004ac003c4a895c003ebfc9d80012080241700a54c800a092ee0006e0801a8701cb7c80c6080011b02bd68826a02ffa4011406c7e40004085e313000084801e0800f950981d880240800c25024ff080560803f67000e24821008173750008bc81b40757d4010a42ed9800ee080181d00bea4800673a580000601d5ec0086080158f0082e880180801b3b000a8880ac08000b508000ef17ade1002a08039b30466d4808a08015411207c8801402657000a808007cf00d60080ba,
  0x6c101c003408003c707407c8288080ded100024c80f20255f800e836a8d8004808004ff03181880623a18b40052081a9d5001740801a081246d00161c8012101128003408003a900e100802a0801ef7000cfc803e6a8a9000040ab94800a40228e000700336000044080031302d4488118080055103d908829408009d9009720802621ebac00cc816c74000a080028300691880182ce3c80038638c68017ad347dc020a960380020408008db0140788048d780580034080040f21be80802408002b306538880320804c0d00a6cc80520851ef90000308074080d099000158806437968000022d76ac000a0801aa702de88802008001f7018298800c10c4f000a00ce7f000120a13640030149934003c0313bc017aa855e00122080366d07ab0480160889500066119184015c080020900cb34808c08310c70000dc85bc,
  0x4f8a9c00f00804261021e0c80421aa6b8011a04013c02c40254e40072053078000a0800f5b017a9c80a2085a73300003080aa0800cf10022848042080064701c2c8805207fbe4000c08001150218348006080017542ecd0802604e16400482664d400540800565006c4c800a08010a30a2108801a0803af300a30c800a0801085002670806e08057d1002a948076080186700121882160df3bc026a0800251285ca880b40804159035e80800c0800cb300d4e880308c728800188f6d78008028bc08011808011a100829881b808035bd001aa880240825181000070802a080023b06c73c8012080818900123880dc2c70c0007e0835fe700005480560b7b3800123b041c00280801931012aa48024080017b01a94c803034125c003e0803d43001a80800619bb6c003608002a102786881141798a002bc02848801ce0806b75016e9c8032be1eb8000c1403300036,
  0x5ede40012149d500004083c6610000d8801e0803cdf04152c8020080017583869c809608006d33606808090cf96a00042a0d3bc014e080b6b1004a4080fc08000c7033c4880121f2e4c006608001c1109758800847cc38001e0813b6d000c5c8006080183500ec0080180801d7d01b070802a08009a9afdd0481ba08105a100010881ac08d9ac90000508094080493701ec1880c20801a11004e8c803a1e1b30009e080099b00173c806608020c50320c8810211dcf402503800003621fec811c0801f9703560c809a0356e8000676f77c007e29c610000808000b3450b20809a0c93840008022484001857ccbc00042c3a9c002a08000b50d2690801808018850098a0801e08011d10f9324806e0b6d2c70000088064107b800104080327b000b08806c2c3ce000d0cd1400029419fc08014c0804b3b00c74080100dbae0000610001370e28e4803208c97690000708012,
  0x80c7e10034c880060802923000804801e3f7380004a08001e79e9d1c80b401b5a4001e223d6800180800d3d0bada880963f87dc002e03a290003e0800191080020b048e2d002a445c40008a08004cf018ed4800a08044fb00034881520827793000e44807c65274c02600a452404ea8a6828001a08ddb40072021910004c089a34300004880081a6a28003a7df58c001404f63c005a08011d717f9f8802809661800960c4b6c0032093d2800180800125091dc8806408038dd046980800808024b5000a908030021e30001e0800c2f0072c4801c0800061054a8c807e0801b55070c2080081fac30000c423dd8009a08002cf0752f48024081821500107480b403287400081d971c005a05a790014a0b2dbc00a608001df0c1d1081b2080193303180482a408004b191bc248150080fc3700174c80d8080006d048abc8032850d90001e,
  0xd127b800380bde480046074784001e1800007337d40802a0433440026476da0001c01c338002c08011590289908058022560000c0800c83002fe8800601e5ac0024028a0400ce080035b018da88048854ca800a6081357f000ef4804878cfe40066080023b08002e3026be1001208002ef0e559c8026080b443000c1080400800581053df080060800287699c24803215724000880821d8d000810808a05ba4c00060d9890000e0802e85000574800a080654d00d0e0800608007612017748006080150b004cf88030082813300067880301210380078080864100331881b2075a84020208197bd0001b0817602cb7c01a208000f10800167013b0102100810f61000660805008008bd092b40805e080340100060c806c0a4d6c000e0802149002b10803008092410001f080640c8b9800bc093e90004e08018eb001dfc8028080e663000c84801470291400060806139011f908004,
  0x804c01000af0801e03a55c0058080008b13f044801a474cb0002208129470000cc806630000030800043d2ec41003e0e6e3c00300a0c1c003c080dc750006a4808e080048100471080263f820c002808016a901200c801408001754cc78c809a08012fd0a189881820801d6900f9c4857608037450009c88022ad2e3c001e080033d022278808408089fb004aa080540693d800c00801669204a68805c0807db70007008118081560100093080127beea40002047d2800281b1398000c08000e3018b40807e120e1c00080882bb900007480420812bbd0002508022086bd89000084801403b02c00400800cbb01650c8020023dbc003c07e724070e5accb000a20a6304001c080026900dd7c804404aa1400fcdac8ac00120278900034080b31d00b658802a2d37d4003c097a5ad00000c800c22c3bc001e371a7800ba08003fb411fcc80900e8e6c001e,
  0x42e45c00f60800fbb01fe88819835615802ec0800641151ad08030080023b02aab0803208068d100c0c4802208010fd2f8a58804201e93c0020b568640478080020b080026b00bea5001e0bacd8002608862af0000d4802e0802d7103573080662eb95400260b1411d00000880405ba2c800f20851c31000214807608002231b835880920e147c0004020bbc001e08006fd4cc4a08002080038b00dce4801208003b903bd28802a08501f10000a48022080a1ed001aa0805008905810000408118100001f6f8730821606ecdc0138a1d78c003208071fb002e708046bbf4ac0012080016f080028d048ea10008081f0390009b080540853deb000068802e0800d8500120c802601ac800040193b0000029682ac00d03196a403e008353fb0003c480900800ffb0032848024113ac4003008cb4eb00007480060805f0902a958800c2ddd9000fc0806a3d000e788034514e90003c0204a80074,
  0x5c141400360808687000300800c02c178000208004490f890c800c08052c70016dc80ba02172800761f3cec0056081a4000100801115000d20802ad957d4008a080038f0784388012080826100c0fc80560801c4b03bed880c403fde00030033780002008028070350c0803c085ada30002f880ca0815f4004e0822fb7000078803608c3a3d00009c80a41e85e402e00800f7f00fb348014182d8c002806fffc00560800097140000802833513000122bb1740056019f600064190c68015c08006a31fbea0812008002a5149e20803c0800509016c38800c081c30f000ed080080810123001b8080e40808365007528809003ec4800b208003fd22f9d4800201a890004e1b19940012098e30008408000832cd2d88064080004908000a303246100fc08006538f65088008276d48000c0818a9d000f80803a08003e50761c480122fd3d8000c08001c1054e708026,
  0x800af36853d88048bad678005e0800239077e1480ba080064d07573880620802be70474a4803c0a390c0006257870001252b8d40138062194002208002e30051488020023618011a01d50400fa08018a7046ef08024080e01d003468801408002817a546080a24e0854003a08026c90d0f68808c0603d001240800e870b0b08804e080dca900018c806e08003773a15f080c408c4ad500004881ac8e1ff0004e0800c610042a4808a0807e4100ce008196080298f0012e480f640ec78003248a904007008000b308000c166726d00c6060c48004e12789c00e0080491f02099c8046058ad000260804b0b04360c80720802b6f053e0080a80800f4d08cb3080ca1cdc7c002c080c221004dd4807c08072e3003d7480300800761014c1c8284137764003001d22405280409c400160867da10000a880060246e400180ac8cc00ce0800511057350801ed69a840004,
  0x5de300012080b4e500bf8480360804ac3007600801208d12d3000014800c240044000a0801f5100aef0801e39288c0030080023308002b30106bd003e43f70800a8038158002a086c49f00002c8030080b46700088480360800dc71a258880a00819f850003a880da080335f0006ac82b21e45d000640542e8004e0232bc02e2393ee80020081d7fd000578808202790c00b40b11d4000e080b8bd00512080280800035da08b080067ecc3c008608011d12499b880880800acf008c2880e4080038f00afe080603fc420001a5afcbc001e397ab0003006b6500006080b8f7000e5c8042081d9ab00028080040816e05001e48800808006170121b8808e0801e8902ae6480080800c2f0043b4800c0800623842e3c80600800a67430bd481300800517008bd4860008004270c08dc80120852bdd00006080060807ebb00084c801a08097d90003208018094f765000010809a14b92c00060800dd5008eb0802c,
  0x800dab019c58803a08000430800071127eb5003208002dd08006fd0088c1000401d298001201ad9c000235a850002aac2a1c002408001012cd65c800408025b101ab748036080195b0037808032080012511619480340c99b4004a033da00024053b88005e903c3c021008000ad08003e508652d044c08001330106c4803a3fc4b000120805347000d4480020800199d7435880543e25a00072757624001808020c311c19480a82ccdc401989a868c0006080028300c680807608017cb01551c8008080003d080016797a91500dc080013308002a5099e95000c080376100e2d4800c54183c00180c01ec002a69a2a80012080088315fd2c802c231f7403e408068ed000c5c842a080017b080095500a3810054032268007e0802db5000e7c807e0802e2d03b6a0804e087b21100009c8020aaac940018080341300e7d4801c0800d134510a480380800fb3005fbc80d60607800060080002b08000c711fac1007e0806cfd00093c801a,
  0x8204d9000f9c8098089eab300008c805e08045610315488012080062f008244809608c8d530000488084080004710e570808608012bf08089c80640800acf0590dc8144120ef401c4092e6db00002c809403d47c0002043a60000a092fd7f00000c8008d3b524006008045050011b4808841bbfc0140323384002272793800f6029b8c007e08006d304ca408062371f140048096262900001481cc0800653021f84819a0802ee7001ea0806c0802a6504ec58805402bc60005881c9f00030027f90001402684800fc08001370c071080f401d59800e008031c70630588072b565f4000a9373b000262bc334005a3ca69000340287b8000c1f3110003608cfac01220af3a00088da72700032033134001008000c708000ef09699d005c66253405380806f4d00086481260803d430192d8800808000e90496d8804608005db00ff3c8032,
  0x94c38f000030801e0253ec00267ecf98001c0800989022b30806e080cc610005448016080149f00e088803c080025f0870f080bc0801cf3079da88306080999500019c819c0d68cc017cad4dac004208000e3039878805e0802e39002fac801a5a4c18002a082a7c30007f480d008178a300236482be080169701d4a8800808012310578c880160800aed3aa7848062095ac5100002880820802fa500a2e4800e1b1eb8005a0812b7b00113c801c08004eb01b96c802655ac8000042526a80036080da5f00078c803c1bfb7c0042080112d01eed0806c08c7c49000018806c080388f0088e082601aa62000d8080017b899b9080941b922801280800f0b029d28802e0361bc00440ad51c00c0d9b8fc005a08d6283000020803011ce0000660800bcf0159bc806c173b9c001c082ba830008ac808408008cb3c36e480200802513031d2c80280802d4900c03c8030080044500d4ac801eb4d470025e,
  0x81356100204c8002080295d004f88807608046f9009e04835608021af0936d0800a08e7e5900005480140800ce5019274801c080a279000384800808025cf0800ec80c0245464000a080188501ccc8823c08079010129208006232ab4000408144730000fc80060835a230000c0802a08000c5080017b02f09500200824d2b000ecc80303cc1fc006408001750194c482820801c09186480802008001eb013640811208001af0c6fcc80c008008f5048d1480ea081b2a70000d88050085d6ef000098807208011d122e83c805a08011e703a97080d208203cf00011c80d80f11a4001e3ff800005408003b901dbe88028080004f080017513aaa9002427f6c000420801b370378848050080045d0c434c801e233b600244080079d3bf5388020019ef800423049dc0064074de400c8080082703a27c825c0800067080014b071fdd009608002c51a5ed881640805da300edb0802e0442ec009608008e90065288032044bfc000608140590023c88030080187f0015888004,
  0x809355002c8481020805e270003208058083baf7000330821e02056c00d208415e5000050802a048e8c0046176fd0001208001150266c4814c04b89c04ae06db78000c0804c790051c08084717e58006c5aebe0001a08000b30219748016080003d080009711b981005a08ee37300003c802c08002f9016244803c0ad834003001de54003009ef68500001480367059b000967e95a4003a2b37d0001e08003df68e6148026080035f011198808e08012df004adc80ba2f6b0800fe080051b00370c804808085ff000d24819008005cf7de0d4801e245df00036080059500381c826c33dd3c001608026810012c0801e0800f4700434480620811f590016c080047a33280002080b9dd00022480a608da68001e3b7b94005a08004e1006f18800e0836ab100046c81da07d81802a4581ca00006098f940012080b03f006c908086b5675c003008000e5043d14801c,
  0x8005f3058e8880061c04d40018396d9c003425d55c005a080d70b001470800e08003a9066c6480181dc24c00ac08c21c70000248036080065300750080c2080509f0033bc8070086ce870000fc8018080253100dd94814c08000e303113c803c08018eb02191c80120800cb901ba88800c080152905d520810221a684000c9a494400040814a2b0004148008bc61f4003a08003b901bcd880a28fa60c01a4033f3c025ecbadb0001a80dd8400462aafb0003c080009702a01880420800a390030848044080010f080013904e73500069d1360002408049d300197880a208007cf5fa11c84540bba94003206c3680036080ecf30002b4805a22c4f800881e7e18001808000ef01c788801e08002a5005a6c80140801327001f1c801c0800a8b2f0acc8008080089b03157480642d990c009808168df00041c805208009250094e08014067be8002408f62e1000050801e080a8a90005b48048,
  0x5cd494024a14d2b801380802029144c18800c080079d04db50801a05c7bc000601e4f00012087a0400ba08003971b95088082080085d014ae4809208023ad017410808808001390142808030080132704986080d8080003d1e92d080300800407003f90803c8be438009609f93c003e9d1f300024025198001808024c5000b48805e08029f30011f48018080194901f8b4801e0800af1004d708002087baf1000074808a144f08015a082e4e70007ec820c080775f00244480600ff7ac005e08601c7000030803c086feed0000a8807a92107c025c080010709d3a48002080009508000c104d0a9001e08008bf0dfdcc800a0896e800140800d0352e7708016080276d00642c803c34e0fc006c0c150c0030080018dd12d348236080010102d388800a080cdd3006ce4801a0800b2d004c40800a08001eb008b7480840809e270027cc8272080018502bf4081f6080cef50001a480300a24deb00000c805c08134290033f4802a,
  0x804e37000bd080aa0800f2900211c804e0800281010f6080580803a6d0006908018080215b018300809008028df03e82082d65b18ec000e080014b01ab48807880ec1800c402c52001d40801bd10bac788198227748000c01e210003808027170011c08040080064dd83fc080d208024dd0007a480240395c40020956bcc00be080f5db001ba880140802b3f001450800c09b3c8004e0fa7e400728c2bc8004e2b89d4006c0800c7700134c800c08083d7001c54803a706ea800866ad564009c0800af14bc54480900807b1900270482bc08006110a4bec8032084a285000098802e0800d2d03951c802a2a4e1800600802185002988804808030590179588072080eadf0009548078100fd40032080264b053960809c0805e850077d882740802fc3001740800c0800923033a6880080800d554612a8800401b510005008784670000b0802e271a1c004a556700026e080d03300093c80bc,
  0x827c9d0000bc80640c9d1400300802a2500a35c8086080071334bb488004084db000380801381009fa0804001e660000c0802051000e8880180848af700010880320801393005fec803a080138b02a600801208479ed00030c80320800347008458807073e5b8001208007371998e4803001c824002c34807c002e03a9e0001a080af750009bc801c0801e6d000f6c80380800233012ff4800434953c00f00800409008c7c80a808004270431348018080252706c504804a31a00800fc08001cd01f13080d0dac2b0007a0800a8b013a748070d46c7c06240703440006080014b033f188012081d1310000fc80380801cc913afe480ae086dacb00006880d2080d7a70006c4806a0800b8d97a5208030080044f01d4008012080224f00dc14800e0801a87162640804208725d7000064804e08001c900ac60805408002cf423d48800a080065b003b3480141234f401240f57540014337e640060080010d016954805e,
  0x594f400420801afb001640801ed7dcf4002e080003508001b1049909002c080389900d85080c408e4a030000788062083ea3100027482020800125019f80803849e8b0002a0806c55000f64800408009434c5d8c8012081a34b000f30802017f4700682bd1d340012080249b002868805676b334000423339400420800d79007590800608001fd087b04807208010032c220080142acc08001c0a0b6000620b73a40046080da3f0031b0802a0800c8358db5c80300877c4b00003c801e0ca9e000023c7bdc006408001f7014a5480980b9ad17000004802404f9fc001ed098a0000c7a8678013c0801a2d01ddf0800e02972c0048023ca400820822ffd000420801408035dd000548806408042c501d7f080545bf4b8001e038e2c000e080090507ae70806c46b6f801920805d1300f73c86ea2bbee0007ea5bb9c0016080e4010001688044120b300072,
  0x80004f08000530fc349001e0800371be9fd4806ecff370000c960d78003c082434f001280804e0802f57097c2480100ff00c003e0804801000f2884a4054400028c0800101012b88803c080006702a3f0801408009d917211880ca29814c000208086a700d9708042320a640012091ddaf00003880220804609000504805c1f3fcc00120a0dc8001e080392f023f9c80069526a000100800745007380801a083e7cb00017c80160662a0000c080b08d001a58803608011e7042b0480206483f4000a080112d2a1548808c0813e3700041080580800647064380845c03271804c408614570000408010080141b017160804408099850004588006083b6650005848022080a837005688801a080011900f04c8030082ede100037c807874595400102333ac00380805d47015e24807c24d74c0084080016f08004e1014245002a130260003208006f7008bac800a081e17b0003a8807e04026c0002378db80012,
  0xbdf0780024d37b80002c02e7c8001608017d52a5454803e14d380001c0559380032080078b0712b480488c7664001647941800ea01a0c405220800d8b577a70800c0ad3880032080363101187c8010102e1c00680893a190000448076046c38020a8346e4008002d2ec003402ecec012890cbbc0064084df7700003c8044081ca030007fc8034080597b000a8c8032080d4e3000190801850cc20001208002cf06318480060802fd1002870803c0800b2d002108804814403800580bee78001a046db4000a0803aa503123080620804645011ee4801208005ad0800a6700278900f00804b850006b8805e081259f0002c481040b74b40148b6cc4c027e08004fd03dec880947aacf001aa0800cc700c26480240800139159834801804aa0c0030080eec10001bc801a0998ea50000108060096efcd00001080100808f9f00177080b6080114706e0fc81ae,
  0x677fac006e0800f430461c08036049324001e080005908000df0e726901080830d5100047880240800d3d02cfc0800c08bdab700002880361fc90c0004080179b00987c80601545240006080049d138af880122e632c001e077058003608008055a5bd4805603d250005e71f2d4006603c2e8003608034d301023c802a4c4028001e124ecc000e40f1b0000408092c300a18880ae57ce0400601a8c1400720800683006cd8827808d8e5900003880e412d2b0007e4622d400520800edb0d22d0806c276e28002a086043300003c80aa080161b0018108480d16ab000d24e4b1c006a6dcc38001eaac1cc001408016ed0011b480060fb288004c08001b726b470801eb414dc002a08001ebbf1660801208000c7080052702b1c50054080327b00365480189b099400200b7a0c0040134ab40050043f4c003a0e75d00024,
  0x8100e10011d8805a02522c00460800f311491d88006080002531380c803c080672700090c80320803ca7003fe08052024b1c0030081bc77000cb4802a4c80d8003e2c2cf400d2810518001e086052100002c80460801525005a608080080010f0452e08058080016f179910806008000c7080037702e171001e080b7550083ac806c04647c003c238fec002441156402400800337006d4483de080a8550013208348691830000e08018d1002f9c8034259284000e08051cb00b0b0806c08017770fe4588060074be800048ffa90009811c620001c03aff80008080006dc8a848803c080160f050aa0800c4b73e800a2a301cc0012071360004208022250016048046db3c3000b601b2ec000a113550002a0897fe10000cc802606ea50003c091d13300002880520c486c003c03fa8c017a08002e70052f8832008098bf000fc8837c080a397002d90802a,
  0x425f801140d98b000400392d0017c080b885000638801608009e302cae4802408002cf008cdc80020930f2700004080280801f99000ab0804e0805713004efc80020801639001570805208045410048b480ae03f270007a08015052563f4800409d618300000c801a08003050132e080c60801a870268ac80060805e450009b880820365dc0056080402b03734880040800329c473d087d60801da701b01c80220800a75106c208096080c23f0023f480086c02bc00460800293017b08804e06bf940030080ff2f0000e4802a08009f500afc88008d85d080052080159102e19480cc0806cc70015e4803201dd88004608000890243cc8006080b4e5001e00803c0f93a80002891004009c07ed04002a080091d08af9880040801069002910801e0be05c001441de5c003aa356480048080075716bac880080800b5d00423880300807aa5001478800a5eebc4001e08016ed0a9998800c0802ea500bfd08014,
  0x80925700024480780810a750002e480120801127088678800a080010102774480245a16a40032080b56f00060880ae08429ef0001b480220496f803c608005cf2e63ec80420800cb34a7d68806007b4f80014029ae0003c0801c33048418802a07381c000c0800b5100802480240802c410041b48076021b2800781103e80186072924011ad15c68002a080254f0204fc807e066708014a0801777002124807208096fb001290801a0800b29001f9c800c08d847b000014803608001a308001e701cac900100807db70082c8805a080006d28080c802654e738001e0810f1b005234800c081ddd300008c800c6074ec000c080bd5900181c804e253a08001e08001cf018e5480600800185261b7480de0402e0000c02f2e8012a080012501acac8032080023b0185b0847ec9f1bc008a08000c154b10080ae080253d01e1bc802a2e3a70004208001af8f163c804a01b688002808098510003188008,
  0x5dd81804560804f81009e04800e0d91b00040080016f0c6990801e19c08c003206d07000ba12560c000cadecc40082246120002a081594001a081957900168880061b347c001208010730150888042080047f09b41c8040080074f035f4c80420800841019da0820008033a300442082140805d3d0023e880385030380006070e7400040f2424003e07f0a80130080c02f0011888104081ac290013d0800405e4b8002aa773e401f80807d3f01785c80620823fc500070080122f2d6c00b201c2d8000c023be0000242d1ec0046859a700020038210002408044ad0010b8803c0814e67000190802a0229dc01060800dcd002190801a0800a3d0016e480540800c31002e1c805e080a18d000288805c0801d1b14ef608054080a057002b18803c0802ab9034a008018196850007008004e101833081c2080059f00344481ee0814be70003b08042,
  0x8092f300a9d480e69d64c8008e080009508000f131a93500bc03ba1c000a08008530159608024bef3c800d20800971005d5480060b36280440080401b00044880ca08dae3100003c805a08000e90256208020081d25d000620800c0ed098001c0805f3500c51080444c1eb800340656a0001439f278001201d59c00340485dc000604f9e0001a03225401260a58e00096080008b02bd8480ae0803d7b00074881a208058ff00030c82d80800dcd034514802a0801aab00203080343922080008686de8001c08002b30194a08020080074f003b60801e080b8d5000334803a74c97000381a2cc0000608019ab00565480960f7378001e08271d900053c80720802063017918804c08068e100087081ec080d2c7006d98802a431d9c006e080045d00f69880361b3184001858547c00fa568db800f8080046388ca98802204d7b400320801c55013be08064,
  0x6ebc00006a08017231ee4fc8098080f67f00538c8088027d8c001802fd0c03862881f001c21820e4002208097eb001278805408001c10108c080a8080135d18a0b08012083f0b9000444807a080e557000cf881ce0804cf1002e64818402286c0054082d341000abc801a0807eb900c418801e0804c150006f4803cb069a4000a08001f7009150800c1c08a800063153540006076da000a4aee9d8004c08039e501f3808044100002f80d7288016080007f549ce48012080529700b7188230a2e8e8010c56bcb0000c080009d01a9e880fc03402000900800061080011504e601007880391000b0080930b00a97081080f4b2002700800b6f0172c08178080023b16b87080b0942a300010080122302d2d08008080015b0cb5408018080bd4f003710803a2212440144080de5b00381c8036512e68007849840800600800a8162971880140802f45000c508018080cfb5002f608046,
  0x1bf4802d2080548f0007cc81e00800eed00d02482520802f1102ca5080a2080d37b0002bc8096080158f100d608066086cfc013808486c005e0802581007818801a0803db500088c802208001a50c2430804804e2a000660f458400061576f800b68d0b4400042f7654001808ef1df00006c8048080492b0092f48036063af8004e08000f108002510425ad00260800be10125c080049d68d80072080336b012414803c08fc9402b20ec1180006080c4610083c4804a25920800422c35dc0112019fb00050dca170001e0800949428f8c80f497e09c00960e70c0027608010852170d48008080004f080065502e61d0048080219703da8c800c08001150a7e9480420ffc58002a02c14c0030080658d0064b480b80805b3d01b8948204080006105c904804e0800e7d002910801e080008902202c803e08010f10147f88018031118005a0807efb015904805408159e30014ec8006,
  0xd3c134022208006ad03586884c408006fd0307f0804e0800829005174804807213c00120800f6b0164c0809002ed20000a18b4fc000206a5e8005401ec20004008017e100c96080061388040098080835100dc3c8040044e7400320800655002b40804008029d70008408006025b24003803508400c608007c3004318802e080265900395480068c163000123e09c40074a2a48400100800d0143ddfc800208000a7108be080d20855f6d00016c803449c2b40018713364012c041f1c0006080008b0871808374081d72f00023882ac0803bc3004ac08148080dd870022b080140800f430011a8800c080061f057790801c075828003c0800fa308a0c0813e08002dd006b4c805447364c0006082bfa90001b0803603471c003e046058000608001df00edbc805e080023b04c920809e6e99ec000c049bd400042c2c44000208014590165808034,
  0x9bdf60002075292000160b664c00260809ac3000c08801208001f3009f7c80060b353b90000088006393cbc004e0800c6d005ab081269a28e400240d002400c4096dec00560ddc4800160809883000444801e08010f10161a0809633b2d400064d7a9800380f42280078037448005a0800d8705a9f4817802a86400f00800101018204855e05794800b0080045502bd1880340ae1800002061c0c002408044fb00242c80167556880002080428500d06c814a080211301c0d080069d13a4003a08009eb006f30801408003b905ca6880220800d0f020acc8026080205f0020a8801e01bb84000a0800e2702c9e8802c08002e3094bd0801c0894c09000018807e081b86500051c801a073dd800044220a0001a08049b500057480060bcb60001e1d2b1c003c0802467015874803c5b318c0054081cc510006ac807623c52000a2,
  0x827500124870348004450b46002020801aad005c64801202fe68002a08018ad048624804e08c5b0d00007880303a99c8009c1d9850001208605cb00018c8056080441705236080060804c1b00a114804e0838d6b000068801e0c07d77000004802e27d560005608012d1395434809440a09400ce0abbb0029e456d8c01be716ac8007646419c00420e74980002414b8c000c08034450013cc811e030330008447f29800aa18a204014e08002f51ceee8809007b828006e080092f004ea4808e0800a990023a0800e0800fb30910fc801208001a308002ef00d6a1002a0813ab70000bc80940801357030bf4801208002b302b5c0802acbd3e400840841dc100009c8038076ffc004608003d700c28885e406382002800a752000600818e450007e0801208008f90033e480300808acb00bf7c808409a41c0026246698000408010b10363008090,
  0x88a6bb0000288396055864008e0386d0003608001a30e6e5c803cc291e4006c0801da70af7c4801e081548b000ee8801206aeb4001808040bd016e3c803c08004a9557d248042081dd97000d9880320800469c14f6c80160abe88001404c2d000240424180036092cb0f00004481de1d556001b223ee44000a08051230022c8806821113800400673c800600804b59000cd8824e35090c00641ca364008c08100b700011c801806496c004c0dd364003297c550000c17b71800403efc580050051328006c0800b297e00a0800a08001b7074bec80060838209000300801e08000c508001912d99b5003639bbf8004419d3900054454538001c2b2030001208003fb290c348026088280000408091ed002fe8803c080003b080008932ee0100a2080090707fd948062d94848008a7fecd4004608001f7080025900e719003e02674c02d6,
  0x25464c00380826f0f000424804617f95800080800a4907abd880dcbcb800003c0803ec9012d0880685ddee8006015846800781496680010080009d030258801408ff3a1000040813c080008308000ad1a3f89002a08003a9019644801208949000500800107020cb0803601f08402d0080e68f000374829a0801073002ad0803427a2480020080275300063880060feca4005e07128000740835555000758819841123800d232b4a40046d4c9b800060251c400ea0809557000f1880020396ac000a08021e500b0408012ad11d4000c4176fc00660800649008838809608000710768e48042228a68005a05c0040002080137b1c7e10800c01bbc80034080bc33003b7081400800683003b50816803af00002e181c44001e0434b8001e08018710053ac805a08000950f3e58802002a278003a37682400e603851800f0,
  0x236c70001e08004a3024dec8444081505f0000cc80320854901000098802a08012df00395c8012049730003408b8901000018801e02490c007208014b7001b18800219d3a40036080224b0008a8803c08e7139000040824a25cefc01980501240020080310308c03c80300803e77001034800a4a182800b0049f2800600800e9b001c4880460820c3f000f3c80020801a050077f88012090efc003a08001c1529200801a939cc4002208041bf000d38800e0800137080031d021485000c080125302cd2c805a080128f1a486080240804e67002cd8801c08001cd080028d00d4a1001808005bf0800665005251006c08000470faa28800804d03800420ac124007801f6dc029201ec90006e86f354006c08058c700233c8030080221b001a8c80640810753000c3c8036080079d036af880c00800935021ac880380eaad800286d0e4800360806b41002784800e08356b9000260813608008ef8f6cc4848c0800dbd2efd64800c,
  0x800199009b8480b2080008b01a34082d215e084004c083590f000564803608012230ec2f880260a1b2400580800e95002364800e0802c2301e3808012096721f00001c80ba08366c700006880186996b800120800a99030fd480348c0bec00060842589000060803808016db1011b08190080cc19000e7080ce08301fd00076c80124445b000480804f09007940800a5f80d40080080009708001150ae6ed0004bdc5940006090b4e100001880140801bc5166310800486fd48000c08115010032d0805408007cd09ad8881941049000322476694004a08003cb007718800a080663b006bac805a0802af105166080203701e0000a0496ec000c2c0afc00060800f0b4b1f08804acb41b4004e08017bf0b0b58809a080111503ae0c813a2f56f002260802cb307692c81c40279d4002808000fb02dfb4803c09630c00020804bcb003b30802a02684c006408e6ec001408037010401fc802e,
  0x4c0640022083f1450002b8802a0708b4001208000bf032340802c845848006607f2040024080114700b3ec80180801091002164806c0c92d4b00000480600e3bb4002a080023913f62880520a677c004e08000490641b8801e06d254006e0802b3d005aa080d608026f5001944803c526b3c00aa08008050046b8805808007e1033138814641e5ac044e081e90d000c30804a080a32b0013cc808a080f2090005d8801c203eb000de04aeec002008001c10800373011af5014816df94004e03adb800985976c8004e081be5300015480520800061b2d628816e02211c005a08ff58001a03e80c00060800853186988800a3937bc000834938400ca0e79f000a216a2140006199bc0005a4110fc00540800cf7020b74801a081171d0000d0803408010790c0558800c080048b81ddd080780804f250006c080440260980012085c5a500004482b8,
  0x80487900057c8020081d2030005bc8178080026b0f387c80a801c7c400ae08000593e8818804408018d71a608080228b35240018122cf400140800cb300183480040804f7b02256c80c80801a8900490480120283e8005808000e31ed4b881c4080077902981080300800b037b343080060bfea29000004800a61b0f0004e08a05fb00002480260b06080004178c80003649eb64002c7763e4006a08071f50071888560080247d001dc88132080327b00602c8066080061732a698804c082913d0001208032280db4001816775c006404a724000c05fcdc00320800cfb001208805ab989c4006c11778400d208020ab0007b880640e0850003808002dd01e92080220802d9d0020f4800ccb319c00180c408c00423a9050012008065f3000f3080c608003b900756c814a45dad005d6066e64002c0817f210001e4807208ecec10000388030351f380036,
  0x8000c501644480060805723004100805e080122b01acdc80060802da90189488068080aa950011c881200807a9b00cbd880281c0f38003274848c00061ba6b8006add6f04002408a8e0b00003c802a08008538979a8800c0801f51000f6080a8082bd1b000ab08224b1b72801a20819b0b000d448006129c18005a0801df900114c804ecd249800380800d851f82a8801015d248008c08003b3004f00804e945044004204d66000820326ac0020b58cf400346fcfcc003e084952300012880fa01dbd4025404b7e4002a9b6968000608002f5053e7c801603f39000140800295005e888034028e00008408b444b0000188024080229d026070802a08009ad1539e4805c08aaa2b00001c80220804505024c608038080013703a5d08090993470029a29347c0262080028702adf8807e080025731bfb48036230b500030080044f08007c9003b7100442bad680052,
  0x5d4354000408a37ed00005480024024d8000ad22c04004a08635170000808018029150003a168d5c000c08006170208d4803e0debf80078081836d0000e8807833864800468b81a405060851f9b0000508034138168002a08052bb029484806e0800337037478803617f84c00ac0800ffd001554831408084910009dc80f60800ffb2faca0804695f0dc0006022d58003608006a100d7f48018b29f5c001a082aee30006088010080c28003e0801b650b393c800ac853f800060e448c00360427500062697bd400220800095030f78802408000f1080028702c881000210253c003008008711212f4803a04a1d8005001eae8002401afc0005e080092b75a98c82a2080292302d4c0818601d6a400b2080147105037080680844ebb0000808004080187105efc8806008683800360801d9916442480c20c16a800760c7e840068,
  0x264f800520d1e44001208014d5262500803e080007f0800581031ebd00300800097080013707aecd004e0886d7d000158803607856c008493e8fc00240800e7d001edc802a02de78001c08c64000b4ae5808007a1ac704034e0821ca1000218818a0be254002008067e5005c5c80400477540018c1281c00120804d51013560801807929000a8080309107356081340800fef00471880b2082b4390002dc80380864f5d00003480d8080007f08000e332dd7d00368ecb8800100800d8b00b0b880080b1a48002a0802405001f54801608057b50003d880260800a1f001cfc8064080119b0083f481f80a02b4007808005f3002fac845c08008dda947b48008080010103b23480ae7b118000247d2f18002e06ce4c000e6005c0003408000671a1558812c080009d01c200825211b08c004e3378c00024080050900dd2880205247e800c007d468003c0808ca7009a408006,
  0x800133080036d00cf85005a023760011608004d54854f48070154eb40066031cf8001a080d48100017c80221a1690000e95d6c4001005417400440801d7b00159480760803e330005a080a432faf802ee04781c04c20800e8f00a5f880a00801639011d48804e0800599028c4480444d8544006008008dd02296480400800623022b6c800e0387b8001601d5bc000e02543000340800095d086a88018281358003808080db002378800a0c4374000808019a31648e480a05b7a54000605bf98001e0804135007a6480ec7a5bac00040806869000aa4803c026c4c0158080042d005aac83d029100c005a080032b29a060809008011e7027fc08032080157f12acac801829b14400880ad544000c080033501f734803208028f70127a0803a2bd39401287ccdbc034608001cf61b990800c080afbb004c9880080704d8001c1880d00014,
  0x1e0a40028081120d0025a48018c49ac4003c0800593068634800813aefc008a080116305357880160375b40008406a9c004c080a4270014f480420802bf9000d20800e08006d3002fcc81aa0800409077830800408089db0027488024036420001e080020901890c800c082d3d3000084803e268d50002206843c002a080fc950008e880180629b8001e082b50d00024c801e08001f7a2c9f0803c0804511000a388018080009508002bd02d499013863a6c803846a77f000020bbff8700000483ea0e5058002e08011c30799148032258988009608024c501309c8028098544001254bc28002008087170149d8800a080009d4cb6fc801808314f5000714801a13d800004e05047c0036082dc190000e8800a080356f018fb4800c135a2c009e080d60f007150804c080597b00fd08807e7873ec00440eb28c00d808005a700aebc800a0ff930004299300c006c,
  0x80264b05c6fc8016080003d080013d4131c100485a081000080805381007fa080a08ac36000aa0800ce503cf2c8064c8d3fc003c3e24c4005c080207d0016548300080bb4300567480340806065000624805a09073930000188008080031308ecb8801e4e5b7c003c08044d700250480b208002ddbe5690801402c4e801a408016d902c42082e6080052901c5548024080052f01914c801e09b850000e020f540016377568001e08008595dea84808a080033500706880664219bc006008008bf2046e480da0551f8007008007d30125e880180b5278000e6f155c002e418b9000140815a9900012880c69b8e7400480800755001ec480469a7ca00080084802500016082f408021fb009b4883c608008ad040804814a080050b1bdec88010080004f045ee8801e084978100012c80180809bf900168c8036080138104c320803c01f9f8005a08dc8a900002480e0aadacc0102083d693000550804e,
  0x86016f0001a4802c0803daf004864837090b4540054080215f00453c8042080011b012c60803220076400100801369000c6c808c08003f100c31480120801391002420805a717964003608019ab1badc0803aad0bec0066080067fc1a100809208000f1038b84802408292550002a48054079cb400523a2bb801044a3bc001cc08047cb0035e8806604b72c002013d68c00180805ffb008404800c0c6fd4002a080970d00490080760803bad007f4480028404f001540c511800204a1e98006408000830800097043561004e08002ef0054b4804e08173c9001248824802c33801001c801801e80800065100678802e080181d0602c4802608012fd0027e0802a07730c00421f04c8009408010af0028e0802008000ad0d93a080163b1bc4005a03ab00001208002cf128a54802a08000c523176880b40effa0001ed0e2dc003c0c9aec00440800ab500aba4803c,
  0x8014d500809480501bd93400b40803e8704d674800a08001fd04e7e0808408004b10069d88018080090500aea880ae0839e5100066c806e080018500c43081140800eef293528804808000e31d7568800a038cac008c080110b03f73c807608000c1074160800208034ff01c7b48156080010100e2d0818c260a8800d603aaf400b60802669001240801007f9e0001803753000240802ea5001f68805c86653001180804cf3009b4082cc080227f132d288070080028708004250225d900ae08035d505b74c814a08002bd00a0988068086a03d0000f8806412edc0000c08000590800199126df9006e83babc001c05b1f4003c080001f07e8dc80023dd6780004765e1000360800f4300923480b0080276b000ca4802208018f502ef80800e08057610015bc806a08058d50006f0802c080004917a7a8800c0805cc30013a081e41b2aa80276080bf7100306c8068046f7c0048083a7a70003648028034c5c008c14d2fc0010,
  0x840f03000264801a080041b0060e88010080314b0025c8807408003f507175080160800283080040901ef25000c0800d810537fc802c08001390121f480289690cc006003065400180801df5000da4802a5f58c0005c7af888001c3772b0002008000e52e037080640cb358002408013df00150080ae080098512462c8032a5ff40017e28c8fc0180052bcc002c08005d1014774804c0801bc5024e7c806808017e900370c837608011470db64882a208b274000a0339c000020ffd240006142f300096b96b9400720207e0005a080bd8f000314804e354fb00028080046339d3808002047384004c080f35b000384805008121d900015480223b5e00002408003b314a528801408085db0021708070080f86f000210824e4024cc002e0800d3f008a18807e082023700057c801e080015b08001a5013981004208004a369927c81c2034f08022e08001f708002870083dd00320aab94b000008805e,
  0xa7d95400140800e7101916c804c0810271000144806e080249b038920800a0a23fc005a08027a7003f78801e087836d00009c802403354c0042080060701f77080a4080470f000d18802e0801231028f1480020803d0d030bf8806008001d366d64880900800595003b48849e02ce4c01bc06120401ce78c3c8004ec26e84000a08006a3059ce88006071b2c0024025c740084178104000680892000c04302600048080093500231080a208007eb412fa480125e8b28003c5e7550001a04bd94002a080023900cff8803a16abbc007e0800371009d38806e080042d0043ac80100806521000d5c80265ad210008e820c4400360525180044080741b0005e08048080a91b00031080a6080095900f834803608006a1a6225881460801e89000dac82640ad3140102587b400126050c14029a080015d01234080840dec68000c080030500f5e0803a,
  0x8016930288c8821408000bf016e9085c0073cf000120298c4004e02b6f0000408002cf366cd880620804ed10048bc800402307c001e0bebc0004e0800f2900c87c80740fcb24004069069c0008080690b0003ac800c0808b0d00401c800a0e508000e408003cb010158801e082ea7100030c8014081da5f000d0c8022088124b000030802c03add8005e08000ef03077480620800593254c4880ac08033fd0536a081700809f7d007d00801e0901b0f00001481380be544004e08004c71a8a38800a08016db002364806804de240004080031d054dec8042080074f006ca8801e0437dc000e08039dd0730908054080009702667883cc0800d3f01f5b0821c0800f4f007e3880040434d000060800829007884811408000a701827c80541a74140006062ef8004410d2000018216c10006a166e84007205f8f80002084157f0001c4808808001b7080032b02952d0012548a600072,
  0x80095f024598805e08002bd84b424800c080254b00089480720801bf700732080241b6d3800300800419151e788014080110b1c7f30804eac10d40004081b385000684805015f8b400222e87c8009008011e70042a880ce0d6a2c029a0800f7f0016e880d20967cc04ae080050b011ad8806208000430800097417ea5002a7925800046080069d0805bc800608d7647000018802a0817a53001fa4800c080074500264c803803baa400160802f050005a0802c080165503ccc880220804a8700a3a4802a087eccb0000f080a20800d3f0113f4802a080006104252880062e0464003c0679bc003c08046c002a840ac8001a4148cc0006a897e8001c0829b310002708008080152b000c808016053cf4003c06fd14002a1707d8006c08085f9001dd0806608024af0017dc81260800e716625c8803e08252850005b4804e080003d08000df19dd81003c0af508004c09cc90008c0b728390000088090,
  0x8025d9001650806e20dcec023208000a30800301089bb100ae08054d10007ec80780800cb900246c801e08042c50146e880240800fd304d820802c0275a8006408003cb029ac0803808085e1002fb0803008029ed000610802e81bcf4002c0802ce900076480120829c9f0000c8804e0856640006a520b0001e081c933000f4c801003b6dc002608019310032988036080517900b65480420800397020c488072963c74002e0804e8b005e08805c0d75a00078080d2790014f0804606eb2c005c080813100cc44803c534ee4001271cff000942ece78000e0806d9300075480880801723001adc803e021d4003549796e8028808000e304fda8812006a9e8004c0803a5100c57080182e3980001e08009ef4ad18c8066080003b080006b271c09404e0800bb9506e2c8006080034705f5b08024081a50f001068807a080020b4f6184802e08006b93a0f68800608012df38edf48024080029308d324801808000c10f9144800e,
  0x96db400a64637280122052d140036239f1800580800cf712b6b880120801d69002e2c805c293bac000cc152bc001c03db9c004490e7640004c813fc001808006550acf8c808c09943400460801ef7014b08800e080011b00f3ec8046030bd0002a08055c900fcb4836006d584002003b61406180af474000c0fd90c0006027c28000a080048100d6bc801e0800ce50036a8806e08007cd0d34448004072444002a080013d2a38a0804a088c2cf000094807873d47400604057e4002e080fc73000b40803c080020b008a48801e08910c006e26c5f0002a62692c0006188450003c10aa28002a35aafc00160820d710000a8801a0f967c001e087dd95000038802808000e508003fd05b3f90068179d580028080033d4d74f8806c070da0000e080f8cb0019e4803c04d9240364080050900b2a4832a,
  0x2c8464003608000a32e6188801e0800bdd0032ac80020807ba900dfa880940801b6b1be3408024083a1930003a8800c0cf4e0002a279f6c001a083f6c5000128801e080510d01e6748078789dac00f41ca24400d401a674008a081dab30000e8804e080074f004894803a0800af10166f880480800a63020508800c084386b0003f0801208005e714931c803007d46c0020080036d037334814e08000ef0427b0816e08027d101f464808c1f18dc007c08003c7605ae4816408002f9212adc81c206ac480102080384b01959480700800337248b8c804808001d34a77148074022e8c0064085f4a3000084800e080064d016388800602bf1c00220800871001b18844c622d50001e080348b000914802a0801849047f808042080059503c3d4801604f2f00024080093500b2f88048cc1de8001e082cbf30007bc80540805675001d0480b443686c002638ab6000e81c6d7001ac01c1a800a2,
  0xa93069000008800633c50c013001fb9c00363d97a0000608019a900762c80368a0468000ca499d0000e0800b1500bc3c862208014cb041d308056080082900538480280251ac004808003fb26022c802a080221b13a490803208000bf013f94801c07fdac00e46945240072093ac8006eaa47b40012083aeb9000058807e03ad740066080259f015f40801cca5018002c581b30004e0806d3f00f0dc80de01fa38006c080116f019280800a031704001802c7e400060802f8300c3f08020080264b013df0801008007db00a59080180813f070002a080300803b9f013ec0800c08002bd08005f300538900080805fc5001ec880d0067698011c08007ed004b4082400802cb30380c0830655235c011e080442900064880680cd058003a080085300b004804e080003d5b9db880680806719012c08804204cb8c00160fa48800a20e80d4003001d1b40030,
  0x800acf00def0801822da600048080000d22551080620800fbb04ea1c842a04093800320b96689000004818a08006cd005940846e54a26c001e080172700d8d8801a08b91c0052080e0e3000870800238e59400420804b1301d19880100800653019f98803c6a5750001a5bf43c001808ed2b100002c800608021410876408034092244300004880b60801ddb05fe3c805808065a100600c806e080002f36cb20800a1cfd1c00c07bdb8402e2591b2800020805ca70104fc804208006d304600080480803e05000d108024c313e800f40800b9305214082cc0800259014558823e085f30f00009c804e080eb9d000c30800208007c300d024801c081af17000b7c80180803d2d0006fc80060800029080006b1146a9004a08003ad2d6f4c80423ccd00001e042284000c06ba3400d00804025002f94807a08019db0021b8801e9273940100080152900363c800c075d14007a08b0cdb0000b081b46e0c880038,
  0x38cb9800500801edd034d0882c2c1f29c019408042c50017ec833a080268f000cd880c0c8c23801da0d4bbc00080839bbd0000d480122b2460006c1879880016080010f1cf9448048080162500398480020800e8f0062c880361de95400660803d7502f5d0801212a2f4002408015111a333c80061aafb8000a37323c0036861858001a0801b91045d94802808201230001a4803c03519c00b608037ab0195d081f209c0db7000014802208003ad0648d880bc080017f0301d08082075534002602bfc0034c588a38015e0800c9109f8ec822ec7e910001c0809a75003f4880a208007db00c1a480060804fa9029b388002cf52c40012043ca0001e45fe2c000a0806ebd009390803c080356f07b10880a208005990a7a6c800c0807f3100267c80020ae238000add4cb40030080083307f80c8044080ae8b000a64808a496ec8000c080079d12f2508040,
  0x800119080014b321d450074080089fb4e8cc802808003b904388480749df97c00e84324a400c63e131800b6267b14009cc3cd6c003408021e9032c9480aa08002bd01f83880480801fbb00173881780802597065ad8805036b12800c0080051700a4d8805808000bf080017b029959001e3338f400aa0804be5000508806608000a708005f302b805005e165000001e232bb40054084a54900006c846e08004cfbe73408056a83a6400103359f4001a0b234000540801499084a788024085cf0001c0755b80032043eec000c0916257000014800c081432100061c80160802b6d0230e88092080003d788e1c805e080079dce140880240800c91064b9080f2321afc00128888f8002a0809985000fa4802e0800aed6901c8802c099460001608011a7021a74801e668148001a0802a6b00132480280854b5100030c8104072934000a4a5b78001822f9f8002c02d2500004,
  0x842749000048804e083c41b0001ec808c4b6c64019c115c2c001403814c01a2328bf001aa01fca4032603ecf000280800337005b208024040f3800200222980096038d8c00e4028564003a56391000c201a74c0048471a9c001008007e119e90c803e080015d77534080667ff2d4003c08005ad016e4c805a082dc4d00014880f40802659001f208048080364f000690800e080076d2728fc80100801b250014dc800c1ed5b4001435c77c005a081bc43000160802e08006fd1817348192080017b015720800e0800509038cb480d00800e3523439c803808005cf052cfc8018080006b03ee0c80120800065080009703b1a103b8071c1001e00b1c30002a0800ec30019ec802c0800d1300662c8072280060004608071ad00ddac800201b3d0005e081853b0001ec805c0f6d9c00580802c5700174c8038080022d124924804202f7380018480f980022,
  0x800823bdb640800c08027530c3eb8803c0214b0002a02d51c00065888100020081acb7000670801e0800ae702ae4480940800c9d52c0ec802c0800af12df134801e08005e704754880180800841015148800c080008b080013d01a591005411a57800060854dbb0000dc80be0800061768ae08030039240010e063834000e0822e6500029880b2308f7c00780800301006b9480260800eb1002368802a08271010004c48036080fe03005e58802217453401b208036ad06958080880800493003d5085be101a9c007444227c001e08031c3001150803a08002dd0cd8cc8012080023b01d448803211f314002a0837a8900008080ee1b97d400a208000c714aba0c04e230fdc00363839580038825d48003c0801bd90039d080360ddc3c00361091380028080dded000378801403c3e00040080623b000a208080b951e0001e08013df025904801e08b05d5000028801e5fefc40022,
  0x13da380028080062f00b3e8802008063670002a8800a09eafc00780c5ae400ea08051490015c080e0080055100e30080c011d28001207ae240025eada76c001208000ad016960803409115800ae08023bf070ca4807e08000670412e080120800e710129fc8006080008908000d301ab5100061d3514007e0956280374080926b0009808036086682100005c80b8080092f005dcc80060804e95000b5880026e8a0c00461215d8000e0911ec009c08000fb082924800a080036d02292080320800f53008f5c81b00cf9ac01421def38018e0803c8500167c801208351ad000118801c14be6000500809f890004c08024063d2800b412c850003608065570237c48022080010703eca080065a054c000609d9c8004208116b90001a48066080011b064ab8806011e6c8003804b0580040080b8270067c882e80819df300172884b8bd84b80034080044fa37ee08030,
  0x8006f103a380802491b31800021bda3c0016099768004408001cd080041900fc8100d208004a301014480d008118e5000edc811a0800035052e18800c08001610a2c30815c08005030f1c98820662cdbc010e16b650020e127efc001a0472c0003c0803173028438803c027650001c0801ebb133b1880320800fd900135480b401ba7c00546559cc0010affa7c000c860de4000e5f7f50016c0800db7048228803c080005308003050b7181003e084502f00026c819238f9e0015408031f7077748800c0807e67000f608060bb54e0002c087ca590000988126080188f00368c805e080000d1c230080d2080035b0093fc801a03981800160685ec0246723e7000420801459258cfc80d8453894021808009ad005e24803032c5b40070c9c35400020800d87003058807e13cf9c0034023d84000208009f50031a0801e6ca15c0058033f540026,
  0x2e7d0004e355d4c000c08207a90007a4845c01cee4004402446c0522080440b00b348804808045bb004bf8804c080551b005eb080140805e3100f7a8800a035dcc00140803cf100062c805208015c1000af8801e08003ad0a6cbc80500820ba5000674803a0ca878000c0804c610142e0802008008710fb4e08064080065b0147d88018652f3800184b6708000208a25d700001c80b2080001f080017b0b1811000204346c001c08213e3000abc80080802897051acc80160494b800420800c0700153c80aa080002b4f32808052080011b0dd9dc801408cc7eb000064809079a6b4002e086b6ad000078827e2613ac02980892b6300006c8026155a40003608845e7000034805a08048f700c9a08096ba1da40222089cb83000050805e021324001808090070071048002080016f0215c08052080041b76890c80020800b1114f1c8802e0800d6900111c8026080049d8defb0800408024dd00b0e880a20800a7549df1c8012,
  0x5221800720808e8d00054c8002080125f000f50805208002f9004d6480121ff248000e080534700066480940806d0f00f1448020080002f12b1ec8012080f60b000d60802a08042e302396c808a0cf538001208020650053d48004a670dc00922156d800b4080004710f40080640802719015b5880b608007ed1f560481e60800c5f494e00801e209cec0022040c8000840800a63001cf880b008000830f831880cc080042d41c68081da069254037e0802831050570803421718800080800cc7048488801c364b60000c0802221009738801e080078d00ad94800c0804997023d9c800e081ceb50001d8807c219de0001208028030be01480180800623008694804208006ad8efc388012326814002c0800ddb023c0c801c86a204003ea9e3f800ca05657400863f5a88000c0285a0000c0897159000038801e18b67400100810a71000174802a8f47380018043a28003c,
  0x8003a1087338803c0806f65002ff08048080051b0dc000802a08003c700a2ac80160801777053580805a82905c005038fecc002808002e30576cc80260914ae700001080e8d22340005608006a1008b248034992694010a08051f50100d8816c040140004e080425502b32c8086381d5800760e3784018e087f50049608002c508005270062c5005013bff4000402967c002a080040fb59578806208062ad0020b4802208023a7001020803208016e501def4802a0df078007e070c24001802e844006c04d614003008001fd02f6fc80400850f110001ec806008a2f1d00003c81200708e4003801c93c002e08000d3163398802cc63e20006c07ba28000a087543d00009c80200a66f40006400448000a08030e5002544800c080ac27006fe480620800089080009d2805290064080059502dc3082ee50e2cc036025d124006208100b10008b0805805b4a00054,
  0x8c5ec9000018807209732fd00000c80623fac000016250554006e0f94d801604423f8021848b31800c004974800460379d40092081183d003a78827c13daa000a00828fc7000420804a082eaa70006748034080098996e6dc808409896cd00002480561cbe300018d382c0004812139000fa0800f4d00b034800e08039e5007d20809ac3d9d4008c080b8c70066ec801008173ed001dac80320800a57004c7081c6449fdc00600806a6700d104800c8314a40032ab6b9801184ee23800b4498f9000de08000ef080022301437d02960802d4d002d688024080025909e0c0805a2815cc008a080026908005cf00a019001e08165430003bc804c6ad21400720831ead00054080c0080003d215ac0806c080050900811880324fe5e40018033df4005851273c00200809e230003c4802a0820f8900013080ee0801da50053dc81a0865bec0250080183700aa648026,
  0x376638006c2a6d8000200808821013cc0801008004077897e0800808001eb042d70803c080020b0319d88022026c0400240800b1539dfd4807497f8dc007e080275f0018888264080624b000b6083fc0b0c8ef000008824095b378005e08018c7003294803008000670605f4803608003479274e080120800f6b013f1480020800b23043a68802208000c508008c3014e8d003231b430005a0804229001754808214da68001810000479506e88056088878300001c803480514c002a50034000f861ab7000fa080d4f9001734804413d44c004630cb580020080519700039880700cee68006c0803ec50004b0811c1b46e8002e2907fc006c02dc3c0092b108c0002208003fd05b58480782dde24019408174ef00037c822c0803eef0031a48156080038b0de8a080081543f000282e800000a25bcb9c000eb77ea000585abcd00002963c340022,
  0x3f5b1c0204084f34b00024480c601b2a8004c08002f500e8b082660297f400f6739018002e51e5140008403f9c007008005030b8614802c080033b01ec7c8058080360501a60480200800cb9073084806a0a6ef0003c080b875008868804401f6f000040800727224f28800814250800221f7bd40006029838002a080017f080024100d555005a08015d70068a080420e78dc006e0803d1b001000803608018df0057dc808e067b78004a0803c8900ad2c80fa080025f00b67080844cd268001201d03405b89210fc02a621c7080002256a9c00642418fc0062083eb21000118800c097ff47000020807008010c9016380800e22edc4002401fd4400361a7cb00042080072703679c80060aa6e0001c3c92e8004a080589700ba1c800608721f70000f880660cd8340046080032904e750808c0859a8003603e1bc000a,
  0x7a2d800300821de700023880043754e0001e06c27c004839096c00f6080654b000348820a082aaaf000084804404aa7400722d21f800c6064b44000a0421c80032c27034001262ea80000c080040904a158801204bba4005408003d1003db48054d62a24001882cf3400100801e250672cc8054080bef900024c80aa0803a63003b18808808008dd00b598807e080082900264c8056650b30002808006cd0592e0801408008ef004358804808003593ac38880f60b628400de2b87c002da0800d8749efe481fe0811aef0000f0806602d6b402c401a70c00088ceb2c002434abcc0004080134f0d9f8c8020080375d005924803a0238c8007e04224c00503af6ac0024080b71d0098e480460800a8106a7e880186406f8002c01a410000a020ab4007408226b1000a94805e694398009803f9080216,
  0x80033d01409c802208003b3016b60803801f910003c02dcc800c4080510b00375081da0813b1f00015c8194020b040162081444f0000d0801204d864003c06a32402880800e21001fac80f0080257300070c8082081f1dd0011408048627c3000cc08c4a8000808016cf0089988082080594b00392480082152640082080080f119a9080540aa50800080800c730429e8801c080001f0db600801203a04400ae08011c500a9808006214d1c01fa08018eb025d808022568be4015e080065b02c080809a087f62700006c815e2900300016096c0c009208004251534c082829f26a4000c080094f00230c805808030a90414b480c8151a5400ca0804eaf0015308060080c13300069080f008045ef01bf30800813d720001e0235340022080008901c9e080240800cbb032ad88068080099b3ae1888076051cfc0336d6fb9000da08000e31060e48046080010db2f4d08014,
  0x801069123f00802608007090a894480e808003ad8c6ab481880801b59004b048274080a98b00c96c804208005db3c3fd8804808a8b8011651be9c02500875d5100003c8008741efc005453aac4002a38000020800065c32e314006080074f43dc448040080c13700069c806005d5ac00800803d3700f37c80b4088634500003480a20cbae80028088ae83000078820666e03c005e1fe63000440800469652e58804815e978003a3a1b8c00026ff760000c080cfd10001888022b8fcd4002a185970009008001a50d8ed080620805c3900a28c80c40801237004e548090080327b00cbc48066035a7805b23576b4001a087579300004080100bf2e0000e094094007e088f0bf0000588006080001f08001cf0a7e55004e754fa00046080e2c10009cc80ae08001a3017da880b608007f700721c802e2bed50004e0c159c000e080244d00adf8801c39d1400002aaf23c000c,
  0x804819001c98802a08077f900045c80a80800e57007d6484ee082a47f000448800c358a60008208009e301580480180805e21000954807a0803af304229880160801091533754804e080002f0fc3f0801e081b6010003fc800e08028970009c880dc080050b018de0807208000c505e11c800e07126000122d2e7c0124b7978c00e4022434001408235f300044c80a808b48a5000044801e07527800f00801c270017f880040801327002f108066080da3f00258c8024080008908002cf02a3b5019e046bc00044a1f648009408005931d1ff081ca080015d01c24c83cc0803d7b000974805e3ec328005026f24800580834f4f000048800c033840007e0855b230001a4803cb372ac004406ebdc001e0806fcd0048388028190008000e415a2c006a048768004a027a0c01c0049ee40054a923b400681cdc14000608463c9000130801c080016f1b9fd8801a08b39c0022,
  0x6aaa4003609dc28d000008803c0800481003640805a08009eb004dd48040080141b2f17a480d805a4a4003208051d3005978805408004ff003a30807c080035b0342a8809e15d31c009008587bf00007c80180803aa5001b4c801623e560003c0800061080039703a729000e240ba4006c080040708946485944ca644026a0820b800280801085002f2880140822b59000340800c020be800723c08b4000408080230001d4801a080298302ef2880401f57380006030c2400360801b2f01ef3080360801a2f0030e48002086c25d000160802e0800611149b8c800e080074f0048c880760811fab0007a4803c061af4001a08009d9056ed0801034d9d000180513c0001a31d5c4001c0863ac033e0800d03031c7880a856b14800040800241080032b008b81000608055a90027248008038a7400420805c7d0023e0801c080015d6e7528808a01d2a4005a0839a0001e08099f100738c8096,
  0x8007c924e76c8014aaa35c0048080060700a3f480061b295000060804d290013fc80548fe12c00160811e15000e1080a20812157000ccc80120804253052008800c08005cb017130810ad3630c00600cba6400640800c5f99e0348008262c0400b208082330001e08476080009708000b32b9575023206b6d0006c080128f005058822e0fe40c000e08784af000040803008001b101cf60805808002ab34e4508032133a6c00040978e4000e156668000c0455b0001e3a02dc00720581f0001c080238f000858809208266a70000d4802a06b6c0001c1e4878001a080775f011c2c800405a0cc005008035b70049048018088ec2100009480a00810c670019bc804e080050311fb20818e0800c9d001dd482be08018df116908842408001cd04a4c080aebb25f40018239454009808174fb000d84803c08000c108001852097ad000408003a900471c802408039a702bf5c805408a121f0000248038,
  0x81867900014480140f8ecc003a0805213020d0080142aa238000a061f44001e08003770246a8805a080029502385c802c0802d710073cc861e080069d0026c080dc0800e8f578c588012080296f007584800e08002a501c2e8812a0804fa9000b7c801e063d080018044d48003c9eff10001208106c700045c803e161b70001c08051170070c88008bc39c8002a080a65100110c80460802629000a3880b009a1f8000c082ef5b000550801e0807295003b9c800a08002d7059880802604e2fc007063638400b408021e506138c813a080141b00cfc8804608003d100624c82760802ccb06d2008416080027702b37c80ee09315c90000188018080094f15f078805c041f90006a0417e4002606a0300046019fbc0038083fec006c08afd3300004480d20804fd90032488024090f500018092200001002d8a0002a080033b61ad3c800e2c8f90000a08013f3000c0c8024,
  0x57b9c01c008031b103ca4480140bca1400a20800101080025103fc4105580803a4b0074f0801c08001a50b1fa8801e0800b5107d3ac800e081e7f7000080802208000b5c6a79480180ba45c001e080267b066db0800c08001c91c8228801a033694001c038cdc000cc986dc003c577f74022e0223e0003e0804ad5001d74809401e3b4000e0801b9d0011208082cab6cc00b00800455321dfc802a08005ad021598805a03398c00360800e090426e880a008000e908001f307882900080b61880052088854d000084801a0800fd100b4a08030216340000c082ee1d000118801e0805a2f000334812a080df730004f8815e0f415c0022080143b00b3b88020bb205800be0de27c0024080bbb1000ce4801809642c02240801e4914937481362189d00038035e400354948568003a08001f3023acc8086060ae8000c080009d0775008064239988000e080d0e70029bc8040,
  0x806ccb01538481ce0800e751caca0833c19b4f8035619462c000a0800139c69708801a080688700121c802402d9f400067d7760003c08002410359a8800a0801e6d01872c802add1480004e08000670aa244808c091a389000014804091a3dc000608060230021c08026413d9400040803b5f00356480320801a3f08bd98803c0804799007250800c01e788005e08024df00237c800c080422901755c8014080009508000b30371a5004809ef2400c405daa400925c95c000580442b000204c2170031cac6cc8016844437800301963c800ec0802ddf007ed08060234830004602b5fc000c4d9cdc002a080033b0532988152080153700190c806c080138b0029a4804808005cb007474806ada25a80018087a0b90000d8800c02e2f00038190dc0001833ce90001c0808c5d0002e8807808002cf17b42880600d3008005c08026b3003e308162,
  0x4065402b2080038b016310816e09b6cc004e02d4e80016727734001edac730006c04a238000608097c3001e54800e08013d900e45080347dcd78000c53e95001c408007732fadb8803618f7c400360800ab5001930801008082b5011f70802c08000ef08005fb01f1d9001608005090b6694804201ebb800d20299dc0032032500001c080028d080033502bc3900749d75a00054080021d03561880fa026a6c03360800d690b9b6880140800bb9016f308022080232702112c8024c33c3c00fc49c1dc045808075bb0014d4809008003ad013f7c800608018d911d8508022080a7bf007ac48068167b940084080c313009244804208009e303b8308016142d040030080677900030c801824e3f4000e06a7a8006004e1b8007c2aa1a00098080048b0081b080221b773400420801feb002328804815c5880002454a74006008c834010c,
  0x87be6b00006880240800cf70063a0805808008a5002790801e0803acd01659c803c081a0c500036c80120800cc727b6b8800e0817b91001bf480309706b4000c0748b4001c080c38300084c800608533290000c0800e0800ac1060d648178080015d01bdec803616f818002a0800a7b0187bc8080080038b0045048028080285100f534845e080016f08829882020324fc022a0802c23000d90800a0802b310013bc8050161024003408064a3000a8c800c0862dd70000548044044da400160ae7c8004e045d44001826d1a4001202c568001a085a59300002c80240805a01001ed480420fe58800944540b00050080036d014ab0801608000d30e739c800208002cf0083c0801e1606540006080cf890026a880420803a1f005f5c80040407ac00a401b584001608001bb32f5988092892aec002a497d8000d003a7a0014c08134050003b881ae08000c10322d480560b0ec000f6,
  0x78fb800288b4658001a06a4fc004261dba0002e0800c6d0f1dc480621cc90000342e0c980032081b7ed000c94805e068e3800d8080069d7da7f8817654479c03420e525800242aab1000b408002cf07766883c6080f20f000424801c0801d2300519c8014080f1070035cc807c1f7c94004e08268490007f880660802ea5000594803008008ad1b86048014080023304252c801c0331d4002a01d9e8001e02ccf4001208002a1024d08805008073e700527880061d3d940004ba324c0020048f94001214141000181cc160000a75cd140048aaa4a40006080099b00429085c619a1d40072080a35500428080580812bed000870829c080041900a6788054079c30002a080a577000bb480c402c9ac002a08025f901944080500800c41001ba080100802cdb0039008006b75454005410455c00140801d750081ac801e,
  0x80e59300018c8126159288001e080013918b9ac813208009fd02ae88808c1b1780062408124910039f8802a080018d0146b48012080086915d9c0801c08023a70043c8800c080024b012b10802a04316400260805e9f006c708028080005308000df59718100800c0380001ea4083c0018081ee2300095c80d242d670002408017d50022a880100804c070003a880440802b13084b8080343542e8009c1df6a000da18567400d6081c67f000a80801208035ef00111c803208254d70002f8803604549c00180806d31001d84801695f010000c0f8fb803780801a4d00322885e80807aed00046880f00a48c80008080183b130d08805a01df74000a08fca0001808000c108001f3025411001a0f139c0072153fe8005408027a70078d08006080178d005d74800608000952640f8802a1ae5f400160823f59000828800e0801ecb006634804c25a8d4008c18a2dc0004080007f08000950b862d000e,
  0x80107b0011d08266080665b002b7c800a08bbc7f000090801405c3d8001e080e453000404804608008050182a0801a04c964002804a2a40044080045d00d9c48034080112d51668480481466f40008067d2c00ee0800f293b2c50803202c9e40048a61d64001e3299c000ae030a94002408ddb4500001480702c9ed400b60804609011050856208e3ec0062175598003407ea20004e27fbdc00f808136bd00343480ccd5890c001c0223bc003202d0a00082080006508000974a874d000c3414b4003e080016f080033d00c86900583bede8001208003ad0104dc802c0803841001b5c804611c7f0007812b9a000ce080013d0c218c800a08004a90040b0804a0801529097834804e080e6cb00038080705311200014d82618003601b58c00a604314000f00801db700552080082d8c3000246698c80070047ce80012,
  0x800fd1027208803c080c8810007c080704f36e000420cdf8c000c2cae1c001e06b298002a0809c5f003924804206441001041c70c80052092cba500000c8038507f34000a08000e322f200803620dc54003c080087100c264811608510df00023083600801247000ef080220b01cc005402c94c0024747a2c00020800b11117308801c57dd4000540ccaf8004408000d30241d081120886d400aa0815c410006f8800618487c001c0f759c005a080332f00eb20803608cfba500002480804d335c01360805597020e68800c05ceb0001a0ccb0c002a08009550133a881080800b8d238a0880720801709049cac801680aa98002014dc58004c0867a63000090805a080405d02bac48036082e1ab0000908006082484b000e048048080035518dfbc805c0320cc0340311fc400180800f4303b1fc82f40800053a3164c80260801fd306c6c88094,
  0x48cd740048081b389001b6c802a0802b8d001530805c0800c0700b638803608009d9001a1480240806403000af480580287c4003010449c00180800de517ffdc803008000bf14a75c800208003133f4700806a0804f9100dd7c801e08005b30928b084221f21f401180800fa100134484560f729000540802fdd0171788042080011508002510db1ed00028d5ae00046080025f0800529007405001280ab70004a0803ae5026fec803c035b540006080067f005368803c716020005214ad5c000e08c10af000020805a178a8c0042080043f1863e880280615a80002023e840052080ad450012908006c65cdc000216f220006008068030002e08078296b3000cc084b6c100036880d2038d640084bcdb3c00d80802abb01d59c802a08961ed000068806408000970184e0815e04d9d400e20807a23002220808c0800bb9019868805e08005bf0030248026080230b087500817408047a5000d5880f0,
  0x82b3030004ac829254b5b00218d6990000160801d21006414802a0804963015a808012080ff4d000a8c80a420bd8400120800a57004f70800608002870336348180080031301fa0c810e21476800522a3e1c0024080b37d008f34808401f6ec005691cda8000a081b9eb000b6480200800713068ac4805a3882e0003a0804c0d004bcc803c08001cd08f51480720800f6b002550804e08007ed09a1dc802008013ed00287c800a0fdce00006080017500a2cc806ec9af2804320d14bc00fc080047f017824801e08000c701a96080040970b13000018800608017c90011ac8024035b74000e09464800d808000df021fe880780f4e980034305a60001e08091c90006b4802a08001250800445039c31005a086be9300018c801e08066d10059a081a408014750081a8801a06967c00460800301023b68800208011d728fc4c806a080064100ba0080ea01de2c00480f2a5400060802047001b30804e,
  0x2008b400220800119034500801a080041955c01c8064080006b0d3c5c800c0aebf4006e0800a6700763080c4b393e802b46eb22000180227b00058081cc8b0000c0809608046a900c09c8006080e71f0044588032093e30100001c802a054a1000b808018ad03fae080563696c4015614d11801f20ba5a400a0af7904001e08004254f2798805a0800b5701eec4804808045ef00368480441d56b400de2743600052049c44002c02f93c001608005fb12973880e00208a800d608000530441b4823008028510014e480d808306c100019c80a0087d29f0000248038080245f000b2c8040379d640032c84748000a1cbd5c005a080006108001511c8d21006074f22000f008001c9a9830081a4080358f05aca8800e099fec00240802c0900080c8012080033b0057108004ab27a800020834c07000044807e0803cdf03dd388016083d229000054803c080010108001f70117550098,
  0x800ed555ba0880e0080135d00701885820804c0704376c832477296c0046080010d049dd0806008066e300363080480800065582000803c08016a90045d8800201d5dc00460800107028248802408010690017d0800e080bcd100019c806c2cd97c000489bf14005008007791beec480104f3ddc00360801d230020e8808a085ace3000054804208fedb900003080062c19b4001e080698901bac8803808be1dd000028802808003470153d8805008007eb0adcc880e4080004905af808124b67498000c08002bd01c9208044080085f0a43f8801c081947d00012080ea85803c0042080023b01fcf88018080187113a988803e01f10c01fe3e6ae00024035728002201d64c005a05a42000c657e0ac002a47de4000d81bacb000660800a3d373ddc80120803b0302e860800e0492f400300804997000994832208000430460e0800e0800a61314d8c802e080044f006738807e08002f9785ba48014,
  0x8729370000d48022dd82d80078080036d00b448807e080009d7a22fc800e0800565011ec080340806689001398800808001eb0235e8801c9579f00084080232f003888803208020e3026074805208018b907f3808036034f5c001808017f5002cac8006083d7590000d8800e08001bb07c12480060801ec70d8790808e08007370023dc800c08366890003b48038080118d06694c802808010910018e4805c14fbcc04300f351c046208004811fe8a08032027b2400100801c27003ad480260813fff000df0800c08001b108001bb0160a90058217c98001a48a5dc001c08001cd08003130539f50002093a29700003880220812b11000ffc804a0800b1b05ba00802408008ad01dcc8800a1da87c003c0800d0f1a29a480022585780012080153d2e1d5c802216d4c00050080040708006ad0051a100160800bcf00ebd4806e08043a50008a880421cc5dc000a03b880000211e1a40016100110001a0817f4002a0826dc1000c888070,
  0x8017410a67d48028080008308000c70d89b500cc084d3e700009c80081e6934000c02be7c005408023c900c194803c08005e7006b9c800a0810dd100079881940bb040034003e64004020802e790010a4809e080b047007100800a082aa510003cc8014ac634c007e0673780012080097700181c80600245fc00540803dc101345480060800f47036250800607f694003c08003470b8f0c80d608005fb033c00800c07f788001e08002330682a4800c068364002a0800e35058a4080966134ac001408005cf003ba4805a29a57800f008000fb103b9880e2c6708c00200802b2701c81480ba0802cb70009e0804c04c3c8004a0800b2d00e7dc8028080de610002c4804808005650dabec82a838476c05d0080114530dd6c800a080095f22b1b0802a4f2aa400182951f4005436882c003c202c440002080032b0e52b8800a08003010800335013f750012080020b08006cd00c811001a080037113cef48018,
  0x44a820002e08014b7312b94800e01e69800b810ab3800ce040c6c01f2080bd9b00126882380214f80036080ac7f0021e48018808104003e08001e7011d5080523b8f14003c26f8bc002a3d6b000044068728000604f54400100801c130018e4815c08033ad009a1480c808007d300cd4c80060800a634eb8d881185c6ad8009208defc028608003290800925004b7900140800a3199f250831008049e5004530809e0800493004bec801e080bfe3000bd880600800059161e288016dd3d6c00322c6258000408000b5080018d02f88100442123c8002e08017e92155a4800c080044f066f6c800208e48000881c3410001806ef40005010000251b9ce08028080035f08006a10043b100a8080425b016800807a4a7ebc007e0a75100070080015102ffd0802cb1c0e80190080038f07bd08807e18f09c004e129a20000e080286700232c802a080026902e2b08042,
  0x808fc900129c80540e6e14028e0445680192082580b000c0c80380940fc0052a7e05000d802eb600036080f1370054fc80565740e800041c5e40003801db700016183b34009608000670800083084fa90008080147505667880240801b83014ea080ae0805f770002fc80060800e1d0de6c8806c080366d01d720800c0ce96800a0082b27100079880e608073f3000af4801e08008e139d90081ae08078d300039c82e4173924001231d8a8008e0b7b1c0062080057702385882fa02299c00580800029080025162d9550006080042d007cf880b0080122b0023a8802e08004b124d344802a0811a790042a88042180e94009608040430098b88048020418001e14454c002608003a96c1190801e0815e590000a48028083a4f500042c80420801f97187d40804a11701c0066080a7570004608066a33abc019801cc64010e0801105004268820808003971688e8801e08008e1702f24800e,
  0x816057000690801209c88a700000c80320801a170174c8800c2a6a70001ea4720c007608000ef1094e8807e0805855005bd4803620c52000600800dcd0937e0807e0800ce500747c8062088713d0000e0800608011830042ac800665ee3800480c449800a61c896c02220a31b800140800463003c8080060fe164000a6f4aa000440b0fc80034080a535000690803c080427302c088813a10f954058c0806713015a74801a0801d530019288004068a90001a150ff40012081f9d90001e8800c0800bb70ef740801c0800653d24728804808114eb001e78809e68c134003c0803cf10011d48066087316b000028801609d424700000c803c1d987400600800ceb2b149c8020080223900b57c8028087d8df00003c80120800727005e2080201c71e0001e08002b30f73dc801c2988b40048080006d66509480620808215003f388070080da7d0009d880483fc37800500a57b8035e,
  0x9739c800200800d3f002be8815c074350016e087fa0b0000ec81da5e2bc000600800577a25b0080c40802f0b00f078806e08255e30002bc8052082a0f7000a38801e0800f0700e4b4800c5f80a4009e56fe88001c0800a81020c1080c8082b1f50000a0823e080813b00020480060800dd3008c2880660ff2f40038963bb4002808885e3000054809c0805f33000a7481082f1b94007408002f9007f0c80720802d3b00a688806a080006d05c0f48054080144d01524c823c3226ac011a04b1d0003008ac8c50000508156d603f400060312e8001e177b9c0046083178d000330800c7267f800722b820400180800ab5068e74806e4155680070080014b080038f046c09016a12bda400e80567e4010408013ff1b8dec80ea0882b800100801357005cb880600f6d380072080156500450c80120800cb303a6e081820837945000164825c092ed4025a059e300010,
  0x1e27400881d247c021608046450231f080320453f4004c081d5a90002648024080434f03d4dc802a0800bfb0096d88050518008008e0987e40024080016100c60c8282081a8c3001470802609874c004e0804505000428802a0800d0306d8bc808e080017b61ba0880fc5550c0004208026150313bc81d01c687400180891dc00425bc378006a08035e700a5b4802a08040870024c0801e080285d00162c805c0bf9061000004840205b1f8000c25c310001e542c1400a009c33c00300830f4002a077e80001a267d3c002e0849fa30001508012080810d00d20c801408035090005fc8190080006d08001c1067b3d00960800209080074500dd29015038455800fc080001d080077307b0c1006e1e0adc002a08108c10059f0801001e990002c3869c8001208015cd004f9c80a2024490003a08184df000a8c80c2044cf8006c083edb3000160800a942c240042,
  0x10000e3293f288060328698002403db60001208019a311912480080827af9000cbc801650f34000260800f31009664803c0800b3f056c5c801c080078d0072fc805c9e762c0606100001155c000800a17a93c0030080077900b43c804a0371f8002e2db07c000e0b3c80001c1d10d80012080025f0a9164801e080075150fc58800e372d7c001008040f900099c800e3705100028084b10f0000c08042080804700030c8054080610f0019bc817071f6fc00ac2aff24005008003e5005c2c80ea01e9e80136080004f15cfb4805a080114504d56881760800a93019f248070154d64003845fcf40016080163d00a9e0801e08008efbeadcc80980801c8b00632c8010080024b01269c800e0800a81004318836a082d4ff0000e4808c0bec70d00000480481aa8ec002208bde81000048801408006bb01d05080ee081e67f0008c480b008000a31f3544809c03e36c007e42aae0017a,
  0x709fb8002a0e907402bc080086900c41480202a239c00180815e210001e48024dcecbc00e21000003ca8000813a080018508003f103c52d047808000713185c480c206e31800280803aa906b3e88030aac7d8003c0ec1300020082557f00013080100802be7041d30801a0473d400460801003000f30800e0603440016082002700124880262000007bf8a6c80280f230402340803f3b00a7dc800808001511446dc8012080b5d500aa30803413cab80012080694f0010bc800608d4213000018801408238e5000130804c02f508002c080092f0573e0803008007274f294080d23f81dc00580842c8f00003c83de01ea50004a0a59ac009443d37c001488cb1c002e384150004208000c104fa3481e8047f9c003c01af9c004297fca001385c19d000a81a88e0014e3bb1ac004e355188001e49e7740086d09220001c,
  0x8003f100b10880780a8598000c080106906ed1080160800c830049bc803008000b531e42c800608003050563e88014082483b0001f080660800a81001fcc803408004cf14604c801e1e53a0001a081e97f00016480360800337082d00800a6c9d5c00c8080314300aabc801208d099f000028805a0801b5907b05c804e2248580016080006b71622c856c0800665009e44811e080543b0002e8821c0814629000e70800608004c735b16480bc083648b0005ec805a02efe8005a03a57400168905f80086080dff1002f3c800408006c5003f3c8054080015d08003b900ebd50002024b18006a0800c077afea4802c080359903791c800404005c003e236a6800460801e8906cf0c801402632c001e08002bd3806a8807c02c400002408eb48002a0805147000b6480663577680018063558002a0804a230006cc8002131290002440dee800600ba4b8003608016db00176c80240801a2d02189c8006,
  0x20030008a02a6c4002808007d301efcc802a08000714a053880e00482c800d20833cc100016c80d20819655000cb08018080749b0187a08066080011b1628bc80044618bc00060800e71004740805008001a50ed620801c0b02c80126080b885000234802608056ff007fd0801e3a99f40030080f23300115c8046081fefb00067887160804f67000e3c80340800907781c44801a080044f00712080361caef4005808007cd0c336c802001a16400100803fcd000f3c8012375e4000420805fa1013e6c806e080634100056080240803ae502069880360803a1500083c80ba08003cb00ed588018038a58000408f1000036083b94b000234801408007c90079ac800608388130007a08064166e180032093518b000034805a080c119000580802a04cc3402200819e2300168c812208321910004a881e40653a002b208164ad00026480480801bf702efa4806203a0180054083bd05000080801c08002f51f51f881b8,
  0x86d16b00009c809644fd7800060ceebc004a08008590e65a8801607c7c40014080008b0640ac80429890e00016083212f000084803c0663fc0030080035b0070bc80fc21dcec032c0801a6b00e2248028080087144bc5c801808002570800373018b95003e0800d2101adb0811a02a37403d20801b650038188028675f48002c0802ff907399080180805855023ce0803608038e305cd948136581598004408007e1005140800408039af004f68801a08000c508000f103898d0022037440006c5233f800600806f9b005178802a0804bbf001a7c8036080bcff009ac88074429500018406a758002a14634c002c08019c7000ca4804c1ac0ac0008081aaad0004fc808e572bc8006e08012df01520c80be0810e1d001590819a42818c00ea3fa3e8023a083044f00004c80d6080003bc1af8880420825ce100008480120801b2f0013e08012134d540066080004f2dafb0809c1c1a1800d4,
  0x8039a7004aac803e0801e070023f8806c080ddcb003f5080700a149004be081eef9000074802808032c900059484c802250c000c19eb1c00260802a2f084b30806402f658002a080157f08919c8074080075550774c805a08026650012e880840800fa109895080280801da5036120802406c1f80056080028d01177c801202b9d800101b96d8001a08152a1000e84801c080119b41064c8024080013d010fbc800e09dff3b00000880060800b932d9b84801001c9d400500809b77000754807c0828a4700041480ec08001c12a12d480040801d350019ec80020800d550016d080180722000082381e1c0186021e1000060dc35c008c0e6654002208006bb065118827e1f273400120800a57012ea880480212d800fc080413b0004a080540800c110014d884060802cff018444805c080047f006cd4800408130cf0007ec8026080089b1ac96081180d6d70004206c51c00320337b80022,
  0x40614044401cf2c004464e4ac007c3c138c001e08014d50d4bb080360804e5f001a94801a0807669003d30814a080d2790001e481300800067169b9c8146748250001208097490008ec8046491a000038054a3000044283b8003c02ccd0001a03100c002812996c00140800281029d1c802a0800649daf57080523661740006800e20007223109c00381e96f4001e4ac350004803a340001211935400c0080016f00d084807281faa80132081dc5f00026c824c0afaa402aa080c307000708804401ee2001684f72d0002212e844001e0e7e7000300800f0b086d308050c0deb000720800d850fa9ac80c4083d15700030c800c0801d710019a480a80801a2d002d3c8048080006d08000e311f19d000615d3e0002008059f3000460801e08008050022c4801e0f03e8004808096e50008c880340800a9303d8f080c6,
  0x3834c8009a0802f510008f4803c082ba6900014481b8494834013c8d288c02d8080011b0800209017385002a08058ab002ec0802e98fdb4002a08040b703099080020801d1b0bc23480102554a40018080059500c084804a0f96380042082e2590003dc800a0800f170014108018123d2000de08000e5030e94803e193358006c1c54d0002801a4000020080035b05e840836c0b616800de1edd5405340fd984004849191400224d8cb0003c085143300013880067c9bcc001a080e747006158800c0b01a0001c542fb8000c080051b4d0a9080aa0802b6d00109480526a5468000608000a70800133041fdd002c30c40400280802a010129548042080008308002cf179ee100c8b7bbf0008a1728740052143778006208092870031948004080127900141c804802beb4001a834758000a080321700c6fc808a080546d000660800e08006550024c48238,
  0xc0f9b400560800eef02357880045128800024081381f000168813a0804f490067b483240803d43002efc805408043a5010ab480160324a8042008001cd080050900ca090032090c7c01020800943cea800801608002590080ac80323b99300084080014b0117f8800c08c5700010080e159000a5080a25786dc0048080559700078c801e080228700b160800e365e7c001608002570091c8803c0808023000d20801e80cdfc000c0b433c003e0812c77000170802203bcc400600a452c006c08010f32670fc8020081adf5000dcc807e080b69b007eb880e80809ca3000a088080080c4b70034588016080025f009dd4806008000b501c194803e08000ad08001910193c14018080540d020590804608795430000548060080041b2213ac802c080a9430029e48028246a14002c088f5370000c48220080028104079480d408255730006ac811808084f1010584802c08024f5000bd4802877ccdc000608001330c445880381904d80018,
  0x8006490325ec813409dc5401860800e5d24f48880880800c4104f72880202f50a80406349cd4043a2414a800160a5204002408002bd00db24805021f37c0034080089f0c29dc802408929d100002480181fcc7400300312cc004e01eb880014ae2110002208005fb0bf13c800201c1f8003a267054001a080100f014e40801e39827c000a08001bb02199080480800a7511e4a0801e0c204c003c08089fb012354800808002f9004d8c8168408cbc00481a66fc0036cdc510001e0800115080011908051d05a013493c02520800dfd0071f080040801a2f0144a88020082538d0000b8804c0801b47001b30800c0816bf10000a8804802566800128866a40024080b3f9000594801e0800233784500807805d4b000060a61f400900800fad3aad24802408001b140a25c80440801147002914801e08e90fb000038801e28802c00160800115026970801e,
  0x4f6c0803140801e950029f0805abb30c4007c080010d00ef34808a08033eb00861083ae0800409009264801a080013d019de0808408272390001b88004080015d14d63080b001b17000720800dab013e8c8028092a8400b008001514b4b648094080028d09b8448014077d1400248583140078080273500e594801c0801e2b08ec1480060f0c90000e0801931003cf480340ab302b00000c8054106884000e469a78001008003ad02a4f880240f40e0009e0801bd9003c34820a1ab9d0067808019c70c472080a00800e4b2e5ea0800c031428006602b71c001867ba2c001a0813feb001598802830d5d800080804c8d0014388060039e780004080110b0015f0802a05a7ec004e08000f1080062b012601003c610e7800ce1266740006083ea5b000260808a0805b2b00212c8010080f2db00168c803608006790066c0802a090324001a0bcea80078080024b16d258805e,
  0x9d34c001c0213e400620800a8b007738807024d068033c0801c4f0224708234724ba80008413d5800060237dc00426aaaf80018084d69f000388804c1b88e00038080069d0149b0800c0802a9d014b8880163a13c4000e08005cfa0e170802e08000c70197dc805a080009d08003b90a7701005a8440d40086130b40002a080007f026804801608003fb02124080140801bd1008f08808a09660400ccce96e400cc3c9dfc02bc2e6af40192026fe80078084c111000168802c01d7b000640800b299ff7f8823003dc880196081736f0001a4806e17f840000405569800420816aff0005dc801275b1f000202f2c90000c0a28a8002a11acdc004008079af009da4807e0800977018348800604f2cc00cc01df04000e081f99f000238801e08006235ebdcc80542bd74c0028080312d00e6c48032175eb0001c,
  0x229b8026826122800240801945000e10802a8d590400143ce6e400340825631000594802c0804d41000734801e08002f92d347880342a9450000e027ea400ea080160f0030e08054081bd80016080181307b63c80060817c630012c0806c0803e090006a88066080013306e2bc814a10ab0800267021cc008408057a901690480b20800dff00c6f0836208317c037e08007610c30d0809c080274d034138800a0826b4900066c800e1b6698004c06c0f0001e0efe74001a081a97500082080700803ae5048b40800801d150001c959d78000208004cf0057448022080010f00d9b0805602600c010208031d5002b00816c080536300544880562ad48400060ad3f0000a487b54004408003a1031d3c806c08001076bc164801e06ff400016080371b0266dc80609602dc016e09b55f100001881aa0800c6100146481c2080023b007620800c0202c80002,
  0x65778003e59342c009608000ef08002c50350c104da86e90c000ac3745800442ea1d0000c029348000c0bfbc0000a34da0c003208009eb1cd038800608020ff01d0748022490ab800262bf90c003c61724c0088081bd790009e4801a08df571000010803a60e6c4000805fe240034083f0470005048050315ee4001608005fb006d0880b008004071120d880766fca4400c008297d700012c817410000b325172481381eaefc00fe081227b0003c8800a2b1904000ebebaa800580804f07006018800808005cb018878801ea5b434004608006a1ad12a0802c08001510485688084080023b014f808166039714001a36508000b8080283d00a950805001ac30003c2f0138001008019b5002868803208698d10001b48112378690010408013c30021f88006080326300afcc8072077018005a08000ad01dc9c82ec08001eb008dcc8062,
  0x4274d0001e0800bcf050c94804e07e55800189723a8005608017bf00fa4c81ba08006839aeb8883960800107024f6c802a7bdd8800440800ae500386080100813705000180800e19d72c00240800923067b1c808a08000e5165e98803a285474017008003f1145cf4819008001b702931c8048080010f068484801833846c0056123ec8001e0802ddf001324803a08004b1009ca880ec08024670006208090146a8000ae328924001204a60000040800871017898806c08000df02bce0802602966c0012084ce8500007080461f713c024e7bb54802aa08ed69b00003c8066a78128000c0adfd0007408001fd088978800a093594001e080314500052880443b479000a0080568f0073b08176088329100004c8024080f4df0008148006097b0850000108024380b5800161a268c0014081f471000124804631852801c2080a45700714c805c0800c610243d48022,
  0x8008410ddc20835a058bd4002a12c028004e0800283ccd2f4802e0800c410022e08060080009512b6a0802a068db40006080154100558080180814c65000330800c08002238fe5488012084c5b50004148032083ea430001f0801008010870c6c30801e080269f0015e4801a1c38e0004c081ec3b0015188030087d7c7000108809804fbc800b2227f1c00b608130190011a88016082fd1d00005480bc45ea5c03de0800ce3002c388004080279b023940805408115a9000d0880422d5cdc00088a3e5400820800755011b8080120801b73000924804e08043bd0009c0802408018b3002ad88030ab25f8000c08df000038161cf0002a0814fad000194803a0802eb7000bb88086089d59b00002c80be06bf4000381058b00004080136709160880240800071080017f1cae8100a20559a40006021ff0002408009fd014b98805a13bd1400063f0a9800bc02bc300040023df00030,
  0x800a7b034d2880080801d35000f68801008001bb2b4d48808601f0e400880abd2c01020800d2b0014b884d0063fc8008a60e0e4001208012c1043e40801c669168007e082008d000bdc80da5c6d98008e080348b0299c4805408029870012b480020800d0f002b7080a80803e1d00ee40802e080cd25005b448014080a7b100408480d6089437500009080721b2d840030080009508000e94f5e350072067c68002c1d9d7000360aa44400062b7738000c0803d33001400803c08071f501655880786133e80022080006d08001190423b501ee0801567023d38801e290774001e0804f19000e00800a0804c8d015e4c805c49c67c007c08018df01ef6c801e34140000ec0801d690017488046080055100c06c80620800259472d08804014d5b800080824641000488800c4d22d000641935a80030224598005a0803cf100b1e4802a080285b0006008198134250033805e6600060,
  0x80546100090080140f53d800646a8270003c08066cd001bd881ee032b3c02881a55a4000c080c145004aa4807e044bb800248f17300022329064003263ea58000408001c1080036d045661006611361c00564eafe8002a2e19ec006a08035bd0054008090080c6410008a0803230178c00125c0fa8005860283800184dcec800200806fbf004748824408008a500765081520801db709a604803c0986ec003408005f354b22c80ea080413f04d9e8805014c1680154080011b08002e301935104da0800827005eec80080802479036454802808008bd12c09c802c55a1ec002a07e5b000366acb9400040925740008098c2400640800d2d06d59c800807d624003c097dcc0004080074b0733148002058090002e17774401b813bab4001e06bf08002a5b8f64008407add401ae08377110000908024,
  0x803b1100b318802e0831ff70005dc800e023990000408020ef007de8800c084633d0000f0805029cb10003413bbe8003c08000110800269103231002641d28c005e08003f129cc5880540800337252000801a7fb974004610a4c000781a7e10001a72aed4001e081af8d0000a08066080637f00178c822e0817ee10014c883700801147009858820c088ff4b000040806a0800853003b4c801208027e30223c8800e1dcc140010a03464003e080160700b630804611ac240012080001d080049d1517a102b40804a81001c4880040802bfd0005708006b621dc0026080141b0983a88036033a9c00100800ef9048a1480240801e13001cec80d80f830400024da790001e080446f00034c806608009f512854880c40800191028c8080080801079022270810808bd7b5000020805205496c02a20602f800cc080dae700026080e80a5f3000549272e80048080002f08bd58804809f6a80024,
  0x42fa64002a092ce930000388058080321700a6f88008084c5a70000c8801c0802c69012a80805a08018c7006894804225f9080062080b82100220480480ab09400640311940032,
]

theorem S0 : RSFrame.seg 52999961000000 52999961998442 0x410400000110510114004514104500415555414411555514554545554554011455554551555554555555511554451555451515555514515551555555555411554555555554554554555555555455555555515554555555555555555555455555555555555455555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999960991808 0x0 D0 7557 = true := by decide +kernel

theorem F : RSFrame.finOK 52999961000000 52999962000000 52999961998442 0x410400000110510114004514104500415555414411555514554545554554011455554551555554555555511554451555451515555514515551555555555411554555555554554554555555555455555555515554555555555555555555455555555555555455555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999961 * 1000000 ≤ n → n < 52999962 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999961000000 52999960991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999961 <= b) (hhi : b < 52999962) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999961 52999962 RSData.cov b hb hlo hhi
