-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999864
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:48.931856+00:00
-- url     : https://prove2.me/submissions/108b7780-9f52-4d9e-ac83-051855370d7d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999864. Every even n in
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
  0x8000b508001a30420a9013e0800d8106f294833c0263f401da5dac8000088a96b000240800059058558800c08001cf68da30800c080b8f9001238801c080144504614080ae08011e70257348096080139d001188808a04fd04002ab135d0000e08014a100118c80a208b471f000050800c028568000c08003370282408012080230b0013ac80300828ecb00026c803c0801a35002a1c8046080028308006410079690030080654b000288802428c6500050b06c900150087d59f00005085e008032ad05a210810a4769cc0028080510b000834800e0800d8b02d25080300801499089e3080a20800ffd39d51c80185ef42c0064083f2db00018c80060cd4e800148243c000040801c190d07b8804a02a6940048a0ab9400240800013080017b11b0ad00dc08217130000b48026234878000a08141ad000fcc8018080058f00f09c800208000110800209479601402e0800b6501494c808678023800042da0b000600861ebf00015095ec,
  0xa27c80002c0a69c001c090ce4001e080d199000480800c08123d9004788800e794714013608005b303c1208002080a40f0037b48034080392300f5c48056020ed801ae08010e70035648060080023b080031300ab3d0026153b60000a058e5400420b1978003e05a3ac0016088eb8b000060800808006a31d3cb080dc105b5802780806a670005f882fe081b9b90002f4807a038d88004e0344e400720803857005288800a0810d1100072c800c090832500005480ea2583a8002a080018d98a9cc801208000b3021780804807e090002c379988002203ed2400200821bc300008c807204d870001e0817275001db4804e04a9a80082af58dc000c084c5650000548026096fd000820804f07000594801a0801393005c6880e8080023b097c9880a2080006d08003a9020cad00740803c1f00190480fa03613800c0ba9078000e33edec004e2330300034,
  0x800fe9001140802a087c3af00008480a4d7b844001008163f9000b94803002429401821476e0008e0803f5f003ad4825887308402f6051958007c08014cb04d9708008030b600072080109d004a0c803a225828003c08003130bf55080080800db700c080801e08002e30097f480900b89d23000004803602fdf80010033eb8015c080201d0011a0800c136038001a327d6400540b92dc001026bfec005c42193c001c067944000209f9680048609dd8001c08028bb047f10803c100001faabf988116080038f010bbc800c052144003029c8f400340800397023874803cabeea4001408b5e49000094800c02617c00f00804261001d3c801208019ed08c6508058143ca002841a8a68005408024dd000670837003a050001e0e4234001a08000d303bde080100800287014a0080200919c00012081fb3100071c8052,
  0x1748fc000a03ac2000380826a130003b0801008808eb000030800603b8bc0002949ac0006415910800bc0a8e80000a02f184001e31ecf0002a171e0400300800af35485bc803e02c80000a60803be30012b4823008012bf0025f4801056a2640060080021d01af7c8084081df1b001a3481ce0800209013410807e0806221000e4c800808673df0001dc808208010a31c92c0801401f208000a080b4b5000714807a083715d00005080521b7d4c00020800b1b1a9c6880600800097444508805a08345eb0000648028087a14004e080133706c9d8801e085525500005483e009660400300287240006080038f16e4608022080a2910001bc8074080227f03883c81120800b115d1ef082be080424300b43c80a40811ed90031348046080006d080045d051781001a080363701e53c805a03e648001e0810bb3000514800c19a81c001625489800260800251024efc800c08d274003a,
  0x8000e9020680800a20c55c00382a14540018087a707000094800408c3b5f000084801208505790001e0800e08157c7001514801008011fb0014648138114aec01f2020df0003008006d3009210801827378000380803635011ed0801e08012cd181f6c8006080277f0026188040085099b0000a8803807fca80030029728002a0964b4007601a95801741e36f001e8739e80015c080ec1b0002a880f00800bc3007198800c14a830003c08005db008e7880586b7768004a0801b830018d4800608022f70006688076364d94005408028750027fc80c808521e100011c80c01754cc009a070590000202bb7400282637fc00300819c4500015c805408246b500008480260800b3f0167d8802a59c90c010055f05c00de0801a4d03bf8880a804a508008c0406d0049608014bd115734806c1138d4005008001af009ed480b40b04640048,
  0x80235103055880120800c83011f1c800c080037100869480620822580040080b947000e5880da34b3140034081f4cb0018e480aa043f880024080001d092180800a3e6214000c08030fb05c43c838cb6dbcc00ac077b5c04343a99c400180afb1400160a6020000607f9a4000e0803d330005d881301d2548000c08002090a2a8080620404ec001e72b380000612c074003a08009eb08c7008012a6163400c232a5680010080003b663078802c17b1e0000408023090012a8803c098160006e081d71f00027483940800dcd0fb76c8072ac1148006608000fb2ae78481f8100001fc561848056080078b02111080303c2570004008da50002014635000040805da3010938800e0344840070080308501eaa4807e080041b0f4830808601d74c003003f15402dc1bcd9c009a080024100acc88020027088006c,
  0x81941b000880804e050fb4008edc09980012080a0b500cb348018080028101f0148056488cf8005808011f5011e08803e08001d3060874802a0283780048100003d4a718880062b177c001e080011508002c50587f10058081ab8d0000c080060c1434001a0e6c80000408041110031f8808a0800a8b00d26c8134095114032208009e302788880140802063000bb080245a3dd8000c148250001601b2f4002a0964e3d0000308030044cd0002608000b308000f12345750046080bbf90009d8802c0801ef70044e080542818b800700897327000078808a03fccc007ac4a810013608049d30007bc836859c18c001c08180490000b4800815c83c003c08035a102f72c80820498300302b01064005e080011501b51080f8083f7b7000320802a22f6cc00100800119011fdc805608000650254c080300b93e0008228aebc00920801bd9000e08802e0680340012,
  0x9607cc0012082d2ed0002a880940812f13001290833e02d55c0004080345700789c8062023f78001294f72c000608004b1003d28804e080207d024a9c800a0802ba9044bf880241d2980003e9a651400160803e77054738801a0828ec007e0a39e8024a08003710059c4845841bb140046028db8003c1c3da0000c444c1800080390c8000c046520001c049518009c036f90001a08001df0407748004035ff4002cbd0ba40010080074500890480861f4cf0001e080895100da6c80c606d5380052080020b00858c80660802e9d01f0f8804e0808c9900bcc4806e0f9a40002a080064101ea34802457d0dc0016702d980020283568008a089d2a700001c80600295b40090148a14012408000710800137069a2d00d8085792f0000b4800e0278500120080007f069d9082bc8b6248003c0af8000140,
  0x2224000480800e1703875080160801a2d1dc22c8008a586d4001c080267b008b74811667a0900016080015da2fef4809608343b70002588032089420b00006481020800199022c7080a60800eb7013764800608040f70004388030099e880054080933d0024f0808008dc7001b00802947000890833c08009f5023348823a08000a71736bc8046080061f036948802a080763300027c8006080026900d788800e0c0ace7000004800c19ae34002e08022e10070f8804e0526ec001a07062800040800c890e6430801808006bb040e60805a08042f100261c803c0c8634005a08028f700eac0806608004c169f984806e086a08002808026ad00c5e88032080062300618480180800b473bfa1c80165b051805de080240501850c8010080002f6b89bc80ce08038dd007370803a0802ec30583448014080b215000224806a081933f00222080ba01fc14004e035a9000440e3788000a080195100111c80269091280036,
  0x80359b0008dc8044080010d08001e70328fd000c090196b00002c800603ea380010055038000607c0ec003c03e094011a0800017080009519404100500806ff70009208016080202703ad1c807e08001f70b2098823001ad3800cc025d80001204662400100806c2b0016ec8024080015b2118848006463f98004e0554ac00b60c03a0000408035990016c880627cd0fc000c05207c002808069c1000444800608041cb0349e0802a080152b211f8c802414994c00e6151f7801e40802f4500093083bc26843801920800ac101ecbc806408019cf003804804e029df000240812407000d38801405d40000640994fe9000018800e0808f1d00070c806a0a567800301000017197cb8801e0801d4108c4b48050b0c314013e14af50000408002cf4db5188042090e46700003c803227272000186d7cb000180864a7500004081a8028a100168080d4590008a08170,
  0x802b3f000adc80946541740014080585b000e1480180801efd00614c8030086a1830000dc801e08010030f1b808018081abff000e9080640800d8d0cb38881be054e840472080009588ca28801a01d00c002808012cd04f80c80b008009d92ab944801c861aec00540805e57003a8c801a08282230002f0800c1141a800640836ee10000f080b6080083300425c800a957a5000080800d690148c08058087aa1d000030809608027350071948024355104001408009c7af12c481f2080082900deb0804c03dbd800b006a0d800046f8bb00054080570100af98801a3859c40004086900d0001d480380800c071658548036793870008e101afc019475d9dc01ce08004c708004ff005d7101ec02c61800880800a81029e38805c03a75000760b3d3c0036024228003c08178f10004808002080e819003dac8022080019904dec8802450373000ce080317309e9bc817a080443b019ea0814e,
  0x381244004c080181d00119480180801349009a2c807201b978011a08002dd0b4a14800e3026f80012083648d00007c803a0339f0000c080c8ed0042a880069c4cec002a0305e800082244b8003c080260f02ced0802e08007c96be05c80602207f4003c2fa06c002ab06da8006003e4a801fa0914d7b00004c807c08184c00840e022c0500080165500bcd480160e41c800c0080015b017478804a083ad6500004c809c8b2db40058080093509e1e4800c08012af003c0c802cd29fdc000a08032750023b8802002b9a8001e08008150032148036095dda5000020806a0801af3015fcc800e02a1d000046a0c68005434d94000440f5fc8007808001bb158218801c080027702f1308018080050b05d1208002081b15b0003748024262ba400ca70c200009608006d90827dc8006100758025405b2a0002808013ed006990801a,
  0x802bf307624c802e0a42c8009e0802597018764802e01c620003c02e908000c2618d0001208004a9041724802008006b90c146c80642d92f400200427dc001c01cd7c03f2080c1490013d88094082f22100006081b83d1bf0011a08dd4c00220800b2305f748802408011270a81b0804e0801433002a5480fc080009d080035f027115002642db10003401e5280020128698002aa3caec001caae89c006c04a13c001215d6e0001408035410845d8800404a370003817bcc00016080465d01da24800c0811593002f64804e04b1e000200f0a60012c22172802b208009ad21a11483a826986c00160800f67003a9880120816493000cb4805c0223e40004080017f010044801e0800bc302b4e880120801505008754804408052ff0002e4802205d5b800120237fc0080080055d04991c8082b3259000320802a250203b48054,
  0xa983440066080d3970001a080300800f6b006880804c080154925ea08800c080009508002a10eb4110050ae5470001c0801d530013c8800c080107b53a660802008004d53ab5e08030080085d001f4080224631ac00860800883003ef0800609304bd00002c805401be9c004808003e51361cc80760801b3b003b40810402c72800342d8250000e080243d000ebc80d88c72240118100005332913c82f60800151110f38c136080067900a2cc8092080421f004468804050c80800d22190cc000c0d677c001e0800059a639208020091f825000020801c0800e27029fb8807208016e517525480080f8ef4005a0800025082f4080841dde9800789194d80024080668900be00807c0813129000288802408002cf031ec081ec086ad950000a8825a0800199014644809a08001c100930080920dc7fc007e01cde0004e01b05c0052080007f45402081401e96a001620802eb7002824810208873cd0000888042,
  0x8035e7078990800e1002bc00060800cc72ef4488022156234006e0806bbf0008f880420e1ae4004e080eee10045e8812c08225c5000650821a080016f010af48654083b1e30005dc800c12daac000608048b90033f08020b0fbd0000a01feb400320264f80012972fc4000602ce1800b204bc84000867429c00400f042c003804f4fc001c835c44000e01c490004e08010730080fc801e282a58001c0224a000500801e25000800802408017270053d8807634644c0048080143b0018fc80720800ce301ea38806808020e301e748800c08417250003d0800603d6e40012294bc00036080e9ef0031648132479cf0000408001611872a8809c0802c0f019950829405abe803de080051700b37c802a08002b308002bd018d090098080249b0036c8801c0800bfb0031b0803c080006d08001c11bb3b900966b6b740008080c31300074c800c0800bb900fb2c800c,
  0x2db58000c0805c330086d0804401e6080028028e4803fc03c540025808031a900057080080800119d9c600804607308c003e080c8d5000808802e259f74005a0db618001408004c1006dc0801e6e933c0084080334700e9fc8040080032b5645c4802c24ceb4009c040f6c00c42f8b54002c086286f00002c800a06abd800b408011f534719080424b6dec00720250c80038080e6750010b880cc0832cf90007a080300800aab00f7c0800c03966800d208004cd2b806480d808005fb011f6c8288053be40130047e5c046a0801f4b018f50801c0802327002b98800c06ec4000020800b51785a04803a168a6800301117c8002a067bcc0008080016101976c800c02f7f4008e08027af00a95080060801a17025c748030081942f001974802a0801079004fb0804e0802b2701d94c80ba080004f04140080321020440018080962f0007fc802e,
  0x1e5484006c0f605400480800e2715c144800608003fb01eb10801a08185ef001c24800a962fb8001ac9d63c002808037a900279c801408007eb03e2248016a3c830003808fe915000020802a08e4ca70000148064580d7c002a08004ff08cfd080920bfc59f00000481e6080139d00284081720b2644011408148af00030c80361bdf6800381041b8039a09a7dc0044081ca15000c44802a08004454bee2880300800e4b006dd8816c0801a2101a370801e0806a750065dc801e09abd800420807b9b00111c802002986400520800dff1e3ff080065735dc0020097661700001c802e033558001401c2200070080033d02a300803251f34c001e0e92a0000c0801d4b006a48809608016eb278354805818018c003e3fb9b002fe026184000c080018508002230c47ad001e14b0e00008080141b01d8f0802208000b501956c80122d71e800a80802ff900e5988018,
  0x80e90300144880461ad24c003210c478000a0803a31034a4c803c149ae4005a080058f062538841408493d9000300820608f800f000014805e08c508004208025d9004ac480140377e4001608008ef012720805608016090bd5848006035d280054080016f08003f500c20100189672700058080002f1462208002080599f0034cc802a08023511336b88028080326f0021d8801808062dd001848804a08058df0079fc801608004cd4a6cb88008035c1800161a237400260c2f000010b9652000723b10fc003c03156c00b607a248002808002ef04ea68801a082029300008c803c2a42ac00280817fcb001284809e08000c50255708204080078d002a8883ba080083f1464a480400801df9000e1c802a08000c518cb40800608030d10008ac807808055e70004ec80660800119163548805cabcf4000d2080019100ef3c8120131d44005808001150800653013e0d001e080b70d002490801208001d308004c70086950054,
  0x8d186400de083350f0002b0804608158ad000234801e21d908000c90b97000260805c2900d424827c080340f004c648282a052080066080094fddbc9481200800e7139bd7c80580832f1100027c802a080028102bf98808008003730cc6088016049854000c15a884002a04044000320acc64000618385000048930b800d208002a1cb22fc802401c14c000e0551c0004629b35c003c0803277000ccc803c28bf0c003227c62000640807e6b0076c88018080071f0078a8803c97137001080211e0027e463fac01ea0800551003390805c080108000c08030a302a64080b80c0090005008002f93d2e90805a0de01400f60355300238535860000c2e8f18007e08004fd0ce0f4801208005ab48c40880200801231002698802223ae34001ec0ea78001a080060701b6ac80120803d0300605080360802ae30034dc8006,
  0xeba34002a0857a9d000048804e23e044005c0c5edc002208003d7003d20808603b6a4005a08005fb7848a080ee080005912323480020a634001b4083a6610000a8806015bd4800d808062ad0080e8806208000b567fdbc801005736c001a6d9ed00054080246b001b688042081732d000c94803a0861fb10001b08060029c1000180b0940006866ce30008808030e50044a080ae06db9c015208024c5008a2080d008000ad09414082d20871db5000064808a8030c80018545ca8000c030dc000180802cb301b19080700800853014190800c080167500c25880660800af10025a4802c0802287006a0c82fe0800047080010d04363902760803145005ae480143da6d40012080006d080016703ddc1001c044ef8002012489800580801279175f98802c0801b47008ec0805a0e345c00460800ac100f9008108080fc6500051081c208031f700069c8002080001f250be8803a0861e6500015c80d4,
  0x8006fd0020c0805a080b82b0015d4802e0804043006a50816208000c108001f30174fd007a839588003c08006ad03da00816e08089ff00161c80a80c3cec01564d50a80028080023326df188008080d0a300033880281105980042a155fc00a80940ce700000c801408000bf08002dd0194a50024949f24008208c010021e6b281c02ec09a23c002a079ab80002080036d09b78c800a087b6c100003080a2081d327000f2480c8080021d09c5bc80b802b4640020080006dc02e0c8004522a2c002c0807d45001534806a0800dc71158a88036080195100273c80180800cf7230d3c80660800e27045db081440801f75000a68805c0802bbd000af081ae080276b00783c8026059528000c082e5d900005080340498a8002a08010031edf8c80360800377004ba880140800ed50846408060080056500e680806a2f277c00620801237001fd88226020c04023c08032f3000bcc802a081c4330000d080580800923031ce0802a,
  0x80007110000b5029dc1003c78bbc80008080262900089880160811d25001b5480980be52c03c608ea3000b20802479008f1c8086080321d00b6e083d6080024b10f5fc8060080092b0a80fc8044089cba7000074802e08000c7080010d12201100120809aff00018c800808002b308002d702141d005a14b3d8016c4867b0000e0c55cc000a0e8860001808005990d4e50809c08000df015c78804a0813e370001ac80240e8ff4000408007db00569480080252ec00a802429c000412552c00ec080db55002a4c808e0800071080012505101900f01f768800de080f94f005b8c80020800dd30016e880dc0800d79013fe080680803325001870850e08481f900006c80d402db24005a07fef800222a8a0c00425a81300008080872f00310080601e3440006075b780000608000c10420f4803c080018521947c803070f414002a9201f80004030240004e082225500009c802008019b502944c8012,
  0x8005fb006d8c80020bd010005a232f1c00ee0812713000600808c080d873000fe882680808353007098815c0801025002d60820a080090707fca482600b5c6c002a0a981bf000008803608000711f0a74803c01b104005e08008ad00481880240393900050080006d0672b0800608071fb0011cc802408000b508000c517776d001809b41c005aacea48005e95565c0024083d6a9000084800608030bf001518800c7dfdf00014055c180058080260b008fe880ea3ea2f4011c08013f30757b48520053dcc025a2d63b8005857f19800207f472800161548b4000e080130717b840804c09c04800ae7cbffc002014a76c0078038fa40012080363b015a788040080a62500af0880240814d550002108018d82a0000240472f800180806553009d3880080800a1f6b9c488064080002906e9108002300db400426ba03800660815b29000154808e,
  0x801567001fd8802a08325df0002fc8058080205100b7b4808a0800f6b3f85e08068080621d01cf3080040803d750232388066080049300ea9c802c08000c75d0364803a087dcef000030800c070f980012080027709687c8012080015d01f770802a09337f500000c80260801a2d00f23080a00810f03000c30801e0ab57c000208e2c1f0000108064083fa2b00040880300812725000ac8801210053c00fe02bb98001606a10400140615c40040094cda700000c80d40800a751109cc801c08010a306bbbc800e02466800069d267400540802c09000e2c800a0e90d003ae080046375642c800e0726e8014e0a6c8c0140080010700ed7480b208000890c6408800e430cb40040680db40006080268f00f270824e083afeb00007c80301f655c000a08002d7c78d2080440840d6b0002f8800c0fbfc000063011a4005e08005bf002dd88048b7cf18002c43cdb0007c0800067062b988042,
  0x8002ef07c35880520410340008080647500049c801c14070c001833876c001a0806f65000268803c08036e9001a808034080026b442cf8800c080119b044d00800601f86c00180800a9300530480300800e5d06fd74803208000130800295238c010036080049d0800595003a05010c08009a301ff8c83c209db25f00000882860f4e8401f8080089b032b8c8014027f8c00c6080b1790004788006080dbb9000b3c806408021c7032a2480060f4a58001202007c003e0805071004fb8807e080010708003f100e9d5004604bb4000200802be700740080420428b400040801039004224801a0289c000103c7860000e07c604002a0ced100070080016101299080420802b9900299480cc0805c77013b6c80324bc290005a080018d62a6448066c1669000d808010215e2fe0826402565803d6094456b0000248014080006b03fd84803c68c2dc001e0801c33006d9080240800bb700cff8801ec27f04002a,
  0x6249c001e080004f0d86f080d4080085d007e3880101d1708005408078dd00036080cc0800f17015e8880780800e8f03ccd8820008cbb8007204a654002802bf8c002c08015d7018004807284b21800780839971000278816e081abe500016484260801a17019a50817461a4380046080103f2f3f7c801a080110b01610880040806557004b608006080227f0246848014051224004c080184d0bfb1480142f3a4c004001cc2c0018080079f0098348006080357b00e4f0806633e1cc001803fd5c000e0a06a1f00000880160801445069c6c803e080023b06e53080460265bc002ad1685000300803c53031d708080024b300016080678100510c801208182470001e082000800281199b2083d63eb2e40056080d495003fe88040080018d07e048831e080024b0392948024081319500252c815e59ff780024700b80003a01cfa400020d4d88002e1511340032,
  0x5661c0008056b4c005a080083f001fa880480e6fc800840806f83002a408046d3ef8401f442015400240912fff00002c805e080994900823880660d0014008071ea5c03f40aa64c000e0c2798005e4d7d8c010ad7a5d800700800347024798808008000e5365f48804608042070026648020080076d122c6c80d0083a9ed000114802005a154001608020ef008f10802a58e714001209a96f30000188062168f6400360803b2303296880040806c67000840803e0800125080018d011955001208269b10003e080180801b2300a510805a433da402c408004a3025c24807c07a9ac003c04560c005408001150800761017f95007a08000df080015b1edfe902d407b90001401061800040080220f051c0080020802c7700071c80ee08001f7025e60802ca0a278000a08f72c700002480300813af300012c8008080bdbb000814802a0800a310e33f080160804d830026c480260800dbd0018888016,
  0x80009503146480060862eff00025880120800ab50b3ff480020241d000127734ec000408006cd016bcc8026093f0cf000028813008969f70000d881d6a809a4005a0ff47800120800c9d0284b4805808008db02dec48026080034775d44880160800a39010b6c80200db554000a0c2f2800801b2948003a080267b00ec1c801e0800d2b015198812608013c30cc05480320884257000038804608008f90030e4803c080132d10553480320815b330001f0804eb40f14014e08001bb16e28880263f2e0c07440800f170039148024454e4c00060800bf5007b50800403f078002408bbc0006c080049302b21880324752f4000603bab8000a08043b500042c800224112000281923f000183c25e00014024958007608056170037a4803c08000e506d92c801a10ace0000c01c688001208008c302a71c803408161a500146480120807d1b0001f8801e06927c00c0,
  0x7d334001e0803db5010e788002bdfd6400102a387c00240800fd9013aac809e08022a3029f0080340802ee700718880960d491c00cc0807e9b000c84828e08040df001ed88020075c58000608000c7021a8480220800c9d01b58880085eed48001e080fe05000db48094080adf90083f480120800b23007b9080a41ec4d800160c58d40648080157d04f11c802008131e30026bc801e08084470028d080244881b8001c059130003208008710428bc800c0da584004e102ad8001022234800260800209080050900f275002a971218005a9659bc007213e0e0005e08008ef00fcfc8042085458100006080182f66d001f413c138002e080d91b0001ec803c0719c400020807e2f018470801c08057230111d8800e080269f000bd4801044202c005a0d786800c8068a9800400800649be6c0884a430d950005c0335f800e47aadf000d6,
  0x80009708002230966a50508080014b4f5084806e25c5d0004076ec30000c0805f3b00373880180801a4d22c278802435b6e000080800371006430800c0baea800be14e674009208d43fb00002880d6096b7ab00000c800e08011fb006f70801e085d16900010c8034080358100189c805030a7b4006608011c51eb500801e178834001608699af0000d8809264eca40040c888e400060800083092568802006d0e80060024898005205f60401e002010c0012075ae0000e081af650001fc801c115cec0026da86c0003608022250028e4805a0728e0002e9989c40108bc8f5c028a01b6e000a0023a6001a008001b101f9608178080013d08709080382000005af57c080489f6c50003c0803457001c28804e407f2c001e09b3200018080c8110001f08012359d44001602fbe000444bebe800240800869179ff08016,
  0x801cb5002170801c080003504fff8800c09114000f2080010f08004c100f3ed009608033d300d67080944e7938013808016af066fd88038084e0f5000188800a0800b3f02fa24803808009250c67fc80309d0c1c00420800139080052f014841004808001f7020f30803a01dab40072080045d0053b88026bf9e24002a85f928003c08000a708000fb019ac100161dcdcc0072080015bbf5a7080d40816c99002b4885320802fd1000a1480022c7160001c080fccd000258809808034370044c8800a08397c0006080037106df0880b0031138001ead929400220800a3900916880200934d0d00002880540803ff1015ad08072aaf2ac008e080317300069081d0080e3c90067d0803608023dd110d7c807c01bb940104081a8ff001204802e0807295002a4880206ab8c80052080183b0032f48014558664001e1113a0006a0800f0d562e24800e080039705fc90800a080191b00225c8006964050002c299918004e,
  0x71df7400ea0828dff000380803c05c798000a082e0c10000548006be4a780008080555b002b18801040c788010408010a500193080340bb00802dc3ecaf0027805ac20001003e580006e0801c8b013ccc802a080df5b000130800605354c001824e6d400880801169000f0c80180801ce100867c802a08001af11fe8080d2080016f30531c80745024cc01a8448b24012c1dab04006c081098b0004a4800293593000060800ab501fb4480c60965480082d6749c002c167234001e086db0700004080280800851002130804e192fe4001406ca340166a492e00014084065100054880520624e4004a037400004c0ecce800660802203000894824008000df0800305044e5d00ce0804aef000380804613788c0050080685d000274804c0802033000a8c8050069d8400de8c75e0004619c67401fa0800101da3e608228,
  0x802beb04e8d080020229e4000a5b51980036080079f0097d4809c06b7b40062a4107000105c52f0003808007c3032a80830c0801ab10116f8815c24d910001e03753400640892d4f000054801e08028df02ac90805008001e7080033b00bab1002473de88000408045d901c080803c0564180012986d54006c04bdbc0042080b58d00952880081fed58001601eb64001e036630026a10733402a857dfcc001e08015bb001250801c08000c508005b3026fe900800803dc900e1f88054512090002e13a43c002c0a28840042ddc948000a0800e21093f8480241a0334003008077f3000dec809c08903f7000054801408000bf0399c4831808026dd00060480ca352458003e0800443048e84803c0abae400101d8c74003e0b3229d0000088058100000d27cc48803c0801a8900a500801409deb8004e08014450021bc800a0832d010000a882ea,
  0x72e64c000c1871c4006657a5d8008a0a418402be0806449000498801e02651400360806f3d000540800e140f0c00c60e84180280084d75f00007881b80b7b38000a08225850001a4801201adf0001ab1adcc007e080003b26d7c080a8080534b000bb08028080055124ada08054085cb330000a8801a378f1c007c080076102b5cc80060327c0000c08000ad08000c101a0b9001408004c7002f808084080352d001d68803c080a099000200810e080d643000acc8262080a3730002a08006082e2190001148032abf070004c09e6be30000188096080035b77a24c8042080008b0742988002080010f1ff364804608012b531f068806e080004717f9d48132080027703396882ee0c3c14022808000b501fbbc801608002ef1308c0800808003d1d63fd0801e04e19c00644f167c001e08ecb000cc08006070078a8803008078fb0003d8802622c34c000a0c2bc80048080195b01d598803c,
  0x8240fd000f5c807e08088a500028080640802e01015b58804e0a41cc003e02cce0041e08001c1059d24801a100006b0903d0806608072a300371c803a0801517001d108018080003d60174080860807163000b6c804207ded0028e08028d902be74803408024850007448078080023901566c80780802add0659dc802a0806fe9002178810a08003fb006a6c804c1c944c0078d437fc000e08075770182c0803643cb5c001e0e93a8004c0814e87000180800c08050c9002b9880360805a85002934801a0801607001b58824c080092f006eb0804c08009f510b318804e0800bb700858c82d808acdc01ec084a3b100004c8048b9ce0c001c08016c3003c5480d40803037001e7c8036082facd000838805e0800fa30041f4806e08001cd05a400814a0801b55050eb4803408098c90004d4801e0d0488001808001376ffd98801420d8b0002202dc9c000c0801a9300122480260fb6d8000a01be1c0060080f3d10012b4800c,
  0x64010003008c1207000050801e5da37c003a0800f0b026220800e080011b01a984802a030a90001c59f2080038080bef90021388088188da8008a08024af00843c80300806fd7000fb4805408026350016ec8150057c9c00261326b00052025a1c002c080701900bfd480183cb3140004080a42700573c804208465cb00004880a2101904003008af9c0002080052f33b030803008046e5000430802ed0c2fc0042b8f0b000cc559638023a081b5f900009c827c080201b001464800808079b7004e1480040801a2101689c80d80802b3300062480b00805dc10009f4809a08000a37cb9308168510c6001a067aaa0001c05c5c8003201bd7c00a60805c87001b188014542bf0000c326ba80028080015b0ae858803c08203810002d080140863325000208805a112c7c000a08001bbb73900801ec688ec00020800e7d0028c080480b79b0005a,
  0x979d4d00000c8080080016715631480301fa32c00220800dd3056100801e0827e270001ec80c6051e2800300800151021648804a1a975c00d008002b303d374808408033c1000e6481f2116b380186082bcf100012c802c3920a4001e39c8480018080238f004298804014db2800440d42600018083af6d0004d0806c0807051001598800abee4ec004e22ed68008c0d6c9000fc041cd8023a080033b00482c81960803d43006438807408010bb11f4d08018080bf6b000220805e09b98b700000c800808016f9017d2c80220800025080018d64be1100e60238c4004608000fb5611c8802c8ae7200090874a8000885808f000140801a8907616880040800151013d40801225b3cc00620800d4f001378812c0800089080010d51200101120801aff002cf480bc6d7234006617c9f8009c035260001608028210126248036d2e5680006080043f005fdc804808012c102250c86fe,
  0xb41c800620807271000454800a080bb43006a808078080011b05265080061462a4000237e380001e08054fd0165448052161be001320798fc00180805a0d000abc806201db78000c09023a700001080be08062530093cc8192080083300387080c65eb48c000204b200004247db3c003a080341900e208800202c36c0040238dac0164081423d0000dc82a60d201001ae080174103c0fc803e0805b7900039880540800dc900a03080600801f6708417080180c1900004e080024101594c80280800089080010704d49d0006080011b018e8880721b9f3c0014060214003c03026c00a608026b3049f38800c08020ff0014a08044397528001e08007ed001f4c802a1683e800f40801e4f0382e080da177d3c01aa0800a6f01067880c408004a30c8850821626eca403080804c8d00fe5480060826029000208802a25a14c000a9b0760000c0802a8900f1c88012,
  0x808351000bfc802e0e277000720800c4004e0800209184350803c08001df10048880fc080453100aec0853675d22c002e07e1380030080007f5074c8801208000ef1e954c804406f8bc0006080146b0b6a208010028140000c080060703eda88062080008b6629848004080001d0c018c802c0806ac900031480280bf46c0018080ac9d003dd481140802795003d14806603ce1000660bbb5400140807a5f002a7480be080055703b3a0805a1cae8c00380801b6505bd8c802408449ed00047c8012a1de50002a0804a8f005d94817a9d265802b00802969039288808609601fb00001c800a0800cf100de1880ce0e2d240034b88084006608039a70184c8837a08092f300052481309ac68c00203e6494006c02eb340090077c240028080028d00c36c80321a54a800123ebe1c001e080067900291880040920383000030801a0800dfd02e1bc801e082db390000a08004,
  0x96cafc000c0804549008b9c80dc08010f302e824800c62a6b4000c0802141006b7c800e0c74f8002ad57244006406fe6400300800b932507f480fc877b0c0192160b3000920800d69014efc804c08070a5000bc4810208000e9080017b082e3100b00801279001990829e0800bf50021e482ee091f37100001880560806e1700562480040802fdd027cfc800208009059e5fc0800a08001cf0111fc80020800c6d0025b880c601a054000a0802f1101939880180814a6d00010880aa13a6fc00243e9d4c0028080269b00102c80260806283003560803c0800cb50034188006080384b004ba4804c03008401ac02323c02e8080175d008fa4804e09c7c0009a080697101ccd4801a08013930011f8802a080fc65003acc802a0804ce7008c9080b210000253b65a480440687a4007808006c518a4fc8162080599f0010f0805a08000b508001f30519bd001008005c904f3bc8036047d3000380281e00046080016f01020c80a4,
  0x8037f101e910801211cbcc005e0801567022e30800247141c0094080125f0085ec8074080d9f7000944807e082cbcf00010080120800071064fcc801e0800b1b001c608028020bb0001208029210007bc8126804de0006c072648001e0d70ac007a080010101bc58802e0801d751769ac803601a0100588abea000198088e217000030803808ab90d0000208010080ec0b0003c0808c17db08004e08035ef00bf8480360904a1100002080125364d40090588394004c0801a7d000d5c802a0809257000210800608085f90046ec8018087e2b90000fc80260801b55003fe8805e59ae6400264937e0002a208c54004608001e704158083069ac47c00b0080015b018154818c7d17fc0336080f70f006190806401ed68003806e7c8001e18f4e4016e0801933017a40800439a218002408006410741f0802408006fd620c28801206cd1400020801093089f80804e,
  0x801c55021a048004032d9c01f40800eb700119c8196087d2090000a882f001e9880004080224f001500801e08301db0001ec800e08077f300e9c8801e08039dd00ae7c800a637f08002a080010101ea8c807208028970eeda080080353b000d208006ad00971c80162be0c000c608050ed0018cc801444f90c00060807895001e80800c080010d0363f8800a080028708004cd01917d0032029630000a08152950003fc80500268cc00041b5ab400080800de51352fc8066080045d388e68800a0800269080028d06177d009e08aa62900003880fa08006791c512c8030080a31f000d5c815e0801459008db880160800c6100255c801ad14b98004c0800fbb0e0400802c0691a800fa083f5ff0000cc80fe0386d80030080041b05c87885dc080134f0b69e080160218c4003c02b80c001e0bed4000140b5648001c032820002c08008db0f6aa8803c08006fd02d130808808000b5080043f05b681006c080061100c5b8805c,
  0x12a4f802500237d801e6080ce2100582c803208010b100297880344bcc600026085cce300004480482a4a2c006408042c504fe8480442d78c402b6080015b0263e8810407fac0004c25f03800562e0b0400100800d217df1cc802c06fd3c00420800fb5001180808208c76c0068342bfc0148316074010a10000b5656078801608003050600cc800203287800120801a890430e48046097068029ca490f0001e1fa584002a181d20004603b2a40018080783d000cfc80a82de16c02a8080c47300098c80880801669003f5481ec087906100003c80261fded0007285b1f4005208033a105a738801a2417ec000408019a902d42c8096685c20001e0296dc006e0802d1d040c88803c0801c2d000cb080600867c61000050801e08005bf02f56c802a080002f080010f0953010010c2aea000020800abd05d7dc803a3548b80032,
  0x57b34003e0b0b28001c08006850031b0808427e748002009050a300003880220801f85001fbc808408000e5025224802c0802a7300c0d4801e19e898001c080103901197080240803b5f00eef8803837509800100809f3b0005288062401b840006080580d0006988136077184004e0800017892aa0801275579c003e55718002bc080269f07eac881c20801c8d094d6480848fa9b4009c4a44bc01ce0801237199f98827c084b985000030802036ecf0000c0855c45000038802a04ac74003a3ba69000320815d9d00014c806c5255e400360805363016868804c080006508001bb0a16d1002608001b103ec5480060800493119c08800408022210644d08032be1efc001e0801d7500c830806408000430800139241759007a06e6cc00660800ae70d9ce8801c08002831b74708050080d211002b70801208249c10000c4802a01a2e8001e07a6fc000a23188800204943a800a8,
  0x80f6970001cc801608010210c3420803e080098908ac2c800a080050900ba3080080801b31037cc08082b122bc002011fa2c0030080564b022a5c80608cd344006008036e302b10c804608009d919d130801206e2ec004408001eb00968cc0280ba7d400fc01afac00aa0802e5b001e0880240802b4b014a808006095d7c02380800241013b2483ea081d4050005d0808a0811771001044805a034d88007408000c1045c80800a01ac6401c2080910300e7d88002269bac00840800617003db48024081a17300108480520d7910003c0af488003c08000fb081600804a212674001853b234009608068c50008b08042082ee3500088c8012080295d00aaa880e40af960001808002d79aa3b0806c050bd8003a665a6c003e080107904b718803c08005b304195082dc08000ad1de8e8818008051a7009ea880780800e4b0422f8801e080005358a89c801084b7cc0018274374000c,
  0x3a6c800680800bcf28dd58803a0800b6f013164800c081afdd000f2480840800e57255f9c8182080b56900091080460800acf001cd4817c020e7c0004189e0400120800fb300cd808024081e955000c78801ad05344001e0801b9d123a28809008021c1005998801808294bf000268808408003cb065cb080760800a1f001674802401fefc005a094941d00001881a608184e7001acc82740802363004044816401e2cc005a0aba5c30000088010080010103973880320808c270121c480460801eef001e7880208e87e8009c5919d0002408002cf2e07c880580800d550014b8827208161030000a4804c080135d00f93c80080805e13000f7480340800fe9028944803808046a9000a3c800a5803e000540807bef008b98801e080067f01694480420431e8006c086dda7000060800c22396802f005bb98021444dd80002c15561800408f2368006c1e087000860225d400424cf7c0005a,
  0xc16d50006a08018c1000ccc8020c94d84000c06cf64010c08022090c3924803208038e10005c880de080078b124edc81740801e2b00a4a482940a9424008208091330010988012080181d14916c80060801c811697b8800608153d10001ec80240802849011ea4806208043cf000f1081b0080e2bb0023f0843808006ad1726408004ae103800062dd58400720801c330027a880aa080360700545c8024080003b08000b504c52d00180800fb50047748088100013904df1c800c0824ab500006c808a0800593678540801e080a98500b7fc800c08001cf6d5084806c182c34002c1ae0e400060800d870018b08040030a50005408064150005e880900c2418001a080a6f1001b2c8018080189d029f0c81fc08154c00721d2b4800600878c6b0000788044431e60004c08000a708006490174d900ae10211400060eaae0007e191ff4003602f988001208005fb00a74c8024080351700f864832008287c90005ec82da,
  0x2f4eb4006634b640001c08004fd074b08800208377c000c0f92d400120800653031ca880600b30480024081359b0005c0800606c55c003c06403c0022082a7fd000c188036453f5400200800b5104de54800c0c49c5900000481025b0630005eb1917400e641a9c800d0b865a8011490f5a0052208009050055748002080dfb50002688286b978dc002a295f08004e080d5370008ac800802314c00163d31a0000202291c005a0da3a8004208c16a3000034801e0eaa48001e0a62dc000408014a1377964805a080609d000d5080260800be103c15480483280e400ba08097d90007608072080d9570015d4800a08056d50004f8803208b011d000034803c080074502cb6c801e080010f0131308058041fa0001885839000c20f0b6c000c08027ef03181c803c721e7400483482a4000a0801a69020da88014,
  0x8092e700a95080120367bc00500c9a3c000a080033d00c5b88006036354001a0a9f48012c082541700088080ee0432fc0566080570700393880903103d8019208013d900d69c80581f7a240036191e680014086d1bd000130804c080082909f4f880421b003c0038080017f08001af013e5d00220814ebb000180801a8e1f5c00d0080006b02a39c806008001d303f33c802c080f58d004b5c803408000710f20948026082d9890009e08070052800012008055b1029ac08054106608000203d0c400282df39c00740804b59014e9c801e08006fb04c72080400a926000540815a9900199880ea024ad401c2083907f00012081aa0802bf3067a9480720231a802c4080001f08000470e196100e402b428001408047a50175f0806602df8c00c65f80a800720378dc005208028f705331080621785c400600800133080026b0d7d15000625dc00000a0801835081c2480b0,
  0x2ff58006e081bb401ae080015d187b30801e080044900d7dc804a030d00003c0816dbd000bc8803a1071fc019a080006705cba086b808000e501bcf0802a0802f2703b88c801208073f3003978800c0800f4f02a660803807a3f000180211c0000608f8777000014801e1ef398000a080041b2af15c8018081c7c90000cc8068080b303003cac805e0f19f80030265bd80030081144900409880920800b6f00980c800a0410d00026080023b080025f040ded004c080529d00291c803c08000c10a8564803602c5080002d26154016c08011c3001aac802018df940004080085d11ed7c812805dc64002a0800443c4b2e080a808001f70ae5b0801208006530d63cc805e08000b308002a1081a5100ceabbb54042a080d991000a80814604beec001e15cae80028455268001e08020290392c4800e0805ddd0254b080247e1378001c08000353e69108090085439b0000308008099b6000b8,
  0x802635025a0080120801d350b821c8006080067f0036d08010506df0008a0ab8040002316658001c080f42b003360803c0823f8d000678803c080366d002f10803e0c3c5490000048012d23cb0003a4801d400180800481003774801a0805d13005758801e08019cf006644803617ddf000240800455021778806cbaf9d00016080227501665c804842b85c010202c79000020805035002fa4802408009f71068c4805e080210d00748881340802a4f006e00804808008712b1270821c08082cf0006f8806c926c60006601d05c00a008002ef04bc0c80620806109005ff08004086da8900019883f0090b24100001882642330a00014488d58000608017b900376480300800fd300eb1c801608005ad126f60805a2ba3f400360803659003f00808a080010d08002870216fd0006080004708004cf0341a1000c421d28009808203d1001768803008006cd063cb880460b3394002608030230261a080480360b00064,
  0x1d46c005008000a30652dc80180800c110254bc80540e4f1c00120802a1d00302080285dce100036080bbf90004bc80aac268d0009408013bb005b988006769ca4001a08003f1004b688018bef68800ac08000111c03e08018080b501000db080060503ac0012c0a980004249f17c009ccb8be40230082fd9d000a64805e080f1a5002868820c0806d27000290809614a38c0010231b04001a0435d0005201c2e4003e9878f0001c8099880132070efc00061130b8000608001c9d3692c803c48939c00200825c910009dc814a02c990003026dc700028afe2400018080215f021b70803608004c742bab48068065fbc001e7ae44800e8037d280056093f1c00f008001c1074d4c80fa03f9a8012608009fd0057fc83f04c023c0200538f9400e2081607f000258800c020ac00020,
  0xc3b0002620802fd1000fe480e61b3770012c208fd8016c08050470009c080480855fed000030804e08007450046bc801a0912ecd000020817808005cf008a908086085c6bf00002c802e080d2e30013088006080269f0047f48014081c6bb00015480b4046064000a080309501a928803e08176ad00013c807e080127d0bab20802230fd8c005a071208000806b69800640800a9306ba30800e080163d0275a480420ab8b000542e7758014e080038f08345484be080abc5000490800a0801ec5007c8c804e08001f705f280815c9e60b8016408018fd07450080180800a8102ca70805a880454002e08002e7009e40809c080198101d808804808072cd00bda880202f5e98000a70ae74000eb24758007e080116f23d7cc8004080030100f1ec803208137530005e080049b8a58005003ee2800820802e79000b4c80800805a0d00169484920800089080017b0a631102be06940c0046080077901b8588066,
  0x803121000e94806008068590014dc802c86eb1c001008000674c8b648032080039701b9e080340834c990001c8801e095a84003008016db067ee4800e08042970343c0803a0808fe1007fd4801a08089ff007ac8805208088610023dc81b0080833f0002f4800605e1b800680800bcb0253188006080dab30001ac80065e3660003c03b4b8001e03e834004208a36d9000028801e0800a670538048070183204006e08028130522d080160800cf10026048068084e68b000044802e08038dd003be880380800335226ac8834cbddf50011401ebb800c60808f450001ec80320802b6d0061e8806008bb08006c0b9420002e1a7e7c002a0871de90000f0806220dc040010080069d003c24808c0800d0104b6c480ba08134290001408048026f90028c0800b8d018e88804408031ff00af90801c591618002008008ef244cb8805808003714e9a0880b40800805016800801269426c003208f3763000038803c,
  0xda8fa00204267ed800161d844c006c2c22fc004a358ac000becdd2ec000e08004e1012bf88118080035512c10880ae0c2b44012e081c0ab001c40802e08001f7013d9480480801139004e3c80da6e6ea000a002e4a0000c0a2678008c080141b001d30802ac7733c002808001190a0d7c801e01c710006c080327700bb988078080ddf5000cd8806e049b1c011e0806aa301eab080e64d119401545ea7fc000690c1b000368f547c011c03fa9c006675b60000c627ce44004e08000fb080020b00fed900c008007ed011cc8801c080b1a9000960805c1268c800606adf680034080c6cd000b40802a08000fb080011501104d0030080026901c14c80300800fa1000f248048081af9b00012c800c080f9e9001c14806c02d834005082666c005401bde400120801e4d0b7040807008007eb58f260800e0823a0d0000bc80160800c771701d8864e,
  0x801459022bf48150025eec0076082ab9b000570816a080a23100048481980800577005fe4801c08009fd004e0c80a2357ab0001a080006d04f8d48022080518f000378801a870c4c00340800a3d00ec7c803c15758401260804253000408808c08002f5008a808082531bc40300080093505b2b480060b1630000e092a7fb000034802a0692000030085686100016080100cfd80003208003cb01799c80160800c91005cd080140801a11105ce8805808001eb936f78818608b6ec01e025fd1c004808021d700bd9c80cc080015b024c54805086872c0018029d8c0018080a0bd00356c800c0803ed703b03c806008008ef0045ec801e08032b3000f50801e08028df001e8c802a051880022c080080f0028f880680ac50850000088076020f1c00480effdc0008975464001808036370005e4801c080018d029fc480da08023a7000d70809602c704006608067e50018e8812004521800cc,
  0xafac040030080038b08006110066e5000208008a50635a8801c080021d0a7c1080306e78d00032080700f008ddc810e08030fb005e90801808017f3011020801e0801c13001ea4801608030a300808880060800fb35e72d4802c8a05bc00420801087029b308034c87bb8004e080020902ae7c8084080064d0026f483de0801fd30035b881202f6958003008000ad08001610bc419000c08001910d0e30806208018771f12cc801608076c300e6a080a80800d8d09ad7082dc0804945002e6880620e413c002a104140001c03772800d43804a0000a11f6ac009ed5dd500006dca0a4002405d19c003014057c004208004eb00c448807808d773b000038801c0805e8b003db080565b7c0c000c0801d710255bc8324b00ddc00dc04641c0018081352f0003cc806e057820002a08007cd00f26c80c0d3aad400280800047b51154803008002b300f29480660800443819ff080bc042248004e,
  0x2e39cc00720c1768005a1a0dac000a0afe00001e0800d030377f48008164fa40022080028108009f5005e51004e080e279000264818e080043f7522b8824c08000c50219a08048083c82d0005f082be0800355020e24824c0297ac00a0080dcf90016bc81c40801aff000ecc802408feb1500004c8006028de00010080026518f2408002088a85d00007480060805dc10038508010080f87b0003f0801e06579c004208127210000f080480807781000540802a0550bc00120260b8002a1f1dfc0018083f9d9000054800602e548008c080374f0346a08024082588f000118803401daf00026080077300427c809a08161690001b083386a250003cc185ee8000a5fa5dc00180802bfd001a34803622a3e800e0081d95300026880b408081a700025080d0080012520dff0801e08001cd03c1a48002080009708000b5031bd1000c02700800f620fa9400160803fbf03528080485bc9500012,
  0x8741340044162c0400046e127c0032080130d124d3880f00802659000658815c080006b2f200082f408093a700a85883a80807969002e48800a080532300086480180805b870018e48078083668f00009c80cc0c23f4000c4ef7ec00da0854ca10002f0803a08000ef02b764804a0803b39006ea88010049908000ccb53b000260807bb300f7e4802801cb240032030110005e01e93c0012063f30003008001a3014af0800e0801e130149a4802e08000c10244c881bc0800af105d6c08206080085303c9ac80300814077001bbc80c0084ff450003148046080279d001de880780d27c8008a08a4bc03d2122b200114080156b0013c8800e82fdbc000608071690009708076220b9c003039f60c002c08052eb004aa48040080022d080025f0113c5004a0801ab1014738802a0bbd8ed00000480240804fff0013c48016080003d08000e5066ff10008080a5cb0006408052097e46f00000c800887b84c0030,
  0x80232707f888802e080e40100078c823cbea104038e0219a80002080377500bbcc804810d14c0036080118d002338802208004a9060744800608e908d000048800e0511fc001e08001e740148080642511a800620800b038739948004317ab400602c6d0c0002080017b0e9738800a0800b2d0015e48078ba5bd4000608002599a0a28809008a8389000018801a10a23c007210c360004208009e3016dec804608049d303a1d083420801993135b4c82f40a5d44002a068b5000c0080144520e2308174080043f408bb880c69e8c7400120805a67003c78809610f98c000e08012fd011150801205581400240805b790007c4801e0800773198fb88004044a00001a081c5bf000e2c802a6d66b8003605393c002407987400642507c4001408330af0001f4804eca2d88000603241c004c236ff400146c730c004e080e6390001708022,
  0x9b758009608020630034e4803a080539900184880de5d645c01f80802d4d006eac8086026da003240800eb90025788228085808014a23096c0010366dd4003093b13c007404e80c000405367c001ad07d10002806e1c000624adfc4007e0800c5f001a0080100f01200068080c3d300301080280839ffb0000c08018080010f019650801401d138000a080091d00e4b48060080e1290001bc809008000df08001850370d5003c080033d08006d90048b50042082c023000108801e096b8ab00000c810408b576f0000a480f408008a5003c6c812e080023300f2b080100805df100627080502d49700070080015d0484b0802a08245c300006c80380816a1b001b1c80160800b151234208060089f1a90000608042216ad4000e08443f5000100800413ea08003c080af090001808038049e50015a0800c95005dcc822a0a19a801000800301179e08802c08003cb2e9f10807e0ce434004e,
  0x80038f1858c880ce08034810083248066080215f00500080180800053bd9370800a47f9f4001208021e90377e8801e4aad140222083dd2d000048801a0b70bc00a81f5c7400463d186800120807721002bd48008081ba0900031c8084098153b000014806c02e37c003408267d10008ac80780800ef9006cfc80680800617016d84803a0800b1102266883482621880032351a0400d0080089b00864c806201cd00004603e19c00141aa6140054243a0c05287ef9ec002e080008903b1d8800c37faa00002083dc4b000044804e180000b638440801e0805e0d008fd4802208045a30036c0800601eb7c0012080cd1f000630803c08007cf0023e880201732e800120800b15011f8c800a0800c6d01a760805409befe900001880080860fe300002880769df6ec00480802da903e4cc801e0800d8b5c5cb0801e02f36400500809f8f009ed4800c103dcc00fc080363b000ecc8006,
  0x242d0005a0264b40060067adc005a455c58003c0800757004590800c08070750107e8800c080134900c6008012080001d175c14803e0970d17000020804c0800e590031088038080296f02dd5884ea38319c004803a26c001a077240002208035bf001adc80421cfea8001e08001df0556a4803c08002b30116ac803e08084f70022488010133368001a08019a907421c800a3a9c20002408001a31c7e388002080c635001814801e033448003a054dbc00c85e0eac0054084189700013c82160aa80000600802db3000bc080b24be1e4004e0800137766ec0803c08008dd17608880260800059080008903babd00ac081a77d001e3c803e02b658002e08004cd921d4480ea0800b99002f888006080fbe300032480020be98800520800bb70aea5c80f808000adb7dd2481744dfe6c01f27d624800461083e400aa1ca188007008749c5000138804ecafc7400a2,
  0x70b0c0026150ae800049abc900014080664d000da88024083ef8100062080423f22dc001e080295d007f60804608069e3000f5480ba06c2a0004e1227b4004a568550001e60ae2c006c09b4c4001286c72800100800ce3005838831e0800e6b10c8fc8542269e58001651defc003008011a7022584803e45c6d0001e550eec001801bf8c001e08192470024e88058081474f0003d88002777844001e08000d3080042701f359002408004eb03089080640fc64800020d59f4003a1e33900012096444005c0f3bec000c19c53400460801bd70008d0809c0803d1b002ec8802c14e9a002e20800d0f0563248126098f5001bc211f4800100ce44800e6da5b34003608abb5f000040831208001d302a1c48078caf5d400040800fa7002ff480248e8234008008a893b00001c801c034314002a,
  0x355694000a09810000bc08002f90087b8807601c76400020aa4b8008208004c70043a4805697ead8008408001cd080077900d521003a01cb540006183ba0005a3f72b4004a08013f9007ce88340080f175000168802655860400ccb33974030c10ef0401e67f349000100b5f5001080837e8b000060801e08001e7012bf4801a0462b0001008000df1538d0800c100015100b208803c080fd67001080800808005290401f080d21c3694000a0c5508000e1d94a4001c029cdc001e08001af0220c8805a02352c000c08010730053c4801802ff6400e64658e000280801aa7091dd08038080314b01c960802408029ab0124a8803408000a301cb90802608028970355848052094500009cb06dd80270080013904e8e882361c645402f208026d50a52b880126f345c006e080274d01a798808a0800359343124801810924c0058,
  0x67d520009008000590800089646b0100ba0285e401dc0810c4f000464803002a6c400100803eb9036d1480c2082baf500043081a40805077002d38817408016750017e0824a0802ae3025b0c80b68ef5e00042080004f0d565c804815f374005e0808333001c50803c87e748002c572f00004608185ff0012248036080312100bf88803c10299000c8080c02f002200820a0802737029ecc80100bd09c000812ece400640800a7b0065348036088e48001e82938c01e0632724002407c2fc000201f04000280801f75009ab0800226c6840016169140001a57004405080805441001f44803e09dd00000a03ca14005008005151f2b248040088c1850000e4801e080017b00a71080068e0a94008008031ff007dbc804618fe88002a0805e1b01babc804e0800833303df880a40801e07000a4080fc08004930047988012080018d62efdc801002e8e40038,
  0x29e5400a2a7e9d80022a5630c002008000831e346c8004080266f008ea4801e0800611020a0085e20800ce30235148288080118d001bcc805c080028d024964805208ba7f90000308026a601440012045320002408021b500f808803007d9680012087d82100015480160396180066080130d000c3c800608019310ed0308032080189b06f7fc801c0802a65012ef4810811bdac007803f72c00022e5fb0001e1c270c00d821a0ac0028b90604007a0800313061ac0805a0962b4004e01a1d00138476f000102062df40078a5fdac0366080004919064081c0080042d035c40803808d710000a0a7b7400082ca994002e0800c0b93e8508036080020b00b6dc80380223640028021ce40066080003d104a78c02c082885f00008080be0808663006f9c802613c0e80016080023b63a374801e08002e7957b10800e0818f950003f4800a,
  0x8427c90002b48012080033d032960806c080121d001b98800a896484003699ac9800020807e01000f9480180a384c002a6e99c001301d45a000120800a570174cc802408059e302d41480a4080107b05244480240801a890ae2fc801036498c01340801a7b0024748012081213f002a588016080064700de24805a0985ef300001880124e456c013a08e5e4900004080f60802629000f8c806608006bb0022588012100144002208011a700ac208090080059364a700802a08342d10001a4808008057d100084481380805147016b5c84fe02ce40002e08070bb0014048012080009708000a30ce341004208000c51b8b14802a06e898000201be9c000cbd794c003a05d678009e082169b00049c802a080217d00a378801c0801a4d00a05080360800151029d8480b4080a6ab0056348036080048b0c2a908048452040001e0810f7b00012c804e0831c870006788060081b90d0002e8800836b068008812172800fe,
  0x80099b05a4e48012080085f096ce0802e08004b104fd64807a0800ad913ca90803c1189d8000c0801c2d027ac08030204d6000480801c4f0152b0802e0ce4fc00746c067c001e0801319004610800408000891c255880063786e4003c1cedec00260b12eab00000880c4080018d08004c1018451003808005d53e8b8080060815b69000244802808dd87f00003c822408001f306ceec8370083271f00011480f607a43002e208002bd080030500d4ad000c8d90540006405678001e0857b6f0000b4803e0802345004730800a08000b33ee17c80121bcfd8002603d844000608000470b30e080d009f0c000bc808888001867484800180800bcf002bd8802a0800a390e36d4800a08008ad035700803208025cd000b2c8034880a64002608017f3000b68803c01e230001e08009f5005d5c80720807b77000890816614232c01562c6a1800145b3cf0003c0b50d7d000008842415c2d00116,
  0x80fad9000a68801a0800bf524c6048478080c989000d1480689c6394000abb2a80001404bb08006001be48000a3ace6c002c080319f027dc4805808000b34fb9248044080189d001a6c80280800493008784800208006d9008f20801c23c448006e080bfa100036480b8028ac4000c56b944009ca66b0c03423b7c7800240818805000f008080080017f06d000810603a94400361f9d88001e080e68d00075c800e339e900016080047f005334801e096ac8000e08030d700517480240800ffd0a533480840800c5f002bf4800608001b1021830807c080048b0060a8802a080db8f0035dc800880c3e4003c08a472b00001c8006080b4e30003508004111198009e08057070006048018080038b06963480640548ac05ee08bc9dd000018824c0eb8c00014089af550000288058080122b022d288002103844004008118ed0032ac802c1cb2fc001e080b9830068908006,
  0xbb8138008c080023301bd408018086ace1000110807e037f84001e08005bf77de08801e06328c004e10f580002a027ba40022080092f0dd6e8802c080103f166d3080100805171001bf0803e08047890011bc803a5d258000020800dab00850c800a152598002c0854a8b0000708006b443e4004e080045d85b0f8805a0399d40106080012518175880d4080055100dd008132080a69900061c820808005271c30bc84ca4f0838001c0805ea500b94080080800ae500235080180874bbb000080801c08000491e2fe880020800b2300826c8088080019903d02c80360800593a91868800e08012732fa64c800c0ea574001c47b344003e080b8f7000aa0802808004cd01b7b080480800d1f004500802608018d100bf548076abfa98007a58a264004805753c0094082064700021c83562fb7b0002e08001bb02a24c801e0802395063d08800e0807a570086fc803a3c4ae8001e16b0540042,
  0xa6e7c025c080059f0c30248006192f6000420806ca9002184809e067d200018044810000a06cb040048080013d1274ac80680802ba300096480040804c790020f4807e025a8800680a5968003a08009713063e48002154790002808014a11bab60801e09720e500000c806c81b334010e28bdb000142d7aa800fc0305b003ca080298300da4c807a08005950632d8816e429d3400dc02628c001408001bb085cb48052031c080002130744001c08004a300699c813408006c5060cac802a0800d81054c70801203ef6c001c04dcf4003208002b3192790809cce62280024080094d2352d08022080028304b9fc800808085630003f480060803ba500c31080045f69e8010208011ab00d32c8090a76cc4022e08019db002bf881a41000011080009d41e44103900857e870000608090080ed2f004e0080140802239001988805a0801a87001d54806a0800b1586cfd0803c,
  0x80009d06835c8016080004f08000536bdbb900842e19a0000620a87c000c18e82c004e08fdbf500006080140800ceb076dc8800a53a744004a080139d1791108100080288100873081260803109012654809e0ca418020208002b37c3f7481dc2a06ac002208162c70005b880960896b7d00006c80420832869000078806e080146b0ce7d48048708b84010c08001c901af7c80447abe4c00d80802c35001894815c035ecc003a08289730002d080a20800df3003e4c8014085f3db0000a48010022b9c004a8e38d000a218dad400400493ec005aa982280042080103d003f5480a8080067901a6f4800206398000b8080028764521080025a5cbc00d608003df014760801e059784011c58015c0082080705101e558816a0801e0700c54481841412c400ec080eee100031c805a086e411000080811e172f8c013408001e76f704c802a0801a05022088804e2e13740024,
  0x80035b2512c8801e08005bf00d6ec80503c4a9c000401ca64001e277bd8001e0811ff90000e4800608000490bf6d080200800bcf038a1080480804eb30128c08118084b1ff000030801a080024b55e66480de3df420000627d9fc0036080078b02c938800c0800f4f0759b0802e0800d5575db54801403479c0016080015100eb208002081f1f900014c838e16c440025e1594ec00c80ef5c4002a0e0620001c0804409007968803c08002f50101d0800e01c25c004612f67800300f3708003210827402680802ff9000e7c8024080501b0005c48038080131914387c803a214c0800d4083e1790000a08064080010d0215e8800808002570156988066acc2a40018080134f00a45c825e08001331e0f5081741547d800240800c95006fa0804c08087c5001e488026080026b02a4948012080063dc8322880821579bc01d06a733c002882e324003608002a12ee1c88032,
  0x128cd4003439426c003e219980004e080068308c42c8042080051105296080160806efb0007bc803014bbcc00360800125010878801a080392301418c809c080afab00016c808a05f968007830bf48012c4d156000a608030850309cc803e080045d04d6488064025cb0012c080024b2ef5188578080ab05002968802203786c0008025e5c003c080013d01b67c801023f844001a080014b0196a88058080194901edf880420801e25000ad481c20800125097a10804a08286a50001b4802408168130007548004142e840008080036d1b06d480047f2f0c0044080032901b104808808074b100042c808c6bee4400420800397080049d00d54100a008023c5089b8080600808acb000b40800e082d74005e090ca801820810811000a9c805a6c71f000e40a633d700000881360803ec3003054812e020560022c080a765000438800c080032bd2c0f080aa08099f1001f848070092dcc0042,
  0x800223014db880ca0805921000474800e08010bb0238d8802252aff40020080007f3bf52480d008018490012e4801a080043f0587608004080044f2e960880f061741800b0080854b0016e882a4080002548acb080b608029a7001d6c80c4080041900c5dc83d4028e6400640802a1300408c80241f4d3c002408000fb7501d4800806f6c40022774fa8000cd505d00086080007f08001390348a5002a6ddd50005e0806db700045c802614f108006c080035f050c30807808016c30053c080fa080a153002a6c808433f81c00020808df70004c08046058f4400320801f9703a210801c3ba1380164101e70001e100000bb5872487a8033894002c0815adf000f5c803a08018d7003a98800c0845bab000120801208001b1069564803e08a7c0000c0c8b280004083e45f0002a08038080156b000d9080285d1e60001e30c96c000e3d599800340800c3100546080ea08004fd02661c8074,
  0x3aeb6400900801c45001c2c805c66cd0c0004080a1fb0018b4802a02a4680014c5f35000b808009c7562bc0802408038470092b88032080037302ad3c800c080055101a06c802a207238009a0802ac504c1348002080085f002990802ac68ca4006c0801e89001d74804803bd2c001208000431c68d080400219f000aa154f6c00060820047000eb080340822e17000c78801a0bb6c9f0000048024082fcb10001ac80600803d8500355c82641bdc040132080011905ce60809c0801cf9005eb8803030b0480076080006d02970c8104bd241401801d81b401aa9e8900018a10ca4c0024082bc3d0001a480620b486000b80802fb3005f1080260e6a1400280801f4900de6c8018080536300fffc803c0801d2300110480060801cb503606080720803aa900260480320813553000608804c08009ad03da408018345750001a0800137080025901ce95007c180ce400ce3f98c80030,
  0xcce480208126b280036080010d02a5ac80080800d6901e4cc800c08107db00034c80180803e41010cf480540800f5b02551482400deb2c001008001076d12ec80240801393104d0c808c01a6e4007c033d14000e0629980082026e7400200800665002a44801c08017ff00582c802424504c0024080055700d23c80368cce20002c0810639002548803608016cf093d1c80100800191017694810402ccbc01420a965002d84d0380004c020628001a08ef05d000014802a080af43000160804c08081a70155888056080164f0016fc81f008f8cef00003c802a0833565000558801a01e0bc00820c0930008608008f93cf5bc80660813f27000c38808a69ed5c002a0803217067c70810c081c26d00010880020c1474000408d2bff00006c805c080025107d8fc803408014cb0b95ec8044119e64001c190194009c080a10b0010bc80ea080049d00642082f414713803f6,
  0x8003050120f08012080f7cf006504806e2f9d100096109bf400040808b070005348006161bb000a80389400020038e0000040805380056081c9d9000e74808a09ca780142089f1c0032080074b040330801e08003e506eb5480360802e03001a488012080223900c53c80dc5576f40038d239140010080009778888c801803746400f009b3c4002c09d15400520807a650073b080f00806ebf000930812208022bd0029fc83880912e9b00002480b008002a5d2e26c816c08047e102a12c80740800b5db713fc800a080254b038e6880140860409000220804e080141b0d65448070bcb80c0036287dd8008408013d500573081221380440048315df4002e080023902fb80801a0943fc004608012af0cd2c0801a6e2e2c006409a614006c080009708003e5053155003801a05c002802214c004a08a573700003881441f8a90019008329990002708224,
  0x803659013994805a054668002e08041bd000504800208384430002f8802a7eaba400c608000e308001911f8f89017203e90400140a0c1c012618d79002d0090e2a1000010812c08001c10332f882e22c68dc004686ca7800080cd028000a08058d30032648014033874005e0803835018a208008dd5150002e080577d000714803c40e74400065445f0003c08000e5010d588030021ca80002070eac000608007136b762880221646ac0008063e8c00ee0421f8001ed474d40066990030004408007611ad5d880280802ec1002d78802a681f5401160ea718016605d18c003237c95804380800283078c38834008032350732a88018099b0df00001880da08022b701cf54806c080097103578c80768a5370000e01e034001c01f194000e85e880001c080422f0024d8800c0800313490170802408020270026e8800c,
  0x8083dd00abe48092080443f003f9880f40860e57000060821829a4f00468290a20000408008f9002f88801e080a3e10002dc804e080399505d84080540346080030032e9800b031dd98002211fba40024b0157c000e36c8f000ee08b59c002008382bd000434800c0a55d4003c08024c5004d14807e0b759800460bba94003e67fa80004c0800593102e2880984095e8017402f690000a08b1d0d00006c80120b3e98024808053f300068881d222c19402be08028670063a880060800985066ad4808610000893746b080c64619b4000a0800ce51f5090804808045770146a0803e03458c0040080c86b000b34804a597eb0000a270dd40020914f3c008208f970f000018800808018a700d23880100ce1d8011a0848619000294800e080335f00d65880304a6d6800700806629002ef8804a0bddac00422b20e00012,
  0x8059e30016b48060080544900238c800c4b76f4002403ba94002886271c0006082bf2100009080500e89f000040800649006918803ea3878400040b7054001208626750000c080660801bd101731c8060080040f0096b4801208022b70006f0806e023f6c002808209a50005f4808490e3f4007246f42800060800af152b174813408d870900005c802e08027ef003e8886b43c21c0002643aac4007c08f58c0024080010d08001911625f500147b94e40006087580003c0801343009fe88130080013d080044900f679001808008ef00e8c88014adc770001008007272c847080560802905003e84802408086c500161c804e08010af001c6080601cc6600024041bb800186d7728006c702670000a08002bd2920bc802408007c300b8a4805408026dd0b35a4802a0234780008080007108000d327b19900520820e1b0005c4804a044bf0001608000a701de5c80b6a607180016,
  0x80047f2ff718845c080095f002c7080420800ac10015e48078188604003c0a24ae500000c8032044ae000400800137080021d00bbe1003c1d8fc8005608001c9040c3480c602bff0001e89d904003440a8a400060d4580000e03ec3c00061b5738003c080800300b360800cd62a28002808044ad0020b8801e0201240002044128001202f30c0060085efdb0000bc82220813d9b00047080780800e09039fe0845a4ec9540194030ff4000c080040f025dd480821f3248000e3cf0ac00060800b29194f0080062c63fc008e60c7980024080026502343081260807d77008b8c8008041d5c004016842c00600801e7100164480781b669c00087c99cc0046611a18001e08002cf00566480200801c55001a5480161acdc0003e028f04004208018b3181dc0800401d23801ca080828501321c83b408f8d3d00001483d8,
  0x21138000c08011f506741080c6080060d0974dc802a3650d0001a01fce4002414164c004e08221470007d880ac08000b512588080d20bab7c006201cc58000c0809221000e0080300801b65018be080664162cc00cc0941f290000348048028dfc007808004cf039404808eccfea001883d417003fa0cecc4001e0802f81001260801208025e100558c807a0b12c800061b2fbc00cc080bacb002f24805a907a3000060800d4f053bfc809a0802eb7015c3080085da52000041401a8003c08039cd0046e080ba0218040078080079f00594c805408022e1005bec807e0800107246eb88014247430002a080471700120480b42e63e4001c02ec5c0012080092528e8b8807808005bf00757880200817807000de8800a0800151ba68dc80204373b4034608023a7007a588008022b58000a08014bd000da48020081a6810011bc80b203e40000cc,
  0x80026b008ebc8026cabe5000180800bb700d94080f65aa90c040c10964400440801efd00253c800609c59430000088022aa7eac00060800aab002dd8802a083d92100003c804443b10c002a08006b9064258801e08009ef5729d480041aeca400b408007c30c995480300801181001df48026392290006c0818daf0000f880720de78400060317c8001023cc2802240802c57004360821a02b32c004e080040f04ae50805a083c2830000cc800c69ffb400c208006f101718080a60a5ce4006609049c3000018816a0804bd902083480ea0837ddd000340800c080e42b0014788016382344005c080444b009f2c81027fed4000c0080e46d000c4080180800eef00f6d0806a12675c0056272ef0000a08062530010a480360f1170000608013bb2f880c816850f7e4000c0800125074dfc806008019a300e58c814408005291b645c8222080061119551081fe06f96c0156,
  0x80f743001f388032247b8c000a8cf490000e02dc7c000c08003f50053b4810203c7b8003a727a04004e095aa8003c9ba6f003180410a000680d8bb0001e1c75040090086dc400040800c0b2644d484080800dd5349e0c802c080c115001a8c802a02ca10002a07279c003a153678003008041bf01513880200800a7554c06880d20228940040080009708000c50486e5001a080460900073080480800167080037302bba100f05f0480004c02eea80006352bfc006e08003051c0400801c0800ffd35c1d880c863266800c00803c35014d38824a09ea0c0048080092500228c80aa08003290b8ac0806cc136a800524b59dc0056a4309800c0cc00380244212af0004e09caf7100000c802abe51e0006218ec5c00221074d80024080233300105081a0092dc1f000010804c0801357001608801208032ad000714800c,
  0x2528800760d403400c209f3c800c0082490b000628801808019db002428800a212f3403743b4a64038e10557000a808005c91a388080800e528000b40814b8500030880180813c9900026880580800c9500c918801802cd4800b402dde0004e9bfe5c00b408016330046a4800201bc980022041874001a7f85e0000618298c0090086c80500004480360934a8000cbf36500004ae4b48001a080ebb7001fcc800ad89d20008c1f196800de168d7c041a0818247000f988012045614004682b108005008d5df7000028801693261c0030080050302bb9c813808374f90002dc810408317e900011c8012080036d004a6080b80806ee3003d50810808015d7284ee080361fc3d400da080075530c5008036051bb4003a080141b001560803c080006b08000953df93900060858307000114807a080878f0002a8803a0801ce111d72c8096,
  0x80be75006de0801447381800060800fa302287c801e0a1fa6900001080a680c934002c4b101c007e2596f000b2080db31000bac8708081058f000774804808043e100072c80060800f470726008054088062f00004880260800971004964801e01c45000584642e0000e05d61c00d60774a800200800c0707979880280809271000528801e080008b0236048080080141b06182c800a0800ae74d7708805a03536400020800b51001cc0804e047ef400421b6fe000420724ac000c08089c300310480340801f9705eaf48012084817b00004881102f27f800420803c0d00a2bc81da0800d03001fa081e608000ad080038b026ffd010e0811ba9000938821a14325c002a0800c251c0a70804808001370800335021c6100c8ba673000be039114003c0a059c01380803f0b00b9ac800608002f5010860801808001af02b710801208eb3c00080807d5900472c800c082d86f000484801060ef34003e,
  0x8008051927bc80061951f8001a1e242c002a142e2000340800ceb02b4888056080bc5d000604803a08013ff10db988002d40d1400e80e9f64001e081fdf90000a880ce08072a300c524809672d88000b4080175d04289880de0e2b94005e45156000561254bc04b00800083a781cc8126080158f000d78803c0803d21039f1080100819acf0000f08090a4cf1000ae0802d4303f8ac80840849b7700003c8014037604001c17a2040024043074007e08000675700a88018084708006c08002ef015480800608001f37894bc802a1357e0005408004c769c678800e0c84ee9000004809ad5b3b80012080529d0005dc80122450a0003201e554002201a238002408140930030f080360800d690033e4800c05685c0036080091d028200801e2552ac001402bce40016025530006c080754d002a488054086cb8900003080b022a05000b8,
  0x48d77c0014023aa40006870d1800400810b250005b880120801df500bacc804ac38470000608107e700292c805a085d053000050808e0617f4005a08007f7016020803808048a1000430803c855968001e0804faf01e37c8010112c140086080079f28e6b0805a01bfdc002e080025f031800812808009e3001e5080b8080e2750005408164a3ad6801bc080128f003a00805e077d0c0024380f94001a080d489000398800a0801727020184801e21eb9802f0049928003004f0d8002201fdf4008c033d34003a109ff800021651dc03461843f80006081bfa10001bc8032081db6f0003288004085e6bb000060803cbd8a4800de080963500033c801a08040b1000488812a0802e0d0005c4800c08010871b3dd4800208007b55b7678802808647802940804ea10008d082b414bda8001008001c1121c6880189adfe800680833ceb000458800a,
  0x8000131764f08020080019100d9d0800a08000a301b2c4809808052ff0016ac80242bcfe4000a08014a11bb310801a03d6f4001805256400460800a1f098ca0805c0801d71009ad8800c080029501cd50802a080315d00209c810c08006d32ff2bc80020803a6d01a260800633cb74003a025920002c080984100d47880120804d3300431c800c080eb3f003ed480d20800de5031e8880a004e9d802b80886aad00004882c028d34801d208125210000fc800e2ccb88001c0800013168f00802c08760eb00005880100424c8000e567004002408000a3825a6480162a3468001a080022d022e04801002607c001a08004b101dc9080400801021001290808c285b98001e08004e1080085f003e7500580807b3b0004d4809cb58714004a489e2000fc080ae610008c880888495b803420817a8b0010bc82120818900058211140021e712a24006aa1955000080a20a00022,
  0x81d44900045c801204d418004e0810b8900039c802c59941401000b229c00320e11f0003408012fd0412f8811aa45cec03621cb9b001440800e2f00198880100800f2501fb48802c028790001c055a2800620cc1d47000004805469996401240800d8d02543481643263740022080ce210005b880080ac1d79000008806005bca80022080f86300096c8050084ea1900011c800629dd78007c132c0000080800a4906df10803a0792540090a6389c00060912f0003810e920005e08231af0009b4801e08005578d60d88014080326b017b4081d209f84c0014a16b5406c608000351a96d8803408016ed1ae5008048080006d192810801e0d503c000c2bfc5c000e08008cb001a00809c0acef80022080034725acdc802a08001df01a8b08030080015d0254108006a356b4000808053ef000a4c804644aa08008c1090100010,
  0x8017cb046158801a08238190002bc8018080122b00356c8006080005906ebb8807c0800de509cc3080920802b13008d0482f2136a8801a004ed180252080189d0019ac809a0800c955277f08018079800001a0800d790100b480900c8a0a90000048052269388004e08006d9007464802aa208880074083c7bb0002308070080011936b310801a0805f5701013c807808002f50064248082100000d080004745ce890032609bbc0046280d28001452c270003c0bb3580022080f6eb00252c807e03b3e80074156c500010080bfb90002d08002080b2d300016c801c01d04c01b60800c830404888104189ee0046c0806a750007f881340b4220004208003350053248030689204001e06a340003a0800d011b60848066080005908000b3580e0100320802d07018bd48070ce9cc4008ccb4574001c080913d00897c80063630600018080501b007b90800839ba20006c08022310016d8805e,
  0x800dab0144b4801a0800a1f0064f0804808078d900218080240800dfd039a488006080014b08001a30119bd004008006d3035ed480480804c0101019480300372b40006027db000800800db71ca9508084080d9450004e88456503b64032e0821de70010208098ce4910005e25cbe4005004055c00e40801f91000a848076699420000c0809b8d001818801e0800773003bdc80f20b3663d000008801c3d8a50001a080b573000674801e0801583003580800a5a153c003e01de700022a3653c001408007cf003a0480640c0114001a21b2b80004080889300f48080388c31b0003009afd43000010807c08078790024a880660800679117414854612dda000900393c001b2bdb28400be08000f10589e0804e080044301782c800c31580400300800e57000fb48062080321d000e788072035b84002a0b2e5000360541ac016002090400260f91d80010,
  0x20592000260869f2f00008c81b00f6e6c0214080040f00e46c803608000a70800529027ea1002401f99800180800f47018bb8801408773d700008083d80803dbb01cd30830c0813643000128807e5415740004057084002417dccc0036080026b00ed00800808000c50322308018080310307cdc080360324f4002809446400480800d030e577c802c08002e300b1c4800a128a480024518c40000e05629c00100800f430012fc802c0346cc002e080072700bc708054080946300c078800e0801a7d025f84802408000c10f63648094080c9eb000c9c806008004d506882c8072080a691003468827203a6540060080143b02068c80fa153ea005e208022911337c48012080009d08001150b70a9000643457400260805f470075a0802408007730029f8803c0812173000160802a02c3e40016457aa000081966d000b4080769f01a6f88076080067f0629dc80501c97d400040806ee90161f48048,
  0x661e2c003a0800043248e208048376e90001e028824002401e1ec000208058ff002cd880341c6da000d20809c6700032480267171900028be9ce000440800eb10074f8803c0817fb3000f20811802ca30007e08003d1177b64800808a505900001c803a069c30014009ae7000d007b450000e080499700380c801e0426e800286019f800142941c000be08000970229ec831406c30402823f2108001e102b8c003c195ee4000c08062a500187c804e180000b4cde108016491db4004254c18000a808152bf001e908018080011b1c9500802a0803eb9025d7c8012080038f0393488032080109100302c80160801df9000d0880320802d1d06f52480100804d1b002274800c01a58c005a080015102b69880781c9ba800200800aed00357880100800b651a86c880500800b6f096758800a0850e370000b4801e0800df3028938800c9440100078,
  0x808c810013fc81260a335ab00000881240800949402ff08144081f92100091880560800c31005dbc80063a84f0000a0801777050334803c0800419004614804402e31c0070034044002c2f90e400244faccc000416b66c002c87999400160802ccf0b1990801804cda0000e072fa400342bc80c004e08000353f4ec0801e10956c005631e2a800f6021afc017a080082704f8b88250067cc801e00ef178004a8226a4012c2d3d0c00880233340012626fb8000c08002ab005be0803e44fbe400ba502d30000608035bd0095cc81660801e8f000d08800627b43c003c0801cb50d35b48020630754001c0816333000e0480200d18e4005e0800bcb959be081ca080060d02f01480520c3a6800da3eda240010080680300318c8038050abc03e4080159704656481c202df2800968c6cd4000c,
  0x458e7000f63ed3ac0090085b7e90001e4802e0800bb75f8188800c08526f30000908024080033560da288014051340000608026530014fc800408010911e884480200376f4001c080ae6700258c80d40800265025c24801c08026ef06740480c20d2df000300547900012bd8f2c0072080610f000e6881420800b7b1ac3648108080274d01ec848090080071f0714248332059e7000040807a23001308801408c2d89000020804204879c00160c42f00024090a3d7000018807875e77801fa082809d0007fc807608cd079000018804e08026290eb53c801e080062b2578808026b4203c000c0801c3300085c800a0802fe7016968806e0801e3d0025e4804e0811a23001cf080400501f000600f9090006e736c9c0070081e475000c6c804a08178c3000400803c1355c8004e0c397c032a0826b190000b88328080089f05b068800c066e70001e3f53dc0008080db91000d848030,
  0x81a53d000b68802a4c8c340006a3d3f800100800e755a76688038202678002a092271100001c8034630504008c08000ad01addc80820864f610001508038506cc0005408008bf01271880c60a7e8402760801bd9035da084620bd9040010085875d00003c803c0800065080010102f725003c0803103059844800e1c8110009c080059f246968811a0801b55004604803a0a32f000120807091000e94805c08036cd017a5c800a8ee3600018080082900b2b0800e082949700092c802208001750777f08024080358d005268803808001bb391c888046b834c4000602b20000480804a0f00de90806008114c1000d5080020988575000014802a030068004c107dc0004a0800acf0ff004807608013ff08d54083fc080b7f50045d88294059e20000c086016d0000488014080b9030071e0802a4d29240120055364009608006df1515e0805a04f24c0082081b8110012d88006080175d0039248056,
  0x9935cb00000c800e080091d3ff94080d8080875900787080220801ce101017c80780231fc00242061e4000c08007db0380f480020823a8001e62e564007608003738ce47080362e80cc00cc0802f4d0359ac803e081593b000410804e082554d000e6c8078081281100136480360f6188002a023ca4002e44fef80036080007108002f90422f500320824965000db88028876be8000e2b7a34006008470bf00014c808808007b5d66f1480a208007d301672880620810489000cbc88500800c1102946c806e0800469010b68801602f6ac0012080048b3db2b8800c08000bf1c2c308018156d80001208016750923dc80502030bc002e080023902dc60801a1baafc001c08e559500006c801e0800b2d00631880920829a890006c4808863f2c400720803c85000720800e0bb7e4000a080029551c7b0803e01dc84002453645c00289b849400120800151016038800c08054e90090608014,
  0x81dcc30005108194351458002408c439d00004080460431c40068080299b00a04c80609f46b40016080010f035fe8801e082019700030c803c1b95f4004825395c00d208015bb004a708638080082711a2208076080368b0029648008080438d000a64800a08161b30031b080260bb78400cc2db26c001c086a24003e1b1c580012517ad4002292ee9000363490bc000e08042830102c8803008002830e49f8801608140db00063c809c08016e5008fdc807847f0dc00aa0212800070080294701f860805aa81074000208002b301398880c40883e001b0052800001808207f5000930817a0813625000f6c8002080b07d001d988736080d8cd0001a48026112660007298cb0c00a82e304c0046080076d003de080020800509006c2c80280800eb700252c800208005276bba08801e08037070090f4801c080ca9d000354801a0805435000620802a40c7fc0058,
  0x89639100003880ca080089b2e7a0c80b608001d3080043f00afe90204080d94f0002e0819c0801499052b48800808000a7036d18800c056a400016cc4a1c0032129b90005a080077946b304807608203090000f0802c019e28004e029344003c026b3c000a081c145000db08048080156702a00080bc1631380088080022d251808802ad7454c007874fcac0002248ff0002e03defc003c08002ef0081fc80c80802af1053ec4806a01f008002c080174100b420813250ba5c009c25105c02140ae86403aa0801d21000a2882b60518f4003619ca70002013a15000461759bc001e08017f50cf2888002b9bb3400460803b89010b788006085387f0000e4800c080cbff002ae48032081a10004601aa5400080809ce9000b1480040b36ac00aa3bb4f8009c0800f316842e0800a08000d303255c800e082295100013080c40676f8003c,
  0xc3c7b0002671cf5c00483f5fd400a001cc1402a8081402f00035c802a080018503cfb0800a08647f90000548084083f0a30000cc800603c078007829191800620274c405160918e800526e43cc00020804291000e80803008000d30800107019b21003a0800a310d041c8026052060002208365950001d4801e08007c9a909e0807a08016150013cc801c08002e36b4b0480d40802f11000704818a18b0b8011a088374004a0471500012026e3c00dc730b9c0002080819b0033108010080015b07f8f0802011acd0000c0920f8002808001cf0a9068803c08055670016b08078570a20003608181d500009c802008016c30850fc80360ad88800a60818edb0006cc805a0820335000078802008001670148b8805a01ed1c0052080e819003810802c08162350021688022080485500057c803e0520280010082c3fb000618804a2405ec000a080047f0059708374,
  0x7d4b8001e0080144500ff40848006914000a208348ef00007c800a081d8b50000a8804210fe84007a0890ab1000050807665058c000e08002cf03fd8880822b18ec00120801237005640802a0fc6b4001208013812e26d880028423ec00ba080267b00a3f080160801645006c84801417fc140054088bf850000a480100768540014080509300b98c8112121c08003620a9840060080134f005cdc802c0286ac008207b7e0066c0800d2d0033a88008080dea70003e8802208c3ba5000024800e08084f10004488024080763d016e10800a1065fc003607c9b0001a082b0ab00070c804c0476940050080025f0f60f481d40f8ce4002808002dd228e1c80020f2008002a080135d0015ec80240800aed264b2c80700794dc00363c2e8000080907f000d0080085f00ad70800e08002ab007afc800a080457f001260807eb9c18400300801ae3004fd4802a,
  0x80433702a5248006080008b08003ad04d8f1005207a994000808007cf0063c4807208010c9043a98805a08006170264dc8012082fd8300010080060c3cbd9000004802a04fe20001208382ab000094802abbd1b800221d33f4000844a29c000a0800f173d34408026080047f010874800c0800fa719e73c80e20804b43015768802a08000a301bf6c8044ba5ffc000a08027b901d508800c08000b5859e90801e08000ad08000d303807d006c0234e4018804863402ee01ccf00288859d8000c0080202700a000801c0535c8001e0d289400320802ddf001958800c08006f100e470803a080562f003edc802a082139d000078802a098bc2700000c803008343e500012c802a0306c0008c6291f8001c04f470005a0800d0f0edf6c80a80800c7703a9a4805c39bdf4008401bd9400760801337052bc0800808067e500049080b808002f5d2dbc08044027f3800b202133c000e0800fad009418809c,
  0xa1b6000280801d2100cc30808a140154013e0ac50000de080368f00c3b480d4142c0c03f00800761166444837e959140006a8b509c00844edcec00085dc08c00040984e5b0000248042857f280002176cb40010080006508001338e2265006e05dc6800100800e950f8e9880443feb60003c080508300e7e880160271a400cc0807cd5000dbc807808001cf08004430245c500020800d2d1c3a908004080020903bc588042dcc74c005004e32c0054cf6884001e087bc1f0000e0805808001df01071080609c86d000a2080210d05454c809e081de1f0012d080c4030c4802520800c6d0f5d9c8270080014b0fdf2c826a080058f07ac10800808003d7080044900928100180800c61010f7080ba01eae4004c08012bf00737480180803d79011fac802a7989c0009e080cdf100550c80660802ba900075880180804e67033538801006b6e8004856fbc800e608065710003c48048,
  0x2a83dc00663b49a8013408013812f6f90805405a3c8000c08048b9002ed0806008112b7000b90800408018c7007ed8800e0bee4750000048028080a4230047dc80aa8328e801747f62a001e40800251027258805009fba8001008000e307429880360807105000d748056080004704448080cc08229a30009988082080022311dd1480060779e8000808214e1000d5880220b784c003c03d92c003e080cf550004f083d814156000d82945b0016e0800a1f00a38480d202c290001c47fad80042080254300114c806c01c65c0024081ad430010bc8042a76c70002408006fd0146b880300806427001c08802a0810ad7000ce480a8426a8c007e40b288007e248f4c00080833df30007348034080896300819c800e080043f003d78801e24d39c009046679c00420b315b5000008802e846a5c00680809a1b000d248036080003b0df400805e08003a900705c8032,
  0x8001cf12d11c80362514c00096080023319a574801e0800d21006a08802408003b35b3dd0809608001990cee8c80a20cc96000480800e6b0044d081d6080cbb900299c817208002b3006c008194080012500daf881920803d3300e9d48252030bf0004e0ea7fc0016390bb800608fb6c80018080026b5be138800e140074006a08003b9004ea8801408502550000408076080008308006c5032d25004208004934fb030804808029bf009240802a0819e7d00068480420802a730131b8801410b7c000282d015001d008130c1000fd080de146834000408000b3235d7c803601e42000060807db70067a480140b558c003619718002d008364e50003a0802e0800a6f00306c80240800b891abf8c804e9338a0005a08009250036b4806208001198cce1880640809557008ca080f2033134019c0803f8b02cc6480383321ec000a080cfcd000b408068083400700011081f80805fbd01f700809a0801e4900d2248024,
  0x5625c001e080011908001a303af99006290c8a400a208005b3cc92f0800c0f173800120800e2761e16c807208006f7008e708078763ba000e20800cf115f66c803e0805a4d000fe0816808087003f002e090001c1580280036080151f00135c8006269c40000608129310037a480680584740042080062f009e60810e096eb401c80a7fbc0064080b0150001a480182dabfc006c0808ed3005ea4803008005e70042548012080214f0fd86080860801d2300d7fc8010065c9400e606674800a62a93b40012028728007a024184000a02253000120451d4002608016d901090081200801b37001c408204b99528002208001190800277025345001e0803995016bd8800e071bf4008208012970a120880120ffec400360fc6a800064dae7c0008080071301376c804c0800bfb0020f480920803745001450800a080074f030e1c806e09ed40000a,
  0x95a46c013e08076f1006f5882f808082090002288104080045d02ee10801031e150002a1762a4000c08026d500072c805c081097900068c8042083d4090004d8800a08002091ce33c8012080247d003ab080502cf030006608004091e6b44804006e73c0162080003b080041906882102820820f050003fc803214ac5800580801ca5029d1880f20804783002b34808a08001c905b6f080460801a9300ab6c80862dfe68008204d37c003e080a1750008a880b408000df080013302a231004211ef7c01121156f8001a32416400046b874c00240803161067df4806608002c5006ca8805608010e7126244803608035bd03d4c08118023b50005608028f700859c802a0805da300e6f0804608018d1000ce484e2045ec00012098dbc000a26ee48002a100004f12f17480200d2fa4000a082b7c5000060803e0ade3c003a08003a100e730803e8230b40112080353b00381080f6192dec00d8,
  0x33338010808003a901ea588024afb5e00028059f10008408002d700c6a880c8227128004c08101f9000120800c0802d8906385880840801835003cc080425db61c000e086c37f00016080d0840300003e08106910005fc813e08004fd1c3798827408005b30083a0803658d1cc007a039d40001e25d3bc00120801f01000ca0803408000fb01ff38806c1b28e0006c55d0e8008608011ef0092e480600ac60c00526545b8051e080095f132e748048080d77b00559c80047ef624001827dbe400122854b00026082187d0000ac80422f9960009a08005c9039894826c081f5dd0004f480160802b130393788044080668b008aa080d2109ccc00360800d3d0079d08010080478900da10801e0e8be400ae0942eb9000018800c08086d1000e4080300800125080013d261ae100060805777006ffc806638632800500d5728004608003fd025b8480260805ca70004708006,
  0xb1364b000008801c158100000e080ad8100464c801008013c323193c8044085c84006404251c01da080026500714080120800359245e8c800c0fabb40014080e1890033d4801c08009851c73ac80c2041da0002e6d89cc00140806ee9000334805a08033ad0013d8803608000e9c59b7c804204e818002246425c00b0080c103000cbc803608ac3801e605d37c04ba080bd4f000ca880300800e09010d58801a085fda3000034802e01fd880008092844d000038803c0800593046f70800c08007f70a1e28801c051d2001d008042c50004c0817207b48c00660802b4f0009308014059758000a04dd0c006e08003352489f8802208070cf004f4480740800e951f824481180801eef002f7c80bc0a7c5c0082032d60000603a1dc001abfcce0004604d46c003008062a501baec8008083e88100006480185d3f14003608072d901b338806a084511b000264839e,
  0x8c57100096365f0400200802da101ad1480600804e170004c4801e08025cd0cea68802a5f7be40010034bb4001e6a8d38005613b2a4000404ee7c00140a100c007c3c6ec400140801069069cac8016852450001a089556d00006480ae035a400040081885f0000c08180080673700234082f40808231013de881920835c110004ec800e599e4800420801aa712a28c806c0824feb00083c8018099eec001e08481130000d080c008004cd0bb01080060807ce5009de480dc12a23c00020b61705000008803406396001160800b99007474802e0865f8000208007bb0032b480ae57a748001c250e00002608005810505dc81ba044940004260e214000e080475d024760801c080089b004038803c0803e410575d0802008447d90001108006080194900097c807807cffc00a0080202d002a8481a008020ab0168c484ae4a4ac8003c09f5a00014,
  0x80025f08003b9027a0100fa081f697000f54818808037a9000f94801804b4ac002808014b10016d4802ac09a680008081c94f000128800c080001d0c8000801801b250006462c9e80072186aa4004a14485000b2020904009e0c03b000f41220b80380084f4510000888064081289b0005408006081e07900107480a40aec5c0024448b74000608005570320c8803c89e220000452b288004a0d351c005a0828459000170804c029988001a08008f50382fc802a4c8a70001e17c864002e0299e8002002c588008246aba40072539eb0001a3baf4c00780810ab70008848036094760026206536400380e6ce4001c0dcb6c0066082b7f90009d8801e2ade9c001260a968002008011e70034588004080026b01ae80801e08005ad05ffac808c084741100025c8280080065300dbb4840a0b40880004,
  0x8002ab00fb648006ab9c48001408014cb0dbc20806a227964000e080080f003df0807e0891ac0004080007f080061f029b150012080203315b2c8808a08001af090a74803c08f052f00003c824208026c3004c4881560802b4f0028dc80340925ec002a026c70013a0e8c3400ccaf15e400780f127400660807b5f0004a880220805d950009b4804214df00003c0800fb50012d88018081127f004758804808005819ecb688066080023b0cd29c80380203fc01ec080315d000b2c801c02bb5401c8af8c54005a0818737000588800e1a5ec400040802cff006fb480ba2849a000fc080001d0b3718804a080462700266c803a03366002f408009eb5ad6088146523d2400123cd738001e0800fd9001ccc803c0806ccb0004848052b713b00050c2d37001ae08180670004148014080a86d000374801c080362302748c800808c68a1000014802a08005770087b0803c080031d077dc8803c,
  0x800097041b308258080028700ac60808e0800347042b1c8008266b0c002408008dd077aa4807669dbc0001e080349d0017c4806e059d9800dc077f7001380800c8900198081d6079ffc009c0848be100006481900801b4f000834800e08047a5004de080189ebc10005e6f41c401320801a7b01e9f0802408005a7031338801a03e92c004802927c002a23e550000604feac00643843fc03aa08008530090c880045b6380002008014b109a540802e0802e330189fc811a08000b308002b311013101c4081c267000608804608068ed001f1482420807b2b017798802a3eda0c00281558a4004e09e41800120801b2f00f99c805052916c001831a3ec00180d2db40010031a64003608287590000d8803e080854f003c1480960800d790f3e808138066d1003c6082b7b700023c804c03e76c00260800ec300d220802808f37000300ba810004e,
  0x95dd63000010803c0801faf000da88010080012500cdf8801e08006c501448480147206a4000608086e90002a88022081cd1b0000cc80540805e9f002484843e08ce3e30000608240080007108001c9023461000e08003d70053748054483bec0064061f5c01ec080010d158ed480b6c835f000dc08000bf02e398801e0893ebf00002480380802c810ab364801803aa14006a162ca8002041e768001208003b916c2bc80180ad564002a08001df65db8080403ff900003853a230008a0802441009424806c03ed64001e0820b4b000c08802a411a3c002e72a248002c0808dad0032e0802a77dc340018080340100091c82220800409008d98824a080004f080020b0556a50068106c5400280800e75044de481b839a55c00880a5a8c00a4202f6c001024039c0044084f6c7000034800c041cbc00700319bc001a7f2ff80004080e3d10072c0802050ad000018,
  0x5b7b940018080585d0033d4801806678400ca0802d9d0009f0825408000ef0209188040080a5c10052c880740802501002f80808424f00800e43402b00016080a5850014ac800608d7179000018804a08f94c90000348006080061712954880407f3308001e031fbc001a08031f7000638802282bc24003c804d44001a080b1110001a88034080001344859080541b973800c6080010701394480742da48c006a0800b29003720804408002090077488148080f2b90020588186080041b00cd8c82640800277024c9c80ba080016f080032902bbc1000206d31c002a080109d000d78807608005cf2a743480145e85bc0198038c1401180803aa500048c801408011d1058454802a1b12c800120800c8300b9d4802a0cc880013616920c005008032ad0018c4807c042024001e0805003000cc0808a043f7400500344b400425924f8000c11adf0001252b4c4001e,
  0x6b1c50000a08001c90800593017dcd004a0800ce515a5288004d261e000240259f8005a09087c004210000252473e0803c026778003008c53800540804177013020808c1ea2e80088080368f0029e88236b3ec0c041e080016117565080fe0802c23001534801c080006119ad0c8084022eb400f60637c8001808000c16f7cf8801e4df52c0008080022d00e90c8004080052916284c8012080017f0193808044080249b01df38803676ecdc00461800003080001d910801408a0800419a510bc802a0800815061428804a17a5ec007e0804219004438801008036e3000708804e02f70c005a0807fcd005238800e08218e7000c7c801c0802e25000564800804eb4400484098f40048080348b000aac806c3891f400160800ae51dbd10813e0800c3126bac4800c01d244003c0800115049adc806e08029c3015e088424082249b00132080b40804d83004698801e03abb400306175ec002c,
  0x8057ef025734807446f3ac001c8342c400f201b9b800a008022030054d8804457dd60004c0826689000138830206dfcc001e04f11800220800a99030f9c807a08095b90005f0800cb48ac8002aa1b25c005e155898002c16e23000ba1ff7ec00040800d0321beec807408824d700001c80422d983803a21791bc0058083119f00090c80060800de7002ad88006023b14001a08540610000c8806408000d305d2a0830e03fd1c024c080006178f2448004080110501cb5480423a296000182646f000126c5334000c03633c008a07b4e0007450d6b8000c7066600012310cc400105a900c0086080058f080062b003a3100283d5840009c080007f01c6c88006080100300ab54805a08209cf000078802c2391b00006080988100017c80580251dc00900800d2d1f6374802a399b400030084db030001208008,
  0x53ae4c000202c5f000043a7358007a08086f5002224801eca1728000a40635c00181546ec004a080007108003f1026fe10006096783100002c8024054efc0004073d4c0072081b565000420801404a378002a0822e1700024480f003198401fe08602830000288318464168008a43e6bc00481480240010080021d0badd48042a6c290005a0800551009e948042080a5fb000348801e0824e830003848116080028d04e8f081140f434801bc49feb0000a15ad34004a0d4ae8001c08006ad1a0a90803c793a88000208044c9015cec80641db3a4000c08008e183f21480360800d810044b880cc1c3ad00038080138b001be081360805f3300374483b00801127065fb4802e020b6800501a81f8002a0eb58c004608000ad07c6c880320809c650001cc80340822fc0020346ea4000a08011a1001788808a0800e2f004884800c,
  0x5c5764000c0800ae73425c480120804b2501ee588038080076100875880d8064ca8013e2268ec007e080008903c38080043dec48009c080006508000c7293f410036cc5a0c003c080008908001eb0330b5014008003e50126dc807c080baa100033c803c5837dc0012288d68005c0801ab10008f08058080c3830067208012086b485000114803e080f787002e4080520823bc006205e588000a0800bc30048e480360813b8b0001c880060800da3004ac48012102ee800185e195800202caff8001e084824001c0363cc001e08019a90010f8804e08003b3051dec803008007e140c764800202f4b8000a0813d2d003da4800c082825b0000fc801a08000c1013888803c08012471e5e3080fa0844aef000444801a0804dd700c298803a080543700174c800c423cb400600717b4005a85603800a41da44000760800eef023d5483fcbfabf40008080037702a404804837ea6c0064,
  0x63bdc0000803bb1000361eaae4001e087354700018880647401c000500802fab0391a0801c4fdaa8000208001df07a7ac800a089a89b00003080020bd7ce30000048010080c54700120c80a406122c004e46abe8026e080d5130001748114080007f08005770341350194517de4002411a6ac002a08002d700d88080d20800b9b0432448064080b5d50010bc81560d07580018080763d011028802a080de830013ec801e08002510688f8812c884eb0002006f3500028080019902e8c0814634601c008806a14c002c08f4d400840802195004f2480120818c010008e0804c0800ef916be88806208035bf00d14480240821ec00cc47da7c0042be60a000221a8fa4007a3779d800a8080e6f300396880b4080017500a4f084b00296f0001c5d8478008001a7f800460805c6f0008c480020800097080033d09bca9000403f9c000083f5ff0002e,
  0x8000490791348060086d6c000e0806d3f01fe20801208208c9000464804608007c382d9108008080b22d00122081600802a6b0764a081340811ccf00192882dc0800fa729678082bc0812811000b888030080017b02f50880481e2b3800320f0a3400d2080a13500d0d08244080065b0028f880300288480008c5a8480048192d780034080048b0094e08002080188f00f9d48024080c10100800c80040f51b40026080033d1e12808016080153d0080f4801873d934002a0801433003930806c0806b41005e68800c390c600018080025901a01080140867d4b0000688024080025f08008ad006041005a0800a75015694802294624800440803e2900a940803a080004f07029c81340803e63002054802a1940b0083208035dd0047c480ea041c880008080295d00057880580f7ba8000c08005db687180800e6a2e2400280800059062d3c802c08008cb001e9480fa0800b7b0015a8803e85eddc00164741200030,
  0x801fe1000c5c81001e6e1c003208031b101dfe08004395928000c08008bd0189c0802a080052f00492c808c0867de1000134803a66bca0001208008db00903c800cae6a8c00024415e0006608064f1008fcc806c0801949002ec4812c080468100aaec803a46b9f0001802838000720801387007f7480c20800d2d004888803a0800f252c3c4c80660803d030003a880a20913bb7000024805a0802e1f06f2a0803619dfdc002a09cae00026c3fa940042080602f0004f0802e936cb40018080023b0c5844802408030e50249b480fe08019db00418083660badac00220800b3f2c6130802a0c6e94004808086c5000234809e080025108003c700b81100e86dd280034a08098f9000cec80040800727050394803608004ff07a1a8801e3d0e540066046bf0018208003058d1544800a0800427004c68801208005150c36b4800c02e6bc0014080161300e02480360804d65004d48802408001370d08408022,
  0x613c88009a08001b100e004800808039bf00422c802a08012af03c440808808028f70009f080920810efb002e248024083c089000064800a3ae5d0000c0800aab00df688008080038b080052900f02900640805fa1001a40801808346cd000090801e5ae784010a0800053080011502cec10040080d943000240806e081ce7f000544800a0c9e10005a1fbb4c00a80c31bc02960800f5b001fa0807e01dbdc03240800e57024df4803a08023c5001f0880e6082b1a700010c81b608003770a6a90800a075abc002a0800137044f88804287453c0078acd4b4000208017f3006590808a929c240028021b94002039439c001608001395c6400801e1944240024080016700b13c802a080359b000438800e082382100133c800a21b388006c089ca0006608014e3008de4811c080040f161a74815a0800ce30076f8804a0808c3b00b12c802e08000ef080035b030a690012084ab81000054805698b928063c08101ff0032908036,
  0x800209081fd880483abb580060bd1158010a08012fd03a81480a6080165503eb9880120446f4001863822c002058ebe4003615ed68009c080080520ccf081780800371019aa0800c0800407785ef8804e659ab40036080010d00f300801a7c685c02dc081b9a7000274840c08000c12da59c80020800bdd0071988040080083f007ab880140658f000402ac63000fe0bafaf300000481500271540016081138100016880660805c0f01b564804401fedc004e080097101bc08803408001390b60d080020739b4003a0800449462738808a0a1175100000c80240f10bc00364011300024080006708001a30b35f9000e054d7c000608031a9022c008082083555b0000fc8050046ffc004008065a50009fc8042021c18024e04eed402b01dcae4012807f73c002808003fb03222c807e0a95c0001e0805c33000bac80180478bc03380409b40006,
  0x82482c00420801849009060801208003c703d23c800e08001a5157960800c0aad28001e0800095134a1c809c08006d3011fbc806c08020ab010f34810823b654026e2ef71000740814e730000c8801805e618061808018370f01a8801e08762430000c4803066a7440016080008308001af2c46c100065ec98c002a159f6000660805c4d000f9c8024084abc003208afe61000028803a08019a90388a480363a9d8800200565480004159cc000149f8b18000408015f7002310801e731c1c00060a1028001e0231840032a18f2800ac0803a4b008250806c080668900ae48801801bd08003807818800b842052800de06e16c022a0802ce90007b880a20800b65017fd480287a5bfc000e08001a5085fb880fa080ed2f0055a4804208088510011d082d2704d14026a056f68005a0800b2d00512c80120cf7a000040816405001f988030,
  0x8093a7001cc082fa083e42b0000f4814a2276c8005808010f1001068801205cafc000c0806965000d5c8036080007102cca0804a08005c9004e8c805a2fc1f800d8080220f034e88801008007c9039be88018b19d980030abd458012228b7f40256126a38004407bbc0001e08049ab00ada4805a09ff69f000010800a080124701857c807e080016f7755c0800e080285d007ec48052311a0000368c72ac00a80850eb70002ac8048082f19b00006c8008079bac0016080b56f002bf8801e080575f0047c4801ebf4900001a02db54002a0a3241700000881cc0725a0026a02e20c00129eb398000e2a2dac004e0808a23000af0802207ba8c0038080260b018de480f408019ab001f44842c29847c003886ef54000a01df58001e0800be124d74c80e06c2714000c05ad6c002e04f4e8004e08007370027cc8020081832500094c8004,
  0x1268b8002a4b4fec006609c70800ba85a61c0068a99b4402ec01cc8c006808045110064cc8006d4e4f000040b5818003667bfe400fe13e6e0031eb060e4003405e29c001279a388000c0321c0002a0802e6f001ac48024081883b000b04800811513c000a08000430b1000802408007cd7997b880740800137083ef08198080048102c62080a6080642b0014ac8036083a7390000d8801e0800295080041b00858d00021d03f8007002c1a801c2080027700eafc811408abafd000054802cb55f4400c00bcbdc001ecfa718003605776c001e08000fbb042e0802a08000590800065a851ed00ca24a7880074080010701d4508010089fe8f0000308024080016f0507a8809813dcf802462f54bc0028080061714154c80301c5abc004e080e8a50001e0801e08070c300de6c804e1f5498009231daac00d893b78c005a,
  0x8004430499c8800e080037339f6f4804e0c7c400160080856f005580818ccc61c800b001f5f800c408024b500078082e21cd484000e1625200048083df7f000250802e036f9c0014225a24002a131d880030083a5770002f88054080f7e70022d08096039394001008004a902457c80860801afb21a6788046080015d01ef84805a080215f000a08809c08054110032a0812c084ce6700007880b606b254000643027000180838389000520801c0803b03000438804408222e90012e0802408002dd007bc8822008001390b09b8801a08012cd019edc801c08001af0280d4803808023d503290c800402c61c000808001c10855348030558514005e080cc91004a2880380800b29001538800a08010c94a23d480d4038be400c60812dcd00031082e80800409138380800c0801369049ad880822dcfcc008a08005cfcd1cd08026081708d00015480220800097088440805a08aa01700002480560801c1900b0e0801c,
  0x80067900b9cc801e080075504ce98802a08e3b45000014803012ccc40010081aec900027c802408008410085d4808408095b90020648044092b1c000a080107b00232880200800b1104c5288016148dc40062022a68003042bd28004e08007b500d654807c410214000c08002e3007d048014963e2400e426d3a4001c088dc4001431d15c00be0801e0700b6d08030058bf0017450656800c607bb34007ed0a10000c646c614004402060c0580080669b000a5c80149246ac00a208000fb0fde80800a08010fd004ca4804a281ae8004c08007731c3a4080140804339020878801868f708007601ba2c0026079a90000c0800241080025f0701f9008a080bf8d000794801208003710d7f20800403913800241fe2700038294760002e0804c55003534802608033c10006c880187ad3f8012addd2f4007a08906dd00008080c4,
  0x5cac90001e01ab8c00304883dc010e0800de700f79880da0800557b0d57480780811de5001504801214b210000c080edd7002878800c281d80001638c04c001808017631ac5a480560815a1f00036880d808619330001b880be0801ebb01127480020800fb3051fc88046080c0f1000204803e4550c0023e77ccf40002182a4000049940680024080008b08001190753f1014408000d3a21b48816e03843c03660802b310ad340804eac032c002c7e8404000a1de7e800080753280096056eb400480802e2d00122c803c08ddba500003480300800025080004908465d00a201fe1000ba0592e4019027af5c002c08039e50228ec8024088b36d00001c803c081aa2f000784801008002bd0c5a84804e080160706a5a8803c0805e1b01b9f08024426618000e34aa5c006408015430bfc4c8002d2b840025c080391d05a918810a08a027300005c81f2041a10025e,
  0x800d2d469c8483525c4ac800204fba780028b4cdc8003c08001bb018240806e06de3400360835cd100083880940baff001e20800d1f129974803ad57a8800843949b0003c0806fd300037880a4da05f000340800f9501a83880800802f6f0090b880480800119080055d00fc59000c08026c3003a40809c080037300e8e8803408018eb035160803c06de48002a0f4ee400080806719000c94800424c1bc00060803bad000ff08018080bf33000d80803802bcf0001614c3f40006906b88000e080044501bcdc804e0802e9d01dce0802a08000c1158014806c44a67400a00803c6b00b34c80265cefa80070b823d800200807a5900266880c60800edb0f37dc80280800d696557ac802008018c10bae44811e041010014008002ab0d2970817e08a1ec00d414456c01841219d400b607b518015c086560004808002510076f08016183f9c005a,
  0x8014b700275480900e0dcc005a080111552fc508066080259d098f9481100800e7567570481ea08006470060f080140807c070009e8826208e80c025a0801763002470809c0808e1f00c5f8801e080017b0165bc801608020650d6b908014093b08001604e60c004e02316000780801949002af0802a03042c0080080b56700197c800c0533bc002e045d08004a04a24c015c080142f1f9db4806a0800e4b01afe8800c08049ab0098d080a2080044f010ecc821008001eb014d0c81ca0a5f98019c08000290f4b0080480801529172a70804801e72000d2080240500081c812607d310000608033a3001d9480620499a000a8080052f072f10801e0802441023ec4801808264050000bc80460804a0f000828802608020ff03341c802412388400042a1af4002608001390800223109a5100c00891f43000110819005103000781d3820002018f8e0003c08030a30023988090c3cb38010e,
  0xec6400020080f977000700815a0800c5f06da4c820008012fd003254815a08000e5011838800c0800bdd0e0880802a080109327201c80249cefc40084087cd650000b480aa08098f5002648808e0b6a240138082a1870002c480120422b800260a13ba5000014801208005c91db56881720800d1f001efc804a01f9d000160213e4000e09451bf000038802234eb34007a0800b2910d7b081f20800977082d4484fc08230650005ac8006021cd800085002d80024080b2d30001d080280ff8a000fe0803ba7004e7c812003cdfc00a803c37c001e0801c270ac3a88010865608004e11877c000208c6c80090141b78000a080020902e5e4807208000131338c0c012daffac0068081da61000124807c16f104001408ada0500004c8034411234003c15401400980801f1b178e2c808a514bb8002801ccc8006c6fc36000240803299020ef8805a,
  0x8121b70000f8801805c518002808030fd0009a8807a080006d1e21ac817e080ae6b0080b8804e092c3400f240e3f80078038078002a0800db71bd48c806a01bc60025208065930032c480ae0838887000060805008014b7001e4080060805507005a7c80360306e8001e046874007c1f4874001a080021d2c1860800642535400240b1904004608004698bdd0081ce0816ba100039c82824964a0008a0801337002a3c80501cfedc002a9764c8003c0a8c20001e1394a401f80c3a040046941868002a2e2b4c000e0271b8004e08186130004dc803c01a2dc0048080bfe3000b2480228798700048ccbdc00044d2ce0800425adaec00963cec48010208005090032bc801c8cf6040044080076d00c80c80d808002330106c4800608006d30bf97880840800223163d80806a080006d08002bd136705002c0802f0b03f16c800a,
  0x41c98000c0800977002f6080240f5ca801ba019fec011008019b1005a4c806a080f9310000f080544286b80014073de0004002fe20000e0802c570010fc800c09021e1000044805a0cd1c8003005d8a8003c3d0420004205713c000c08000d308000e936bdad005e155d78000e0809c7f000b2480e209799800680800f31003388802a085ac7d00026c80f408029bf00230480d828053c03840cd9ec001411d94c001c3d083c000208064f7004600800c085e1890000b880580800269024f1883382cb14800123e32f4001614cd4800144fa750003a074bd4004202e938002c0800641006500801e0810f37002e4c8012080098f612920800405a5b800121cff8c0030c7f68c0026080022308d2d88054080b5730002e0819608004ff14da14802a0806113003de080b6077a040024080c3830089b4803c90773c0006,
  0x8000d307aa78803e13a56c0004080006b092db480148ac25c000a0800c310015d88038020278001801d3d80040523db8001a0804549002ccc80720819b670002b0806603d19c006a1c1d30005a0aae740078080468d0027248252484488055410d0e0003608847370000c480d27de630000c08428b700033880549fd1f0001e08000e501e9ac8004551844005a08a3fa300001880789214f8002406a1a00086080d7bd00027480dcbe3a7c004e080429702e680800808086cf0002908022080026b0ffad4803c08021b3022b84801a0805ddd02c980804c08028970ac5d8801e0cf4ec00266e81200052080004f11982c8164080021d08002650197e500128406d000a03eea700126080238301a82c82580802a7300207c801e08032630031f882be0802ac5013014807201c3f8005c0803c8500fdc080120800eef194a44800a080136d010878801408004091243608054,
  0x804efb0358e4808801bb7c03a20800fe9006ab083ba847d4c000e1ee360000c0808c8f003c38801208013811178b48012080095f00988080280800905189930804818c5a000c043c620006048c060002a080039700878480140813c2100217480062fcf08000c09e5c000ac080263b022548802a08000d308006f7011dcd001209da1000265200e4001e05e2b8003c0800a9701c2508030363fb00016083b5a500012c802608011c5183d188028080057700fb58801a080fbc3001cf4805a08049e7000f2080ae1f858400420800a7b29d800805a04e62c034c08001cddba734848e03a538001808008291c5cb8802a08015050a5a6480361eb1b8000a08172bb000c54801e0800517006a98801ab0aa7c000408000c508001c1016c8d003c080033d030b7c801a0802b690005f0809a07c5b401760800137012490802e1a4024004207daf0002008036bb009c508048081548b001520801c,
  0x8060bf024c9c802a0800b8d07a508806c0800bc3131c4081a003298001e00862573000040822c0800167589a5882000800e3b001088809c080658d0002b08040068bb000147ce7180142085f9710001d480240800a93804d14800c42771c000208019fd144aa0801c080346d089a48802001e518000613766c008208017ff0492788098046108011404c3c00082085306900015c8132dbc678004208008ad18af74803001d9c4001a5df1400072080543b000fbc81ba08000bf08003df02aaf9011c0420d002381e41400102080059901be7c80fc20918400c60800a8b00afc8803e5a80140096084de9d000170800c0805b2b001238800a0800a9901e15c800e0800db700e0a8805a6173b40046081bab1000cd880540800c890200a080bc843398003013b908002a0279ac010c08000530305f4804a081cf2b000328801e1db0ac0024080010f0489dc80d60805b3d023928810a,
  0x1282e00230033980022cd5d9f8016a08003dfcbbc04800c0809373002234801c08000c1069564802a08004455fec50801a087d80d000044804c182bec0198080559700062480d80832c8900095480500800e7d0d471c80cc4466d4002a080261501fbb88012080038b010db480060815e1b000748801003ccd8000805bc18001c0800ce510b8a0806208023f30008ec80960801517003730804230c874003a0a62780038100002f5417d881600a20a8001e080025108002dd03645d037a080076d007648817e08009550026c480d40801feb14eb04802408005e7a319fc801e0803ca701d650803c0802209019348801c08001cd2ef5c0805005756002ac082a5e7000128806a080011b0d8b3480180800b570032ac808a08002330096f0806818eda0000685a87c001c08006ad128f4c8098080a10f0005b48016c20ac0001a4719bc000420fb74003e080016f61a94880f408057ef00f120802408009070223388036,
  0x6750c0018080dcd300101480380800e2700178480229594480006080031302cfc4801426a28c00167ae458005c0802441006320800a0800e1d00f6b48012991f080012080074513950c801e1eba18000c0231f00078080072700270081ac0fb6080124058fe000200800709017e60800a3ce6ac006c08cba55000024807a0802bcd002740808801b5d0002a08000e308004b102202d00c66362d000d219cecc008a080c839000af88002080024105d8cc803a0321600032080081504ae4c804c039bf400120d0e0000a208013f90d523480e646bfd001c8080012500cda08022080c9790063848054080006710464c8014197a2c000c067a0c0004a16f04000e0648b0002203eb74000c08007610456fc804e33db18004e08864310000b480141076ec0016080276b087918801a17b24c006a08037f700312080f608023bf085c14802a,
  0x8000835e67588066080008b5eed8cc07e080141b00453080fe19826c024c08005fb1639c4801e0c238000040801f3900e598806c08030a9000f6080060870f870001d480020ecef0012404fab8004e01ca340168082f21300099c81ce6498c0022207aba4000c62e7c40044095b0c002408019b506b6bc804c0800107021264804e4e5a6000681f6570008a08018eb0009ec801c09068400f02d1b24001e0804b0b00e3b880025225240036080008911e0e8804c080032b037e608008080045d010c3080ea080009708000e914d47d0318082216b0003ec804e08bbb00064755298002a02523c00441f4d1400be080011b04473080300800c7702427080c8080230b03a16082ee0801591018cf4819e080c953001ef88046080165501194c80260801f0f01a470803c077c980028070e7800260802a2f00141480220803703007c988006080011b03cfb4802a683ce8004e,
  0x800f95002b8c805008027c100226c80600806b9f007d7480280803c4f0004bc804e60f0f0004208008ad0665f4800e08093ef000490813e080098902b5d4808266747000120803b03006d2c800604c440000632fd84002a04aee0000c080c03b001e18804208002c52c156480020461c0002a0970c1100001c807642a50004b20810bbb0021bc8366080042509a03080040800da303f168802a0805b9700f744808c080316d006734802246c9c80038d88128000a063dbc000c0806e9f018b3480482b78bc0056080010d2371c08030668560001608004a30435e4803c26ceec0002a89e7800300800be90175e8803a16db74007e081c46f0000a8803c08039b300c150806c080023b0d4e98801403fa30002a08017090014848018080d7fb0014cc807eb665d000106ebef000ae0803c1705e5e4800608114c500025880cc8f1b7000182ae0a0002ad49f7c005a,
  0x802813014e74806c06665401dc08037df01b2548028020d2400362e74c0000e9fdda4001c080094f0130ec80021d1568005858d9280050087ffbd000028814e01fddc05f03b26f4001c080419300048c8006080001f080059f078e29005a08126a700072c800e0867e8007e0801b6b09649480ba05df88001208002a5008dec803a063600001e0804223002c4c801208012b3057ae0800c08009ad010d8880360da2ec004a263458009a080183b006474805008055d9029ecc803c080039785deac80160aa070008043a4b0000a02b83c007802a45c00f0a2bc9400740802e3308e55c8054080350907b6d480063213d000109e85f004dc04eb68032a08003f50309c4814208000970196e0800c080115903d30880085570f8005e0801855000bc4801e0831ff70000c080180db1b00038080f60b004fa0800609f0740004056a9c0018,
  0x8008510140e4850a08067510009b88078080156b0041d88012080359b00feec80523e1ae0000808001010d39f080040803db5039df8801414fda0002e0800b513da16c803002bd64002008003f113397c80a0080585d0003fc800c08017ff00dfbc803008003a900d764800c020dfc0006116f88001808000fb08002a501108900448123b00028080157f004380806e01a2ac003401ddfc0008118604001e080289f01ad10803c01b1e8003c08000e5080011502e40100580838b1900015080ae222f0c006c5c097c006e080009508a5c08036b8ca14007e0824001000d4884ae3c5ff4020c08183f500020c8012080d10300014080ac22e7680008080018502b8b88012025ab4000c0fb32400040e6f7c009602d888002c9838f000068afd9c001208001c10183a0802e08009e3053e2c80240504cc008c0810be50019f48006080980b003778801827df18002e,
  0x8001bb08002dd039b5900500b3a97500000880180800dfd3bfd98802a1de294029e020d48037a454cac0028081ce4001208000898efb00804401ca9800900864f5700017880ee090801900002482ea6e46f800160801d1b000834803e5c6900002426f73800182e04d80064080017f075b40801e54189c001208002cf25a7608002080108714246c800608000b308003550688f10016080061f00d8cc807808001af920f7c8062080387100077080040800bcb008058807a08099f1007ccc81360807f5b000d68801eb10d2c00aa0807ba10017a8839471e35000b40800c950043f880680800bcf0069b8800a22f65c002c080153d17252c8066085fb1f0000a0807808b8a2f000050800c2b13380016057ec4000608007db032460801803f27000500807bb30056f0803a088b42700002482540309ec00d272c710002808005cf0258c08006a69e6c006c0804505004cd480920808d79001bb88126,
  0x80902500214880cc080045d01c47080aa020114007e4a4e8000d6088532b000024816e08005170064c8842208863f500001c80220802e850049b08044080f35f0002088046028f8c000e028e40007c3186a80020036d58002a089c2d100004c800a783d2000b6080580d00076480e408025bd07a6bc81e66fe0e0000c080029303b67880d61f5f2400600d53cc002a169c680024037f8000384ace10000658fcb4000a0805c0f00ab90815608005990101c4819217ad200240080bb270023a08212080050b053174803608041bd008dd08022178b2400140809c3500d894804808008210236cc8120dc142c004c080021d07c29c8006080007f02607080e61aae1400e8086569500018c806c02dd5c001808aabc00240801cf90390e4800e1135b8001808039cd00c358802a0bce94000408cf7c0068729a3c0042042f080040,
  0x207600008085d757000170800c08002a10165088148141198002401cc20024e08005ad04be5480062f1278001c05e8c0002a080040f047964800c0deec4005c4eb50400540805e4901f0b480be0789a800b0081195f0016d880280800eb9017ad8800e05f68400540800c6101af74803a40a970002605c0d4001e080792500ec98802a080017501183c804e081ab330003f88028080238f005a188014080273701f060800a08b3ea9000024806808f729b00004c81f0b9d63c01fe9a2ba0030e080006522e64c80589e5bcc00500806be10009bc80340800233022344801404a0ec000a0dda9000b40800bb92bedc881ec081810008a0e02a40002647fc8005808011390025f8800e624b14003603e3c0001e0808b210050fc802408030d1003efc801808002dd0052fc8018081ecf70019f4801608002e700a2f080060221dc00085846440016,
  0x814a470000c080141a3ff8000acb114400843a0d94000eab3be0000c4ea1d800665f33d404080805c290052b480725d006805aa2c3cdc0036084c3390001c8800208000a3183d24801c0803d7b00420c8006045f00001808004bd016650803c080028d45fbb880269538dc001804cd6c002e0800065599e80802a08000c108007eb012b95001a0800e17005338802a03a4e4001208006c526248080283b8770001886b800004e0807a0f0003fc806c061d7c001834dd3c000209c6e8004608009d90046ec803c08001a5080023302dd1500743129dc0066252b2000a2089d74004206eac800e42d5710015a08ecad7000054806e6d9a800024099cc8030c0801a171ed6608040080605f000ba0806c04af280008266588001c08006bb0e50808018031ad0009208000b30268dc804608507010003608018080076d08637080a8,
  0x87cc93000020804c0805a770002e8801e080009505f034802c08016e5030fdc801c03e27400324ac06800a23adfe4027c080023984418c802a8c9038007008014cb038cb8809c181d1001e21c111403960aaa40008e03b934007a678730008e0809acf00f174800e6e7c0800360514c4000a6c3708001203096c005402229c002422e8040044052cfc002a0802a4f000668800a0814f4500030c8048080043f00e4b4800c2c6d6c001408028d901244c809a1ead10003e08156590001f4801609124cb000018849a1488a4034c080e98300045c8072089fe8004a027c9400120802eb1000fa080820800be101622480480801a87007ee480240808c8f0006b4802a0801ca50a34d08026085f9ed000164801e0803df3001448801808019ab0008f8802e08008cb4cad3c8018bc304c0014556ad40012259220005808004eb0336f08018,
  0x98940020cc70b38043e080efdb0030ac82e8a07a4c0010080062f04ff74804808014bd07845c8014124bdc00780801a05005a448006080860f001858801e01d3cc000a08001f7203f8880900800161080178801415dff000289d9620006c080094d01dbc880aa8e78e4008e03c138000c0801fff024e408018080f661000570803c080065500a5a880a208000e3080011902349d0012080026985c470800c080017f08003b302cad90048082a7e10000a880800803bff0210e88012737734001608067cd0009d8805408001fd01d7308054080013d08002090b0a7902c67af6a4057408004cf08004eb008ea5002608b6d800ac066c3000140800067080023b0571d9008203534c001a08018b903e35080121cbbbc0024127d3c00540a903c007c33e004001e082c38000608004250e0bbc802a0800097073cf8803246768400460261d80012080de590017dc80023b71d0002808051890018608020,
  0xa03ec0004220c52c0020080258d032d5c803a080937300c108800c32e0b0005a5be30c008c056f2c009408132ad00045c80d80877b4900018c80740803a8700094c81fc0e44ec00e6081ecdd0014e0802403657800100802c17000ac880c008064f7003be880120800c6100378c8044080385f0013b48036080049d02ae60801005bc8000140809fc10038c880720807fc3000664803a647d00016809e9d00408080007f27a7a080200801181022220800a0caaf400145a90140054080094d042f34805a16d00800221c5dec00a20820f4d0000c0803008005d10467a080920800ce513ac2480520ce1a80080264f880054036e50002a32c4dc0132080048bc82288801810eaa8001805a3580016c6eea4004a810a2800960800f29036f7c800606d42000300801e01004a808028127ad0000212f7dc007008005f301001480c6,
  0x800b6f027c54804a9f59600010081b3ef000b4080620800dcd007fc4801008001fd00a16480960b2bf0009c0807597001c9880627fc72400360d4798002a40eb6c0010080b6db00021c80800814d5500068c80d20802353006ad0805e09084c00300829a7100012c802003e2cc0006080609d001708801041290800267128f4011e081e4c10013e0853c868cb8015008029bf000b488028080020b0ce988806007da7800300995580122515b84002a3e1200008208000d304c89c8002a1c7e8000c0804b0d000c20807603ba6c000801a4dc00160827f4d00013880800800295027088805a76096c000cd9e974001e080027700ab70800a05d8c4003c084a32d000144800c08071590076bc808a1e0cd8002601f7fc0058050c04004a7d63f801f6082b85300062482360879ec5000050801c0800175022d88800e02394400be,
  0x802531001ab8807a0dc6c400ee08005fb02d9d882c61c6f2400160800cbb0138f0821c2587680006082afa9000c8480384c61cc001843025c010e03fad002a407b6a8014608004271624fc801e08000bf2b6600803008014b101f660805208957df0000b4802c08345d100019c801c0800989017f7c801a0803f65012fc88006084bb410000ec800a0809241000a9880060801a3f0070bc805a40bbb8001e080065b011634804808052db00078c801208163750027d880300800dd50024d880140803b530017608042933f74000408029e90011dc817408003a1ce1d14803205efd8001e051be4004e08007bb001d5080700782d001b8449620000a02d2940044080832900d3dc801803605c0058080016f9488c482e40802ba3001004836a0b8c080008cfd2c800580397380008080172300beb88022137d3c00244656e400aa0802b8d013be8803c08af6370000208016,
  0x801445063b4080500816cf30000e0800c08010bb0081f8802808018b9001db8807808028030070c88006948cfc001432a0140066aabfd800340800d6900d6e08024,
]

theorem S0 : RSFrame.seg 52999864000000 52999864998052 0x410400000110500114004114104001515515555551155545114144154144155555555154515515154544555555445455554555555545515555455555505555555514155555555555455515515555554555555515155155155555555515554555555555455554515555555555555555515555555554555515515455554555555555514555555555514555555555555555555555555555555555554555555455555554555554555115515155555555555554545555555554555555555545555555554555555555555555555555155555155555515555555555555555155555555155555555555555555545555555555515555555555555555555555555555555545554554155555555555555555555555555555554555555555555555555555555555555545555555555555555555155555555555555555555555555555555555555555545555555555555555555555555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555515554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999863991808 0x0 D0 7654 = true := by decide +kernel

theorem F : RSFrame.finOK 52999864000000 52999865000000 52999864998052 0x410400000110500114004114104001515515555551155545114144154144155555555154515515154544555555445455554555555545515555455555505555555514155555555555455515515555554555555515155155155555555515554555555555455554515555555555555555515555555554555515515455554555555555514555555555514555555555555555555555555555555555554555555455555554555554555115515155555555555554545555555554555555555545555555554555555555555555555555155555155555515555555555555555155555555155555555555555555545555555555515555555555555555555555555555555545554554155555555555555555555555555555554555555555555555555555555555555545555555555555555555155555555555555555555555555555555555555555545555555555555555555555555555555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555515554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999864 * 1000000 ≤ n → n < 52999865 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999864000000 52999863991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999864 <= b) (hhi : b < 52999865) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999864 52999865 RSData.cov b hb hlo hhi
