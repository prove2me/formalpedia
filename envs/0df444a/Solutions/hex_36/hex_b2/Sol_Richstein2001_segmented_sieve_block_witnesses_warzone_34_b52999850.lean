-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999850
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:35.578331+00:00
-- url     : https://prove2.me/submissions/af68048d-fbda-484f-9fe8-0123888d7d4b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999850. Every even n in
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
  0x815d1b0004a081120c62ac01fa02dd1800c4080003b12e5808050310a60000c08011d1241f88801e203594002e17907002e407d9a80138080422f000c588036080486b000a6c804063edb400480448a4000c0800283006ef48032080de7d0002008046296f64000c6796740090053d3c002408020ab02451c82902d91dc01b00806cb300191c801ed2d0d8001603024c0018080737f000414801a08000f10d43a88006080ed2f0001cc807041cde4008c080076d00fa9c8016a2f3d8004208c088d00003c8012080a8d7009450807a01de34007808162df0011bc801e081897d0025d0805206eea40024029ebc001e0804d8d0129488018080619300178880480800115091698802401f680000808cba85000070804608001a505b524800c0800e2f15507c8044082ca7300052c802a0802c35001310800a0802f41003bc4800c02f87400300802cb302010c9636,
  0x879241000074805e08001c902e6e08050080005908000ad98060101020580fc001c093a14003c07617c010a0af77800ae0f9c5c002e080025f038e8086e61c52b4006c5d0cac000a0dc7b8002008002dd0091788004080031d00b88080260800fa7134524800a082f65d000060805a0800e9b28296c804ea8c2d00018024de0003c0e9ad8005a0800511020154801a2a7c4000045b6368006c0801a6b0031e080120d3a04005c0800a8b006fd48010022d7c00205d9c4c00300e02fc00340800053150dec805a297e58000c08018eb034f50804808002592e8f00803208004070061cc800a08003e5030fa8807e35201400020800c070325e8804c377730001808001af1c3ec0802a131ae40024080001735361cc01e0801d75015d3880e4080061f0ad9a0803204086400a608001bb0407108008080c4f1005020808405649800a80824d630000b88174,
  0x8038dd00d038809c08047ed023df080060816d7700249c80120b49c0000216677400a6084b70008c274a480066080c49d004b04804217292800348014200066384a74003c0800ce300374480300801a7d060edc801e08002a5008340800e05c7f403300802d43001874810c080051704361480de080007f0800119034531004e080060700953480600800dc903e8ec8026af2608003c0e3690009620edbc029a083d3610000708028080184d00c1e08074080f19300240880c40ea6f0006208017b30636d4806608005150800551008a21001608041cb025584805a0663c0003e08004ff2c4eec80820818f9d0000c080120800a3d004d04800cad1774003602e27800723335040206080078b00327880c057f4280280b0419800e40800c250f5460803008004eb2be480802408018ad07da1880500801459001078800a0cf024005a0805e570022508062080317f00b8ac8094080008b65c3f48044,
  0x800e59002b84802a080019110670080240801cb700588880062598d4003aac75c800323824240012080632f0095b0803098aaf0000c17c8e8002a08005fb120b3c803a62a75000440254f8006401ba200108081e38f0018f081106710300004080ab1900445880201166d8027a93395401e80801c4b03f7348196080b40d000a98803207a95c003406defc020608059210055608060ac32200024080043f18de688094080db6b0027308006da05ec001a03ddb0000a1ba224003ccdea74003208001af00ed8080180759b0001c080c8530001f880123073d4005008001c1129314803a08001e70275a0803202da6c006609a5b0008e081563d0030cc8026080179b00e2b880780c22b802ac023c0000f0076e20009aab67bc012e0800a3d00ea1080ea08488e7000274825e100001143d0008046080002982107c8066,
  0x8191170017f4801e080035b0e9310800e5647040010080254300aca4806e6bc9780010134358001e080b15b002f34804a08003b3070bc8803408013d9005dc0806603d494001e0800e8f506178800208e7d1300001c803008b5dcf000074800a4dcac000080f27b000787612400094036618000e08015f700825480c61d515001b6037ad400cc080e879002bb486f6034d8000583bf250003e0824c4f000274801002ac240012427b900002081517f0008848016280020004206b91c0006080930b00021080541a6748002a3c5244000c080160f03b9dc8030080465d000564806e0cc100002a2322a4001e326210002408005ad003608800cc464900028139d4000840838e3d00004881eca5ebe002e80805957005f7080ae02da74005c080c07f0008148292041448012008009853f05e880ea08883cd0001448038,
  0x4b000017a336714006608000b308003f1014641006e08013810058fc807c574fec003cdaba64004abbb82000060805a130068bc801e080b2d30002988046a910c4001e083e42b000090801a07c22c0018134054001c168624002a08002cf0800481018721000608155890030848036184cf8019894822804ec3d9ce0005008aed8d00004080120862cc00220800eb9002718806e02ff7400be0807ded002b808008080388f06e6b080480800617873620801008003b310a7c0800803e9b00096080c72d0002b4800c12076400ea08039cd03d35880300800c616a9358800a080024b041b4480260800f4f0f9e9880281d242800960800949018f9c809608000b508000fb068011000e36f46c000a0800a1f00ab00801e08002330337448026085540f0000588006085eb8300007c801e0801051001910839454a548036c5e85d0029c1c53c8000a9fe4fc003802b2040004,
  0x80213505c490800e0800277075614800a026940000808176390001708034080163d003fa8809002e218008408029210005a0813e039cb402f01367e400480811b370002d48052047af000420807ea7001644801e0800955724e30807a08001df556594806605255001de0803d1b0007ec80028971d000cc0809d55003e388016d10a2400080251cc00900818afd00010c808e059f400018081070b0002708108584400009212822400605a0d94014807a70c004832adec02f632a1d000640802beb0005b8822e01c32c0030080033d01f56c80680804d8d00c61c8016078cf00026446054000c3a0424007c122e4400568d1c28012a08553730000e4803806dd0c0048080b48b00788c821024242c00a61c3758001abd34cc008408042910075ac806a08000c5080013903295900680800071289f4881320f388c0142,
  0x801b9d00fc6c807a055238000c02899000c6080326300070483660801da50017d880700801669006858800603dc5c002608010a300d960825808035c3000850829808025810030008044080280d0368f880340800259153b10805038c650003408007370046688006068a240012105168002a082334b00030c800222378000600f3ec0000a1883c4006e08002f9008b3080480818b65000dc0801e0800905002e7c801c367a4c00363a66e00212080636700103481f2343bb8003a06f624007a0c3b9003ae0802bcd04b92c806a080059301a9408006080096b2829e4804e080018d626f58804862b008006270549c002404a4ec003408001fd961be4803c058c140012082e46b0000a880202c4548008e3388740038081436f0005fc804c080057700312c80c80e7f940132080014ba8cbe0808e0800e1d14ef8c8024038994001e080150b1b04808048,
  0x24c6000900800011080003d10cbc100b608005db02cb34808a083ad2f00004080a60642b4005a0800151080024b023941014487a5a8001a0805fe3005e9480482932cc00460820a4f0000788350d846d801a80669a8006c3ce2e0004e0800ddb002844801aac53b0004208005bf01ecbc800a080fa9d000168804a0831e2b000754802e08de28004e04a5d400200a9114003c08015c10952cc804008015250019ec802608013f914793880661b9dac001c08000e31401b480021d3020004008060ad019020800208077590153c4807608005ad00b0d08042080136d16934481aa0805a9d0013388270a36c9803f608214970005f4800c306f24003e2529b800100838ba50002e880aa081fc33000e548042055600004e1399b400060800493793c488006080c7e1000c7c80ea08307450001a8807247d82c00889103ec003c08069f700969c80020800d03010dd8801608010873273e48030,
  0x800337111210803008035bd04c3b0800e0802b7b000e6c800a08009d9197880826a04d91c038008008f5007004801608000fb06b5808032247ad4002808039cd07407c801e080003d065130807202a6b400da080010708001eb08bd99002e0804333000e7c800206abf8002a080341b0017748052d207200008080ac61000290801e0814ca70037ac803a0655e0001edb9bc400500807b550010f4800a080022d0800649008f71001e15acd4003001e8c4000e0816a77000698806cb9eba000120bc799300000480e80800b3f00e8bc800e0803c1f025db080a008001c108002810207f1004208000ef08001750d45bd004401ad640016080228506e9888032081b9d7001324801c08000b301a10c806ead38a000700e808001ce0800b5186e3ec8048085a34f00024c83b008005fb027cc4811e08a81270000488014569b70003a26d42c002628a050007808000ef08003c70209e10046080049d00c6fc800208003a106fc5081020802309007fe48076,
  0x392dc00020800727002968802209ea19b00000c80780820ad3000fe480120807d8f00414080120800af106129c80500802fab01570c815c0803775003f8c82dc03c08c001c080051100f5f4801a0ac720009a8bd004002a080480102cf8880d208005810f94d4817005e82c0264080153d004bdc80523e9b980084049ce00018038970005434fb78002a074394004408017c900e24c803a01f518001e080222100ec7c807208005650dc5d8801207239c002a0800287080069d0068a10008bbd1700052071cf4001e080010102d570806c597138003c08000c11cd0a080060801c8d0091bc802a080080f002940801e080006104f2cc802070e8fc006a08009255e8e10802c2a5cc8000605b79c000a0802dc5003bb8802a382584006e75483800520801db3070b248024176f64001a01a0a80060052c880066080510d00988c81980824ecb000064826e,
  0x81b60b000660805a831b7c0014080217d05caf481de08014e3002688803e0800c5f00cc1480122f6af8002e3c5a9c008408006d3009eac80020800dd3004b40810c08066290183a8801e0800be900ecf480cc080c9b5000354800608001cd00a57880cc0800bdd002130820c0de6b8001e39ecb400a20813caf000578800c28a80001b0a35e20001069f7800120083da410000c080b608011c5010f0480120920433000010806a1bdc8c00ce080002510d9c080fa048684016a08019150058b8800a19abec00062055d8001e08076db003b64802004b44c000a08041bd0065b880fe01ad7c03b4080118303b68482d002306c004e0801a050309f880120287740024835f9400068f0e3000400800b89087f90801e05dfe4002c037484002808008e10d55f480de0766b0003e068654002e0d690800421fbaa40036080f42b002d488096,
  0x2a520007e080069d1a319480060804b77000988801c033de0000c080001d08006fd0abd39003008038d5000468800c61d910002016a570006408889d3000108802404638000d45fd098000422f410003008004d500543080e40801acf000f7880a208005b300479482d2084efef000040809c0b8bc8011208000c508000ef021c6d012c7309a400260800d870201408066080a72d0003a4802408003b301d4ac8012080028d00b818805a080010d0d4f2c804008016af008c7c804808e644007e0820f9300016880c208006170036d481a2080001f6f60008042a82f34000e080669b000920800c0800dfd0cb848801208106c7000134801003998400a41fb52c011e02dd80010a0ed4c40300211b34004e01c610001698d75c0050080aefd0007548010b87304025444d884001c0801bd700180c80389b5d14002e08087b3006af8800e088b5e500001c807074492400ae,
  0x1d1944009004aa8c0028357c54000c08077710026348020b6a25c00d00901140320082badd000064800a0804879000618801416d7d0008a0e5ad4001e080010d02ca20807c08002f5058e48801208000bf0e543480540f9084001a089bb790000c8801c0801139093ed082460754a40032080ef9b00014080220800f4f0055bc807809eba400365419e0001402ca080010080614b0123d880240801e95006090803602cd8400420389a00050080035f0091008066080017b016784807001aed400126b127000b0080f7b100095080ba01f8ac001e03abe00064080634f00046880447be7d000840803e2902c9d880a80250d80066215a94018c0810765004c7c825208019b10b9ed080ee08532cf00006c815e08003cb0204c8816e06781c01869735d0001e03583c0010c370d40054084ffaf00039c8066a6cf200080,
  0x802e2d01c4bc804025fbb4005a3dc3c8009c08003fd301740802c2dff98003c080040f0d0c9081180800d4f053c408008082782f00031080100808735001170809005c91000780f1800001e68dc6c004e081b5f9000e8880780800dbd022128810827a84803a8080002908000671e1ba900f207703c001e0ef0c8003c16fb4000a0080927d007b00800808b6345000050803c085b1d7000118800a080123100b16c8030080011900e2ec801a08012970021b0802e08006cd178af4800e72423800060826dc10000dc8054c380e4016e080001f56bfa881080800425006b18800404c5f000c00b2c500026080a98b007a8480400800095040be480066057a8000e0815ac300046480b20800191015978805c0800751003d6080100800409111300801a0801279097354806a080040fc0ece88054080f18d0006f0806e13008400584c53cc00c0080ac2700513c803608008bf019cc880606789180302,
  0x5bd9c00180800da31057dc800a3af530001203c234000216ceb800060b6fe40030048fac00100800dd502d5948006080055700b6d0802008297a30000708012080009508001f303ac3d0028126eac002a7affb8004208002b308005cb00d86d00740802dc702d2cc80d608f1979000030803c080005908000713ee5790146080006502d70481ea08008410c18d880309009a8008a01feb4018011222402fc08556eb00007c803608e6e9f000020803c080616f0016d8800a08039bb00045c801a082d48b0000e080481ef910001c08028310034988036080458f000ccc806201f3d8000a080044900ba5480120802ff9010fb0809808000a70800139031101003a0815da9000c2480e608014d5019340803c0800fd3001078818c084a4190000708028080ab71003ba085b808001911b8f10805c052198003c512fc0007c0815c650001988080021d4800061001fc00048910b4001e7d03b80012080302300aadc8014,
  0x4b4e0003010000651e5580806c60b14800d410820000307f2920005e08042dd04cbfc803002874c00b60802f7d005b48804008001cd01c668803c08001d31256a0801e1313dc0002025760001868b81000180801ebb111f80802a08000e3567a84802810287c00180804c210036cc808a0804997003be880600802ddf006eb8813a0802b6f05908c82d6080021d044eb883540800647304670821608000e30244e480580800dff00687c80380f0cac0052091aa000180801181000cf0801408034550139d8807c0855b230001b0800c0800d850c5e6880020797a4001608001eb0db9a880e406bf40003e080258d0a348c8088ce29bc000e2e242800280802ff50033d8801403cee00004080abfd00460880241ab9b000060f8e440026080010d00d5f8800a0800e5734bf3c80f208003f5033e00802a08c9cc100005c80acc30984019a94e92005320243cc0164,
  0x4ae368003e085bd4500002c80280400140014211a1400460a9ab8001a7d5c4c00100828a1100006c8030084665d000084808a08003fb080044500f0f1000846fee0004808003977839d0804618fbdc00260301b80040412608002607493c00340988bc00d2156ea0000854ffb005f20801e1300609c80f608005f3147240808c0804e350002d880525e04ac004874505c004208003c708007bb004ef10024078108004e08029c3029124810e0870b3b000090801a080279d022b4c805a0867280018083a681000698803c031120003c110ac8001e08088cf000494801008000e3ca4cf4801a08363470004788012084f82900020c801e0800aed045398804208034910015c4800c080005308001a50872bd00040803ea1003024801817f874005c0800f3113abb4804e348d90030c08007790a89b8847449c390000a0804bf100fa44806602427000d208008050254f48036,
  0x106d58000c080060db111a080560f8df4002a080065505b1e080120809f7d000c44804608008f50267f080ae0807e35001494802c080f30b0003dc800608014b10029f0802e0804897023fdc805008029e302330c80485a10dc003c06d70c001c02c4fc002aa6c620002008051490287e0804c0801ad5001e7881580826749000b3880760973e6100000c817408b007500002480cc08325df00039c845c09fe4c01c81f33bc000e080018d01e4e8801805dbf800180807a2300d89880120800b3f00698c803c080118d18ac04800c691804004e080762d000fc8808408009eb44f35080e2b6064c001857537c00120800b230030488054080223902bbf08008041740002a0334540064081731b00174c80061f3d58002a0804c0f0007148026080594b029b588036033a1c0748054504000c081e97f0001a480180df8840006097608000802346800240878a0d0000d0804c,
  0x8e0ec700001080160204cc0072028680000808a8c590000b080820800ab50186cc8020b0c33c0078080024b014614804e072820003c043538001e854614003004252c003a0897f1f000018802a0813d8d003354822a114f70003a2889fc04ee080187d03e0e082200802fb3045ea080b60800f5900240480340816bfb00015c802406243c000c4e63e40054085134f00009c801e08036590004688038080c9df0004d8807054eec8000808004eb02c3a880300801e0b000bf88004175800004e17082c0008080220f0e524c802e2873b8002c030b20001008786430001808018088fd07000090806e08000e9025894804602f9e8007a03427400ca08029e9000a2080980814a13002ed0854408000f10107b8812803a91800e80824b87000348800233aa0c00782dc664000a042a8000200854d8d0000408064080443f00aa8880c633d11c005a,
  0x6e8b14002408069d300b7ec80160804445000bb8801ec490140008ab1c940054080ba5f0014e4800c08005111ab02480b84f1ed4002a03d518006e08002e3118f3c800c0815841000274806a08001b1080025900e911016808013ff004c208068082fa1f00011080460803e770298bc801a526630003602a53c03a008001d30080ac82ac84917401040800bc390d45c8028080bd40014b1da5c003a665bc8004278a95c004804c734003208010510042e0801604200c0038395cfc000c08053fb02be1c8034067d9400ec21430c00660806f790004608058080064700a8308002080033d0800a490046b5001c08001af28932c801a080080f019d808010080615b00b9a080ea080e90b000414814a0803be30102a8841608bf4c016608043b50015008020083378b0001408022080011b1f122c808c080637f000fec80429c4820001608000c103561c803e0819769000748802e148f5c0026,
  0x84f0eb00010c800c0d2e74003a08001bb00a5c080c2965efc034808020b10017b484b60217c000280802b3f000630808c0801979005b7880280802ed30005e880360800aab0b2884801245c798003c08003a104ce00803c07b0480018080546d00538880ce4c499c001c58356c00023a8680002a08009ef0874f480340a55ac007e0800191080020b03dba9001e0b589c002608018f500be40804c0803feb04fe78802c0800f4717e810800c305228001e080f0f10060a4803024308c00a0147dd400320800bcb006998801e3ff6a40088a11b6401c20823d950007c8816405d520001c0800a9305f658800c08384310000f0802002dbb000a8068d80000a08949e700003c804a06e4680280080248502f298843e080ca5500666c80120818e450004988014c0d3300006094d8c003a0801f9100a950803e4275a400060802d07063268803602e9940030,
  0x809bf9004320800e0801a21015664800c0804061011cec801808005db0056e4801808000c7031c4c8006080277701f3c0806a1fe29400080826a010003648034080035f0085d4802c0808ddf004bc48072021898002a0e22ac000a08001f75af4b080324ba83400342f37cc00260fde5800a2093da410000348106074da8001a0800f0d4836f480641ed8540002080066506f2f8800c080024b185d708018180620007e085bc1900007c806a0800151050910818e780764045a082521d000600800c058428002608002412da43c806a082223d00028881820800d1f00c02c816c08000830317c480745ff7f4000a1738500042044fac00185ebdec00380246440070080010787f5f48012080a45700e538802c01a6500030438b30007001c530008a18870c00380babd07000004802a0a7288000c08000e508001af0151c1003c01d638003008da6b3000028804e,
  0x8011fb104ce0802e01a8a400a208003b90160808020144440001210faa4003004413400040800985002034801e035928000808093430001b880160836a63000084803c1bdb6c007808072ef00635480f62ac9d801e008c7a2f0000188032b90f6c0088027d7400780db9e4015c08013d53245dc8056080067f0309e0842608001df9c98848040080015b0560348036080ba7f009468805013ca0800280800e2f0289f8804a02f8c40012083097f000280802808006110be410803eb7b02c003c080124701498c80305c99b400220800647003af8809e0802f5708c3cc804804594c001026819400082bd35c003c082b0c1000124802408034130006bc80280283bc00261c43c0012a080191b0312cc8014080009d03ec74802a08001eb013610806a08ff6400d80803e0f00168c84e0080052f0dba44808a08b21d5000078804e1f45bc034208127bd000828800c,
  0x48455c005a08000c508002330155490040b4a1880068198a7800ca0805dd300071480b4080473500f66c805452ee0401dc0403cc02ca0803983010aa8828e0808cb10010ac80460883800056350eb4002208019fd021ff0801e08081050157ec8012ba27f00050080032b00c0d0805e9cce4c011c1d9bf400a206d08800702210e8001a320df400282bd844002ad421a000300804297008040800e0800f250a4084800c080775d00ec24805808019990020f4801e08004fd04d220800616f6a40068080782b00aad4802402ee04002e08000c5013f20804e586b6c002a080085f1adf3080060acb84001253da800066080121f0e4e1c812608001c9021f7882d02976780042083cd6f00003c800c08002f5d65ec4805a5608f800a20805ad300bf64800ea9f73802a0080016700e3a88162049774012c06896c002e081ea450005a08020,
  0xf6bbc001208016e5002108803c0802b4f005210804c082db2d0000d880240801a6b074310802a09ef88f00000c8014029c8c004831dd1c009008004552767648040080803f0003cc80da080094d2ab890814240a5bc00ce2d82300376b7b7b401f20801147035460801208004fd5e1eec806e01c2a000040b9dd8006008001af508bd8800e080c06500074c800a080185501339880600800f590083b8804a0800f07094a24803a080ef45000120800c0825cd9000738800e080253100de5c803608004bd01e1c080de080a3e7000e5c801208007730069e0802a05336c00b4024b14033010aaf4042617fac800a808178cd00057880280800f170047b8801e080174106d9d48018968ab4001e080015108002a107ad310014094f58003a0800e7d0039cc800808006cd14a9ec80301c1c44003608014d50018f8806a0861ba300006c8060080aaab000204804a0803ed70005b0804608000c10800133012b95005a0de510001a,
  0x8001c9050c98802204b354000e0803215012ec88082080042d3f4f2c807a0b2fa000ae08722330000ec80060802fb306eb888010044e0800080819643001a78809a0800259080cf480120801871008bb0802a2ee114015e5a1b20017a73632401c60805b8701242082e2080006508001d306daad014c080118d015f74801008034690107ac800e080392302531880102f50f8008608004bd013a3c8036b4d3d000ba0895525000074804e08047bf000a60805a08000c105a214803a493d88001e08000e3021624804e0b1ae0003e080134f12549480ac0800265008fdc80120801de1016c38800c08a22cf000030812c0839997000108803206bd440076080ae4d002f5880180801bf7009b8880ce0800f290066bc80a21ffe58002808204eb0002e88134083d78f0000a0838e16310401d60800199012958804608012c1002d3c80120801597327258804208006a3005e5c805a08001f3795930809e762d1c00c4072d140020,
  0x470f400203761d4004298cd50003c09f601300000880b4084748f0001f08040087532f000030815e0802f7d077ef480165f9f28002c0c2bd001422c2a0403fe081cde70000d0800c8d3ff8004201b1ac00122b4590001004e7b000080800287026f00802e3ed08400d2080e197001b00808c0ed08801c6ad4bf400380804d5100113c803408016cf0739ec801423debc0046207c9000140814543000de880d00800827002088802c0801a1100f67080160803eff01c3ec801e08111670001f880120804801001224804202496000560bc224001808021d70b477c81321183a0006a08f768100003c80724643e8003802d1b8012a08038e30006fc834207caa0003008003d1222900800e080100f039a9c804c08024dd001a7c80440fadbc00ac08002b39575f48050080020b00f35c80d00815c9500045c81b8080aef5001a8c8010868efc0032,
  0x80031324eb5081460804bf100528480420805cbf0094c080dc91cf08003008000830800167052639001a03481c000408006854669d4808c08004bd02f90c804608002571fd6b8802a080201100074480440804f75032aa48028083433d0000548050ce8ffc0084080008908000f12ca7f50018121094003a080002919e2d08080080007f0b2390800a0aa9c4000c292d4c027208004190a81408022404dfc0008081c6f70008d48022098f815000018801e2249ac00e4039b1c001a47c810003408001df32368880080806e750017c880ba08086cf00022c809c3857840502300c4801204112e8001e080521300bacc807a4ab858000c01f94000180438b0000c08017e9000f288018080c34f0055888036080112d0190f4802208d4f800560f5324000a927fa8000209adb83000014800a08000fb08001fd0189c1002a0ca8e400620b4668003a07994401a403bdfc000c,
  0x48ee2800c602750c016831d9240028080164f12ef64800e08218ed0000708010024690004808002ab08d72081044cd12801441014700162086148d00009480362e8320004613f404002a0802add00714080780804e35000330801819ae200006080cb290001d4801e02d9180030081d1c1001c0880060fbeec00a295779800cc0346b00320082e967000290803c0dddf8005401db10002808017b900ace0800c0807d03000e88801e08000bf1561d4807a02652800100837f5d00010880563668b4015c01fe2c006c0bcdf400d0080154900924c8018080118d00777c80ec2747240070081f55b0007bc8102157e90006838ab60006c466dd80112bb1b140044080f769000d54804c080302906b67c8050082fb0d000a24805e069198003c080004f064ad0806e0800e1d0034c480e2038490018884a1c00238,
  0xceea400600812d730000fc803610eea0000c0801ec518d1e880180f15d8005402295000189d77000042162c24003e0800aab0050008076b5a28c0018080002508001153b157d0032080281f016880802a08a82270000c4801008009d9001734801e86367000d20819db3002454802608003b336d060800c0800a670effd88058080147505452882580a52b800a408087710005e08042080afb700079c8040349e84011a08001a502f118826a2ad47c01aa13cbc0021cd7293800a208df5400320807a59000be0800c1ba948000c0ab1900018045080001e08020c502b58c800a0801241002c70803e32d0ac0018085b44d00003480d819765c004679d9e800ea080016126c61c80bc16f994015c08003f5004b1480360800fd30026688060b46bf8003c080101f000fa0800c08034e10888f880288e7328005a080bd6b00089480b6080118102b9b88060,
  0x800101080015b029f4101044cb9680004022b300080080e8930001d080240d5fc800ac6841b0010222074c00d808000b305315480cc07e8640020080a3a50019648096a4e2280004267930003804c9a00016026664005c08012d1000cec8022080062b1fd4188002080b79500033480d6266d4801220806f0d0088e480ea08000830884b08282080c3ad0076ac8102080006d0800097345ad9003c080020b020230812608d47c0030080cd6300076c81d8472ac400121864b0000e080478304995480100800cc7002d3c800c08000832454cc804408003c70c718c800a19b900000e036f8c002208011d10db2a0802408000a718aa5880c641d84c0014080007104e5b4822ec5771800361424ec003a08023f3001578800c080007f08001cd065a3100600845c7f0000f08036a8fccc0030bbcb9c0012080015d1d82608020080015b0e852080d255d5cc051006be6c0028,
  0x80055d00433880740806647001be0825820ebb0012c08000c712d258804241269400041262ac00d807776c00120800ce588c0688042080148d0346448002080087113f33080400800d2d001d708024717d98003c08040db000870803c08103cd004b78802601c1e4005407099c003409096c0030046ee4001410e044001e6728d8055c0801169057960801226bd7c000608008f90a8030801e060da40054080063d0df9d4801e63fed00024080099bd67688805a4225a400a2080127d226050805407ac28000611ed4c0032a7c8a800300801567078c2880ba08189ef0000ac805e0800c6100a6c8801a0822e3b000ae4803007075c00100489fc003608000fb0800139028e79002611c86c00e40808e7f0008b4802e0cf6a800180d12c800d4080006b08001610f49c100122cc7f4056472dd84000402e1f400a808008e912b844801e,
  0x2837f000be08024f7108b64810201f290025408004250b5ac880f40800151080015d010f8100c809f6f81000010801eada85c005a50000026fae98c23e2f028c003008002590536c480020804efb0327e0803a0800fef016fbc804e21bd90010a46e214001010acac00180800e350f3abc802c0800a210aa38c803437b50400120800d1300463880fe4744b400123a1a88000c08005ad91135081a40242680436027bdc003208df3b700002880040803ad5000450801208008ad007434802a04c8480012095f601000024804e080139301b6488050059c1800360d808c00461471e000602068e00008080074f4a8af0805a042ac4002a080026b034be880700801f51011c58800208007eb04afe4803602a7b80018080b17f001aa8800a06ac74007e12ebf8003c0802273020dc0803c0800e5722a838801e0802c0f0c79148090092a84003c08000a71b7ecc8096,
  0x180000b22bd20c0ae0840f690000e480b4bb4f1c00566ae5f000a80800ce50017e0824a080099b0fceac824c080251300c78c82100f9984001e080013d080093500bb09001212e8bc0038080017f17b54480062ee578004808000a308000b3103e09001e02eb5c0048081544f0001ac801808064f10002ec802401b91400064265080072080030101586c80fa080003b08001a50984c100780801fe108b710828402aa78001608533990001a480140770ec0094080023b10ee34808c0cc8d400283fef7c000e257fa800300b6468001e080048b0177dc80040344ac0032083e5ff000040833c0451b80174037ba000d81d7950007815c5c000462419a400120804d41023970800e01d794003a080010700f0008030080016f9bca608002dbf844000a0804f0900403880120801df500357c806008007b500852c80067fa9b800145b76b0007850e8800078,
  0x8869b300006c81f408024bb00112c833a0941100026080055100f02c8006080110b0149988018080074b03a0b8804607f23c003e3c0e60008e08009490019d4803e11822800c60807cd500086c80c6080002f0659f0818a239a0c0044080044543f71480100805cc90006fc807208016e10b745080780caf20002618dea400a008008230b0bbc802c0802485022cac806a080821501123880369c2d84008008006a100f25480ca0800c9d06ebf88114080014b0468c083cc17fd78002408005ad083be0800e323f440028080371b003b0480200f7a74007808608f900013c80240802803000e9c806c0800a61098b54818609d394d00000881ea139a7c00140800da300124c80fc08003fb0087dc801e0838ec90000c8801608003972bbf3c80bc08032ed025cc4800c0859b5d00004c801c080e951000ce4804810f8fc0020aae354005e2b42980018080917b0104b8801a039b74001808028ed00f4f4803a,
  0x802bf3001e40807c344118032008bd841000058802e04a6f40038080082936896c80240800ce3017ee480720803d4300275080100fa9b000260800f0d0081ac803c080082309fd4c81da089af190000688016062814000608032770099c080f076e4e0028408020ef012088819807f9780012084227d0000dc80340952fa100000c80240850977000084802a08007cdc9d38080304105e0002c080135d000bc880705c20c80018080036d004a2880687d289802d60823bd50010ac807015138c0014080009516c6dc802a080262702f3608010080031d085bc0801ec4ddb4004266ff00000e08001eb00bcec801008068ed003d748024080e003001734815c08004c1015bdc804208007eb0636c0815c37fdb800d85157d8000c092f40005015f860007608000e308001d30889bd0092033d90000a0752dc018e0800cb53fcd6080120809a4b00e2048036080269b104e30803a080038b08008e10045550048,
  0x800d87008ce0816e0878115000034820201ea8001102b3360031edc98f40052080002f5e4e8080083b3a5000460800779002a848020156094001c0800ae70511148054080008907a2a4800c0804e8b00222c800608447350001e080081a6d7000220800407c7c5248008161944003a13ff680038080240b002108801c08000ad0152a080807c8b200016080d3150001ec8066968e3800c8b2008802580802cff0bcbe8830008001f30990088010b30c28003c4e3ff000b0084ef0d00007082a67305a400300800b89704eb480040805107017bbc80240803f8b00fbf4803e08d4b800460f8ea4008c0804609000cf4802e080281f03bb988006093f540012080189d042318808c30a4f00010080121f03c7b0801e14a684000c080177b0466a4800816a5b400400c4bcc0042129b28006608997c006c0803a1f06384c8048080016f06956480da,
  0x8054d10003a484680800a3d004cf482bc06d7f40012080012506751880ba0808065007ee4800e080031d75c698809c0809355000df08018232360002a20cf24003a08002ab01a6b8801408096d1007eb080040800c0706e4a88062084c82500008c800a0800b2d012390807a2122fc0070082d7870001748026081a30f0009508012080159b01500480760ba420001e02c274016e08000f12c48e88132080004303dd4c841ab15df002e4080b7a900b338803608019c7025654802408029f301d2f4803008b77bd00004c8022085a773000090800c0800cb3059c88801e080178d127f748008a578f400105e15a4000e08007b5090cd08048080161301dea0806050a6e000462e4604002c100007104d08c80220802851083028805c113140004808002a5240070801608021c7016e248008311d6400349a7604002c06b5cc00e20800097080036d03087100c6634a04007a0801f511356708004163ae80104,
  0xb3a9c005c59066c002e3208b0028a080ddbf000184802408003df7c24c4806c0800a990155148012080049d01f1a881180800f256837d880180566e80006090e0d100003c805008007ed32ac9480540617a4007c08022f701df94800608025f9022e60800edc6a8c00c408018d919d7e48050020804007834bff40352080864d011cb8804e0800347005cac802008021a1000914816c08130d90000fc80500800f470084a4810008002e3097344821209683eb0000108024080023b0800905006f690012080130709d0cc808e05a168006ede0f94008208005cf1bd398805008e5e9b0000288018086c75d000068804c080008b01fe00801e08002a121ef1c80440872ab7000164802229233800781001b8003001b828003231c57c0030539f0c00e21b8ee0001208003b336258c80c608018850da7f080020803c4305341480120802921001a68803403996000a8047c70004a32cc14015c,
  0xcb636c00ae31c4d800a00800419056f58808cb4e900002e370c440012080217d0019808068080dca9000170801e031fdc000a0800259053a6080140800e590027f8802e0804d810046bc803c0800b1b00152480020803c0d00352080d2080534b015bbc8004080f21b005fac801208f396d000030804408008ad288e0880d239acc400b208001a507f500806e2ca19c007e3a66d8008208002abda1444801e0803a63000a0880540805227035f40805408000bf6406f8845c080006b08000b506ace10018026550035c033968000c043de000602856e0000c0a9586b00000880344d06a0009216fa4400160803635022d70803c4cd748008008a2c800283d34e8001e08227f50005dc80685f6ca40018421a2c000608008bf00c64080b2127d6400a20806c8f00265880080804b490156b8806015dc2800244bd180001806ab7000c408000ef08002870612190042,
  0x2cc1a80014037d2000341f255800664293e400120329280092080620900b9a480ca4da03001a60cdafc00583e295c0044080ee67006cdc817e080008b0476d083b608053f50015a480761c5e280020080147117d60880b8080835d00094880ba0d9b84006c08085eb0002348086053ab0006c08003a100728880120804a8f006074801808017e1003b84803c080244106b2cc80460800029086ac0803c080005308002f50c31c9005608002810184cc80400805e45017f7c81d6080815300275080280801e070082e080f203082402e00800755001f2c801208002cf0cdbd880b00433a801f22ca8b4006a08006c50f3240803e030c8c000c08035090004fc80060b3f2000160ef7cc000c080fa6d0000e480620805b87001978804608017632012dc806ccada540006089f1b100004880360812f35000da48018080722f00e2ec804402be44017a107b70008e0802d3b0779348320,
  0x80025f00800080044bf0480020045928004e048e5c00100800305aac43c80f60800b9b0a1d90811606fd540136081dacb000b288042088d4030000248032080beb10002b0800a0802b4f002cf480720be21800200201b800240800251016d50802a0800ce3049d5c80420808ebd00d11883de08003712060ec80e8a6811400d208000bf027fd880e408022a300cb40806069a98000420cc54c00201f7a8c0016d0ac70000804148000101ae8600086083aed300028480a8080042509d77480f408039bb0006b4807808e2e4014603976001f23c0d54002205e7e800080b89e8012c06f3b0017a08032ad045134811495a7fc002e696798000c08041bd007680805608010bb00a8dc806008005e701fad4815008007370082648058080092f003f2480180809de70001ec801e02e6c8004247c9f400188552f400380817f0900176c8016,
  0x804e95000b68802a14e96c003408006fd92b2848018082529500006c80062450a0000613cdc400f89693dc00a60877c8000e104a04000c0804255007904807808621fd000064810687c228006e081164500367c811e0800b3f10ab508320181390004001d4f0002408007c9041aa880203b616801deac0c4401742a3a14004477aeb4000402501400020d8cb0000608018d90fa60480220800065080015111ac01003c080008b51a2d88018080166f0335e8801a08031ff000bec806c02a58c004854251c0082080993b000678806004db9800b40c369000e6080832d0001cc80520806ca10124e0805c080bd1900185880240972200046d0c71c00e61bac8802b60801d890067a4840a142c28001806af28000608029a7000fd48016095a60000208040a3016da4804c08188c500225c8114227934000854610c0006,
  0x960e7f000024805a080010108003350247e100a208005ab0034bc80f2080686900081881e60a883c0070080136d034a1c801e0800cbb0037508032080097101fedc807058601400086e0384002226d9a80006293934003c08020630020948008368bf400403c11ac00241b32ac039e08016971882a082d417b638004a049b2c00060da738000605d25c0010080003d080013d0e946d003c08031a90015cc803203ead0005817c3a0004a080582b01135480300666d40016180000b4b8a00827629480401160a6bf8000a08001fd9364bc806606afc8015e0800a9fd522ac80dc0801e3d084174802602ef1800b80801bc5020358803c080022d006c60808647b1bc004c3152c400e0a29c44000c045f74003601b56800300831c850003c8801008002b3058a58804a0814bff000f2c80a00800a313634748302a9ce20009408002955b23188050,
  0x2fd5bc002208004a9033c9080960801ad700ddac801a0801c8b01a0f08022023fc4003e080006b1f9cd08052020bec001208002a53027a88018020b68003c0800bb9039c0080180800f4f001230802c0801319002888811a0801af301adf480b40813f6d0036f4803a29ff58002a0805c6f0005948038080008b024acc80046136bc0032080121d02e31880d20801f4b00113c80a0083d7a10003cc80360809faf000af8801a535a1400ae080226300236880f4462090001e085c06500024c801208000ef1e1590806c827688004208001af08001df01ce3d00780804bf700066c80ce0295b800a808001912c357880420855a150001b4804601b798006c080289f0d1c70816a08573e50000a480360c7370005e07e0e4006ea6d8180030882e0803360c396bb0000048174030704006a0801e0102481080360809b6f000e648006080e77f0006188008767f480078080227f01d4288052081ac0b00012c8030,
  0x80071345b9b4806c0dcb04004e0b09d80082080605f01cc5c80020801273007e40801e0800d4f002fbc800c4054dc007e8bba10007e0777bc004e03e9f800e208003130177e4819a08032ed006ee080280800943007230807a08000c722dc9c8004020cac00440801bd900128c812002d85c0028080001d08000a377c3c5004e08053e9006de080b60e2d24008208244bd0000f082461c31dc027608003b96f75a8801e07cf5c000285917800060829a8900049c8046080007f0800419056d6100180800713002310804a086f8f500014c8036080017b00c650801c0241f8009808000e95ff6c880600892480042080010f0d8d9480120801f9d027c2080120801cb50024f4800a080974900313881b80807741000758823a06d09c002837986c0626080100f00116880040800425017b20801e63d5cc0014080817d00074c80220238080048081233700010880301a5f0800320c92a130000048048,
  0x800161080071f01166d05463995800010083ee00008c794900096080018d014a2c810204cae000d2085d87b00006480b2080e3e10001988002831b5c000a080184d00870080542019780078080101f02ee488050080023b1e55d8802e08006b900369c808001efd4002401a87c0076080808f001128800808015490a2c38800416bd20005450db580024080011901b930800604194c001e08c3f6500007880441e8d20006a080085d4ad96c8012701208000208008f51a059c80a608003c7033a68837e0ad10c04fe08031d501bea0800c0802fd1017238802c6aee300018291c80002a08006f1190b74804c05265c000c0800509007b3c808a08003a130676880260545bc0004080005305b74c802a21954000c808007372544d0800a0e7894003206f9580090080307100dee8800caa4380005404cdf8001c1cdca00002083219b0007c48030,
  0x29638006c0805da3001180805808251c30011708048106440003c08001bb028938801e080166d310e84800e08037d5005d108012056c24002a0813ddd00078880a608034ff00e40c80540800049080025f04e51d00b408007570075fc804e08000c7be5c008104080006508003551355a900e208003fb4483a4838004f12c004008038cf000b3480420800b1b00bf70801a080114700678480220367f80024080052f005370802cd9188800048fc8b0008408001d30bc3b8819808017b30104e881dc0800503080098f002ce1006008024f70006e0802801df100084368958002463cfc0002a080007f080010f621c550002080b7f5000178804208100030003dc802a080281b036dd080782da820009a30369c004e08020c5005010802a0800d2d175e0c800e086a6270000e0800447f2c800260d3324001808147310000f480300803a6d0600dc8012080008901d6c8803c08002570446608096048e54000a0810edd00096080de26403c00ec,
  0x801e89005be4801e115a6000460803e6500246c800608014750c3438800e08016330146fc80be059a9000440800683071dc8801c08014b7007e90802c08007730041d8805e054a8c00b0088daf300002c8046054ff000ae03390c0056109b28007e0ac36400e80801b3b0b92ec84a409314a700003c824608002870471188008091059f0000288022080118300a9d4802c01cec400840a9a9c000a080008b078b40808003664000060800a9f010214809002e8f4000a0315000020a5ab4000ee090bac9000054803e085e969000028802a0828b2500007480060823b8d0000f88016080058132b5cc80663427500026083d4bf00058c80e80803d79002ba4806c0800a1300d494802608001910f99b08096189914009cb55a0c0202084d5790000a8814008001750299f880a20800cfb004b8c83b80800445005a24801201ae50000808002a10ebc00800608212ab000cc4801c0800209060bac8032,
  0x804ab100747c801208007eb00af20801a0807af900377c8114080063d01fd9c81600800a4905f6c4853c0805d190050248016083664f0004e080620b0a340006060890000a080057773ed1480662933d000080800ac1003ce080220800f59075d5c805a1090f800b608073c10003f48054081214001655ad480062080da050019e480f00f7a84013208a15ed0000208024080073725b3b88016082b2d900006c8008080052f013ccc801c06fb3400660800449468e5880a8316c98006869f69800169004ec0062a56938004c67bb700060080f667000bd087b80305c001601171800026c5e70c000a0fc120003c08003b900ade8801e0800f29004b3c80020800a13072ce8801c0801aa7012390804408002e38644188036080e35f002584802e0331e00068031810006608070ff002744803017344c004e080722f0014c88004080021daec3c080089421f0002a,
  0x80010106237080500804223023b70800c5186980024081f213000370805462e4a80006053ffc0012080041b08004eb00941900700416b80020080017f0233388006081f55f000494802291b0780024080006708001337f8ea1004a0f4c9c00b201bcd80162203cac006208000bf04db608028080135d033390801a0800e4b0256cc804850cabc00be0800071080023b0224710044020c0800100818280024080037307a3a0803c080006b08000a71c94b900d408000fb06500080245eb1a800101daf48014608018491af66c8370080094d006144809804f594000caf778c0126262fb80022066d2c00b4080262700080481d60952c000664a8054000a02ece0001e0641940018081fb650006848018dcd154000c1694340006b668e0001808016450eb1708024080024101312880120801f9902a36c803208004cfb6aa60801e09e114003c495b540034,
  0x805243014bb8831008096cb000fa8800616ea2c00624952d80096ae1ef4005a342338011247e83c02ba08006a100aa00808208030fb012c3c800e08012af0b042080720804e670036ac8028080042d063ef480020299c8004e3e54ec006a47d52800240e4390000e03aed400220dbb70001a14e624000a0c6768010208003fb56cc3482b43e79dc0046022590004208054d10027248054090abc00901beb5c004a4a6cb0002a52711c005e0803c9702e560807808248d500057080600801df9050d30804402580800060800c9d006e54802a01db28004e516a64006602f6200052080047f59b1ac8150121b0c015008007b56bd2c4803208077e100eac880c6080074f00bad4807009867c03660801655172f20800e05a13c008427a024000ca776c4004c028b2400140e2154009a,
  0x908bc00d008003d700690c8032245dd0004008036cd0028b0809609f377b00000c804208004b1012ba0800e66112c004e0813ad700011880765b48ec018608100a5000270806008001cf0096308050080008308001cd0939d1002408055c9008048806c081490f0000b08052080122943f6d480e6080c51d0001408252364ea4010008059e300092480540806401002b14804a0801d39053f60801801de90002e02a66c0042080230b002bb0804470f928019808548150000c8800c0800d2154e3808076024dec002a080052f3bba4080a20814f3b00039c802c08030c701904c81c8081f6270009dc81260572a800b8080024135d918809edbfcf4001608001670800269016b31002408017c90e3a1880ea0bef2c02e20806f1f0004b0801e0809cbf00be14801402f6fc00220f817800260800ffd012cf480d8080062305807c800c08006b900f1cc804008006f7004adc804e1c4c28000247b75c011e08001371e48a880c8,
  0xbce70006608033410004648024080079d01983481201ab7a400f6320cb001fe86cd34007c0803edb0266dc80d80836b450000cc80441be22400060618e800700800fb5003b88800ed01a3401967a76f0000c080060710cb488044084cd5f0000508034031d8800083b8468004e08001671796b4815008205af000b0c8252052678006a080737f009d2c801a0a4a1000580802a8b008a608018080063d0127b0800608510dd0000848018080078b00d79480f208117370014b0815c0803491014498800a082b1210002048012080082700942080481c56f0001e080143b003504800808018b9003a8480180806221010c9c8004080011b0141e480540d4664013208005b3062580800208000e308001f702b82d00c0418a9c020a0856d43000038806c082ab2d000d30803008039e501199080be028f8c00cc1236b4001e0800f952e8120801413c718029208058f1001044802ab7a2c00056,
  0x289204001e293df800c0081ba3d000cb8803a0fd8540002080467f004b40810206dcf4011208003e500a9f881b601e4bc0002057cb8002e082b2970002948068070a3c009008005db0029448016ac233000c0329a90022847fca003000af0e000e40802f41000ac88002080440b003b4480067a8fd80006927a24004608013f302d510800e1ab2d400460801e07168198805c8b7590007030e79000560c6cbc005a02ad10001607dd0c001230ac800092093b24007e0804633003b608048080184d1be330809c081032100042881420805d79015054803e0811de500095880ca1c989c015208000653624e08034839598005008003f5056d98806c0800af3035380802a0800cfb040b2c808a0806d39013f2880700800209007ab88018081c09f000ee8802a9aa31c0144080652101947c81620805a1302adf8811a0800c9106f48c8002,
  0x8041e7005550807a080c42d00019c80124d3bb80054080056503a0d0804608017f300a1c48042028e60001805817000a4040a48005e1319ac005a0801b910cf678801a8e543c00d2243fa000ba3066f4005408009a3024adc8022048fc000120809bc5008bec803c088263900003c802008000c1058de4804e080065b00f2a880dc0800655130bf0802613c844004609aca31000018802a08001c9203c9480142bc49c0036080061fa2e1b08522080a5a300083c820e08009d903e010805a0831b2b0005f480140a1c9c006a080b07d0003c0801e0806d250004ec80300850a010000e4803612868800628ffd7c002816bf84005089473400d01275cc0006165528003608000bf01f07480b6080059396aa008018a879f0008219b5dc001808032c901d3f4800e080427d000880806c05dea8000a08002d70d0854801803d08c000e08003050680c8802a,
  0x1a5f4005808000bf3d9d7c805c080103d00fd34800a14dd6800660802beb002ba4805a0d348801e008002810145f8806c08005150af41081e808011fb234140804008000fb03fe40811a080238f00a9a4801a0802719047c98808408004930b7b508096080031308004fd0057d500667640d803ee0827c4900021c8002022b08001c080050b124bc080620c8cdd9000004800c080207d0006f480346c03b4000816f9cc000a080048b22003880020801d23000e44801633784800748e6ac00034059ef8001e1675bc00600a39e9900000c807e0801b7303d6e08068080062f03fc10803608001330296cc823801e4ec000202c0f0008402f818000a085d33d000054802c1d759c0010080026b07098c810818a464002a08000f10a6e78802a02f8d40020080355105faac8022711a2000d22d831c002008127d30036ec823e08000716efb808380080004907a08080184e28f00010,
  0x800cbb0021f8825e080b7470002b4818601f79000760dc5cc003ec427e8006a080007f1b7ac480a8080013311bd6480146a6e1c00463b2fb0002008000c70216b083d23d6a540046036cc0000c0800371177bb88012080191b017cac803c08295670000848042969738001a08001df19e7f48046080808d011058804808a4bc9000018804202016c0002a5c35000ae08131990023a4800a080010f17064080260bebbc00841e35bc00c4080072707d58c80d21dc7c0005a6fad4c0134d52a44001608019cf1b2ad88086025dfc036c0926d2d00001480fc026164009408001510b5cd480e404e2c400144cdaa40042368000002e0888b230000b480f20800017080014b15f341001c1f56a8029c5c37500010080187d001830809c2ac588000e39f004000a08023b1011f2880080abeeed00000880160b4b940068080185502effc800c,
  0x4d400006c08025ab000df88024080069d005520800c06961800a22a03fc003e0818b5300014884e004c95801c80800c41092008811a08000f108001b1015f2d000a100b30000c08004e1004458802408170bd00105080680802a97004040810c08038c5000528802a0e9064005a02772000420800653091f44803e08001910e6d2080e4088e20d0000988064050f100024081d5870002e8801808021e5001a58802408001af015ab0801e08033a100267c80081729f4000caef124016603cea00062d3589c00640800269a2f42c803c08b5bd700003c819e08003052a68a0822a83fd4401a84a29ec005c3c7754005e0801727044358800e0ac2d4000a0b8ed8005c081da0d001be0802808003a135db7081a409099030000188012080033700cb9480a808002cf1918ec800e080a41d000718802e080028d04c11c80080801e950fc76c8006024d40002e72e6c4006208000f108e5a080b4,
  0x32cdf000da0802327000ee4804c081fb6d00075c80fe082f78b0001d88042080658d0064f48022cbf940003e0805029000e748046080005903022880020803d3702833c80420805e57000f70800a050f940020080169700510480160801e6d199530806e03088400120800bcf108dd08018084401d000100801208e08f70000348016627e700038080085394da40807c717d3805060801aa70ac1d481ce5cb1e0025e08048cd000a9c80520459c0000e08001df015b8c803a08001c98003d080141f2578005a055aec00160804cfd001a88801208012410012e4808ccdc09c0030081ea6300062c800c080187f0e422c802e08001250fe4d8804208005d10ae17480120629700044071db800126da6740016080002b06e898802a0800359066ce4800c3f9714001e080042711ce50801e08472eb00026480cc6d04f4008cb120fc001601bfa800c608cae400d2080003b228c788114,
  0x25f3001fc197928000e651dac000a06bb0800021dca4c001e575f6800a00f766800240800209080040f00aaa1006c74c5f801fa23617c00540f6f1c007c1a06ac000808005950163dc801e0d581800460800481b78a548066082204b000b7080780800647018de0800c245f580080064c28006c08007f700253083d80bdf8000401b5400004a0804e0500419c802ead55f00060ba40b00092046dd4001608003e5b05b008032080015b021be480f6080023b05b7f0804c06a728007801b8b80030080120d00c0d880080818bad000a2880dc03750000260800cfb5bc9048064100001f1d268c800601d8e00018423bd000324e059c00660800c5f1565808084080076d043f7880703b365800d81125d805d008227410003788090080021d0140b8803e21a8d400061860a0001c43eb88000c,
  0x255d0000a0800e95111ffc810e03de00006e080052f01d0ec8034b728bc002608000b5016a30806c08018350026d8808408012d10131f08012080933d005524800a08058f9001488801408005db00791080060800d212bd50c801c081a5eb0009fc8030091080300003c80f801e29c0090082a6ef00052c800c080049d00a57c800a0893da3000030803c9d6a5800680a7a28f00000881ce26b40c00120637e800b80300d8015ecb16bc0372080b005000178802208009a935dc6c809608000bf080018504b0490042ae25ec000806347c001c080188f04c3ec806208028bd001ee8800a0800241016f2c804a080358100d2b080160383f400301803fc005023235400ca04323000cc0800c772865d88036080a207004674801e04c5f00048080037756c100801a08031f7025904800a044c280078080f445002c8880a8055a5800987d7418003c0803f8b00f37080a02ac6f00140,
  0x806d0d004018800c08003e5618be0807605abac0014080014b062bac8046080106900240080060402e4009c37574400a4080142f001a2482c20800ed10011d083aa0801c0901073c805e02aea0018c0800d8d00652880b6049f34000a2e7868004a5c0f14004208002650081b0806c0d86e8002208012791679f4805a0800a81097ce0801e3e811c00800800295006cd48046d46c2800200802d070036c88028080078b6049c88042482afc007439c854001c019f2c001e0800097080010d05518900140804045024800809402ec98001415be9000401a169000c67d39dc002608006bb020fa8801619668c0030080009504601480324651b800340808f650039008006080107308d24c805608026dd078298805806d1e80600080021d0800373009b89004a08001a50ad68c806a08000b317217081440800c9501ea38800202fdac004608009ef0028388044077bd00030,
  0xb51a00018adf790001e0e681400d837e06c0006081e63d001548802408002a5006bd0804a031ec401000809c9d00443480c202b628001c080037314c9a0803c15412800260802a1d0006a4814a4612e8004601b774001287970800360804339000f9c801e0d119000200800a21002810803039d310002406bd38001608014a100288c80360a8ab0005408039eb0028388068084853300006880880821e2d000768801e08136f10000fc80420eb218003009119e300001885ac6ca5f0001409b09800400851b8001e01aed4005a08060d9002658804a0803eb90006d48016080062f01120880140801e0100079080040810c33002d4880680801ba70040e8804e08007512cc4dc808239f198016a080032b008abc80820801ee30563a0802008004cd057ca08024199c18002208023bf0013a4800e080077300b5d880ae029c4400fa081f2c10014588038,
  0x8001013f455880fa08000c702ddd4803208305b90000a080281707f000cc080020b09fb588012b8358400120595b0001408032f30791f880a054409800140604a001c00802e93003ae082f0210200000c083283d0000588052178d1c007e298218000e082326d0004ac8010254d9c00142fce0c007202a500006a08028bd011ea480080800d1f017cbc805e267420002a0804357020ba48080080be750036ac81de1bf7b00194080235900146881480804e53003768812e83f22400060816d7b000910801c2f14c8001e0e2ee4000e08067c10005e080520813ea100129c8114080013d00fb0481109b53cc02920800287089df0805402419800320802467083d14805a03cfb00054a5e648002a0800e6b3db18480040800617008ed4800808000b5084dcc815c0a42f400c00840ea3000074815c0800067138cc4823408004d5012f4c801208011d70010c08010,
  0x4ccbc004408033eb001b4480485e10cc004ea26340005816329002a8099f40000c080704f00ec68803a0b0e4400a246ccb000ea08b1aff0000848288139314013e0e0790004a0324d4001870364c001608022bd0b9be0800e01af3c000a081ed13000990806e08003f100bbf48022080122908319080680801bd7001700804e0849f4f00006480c00802acd000764806c1cc15400280801ead0ebf148030082249b0000cc808c3295b4021408686a100021c81b024852c0224081b11f00097482920800ce30e9790804267f8b4001808011d7000dec801408080f50124c480840643ac00123fe4980006d8356c008208072f500190880720834c9300054c800c0e937c00200800cb9001b04801004c71c0002094c393000028802a17acc40084080035ba3dc3c800a080029500592880e049e5680132bd4b1c01c60800b99093a988020,
  0x802d890007c8804a59642c00280803379024774804408029870054ec80b838100c00500815d6900021481fc28d81402fa08016d3026c70800808025cd0007c08024081fe59000278801e24ffc400ac08009ad01b51c81a6080028d08002f900950901d24d1ec4007208013af24f0f0801238e8fc00780800c2f0cdf8c801402f47c00540821cfd0010c480100809287000dd4814014f17c0036d40de0003622d6bc001008002230424d4801a0276a000a8095fcd700001080fa176f7c001808000d308001b105406d00262e41e0009a02d53400566dd6c000c00800335092e40801008016250013e0824008001c1080025900dce100f605d8f40224019f840022d2a9080038819358000c08001d30c6020802821e6700020080582d00ccd0800a28fc5c0048bd90cc00327667d80172aba80c0102080096b0048608032081509100100c804808057d300217c801c,
  0x81fde300058c80580e11ec000c08012bf01d04c80020803a1f0132588016080150533b55c801208000c70800125014629401208071050069b4801808192290000fc801408017b30060c48046080263b002250801808294c700066080380801ead0019908046084bee1000084813eccd1280066080059302960481f4081358900064c82ce080017b268a5880f00807b170002288038096cb8007808043a5007478812c080202701b280801e0800199090a0480522707e0001408002dd0359a8801c01f5c0003c0804451004f68802a0a251c001408003e5013de4802208098c300076880080800b2d0153c8801c08000a703b4c08014b71df800784244d80102080060700947c80b40801607001c24825e35f68001aa0800c73036b14816608009551768e0802a4d907c0036cc5fa000300801d710018c08008080015b07fc10803a0805a1700039c80d408d7ac0012080010d08004c7032331003408028070033188036cc1074001a08029e30874d88058,
  0x801c73009ed083b008002cf82ead0834c0803f65040a28801e052704000c08025e1000cb4800610ed98000ec1b6ac002e76ce60005a080146b2fcde480620853423000098808408005fb0096a080b20524c4002c0803e1d0028fc80a22cd4a00010080015d48a44080b4080020b021a98803202b1ec001e0801cc903fae880042532f00012080769f005e2c801e0801f1b0198908056080955f0044ec8024879d84006008000b306e7bc815408000496e94fc80260a738bf00000880100b0e0800d80800679020d788030320088002a18a074005c0814d7300199c810c0802f8108ca3c814c080260f03321484de06d200003608010a30143dc803e208978000a08027530010748018080020b01293c8074080033d08003ad00514d002e0800035045ab080120800a6702a8f4805c080162500961480160852a8004e0803f3d0346d48018302934007408004490181dc80cc0800d552a437c817a0557d8008a,
  0x3a0a68000a4a3064009ecff7d8003a8841e4001802a2f400620438a0001e026d2c00400834cc300006c806801d04400105b70f40078080149f0043d4800e11c8e80082081a4c70003e481743e83d4008c036b3c003a83ead000d20adcac00020800e2701e48885f80800c11010de8802a0800443106ecc8026059c08002a0830cad0002e4803608023450007b880880833229000168808408303c1000060804e080195b00353480260800305171328800c08069c5013f60800a0801615003bc4805a02cbc8002008028bb0006f8800c3ea4c0001e089da1100004c8076107e9800300800107080010d117df9019408009430dd3f08054080574d021938802808001e700a4b8801e03b334002a4c7ef8002008013eb0a9d98800c080063dcd4f308010330db0007a12e18c004208071c90125788048080028d01e6b8807c0800e2f023df0803c115bd800b4,
  0x1f14800c0080143b0b2918804ca046a00044c8c45800220804e9b000f548006442608002431cd4000ae49f3ec0018080bd4f000d8c801a08015f7255c80801606129c00b4166e6c000c1f212c00601657a402400802fcf017cf482b848581400180800f29001a4c804a0953fad000020802a01adec001e050d70003a10d7e400660800059080020902cd31014c08002b31d9e188030081bb81000208800a08020c502844c80a20802d9d005ac08120080a0b5000f00805a080420502c22c802ccbdac40010db810c0098080455300041c801e7600b8001003ccd8002c123c50001e4e38e400ba6922c0023e272a3c0020904a74007201c2e00046082386d00036c81ee46437803840ac6f000340420d8002402418000202870c0003a024054004a0b0b7c100000880062d8e6c002a,
  0x203180030c703b8001e0c4024001008000c7080016f06e25d003c267e04000201c4800016026e740062a1eaf00058a8a920000632d2c400065aa398005c080024100a8d0804c3e665800180800ac10aabc880140843e00010080002b4a0a0080860805c47000914801c08018370d52dc80720800c0708aee881348ad01002683662a001ce0801993000b048120080007f080010102d48d003c080044305bd0480020e1cf8003c080906d003d9080de0801c99000a9480340800fb30017f4807e082d70020c92340801000800ce3894b5880300229080086082e0ed0003bc803092084c000a070f08000e37df44001c63ca740002081dd97000b60801e0800d4f2cac34804e061ce800f61ec26c031838903c00900aea8400400d20e4003e7ad5f0003408ce861000048800602733c00b66d871000fc,
  0x8002b3007bc880ac182130002601ccfc0006cac6b8003a08003fd00dcd4804208024d70824a08114092c88008601b87400ca89bdb801c4080a32b000fd0800a08008bf0283bc806e2e8460067c0824feb0000d8800608002d708004a900bebd000204a7b80018058078001e23ed24004008024f501c6a4801a51e6a8000408016f92956b08002084ab1b0003ac80a809ad9c0052102318003c01c200002a080a8fd000684805a0ea0a80020080022301df48804c0800ef9001860805008001a3080062b015b81006412a818015c0800e9b0f2400801a081ff99000754803601baa000a208059f5002d1480dc080a6c1005d0c804a1314d00028d7bf80002c61e62800ac08105730000f083560fc6c403a2080a1fb000b2080181da4f000160800cb50ee8548018080044f0188f4801208de100024806ec8002a5a57e400d295fd30011c,
  0x4a4f001f20820c71000ce4808c01e8d4000c0800b2900217c802a325648012c080102502bb5080240817add0011a8803a64e8ac000204367000660800fa70a00e4800a08007c3004050801e0800b030a2d5c801e0800449035c88801a1fb884006029ccec008a118ed000a633c30c00781833cc03422ec530006008012d1403d1081ec0800cf1004a88802c05eb8000181c6c7000460db96c003e830e78000c080003d080017b03b6b100d208003970692148070080042530e304804a080eab900056880c408008150116108008031280008a086bb4000a0343c800c00288d800b60800f250ac6e481cc4a67fc009e6fa8680114085f31700007080ae55a1640154481a6400062cd7e0004a081c9e700011c801c3b51dc012e9fc5a80066c4973c00281c631400120806e9f00187880260802d07000eec8012,
  0x80ba1700387c81d608e72a5000028800c779e10004e08047ed00328c802208379000540937c8008c0fa13000780800af30057e080040803ec3008a188104080015b0bf51081b40801fb5003df88006081032100026480500800c83003b2c804c0800b470236f4800e0330880054918820002208e06170000248060062a6c006601c4d000840c826803da4f626402583e7e2400820800551439aa0800201adc40018c2836c001ea8f8f0000408004c10cd27880140d3b40002e08002690b2e3c80147a7a7c00880800727007cec803c080260f02d5dc800c08038cf000c54805aac009800a8348f78005a0802f57022bb4804408042550009bc8022076f0800120801e8f00db9c8032d07b90000cb80ec800780395d8019c08314270008d081d606478c022c09efac005c08021dd00fa94800a157b00003e028bbc003a,
  0x40a47c003412f8dc0030039624009622d1300006080062300333c804a01efd000300804ec100eab0801c04e348037a080f40d00012481e42c2d94032c0801ec50bca1480303357c4017208507910000c0800c03e4d8003808001cd0800425019c59003a080022d00ca8c80360800f0b009e28800205c3ec00108bd5bc0068080023b079bc4801865cb6400160800283a4134880200810df500290880160dd9940024080006d08003d107a4cd008608002dd0cad9881e60805c7d0017d4813e080eabb000f8080ea0865940058021cb40162084bc29000378824e1459f4003a0802c3503e778801208112690008ac80a2080430f00084080120ce70c0036080388f0009308014080dc9d000278802426cb400012034b44006a08000675065c88008523c88007607092c001205398800c0aa52a80044066b60002e409fbc03842722ec0024,
  0x9f9580174028ac0007c087e481000108820c0801a210033b08034144f18011c080142f000df0818a081754900239481520840c790001188048182a380028080094f1337e8800601c0ec006e0a15d0004608027730df28480ae08706550000488012080003b13e624808c1bc07402200811de500447c800e09b33000a203288400220a5678016e0800bc30be6a48026183a600042275c0c00780801e3d01425480301ccbac00820832e31000198802413e6c000182d85b0004808006f7a4028080a408028970238d882ee16b11c02d402d54c004208000c71f89f0801a0804f7b006e74810c044394002427ea9c002003794c009608004ebcf1bb080d6238374002408c192700003c80fe12c1c00006082a8d100017c80226c3330003013bf90004ec9a5540050494abc001c08000ef0e5e9c8002080008308003fb05ccd9002a,
  0x802231015b9880105e60f8002408049e70061b080d80800233080042d02616100c029b7a000f008014a10a1c408006095bec900000c809625e918002c13eb30007e08073e700538c80060a76d8000a08002a56cb5a4804a08004bd02c20080220982af500000c8002076a6800300800c9d0031e8800a08644d10000cc800608004a9007b788020080715f01547880720800685002704809a080023b038fa08728080028108002e3007491000c05e918009621df1c003a08012310c83e8800ed9e1f4007208ba18d000038802808006833c9d68801408000c70800355098ea1004c0830d970002b8800866dc8800420998e2300001c8036080015105f09880100801ee3001ed8802c080a2470051708042341bcc001e0800427658d90800450a0d8001e3e61cc0038081c6db0000ec802e0803f7901968081a4080055d0043c8807213290c001a1519a00088080229f09f33080c20800371060c4c801808009250211b480ac0800f1705d1ec812e,
  0x80028d01f5908012080061f006c9c80720526c8001e080f9a9000204815208a0980210150778049208548bf00004c82e8046a6c00121f883000580aa3a0000e0803f3b00128c801203c8200022081a3cb0005f480120f2298003e08049b500211c801e0800053080013308d501002e080634300963c804e0948e37000018803e85b1dc00280800a21d6dea480725ac348001e2800ec000e080020b0800377038c0100220802d6509bcdc803201e8c80034423e10000eba27d4000c08005f3007d3c80900a996c005e16f0200042178f8c00903efb14004274b248009c0800edb008e80805402941800360d3e0c0084080683900bd9c800c098a3c001e0b2290003c0802d1f00dba880060803e650007d4802a175ea800320809a75004a24806608006fb003488842c01e3700054067898004c08009ad11c010804e083b3ab000594800e,
  0x1d9a0004a0ad2ac001e0807c81001d90803605c204006c431e6c0054080376106f6f480120812707000580800a08000c7681f9c80203560d4003008077e9002c6c8042058768007010a1a8002ac8ea7c003808036370740d480240277940028080194500a6148050028684009a08043c700da88800c2102a0011a034a4c010e0800095080010d01e3f10008081a771001f408090543920021037508003903a5920018a077e74000c5a371400200ba094001c02a42c000c02cab4001a08002bd0844308018080058f008ec0803408002390064f8802404ffb000140801cb5000c58809039e768006a02349c003e08368150002388070080357b02c4a8801e080011501efe4801403d2dc00060801597040678802a01d5840016080247900ae78806008030c7060e28804a0801e250022f4813c08004633cb8ec808469cb4c0012,
  0x392c0000c080410b00080880286e1768000e08006231c01b4800c080006b08000b503aafd00ea0a6730001208026830007c48006080105101a6208034085db8002a0e31b4001a14d130003c0358780018081b2e90001888276d7d0ec05762e9c3000a8080077300e4e080220b2f74001e08003cb0355e080420801d950008c480500f9a540004b4591c001e08000a3d75f68802408084610001b0803208000e90302a4802e7337100038547400006c01cf28005234ef54004e080a897000378803806e13800108e843800366a43f400060806917003660804e083233b00096c800c080043f0f4704805a0564780002080109301c1b480f0056a740016080028d2e2fa880380895580022080f2270001bc80b408161270003e482a60800463061e00801208045bb00362480140e7b6c00580a2ccc004a0800ac1012670815a03fc6c052e,
  0x80332b002418801208002e3008904806008030a3001aac8042b42df000a8080047f00bb20811c0a8c5804e008008e135bda8816c080033700f150809216bf5c00120800065741b18800408093950027c08024d5c91800380fc278001c0893f8b0000908032c6047c00160800029075240805005b2e0006a2cd5940008081c9190001ac8064080676f00024c806e08280e70007d880a2082f0ff00006480a0410604000c08001f308002950561fd001e6d8fc0002a080753b019efc806808001190102948018080016700e5cc80700800ec300231c8006062e8004c21e615c02b4081f6b500076c804006a77c000808008dbaf2b6c802a080017f075ef0801c565c68006e1e097c003c1cba3c001c92f9dc001e01bb7000500800a7b359e9080280800115620ac0803605d114003808308a100051480220812a0006208231d70000ec806c57c484005208007e107dca08050,
  0xadb84000a111f90000c0802197011c28808c08002f54de70080363f30d4007e0800a57001c18804e0803b03001034803008031a9019a8c810e18cb80004e076abc00220800ddb8020208056021154000a0d90e00048025cb0000c0802543002808800c08001670455a0807e050eec001e08003b353f0e8801408004c12554408154081316f0012488152030274004c08008db02ab04808608028f7013570807e0806a9300025482764107980198180002508a0b8816e08022030ded1c8088080029318c80480120805deb01e9a88062080026545040c801e0fc3280022080105104fb9c80180ef85c002409099c001a080317f00291880700805527006228800c0801d210282c08012081a4c100024c80b60803d79015230812a43008c000c080041b60bf04804a6ae1f0006a080044f00c3e48018b1198c007a08005bf00e2b881080ee568005e8b668c0002af46c80028,
  0x80229100085480642921dc001a3cc98802160804fb700139480300800dbd02ed9c803008009590e560480520800251008868802c031fd0002808005f32fa4808024080078b008a488008080d4f5000248802205ba940030080d495000564804e0801459023bc8807208002e700d4dc800608d2dc900001881041bc7f0000648700400220602a00042100000d08000976dd8a500443eae5c003a0a9ce003660800a85001644806c08006ad044e74812e081ad170000a08018080050b859bd081a8319560004212ba6c00e4083268300015c825e081b4a30012d880021cce74000408275c5000354802627464000060be4d4002ac45fe0003462b0f8009819ac9800300865a23000088800c08294a90008b0809004265000280487e0007801aa30002c08016eb016928805208000659cfb3482f603a418006c0853635000050818a080ac5b003b04817c4a37dc0030,
  0x800305046de0832a0277e40156080035b03506080f0082fc0001e056abc01680803991012a6c80ba08182cf00104080820239c400180800f4f025c8c801853616c003280c248000408001f73d9ef0801e08026cb06a71c80420800bb707eb70801e080285105ddd480060802a83037d58802404f920000c032508000608091bd001cec804837dc6400328461d8000408e380000608002cf01269c803c020814007a08033a3055048820a02fc6c018c093612300001482380817abf000b4c817c0bb30400701be5a4000c080067f08169c805c08005c9007144804c08005650057e480301c8fe4002409402c003004a70c006c0800101080076d00f47500aa080033d00764880661696ac00b20802135007e18812608011a100168c8086037570001e2142ac00dea9cb080336080a75700154c81028251b8001279639c001006a17c0008,
  0x80099b001a2880085142080012080009506ad8c805e08013ff000b2880660800283009e948038a7c9fc0016087eacf000030803808020510243208024080015b35dda880220b0f4c00241fa6340018080c6b30009b4800c04e3cc00140898bb7000064805e3e02e001500800f7f026340804e08010930028ec8380080062b14e01c801008006a1057bac802a0e5770001e0801c33020424800209f7431000010801238b354008a08395330003e88016081398700048c806e649b10019c0800d3f004a58826a80d1d400f6080201b00f648803688cb840042d73e98003e49451c001c08007550796ec808421e5bc000c081bec3000d44804208000e903069080020ea704009040538c001801d66c000a0810a7b001128802c5f44d0000c0842dd9000058803c08050710023e0803c0802f1100083880220829a0700008480200800bf5029dec80346748d400560800b030015b081f8,
  0x808369005d6880040fbdf000541a54e80014080a4ef003e60803c8f85e8003408000952cbe0080140429b800249cbf3000340801aa7010848815002e938000e0246640024080100f00e78c800a08026690005d081740800a63132108802a080e257004ddc8672080026b01cbf0802aa3a04c002c080de41000ecc804c8cfb5c00320808a0b00ab0880f652c2040004071cac004a08004a30d1cc0804008002810ca7408020bd1d00000608001cd0094ac804808003df2c0b1c802a0803bd7021650803a080036d0561cc80800948baf0000148018080044900e0bc803019e98c004c39c2c400420800d0f09c150804a08037f3054a3c800608016db0013f08042080025f00ab0480460809d9f0003c0800e0a040c009a0576900056313c7c0060448f5402ac08b0bc30000a48190080166900258c83c8927ac40006081411f00089081720800f671892c48060080ac7f0001d48012,
  0xa16ec0028054d7400500800b03001c6c8018080042d02824c80244a131c0012080abb90035d88016054234003008921d7000114802408015c505778c80140800dcd10a45c800c08002b302989c8034458a3c003e0808a4f011ae0807808071e1006f70801c0822dc300028884ec0800277007aa0800c095d01900001880140803bc3053da0802e471d8c004e5b2a38001e6736d4004a199c4800060804d29000554802a3f1a380030145f58000c080004f04eac0801201e814000602fa50007e080421f00d6c4801ea47e78005a03ed140022512fa000123957e4005008010f102c6ec800603ae100042310ad4009c40ac54033c08008ef00196c802a08027e305156880be16191c0054083bf1700014480620800805014da080700801a23002dc0802c080fd6d000188836009b5b80058067f98005408008c330fa50802691b6c40066,
  0x5724c00440801b47000fd4804802f51c00180d8c2c004202f80000ee0801e2500339c8006082457d0001388054aa6c10005c0806bef011788803a0ae8c4001e084cf730001f8803c1a8770000c0800107080013302f329052804c42803ea0801da500207c80020e8eb0001806f1a0000603c6140046080003b08000710e28190008094648004601de8c0002405c080018115318001601fcd400325f633800fc0a6f30000c08006d9005f18805408d250004c08009f794ccc8802609fb2c006003001c000a08015b502b0c880240801f7b0ff330800e4b6ac400b4080690b00022c818a03fb28009c540120005c038b58001e08008830074a4802a30d778001601d9f40014080b69b000494806008005930040c48168080015b04c00482820b0cf00316061e0c009c14261400480800223021f0c802c,
  0x8004eb28eaec80080f635c0018080109d00130c8016081140b003558805608130b700247c802a084b6c1000128801608001eb08004e100969d006e0802f83021a4080280800083080033d0a4af101aa1c7ab400080800a310973fc82b82a508c028841842c002eaa7c900014086f7450000f8827008005d51599c8806008005571a00a8800c2430b00022080028d12e214800e847bb0001808004196367c081000e07c000540809fc1000be8800c0de7800054080079d02f0b8802a3f1e8400661b7248000837d31800d60815bed00033c8042080035f7f2d08802a0805675003aec8006104a4801f40801dc51b985084a8080001d080013d1a05e140363ca7340012080045d00ac50800808006410b914080300894c5100002080460804ce10301d480de31792800fe1d10d40006080006d080008940f971004005cd30008c08910bb00008880cc080014b01d5a08084080099b0269a8800a06ed84002a0800239080028d011f710012,
  0x80380b0053f4802608001eb08002c500e15100540cfa28000a50249400060800bcb038ec8801208150b90001bc8006080175d001368800801c648008401c3c001627b02a40432b1252802be0321d400220602b800540800043042a5080240807a4b0059e880920c6433900000480280801471061764809c08015bb10b8dc802a06d36800420801afb002f0480660800ffb04a358803208000a308000e9214c25003ca2ddfc000c01befc0012080bd9b000c80800408bb480030080085f0032e8802a08004a312bba480089f49ac000683f81800280ea91800540800647002370804808005cf00dfe080b008150a300014080489491500082080016708003c702eadd02cc04519401360249d800785a77b80098080221b01ce088148080006d08001a5061849008408001b103e85080a8303d2001683e9fd000de1a75ac0068080712100ca2480460800f95023628800806d528003a,
  0x2c0f7c0018228da4002001cc84002408027c50bc9bc801e080055d0071208012081b179000464800c2fa1ac000a080085900cf3080e61089d402da0800359027150808a86e344002c28b51401ce25bcb8004c08168d1001d108030491910006e0800b3f36cb3c80461f57f800900800c833fc46882360f46cc00240c3c5c00421adfb0002226bb84002408005090043448018098721700000c8024115a1c001e08003b3527b50802614a34c0024020df4004603bc70001801de8000740800a99896648805a08011150cdd14865235cc40003c088ff950000a880aa080013701792c8024057aac00700223bc0012081f4150001f880380802c81000ff88022080755f00960c80e00404ec0042caee30000c6405c8000404f6b00044080179b005a68803a080fccd00102c807201f05000420805f27023d0c8048,
  0x800ac17dfeb48048080077300a0cc804e080009d080061102d081008a0800d2d13270c801605c6400012080010d45cdec80b60800f17002630801608001b100b67c800608056230026e88012537b4c000c08034bb01cd7c805c08246430000d48046080be5b005b988314080279b0361f0823803a860001472b15800400fb2f8002007abb8010208009c701369481fe0bbfe8011a0800595064fcc800408006110b1ce4800c08061ff000a14802a08128d70009f0801211bf5c000c080a45900e78480c001a844001e4fb3a8004408057a90005b080b20804043008c64800208012b5094b28808a05224c003a2857e004ca923d4c00600803059005e24804e01e5b0002e0803b03008ed480360800ac100478880560802d6107dc3c80400800f2931bffc809c0802135021c0c801e0800eb7186c188006080002b072e34805a08000b32eb918803c0e3fd000b6a1f9a400660800a8b01866880a8129638015a,
  0x804c4b002604804a08016eb083660802ac4bf9400120800fef0057c880160803b11010b6c800e0801d9f001420809008a267d000040802a084e9c7000104801e0a87f0008a0816a09002c448006081228f0002f0801e01cc6c0058080507700efac80420801139038ca0800e9e5904012008004a9c9c7dc80460801b3b000f78813821bd18028a3a866401a208003e58112308206080065300403480ae1e8108007808fac4300003880280594780020080041b018b188004080232f010980800c080e74700025880c00803e7705434880260a25f6700001480220a3968007208038990037bc805608060790023188154080026b2a65a081046935d8009608006fb25aad4802e080337f0022b0804eb2722c001a423dc0000a0800f5926b914807e2c8cb0002a0810585004eb480bc0800eb700265c823243cc8001a0064540026e44f46c00020801cb5037360803a080a74d006054800c0ed57c0014,
  0x312414002c08429f70004ac801c0fd9a4000804090c001809604c0058494fc4001a0838180006d6d194006a08129070036d882a8080193100278882fa080b50f0012c480580800dbd078fb4801e118b180032080184d12bc54800c4183b4008808027af002de4800e08005b3011cf080160806b5f00377480500809d97009b448054080131900259c804008100b1000ffc801e0800551028b608014019fb8009c4eacc00022080065302df848156080078b00303080cc180000d174408c02a01e4ec004a080015117b8b080c4080013309e0e88020202288006605bebc0010080fbb100477c800e0803325017e008012c74d8c002a05531800dc0800a7b039b1080384533a0002808010fd079590805c081073f005428801647b4ac00d8094428f00003c80ae08016f9000de080c61af36401be08021130044188124080c0d3003930803c085eb4d00007881da2912ac0078,
  0x5479c4023a3c1da80114080684b0009b0800a08002ef0ee584803c080002f08003b31f926d003208000711ad1a0801e0552bc0004ac0cd40036664710000e080021d19624c803408024dd011ab4801e0d0950003844c780004608001e703b31c800e6320a8007c0dba200032020294004201d4c8000a080014b4a66dc80380531ec010e0a25a800480803469018a58820408024bb086a40804608026d50da43c803e080cbb3000668810808422f9000088807608006856e0994804e0804f6702c2e080305844c0000613a814031a1abe8001420800b7b00a7948162080543b0257e8804e23d93c0078553b84005c5d06bc003c080043f0cfbe4801c0813f6d001df48078a7af240024080c88f000d44800e0805d6d01939080420632ec00880549240024080049d01011c8008b5b73400ae0816c7b00014880fa0facec01c489983c0178,
  0x65302800260801f9101f5f482a60fe080009c0acbf800100800e4b001e78805a0d68e4000c06ae0c007a062fa8003c080ede300061081f80801b4f001300800a01cbfc00060802735001b60807e08016690022ec803e2abf080028080080f0e2b4880f60806b0502184c801e080010f08001fd0c4dd1000c08024d9001ab8820002c9d8022c080110b02e980805008004e104d6e08016080002b080005907e2ad00e008006d90a7c14804208011ef003f70800a0be62c007808045130003fc8002080795d00a14880be2f17a4009608731e10000c0805c0883280046080236b01014c800818a7240028343ddc0222b0590800e632eabc002403107c002e080c719000348802a0800aab01f50c800208019ed008a50802e0237e4004e0810e2b0005e8801a3f817c004608005fb004818801485f670004215f0f4001c08006c5017664805008069b300034480340810a0f0015cc82c0,
  0x80017b503910801a7b2df4001e01dc800094cfa12800fc0810f51000120817c080069d16f598803a080044301431c801e69ed48001a0800d0f002fb4805208012710d61a0801408019a905a2088016080092500b0dc8014080386f070d2c807008020ed00a47c8036080006b26d8e8800608c3751000024800e0c28f0004c2c27b800f808004091430c880280801543010278845609a71c002a27dc0800187775580002083914000c7f98ac003008017f3033784814e0800eb103afb083c63e6d54002008001b10411d48006081d07b000cb88018080586d000748804602cd84000808076f101976c803a0800e2101081880aa0524bc0036546ce8001c0945c000200800ed50a0b80804e0a39e4002a08000890995f0805a0898cc002e0802a9d0337808006cdea2c0044080539500bd1c803c0800cf1072c5c80602f9bb4009a05e080000208002f9004cfc80b2,
  0x80024b009c6080e40543a8014c08053e902dd00804809c445f0000108024080319f01e8988016066f9c003208d782700003880100848ed5000048801808001f7080032903c82900560b2a140018086a0d3000184801c080539901f554803c0803bad00290480440803c17003ecc8072081ee5300031080a87bbb0000182ec3d00042052d8c004631fec00050418de0029208000d3016b248162080006b1ee298802610016c0036332c80002250abac001a0801421008708809a396f24003804722403ac0801bef000e94802648524000e4080809500854880040800347008eb080080c04a0000a080020b0250ec801e61ad90004e080477d03044480cc5e45140032106ac8009c041140006c080aac9001898801061b768000608010f10022ec80a804dab4000c082f29d000a14844008057c500f6ac807002216400bc08025130775048010080260b001aac8036,
  0x8016a9132e10801846b12000422111c400d80813711000a8c80c2991ef800a0c404b8004a08074ab00022c803402826c00d208004bd0038b8802c470390006c3869a800060807b3500677c807896d8ec009608072fd00e0f0800a08010c1015654805a08098a700262880e011aa78012a080222b05c88c815e1a574804246229b0004e2106e400200803e11001874803acdf2c0002a081ce8b000dd4800c0802a130ca884806c46404c001419927c00d208001070324108072080316d01ab5480720801d3f008fd8800a08006fd003b048014080022301f60c800a08005110183d8802c492940000c080605f0002688006839ce4007608005d1018ff08090080555b0009908038144460003c03a0d801ea080055d725c3480e0081190b0001c4800649a0780022038334001e08009070081a88042099ea6d00000c801e087abf100013881da17a3e4041a,
  0x6d688006a08006d36b11d4802c080ac1b0004b48034420f6c000e049c58002e08002773c8d9c804a032f18001803f428003008000b33f7ca88058080176300f13880140800d870f83f08018cd0540003a0808c9f00bff480d464a81c01d808001250c8a9c82a20cb69002bc02b998002c080023b497260812a0813c0d001914816a3264e80034080006516f41080185a0ba000660bcfac002c080092f006c4c803a080006b0986b880440800fa300b900805809b8b0003e082298b000c44805a576f20005259cde400080808db50003ac803c1b3d340054080229100086c805a381b38010008005bf07dd4880480800841005178801a080031d00ff1c803c0269a4000a022f980050022028004008596800b636436401c6037710021e0e3d64000c0811d4f000134803408198e9002334804e16fb7801040e79b00160,
  0x340c8003e0895405000064800409965bf00000c8072d6e00000a20800a390031ec80300834d4d00036c802a0cd668000217722c002e1100b800722d5124002408002a50dd8bc803847a22400600803dc100dda4807caf7304000e714c28005e9e588400d24b2bf8000c0554400024080078d7fce488014212b90005a0875f4300017c8016040a700098086c14f00004080b2080460100113480202d27d404323489b8011e65bc1401580bc1dcb000004808e080015b1a04f081ca087c07500010c813627ea90002c0800c5f020e88803408003050390908014080d531002158801c037770000c080067f03f1f8804408039dd009250800617fe840028081c3af0009cc800e70e6880064228db000022db47401a2080046901417880ce070bec00340800dab04a9ac83a2080021d080022d070da100180c77d000127276ec00aa,
  0x288d1c002e0806faf0142c8800208015d70514648022080008b08003a9043321007e0801fff07b35480480802629005ed4800698df480098160d78001c082db53000060801e08012533266ac801a7671700036425e4c001e23f188001009a61d70000188026080d6c3001d148012080281300255881ea082ec0300029485c608061e1012478803608064c1001b8c801e02b030003a085ec0d00003c80120802777014da8803e83a43c000c080006702747c801c81dd640032091b68005ad0a354004e028d78016e07ae24004e0801c4b001b208012080069d02501c801c1213a400360a4e3800a208027a700093c80320802ec10004f08040028890000cc98268006608a02f7000054802a1e1a58003c0800065030600836e1bb93c002e08013d5000d0883f208053db00136c80180db97c00280804d330016a480120803fcd0021c0800c0801a7b0021a880120800925003174804e,
  0x800b2301115480300b393402d80903abd00003480160801d3f002760805008003f10097408040080061f00f9c0800803d570003c080443f0004788046093142f00000c8056325300000c090a3f90000288028072a38003608000fb0800133430f8d000630f2a0011a08036e300249c808a05395803ea0f3a2c013206d2600020080003d08002cf23c4e1001205fd4c00248d901c004c083799100030c802a0802905000948803e0422e400820807cd5000888801a01d43400486d601c007e155908002e08004a9120b7c800e4e5db000060b618c004e08000e5361148800603a61c00f4080064100717c8012072c90004425f778000a54b964002a080023b30f66080b6098237d00001c80420381b000a2057fbc03b4080010108003a10632b500ae0ab698016660822c003e0805cd1004ee080841ee28801500802c2f000fc880ca0800ed50188f48050,
  0x801e1700198c80bc080133703e4ac804227157000280816f0f0000c0801e08030d70882e4800802e0dc006608016eb021e98806410001b704716080120803437053b2c80060800fb324fab0801a080023909b164801c0a3434001a098524b000010806619af3c017e62fec804ca0800065080010f40dda5009c9f0044000acf0e58001ed7b7c400e0082cc1700052480ba928e5800180800b15026d088046080259f000a2c80680273f4003c0a266401180c8a840032089a200052dbc5c4001e08111df00030080920814e87000424800a081c1ad000168801260105c0006063d9800180800a391932d8804805728800020809a5500893c801e072148000c08010690087808456089e7670000f4803c898984002e1f950000f0080001d0ca260804e03d7dc00780800371006d8c80561bf428004c16bb100072081b671000c24808008188c50000ec8028,
  0x7fa1c4000a080445902b3b080181776c0002c08d4443000088810208003d10157ac8022cdbba0003024e7c000800800e711e154080a004d580002008118c70001c080c008012290049408012080771b00388c80120804d2901e5c8803402b650002a09c4a401bc08005db4e6bf4800e0a1afe1000008807802478800640be770006e02f644006030d31c0082da86500038039f20003008000e308000e532c201008404142800f408003b30189f080ea080f0bb000204802608005b30f4c90801e08e769100006480180807bb30005cc803a20f73000260702c4004659fe98004a164bb400c4083a99100021c8032678ba80180080d37b0015c8823e0d5b040060090f92700005480ce9556a0028e056f9c0006080dda1002c38806408003df0089d080680408e00184088050f000138802a1928ac001a0800e2f024c70805201c7040030,
  0xadacc0020024d340006080228700d1b080340800a61096b58800c080035f45b0d0801e082b8f100009c805046a9e4009a1a11e00032746c440028080167504eaa480c008053f50064148020080017b00b9a4803034853c008208023350009d880260801e8900976c802405b65400a602de8801b00294d80506882de400240bd2ec006c080024102cbac80880802d610006b48074034eec00281f713c001a6852e0007801bfd0003c0872ad5000028804608128e30006cc803e0842b290000d08016080010d0e0ebc8006081034900025880180e6b98014ac2322c002408014e706e6f480300c8a240036080332b0004e080ce6d774c006005fa7400c4a0664401100802921003ddc80fa094f6800247d2c200002030c140070080035f0087e4802a080676f00460881460801327045a9c805e1444e003f80806d390100908036,
  0x80076d02ac4c80520801c190140e8806c205ad0002a01b3fc001408001f3100724804208121db0020b080224545cc00480805d5500060c800808161650001dc802801ea2c002439dee40036925e48002a084915f0003cc805008002830097b48058042174003808003f547044c800cb0857400b40804c930006048034080268101365c80b608002b3010c60807626676c003212fa30008e080e71f000234805608000bf08000c711762900220a7ab4008a08abaf100003080780804c1503c240801408010f1002c1880067d7a340018080a52b000404800a080067f003978803c0800d8d015d50802a0f41c40024080019908006bb015055001e080c71b000438803c08000f16edc00803c68edb8019a080045d0bf8248202c2d9f0003208d4540564ac27c40006080059507c49880480835f8f0001d8804c227910008608054b300a0fc80a04c06d400020b6d20009a7952040018,
  0x3885400a204bdf0003a080011b027cfc81200800ae79ff45c8002117d1800640869c230001b080e60801aad002e84805a0381100010524970001404fce800400800095019608801e7574dc01700803d75065644800a0cc858003608855a30000248056080999500e740805e0a6b3c00b4ac6c5c005017db5c0058118efc003c020fac003e080629b0129e880104a620802dc08008e101230083de0800241038ba4808019ba040022081ca53000600800808005f30051d080420801069021a7c801868495c003c2b3b040024080d2790060ac800a08020ef0019988018080e58500010880084efea8004e0800be9016ed481b4021dbc00604cea140048080115f00473481ec071484004a0a5eb2300000880240800301951860802e08019990014dc8008080404500130c802a08016db021b60808a08a109b00009482e82683dc015c080016101f504812c,
  0x80092343f29c8162091726f00003080cc08037030027a8802c085be000067ac3a400661d77e800700339d8026a55c1ac0030324da4004a03df600100db582000180804c2d0161108020203b70006c1928a800129304cc00160802ccf033af88020080035f006868809c080d8910004108034080178d013ba880561d39bc01900840e9100042c805c083835900035c806c2009b402e80e72b4006c0800cf100418c806408001df2be7ec801e103920002008235c70003e08016080055d03d2cc8030115cbc0062080008908000bf0c55d100a0080d8ad0086108072080006b0800089091375001a1ba55800ac08000ef08000f11096210074095f4800223e6cc400b41217c400380805fbd00136480062380100042080092f0107d48016023d60001203233400fc08000a7031b5482400800b2d062fc482000802a73018b8c806c02b79c0034080121f0efed48098,
  0x8e6e8001680160c000c6e41bc00ae49b0480002090098b00001480b8b6676c004e07dcb8002604b1040018080037308005bf00c2bd003c080160f00e4648006117d5800120fc73400061a0e88002810fae800146c3c10004208007eb1f2124832e0800acf00873080f87623400024032978004808008c30b07e880460842e4d0000b480bc0806779006d348204397b4c00ee01de8001b80800cb96342b080de080ca07000364802ecd507800440801583060eb080284ad2a0002a080002f112164801e0803145000c3080180cf5a0008c9d4af8001c053730000c054eb8000e084068d00011c8022080d7ad000468801e080204d15e07c807e2fd2a0002c0558c800580806c35003b88802008002e7029698802e080359b01dfac80569080b0018408002a50240788066080cdd300138c804a0806d61005f3882a4080002f8ae8e08006,
  0xa3df8006650e984001c69ed0c003608001bb2f0988803808004bd004e88804c032a3000381c80400034080e80f000138800875cb7800466cf00c003e268840000a5270940006080010f197fa080060807e2b001f74801210641000380809f9100038080d80804087011150830c7ae80802f20800449007d048212037e70001e0805bc900667c80181ef6ac0030868c4c00340800287486204805cb2556c001c081fb0b00054c800c2fdabc002408c875900003c8012c40a28004808008273d6a5880140801f67038d1080220fb85c003c080025758728c802605268800889e7e28002a08005ab00300c80323dc480005a08024d9001504801e039490003c08005d142eca8800c080040720dd0080423a354400160d4850014a1f584c01ee795e2002c20392c4030607bc900060080efc3000ff08014,
  0x7f908004408000a708000ad025d0100181c2950001c8f9358002a0cc44400080707e40058cbc49c000e0848da9000458809403414000080860b570001908082080181d000bf480b408000290866dc80720ce2e0026c0800959001d0881a809cf915000018808c0801a3f000ca080400803cc702d4e082ba0800d3d001f5481b60577c000409753c0001a544cfc00540806e03000f5c802808000df015024804280c850001808081df0016208048080357d0083708008081e535000ac080480d7630009c080a6bb000488800a6da7cc008c0803e8700a654803a08002a101cff88020080c3d10004d8800a084c5850001a4803606a2a8002c08001a540084080480875d8100005080ee08145070009e48018142974042e080526d0221188132095f0c020a23d250002259c55c006808042cb000ed4805a0803121005ab8806602a47c005e8b3e00000608000672ab4e48026,
  0x4fc44001808002f52c9a6c8014027adc00060f241000280877c4d00006080cc0804285048498808c08012bf0038f080340800d8d0566b8803c065bb0001a01aaa4001e064460007609d5dab00000c816ed139e8035a04aacc0020084dc0300004c80360610d8011e08009d900fd8c833ca3cb24003008c8d4005425fb24000e080033d733c60801e08031990019f4800a0805083034e30802a03d89c003203b038006608226f10000c480600800ac100fc04805208018771b7b7880140800509012d408018233f90003a303474006e0dacc0002e08045bb0011ac80380801d950052fc804e0800841086288812005a89802be0a60dc000ada19a8006008000d30f97f8807e080023387714c802608cf5c300008082e208009050037dc82100800fa110f8d4801608004fd9811b0801208002d703b49c8066080006b080039702b981002c0801c3d002048809a161a9c0036,
  0x2a8acc007e08000ef0c5d188168032e98006608072cd01712482a008000b308000f12bbfe5011a43774803c00800503005b98802c1e2ec000220804be3000bdc803e44ce000012858014003c06172c002a0805e850285d08060083438d0005f080180e7760001e241eac001e074d9800ba028384000a080605f000960808c01a3d8001808020c513988880ba080667300332c80b8080062f8e0c2c803010a484002a1577400024119bf800fc0801db3010b0080140800f470cd2b8804e08b9993000014800c02e13c0016488ef8002408016551851f0806e17a944005259d1b000420807ba900072c8074080033500691c803001a8ac0262a2d26000ec08001af04a06880900813fff00062880240800a490cb560800a0800cb51111bc806816e8fc0076080065302b6b08134080b25b000b08808e0804531012f0c809e15cc1000901bfdd0002e,
  0x8013f9000fc4801e15a9600052087747700003c802a106db800622dcf44001c08198eb000f84800c08008a50056f4802a080078b1d7d808420084cc003d480ceb800222a91d400bc080189d024004805486ebbc00960afa4800044e1200002c3e457800241a36600010081605b0000c0801e3399cc005451069c000c0abb940090cc4b0c003c4b858c005002f6ec0042090601f00002880281c7118004a08099f100019c807803dc6402e0080050900bd2481700f874401aa3ac0c0009075afa0002e688074009c08003b902dfb4803206c54800e40805d050002e080f0080013355310080220801df900096c807e08001df6d5840800202506c001607f110003808001c108003d7008961009008008cb003e00801008102370025e0802a25e75c0032186668002a08000c508000e316a5dd00ca0808771000240804e,
  0x800503061f20852e08015d70fa28480b008375c001608a4279000018803e083ddf90000ac80600832c8900006480120e6ea8002a0800dff00f26c80120802e3f0015a0802408003df0094a8804c08011a70021c0800e8df4cc001898a694000a8875e000b00800241017f00800a0800b8d001854806e19f5b000180800e2702d8e080483d18f0004808000e908006d30126410222ccdb140028080297500d9d4800c0800eb7264abc802c05347c001c139cd4004e0800607a8487880621ab48c000a080006b0976b0803608001c902151c80082193dc02ce085a49d00022880240800cbb07ca7080780570c0001ad6ba6401b0168b9c02d0042f4c004c080027701b294805408009fd00420c803e0ad17000e208013872693dc800c08000650935dc805c0836a0f00005c801c080298f01671c800c0820eb50000cc80060813c01002b2080200801eef005f20800608013bb000f1c8016080021d0223088026,
  0x3fbb8000b6080329f001054800abbe9000036323ff400360846727000048802404b0600068080474d002dd0800a0814ab30000cc800c0800a9381ce64802608000470842c88084028c3000780803f7905cc60800a0802f4500db9c800e089d53b0000b0801e73f52c0064117e64004e0800c31005a9081560800347005b4481e6080033b1fb64880b60d4adc0012080871f006608801215d42c0054d57edc000a080ec5d0014e8813404ad8002ec08134290000d881e20e02cc000a08034370006908050080006d080018535cd71001e1cbc7c00160804855000588803208064f700190c801e5fd6b800ac10f35000380806c65000e608012080b9f90028548010080122300108c80321fc0b800ee080189b0fb8a4802408000a70ba654802a100003b3537c0801208000b5080018507d0f500b0082ef970004cc80360bf170002e080133702accc80aeb330b800f6a3de74009e42d1900088,
  0x80051b4d8b0c80060229b00038103a60001602d1bc0012080079f03309080a4080930b00f2c8802e080f4750008ac806632c9a0006008357a1000060802c01cb28001c289470002608531610000d48016025a58005031fbc802aa01d46c017a0381300332080099b1ed8ec82aa23557800300c55980002511ef4004001fd94000e0800745002db88034080007f07e8108048081dce1001380800808001f3100bd08094080002b0c4c0880140800a97112de0805a0bd61c0004092c7c00023a7420000a0880a530000fc80620bbb3800582889a800b6080146f1bceec809459e2b4006e08023270b9668800a0802ab90007448018080bfd500054c804a08000c70364108022080b2ff003ef4808c08075a700f9dc81560800815098188824008f818027013ddb8025284f374002e0805b490177d8803c08008cb003330800607e48c0012,
  0x81a50f000170800a146c7c000c08ea0df00003c804e08f729b00001880560801945002c3c802208013ed249a08806608052c700102c804e08000e90800283011a91000e0a6024001c08c1fdb00003c80e4080283f0062c480504a827c036008009a30047b480827907100012bf16840026080d783005e0080100816a15000a20809202047c007c08032d1000804800e04f0b80004080012508001c10d7ee1008c080025f03e9488016734e7400361fcd10000c2017c800a20842d2d000324802606c9f801360800b1510f2fc837a0800161080044f00a7a900480809b9f000d88802e086f04000c08003a11febf480180802f57043b3c805608004c70800647005d99003c0806c8300451080a20803b59000434803008004b139da14824c6475f401da0341e000304a2540005e08496c00320801bd1000d60801c0801c33003768802a080046901425c80ae0800aaba0060880180599b8005c082b0db0000b0807c080aa95000228801e,
  0x40722c000c08000890800287188f1d004e78c360000208008c3a820b480280f6edc0014222644001e075968019e055ebc00720a5c76b00000883a8080023b00be18833c080101f02c18080a2100010700ee64802409074eb000014800a3858600012080010f020e8c800208759290001b8800a08012b5017a84802613feb800160db45c008408610b50001d48074035b3c005212cd98000c08001cd023e80801e080172314ed4c800c0f4a9401081267d40020331ae4000408006d30022a480604bf0b4003c0802e3f005334801834e744033e080792b000530807e667844001201c2b0002a080040f03e29c842c080251901e31c8138c5e964000a10f86000543b5cc8001209323e5000024801a074d2000720c323c008e4640a0007e255a4400a83af20c00204cfa2c0004179f0400e608003f504cfc08018,
  0x563f20001c080006b22837880260813799002f7480d20800d55069e7880e8080653f00412881d65648d4009a080020900b5c8801808b4ac90000188002080eb85000154812601e2d800120809c4d00019c806a08000b304071080380242e0000689f0e4006401c58400029674a80016080021d0800283027d8d004a080368f0007b8800a08001c905e50c802a035520003008006b9020a0080240805afb0050b8801e08016f9022cec800e0304600066080157f0044d48052080801500c09081b808231d9000080812a080001f080033b4c1a6d029c0e7cec018a081059d001aa08006080106900bae480c0091b5400300a2414100000c800e79811800960e362c00f6080154305a340806679921c0076037ff8003832ed68000a1b9f9c001a08012c100c2b0812a58c8cc0036080155f02c550801a04ba04009a0540a8006608010510010d480ea039618003808002a50096b88022,
  0xc52af400383a462c003624c850001e08b1e7b0000948010080efc5003204801a08001cd022c40800a08a712900003c8068784bd4000a0638b800180800cf7010578809c01fb6000540804ea100208880740801b4f0009d0807c01f9f801800234a800b00800137080082100e7390010033df8006e4acd44001e0822883000ac0807e0809fb300346c8040c82344000806dfac007e09e25804c0080008b40f878802c03dd2000de08017950053fc803a1f7a3000722e6614000c3782ac000808016450a5724805a64bf7000d801d0c000409ede40005c080062b5b2428806a2df65400201b2084004807e7cc00104c93d4002c0800e353954ac80dc08002bd081564800e0800e6b02685880107034b8001e080038f0066cc804e27b760000214261c003a08011fb002fe88102080159705cf1c80de2ecde802e4,
  0xb85b400380429940082046ad000b4080013d023b988038873a48002a0953d8700001c801208135cd00172082626e5c4400020808225008b58800c5dd28000126adb94003a029ec800bc080cee3001970803407fff8002621ccac001e0569800024080abfd005d8883343feeb0019a080048104525c8030080125f00361c8010080351d000894801808002bd6d90748012080028339b95880fe08047cb00cd3480220eb968002a0b7b4c000804db540040022cd401460801cc901b3e881aa0801297297e248198080084105f5948016021ca8001a01b0440052084764b0003908038b9f0600004487d880014080016731fe10807008001fd0ca2f0808a081855f00036c8078080082302b8b482060d7f00019c02b668003808ac6b500005880340800a3100195080120806863002a0c811a08005ad0197588032076afc00be0802f5105a70880c6,
  0x48f04000cc3d8ec0258081d2cf001a24855e0ffbc8010ecb998c000402cd54001210000fb3372f0806c03a0f80054c433b00002080144d001a0c806a08065c5001f6880de05e7dc0006a24230003e08038b70005b4800a07e720000202221c000a08890d70000488008080ea6d0003e880362dc93400280ca05c005a080179f0bf7d8800e080d01500020c8016032dc000b60906c4000a080158f007a408002404864001c094c2fd000024805a08037f700213080420800185d23d5c80d817672400ba2000005bcc5c881560804bb5011ebc817c0d7ef4008808b9c0900005481143196a404d4038b44004403b0bc0006081f35d0001f080780260e0002e826374000ebe977800400803a870110b8803c08013bb262e308002386f440054080135709151c804205aa0000b4462d28001e56e2bc001c,
  0x8006658231b4809a08002f519ec6087040803fe900bcc880dc08000950269a08024080797301150880260977e9900001c8060080028300911c801c0801345029eec80120800853002a3080020800751af20648030083b7fb000064800a444af80030080005313fba8806e316cfc00b811ed640020080015d080018d00d6cd004206e7f80030031958000608004190481f4802e20000053be740802018bb000016084f90300027c800881f02c0028b8b6b40024106fec003e19f55000766f405c02de01a728013e0803419000cbc843001a6dc000c02399400060db768003208153a700229c804e080399b000e788084080040f0d8e0080220757140006080009506a770800c0800d21007ea8803e0801bd902467c809a0802c2300c4f88024080291100fea08018080051b013590803c08068110105d880d4080729b00541080480800f7f155ec08064080069d1e7c988042080769f00273c80020800425003a70802a,
  0x805cf90024b4801869d25400020800125080013900e1c9003602d5ec004608018d91473908108080078d002400863c08001df3155e880140801ca5006920808a08012df0108d4801e168e50000608023e302b21c80180800e9b001ffc801c08bafcb00003c807a230018001c08000c708003b3058a71006e081bd0d00008c802a08003ad171940802a0632440018080909d00713c8040080008b08000b504e18d005620aa70002a080033d00481c805e08002090800503006d81008a0800abd0223a4800608001cf02c520803c08475d500004880ea0819db9001ecc80e4d3908c06ea8a7a28002c0803a1505f2a080400800043055da080065ae37c015e48ec3800060800ae708fa34804e1b1990001808004c791fd0080d8baaf700006082bac900034c8004080266500363c800208153800160801fa50021b4806005358c002c0804efb0002d4805806cf840012739860005008004a917b4808096080118300313c8004038244005c,
  0x15dd3400180357e4004e08002e308cfa084e2747e6c00ca15f9a8005004fbb8007e0800ddb00e80480060800acf009d608028501c90003603855c005a05d510004a080099b0040b4801e2bc22000780800871066ef08052080685d009e64802601cc40000c0a56eb5000008801e080222100119c801206363801b45212e0005c08000a3381e68800a0ec1e4003029df0c00200801d750154dc805801f14c00ce0801b3104bd78811e08001a308001e7037cbd00da08058b5000cb883888fc1d8009208962e100005c80068210a800541aad30002a08fda4001c082a5f900018c804811b50c006643ae38000805313800522b473c00d80800dab009edc80180800463004d348002080dc850004d0800a08000fb06540c80aa080094f13bfe88220249cd800ae86cb8c0008090629b0000148018080591b00764c80221a4fd80006,
  0x6520d4003e339df000f608279c01da080c401004630808403435801c854af8800be0800eb1030444805a16ff08004e08007270042fc8068081284d00095c80ba052208000408002590061e0803e080198100db1c800a0501f000a8080aed1000300803c080290307fc988038080041b032e5881d804df5801ce021774000655ee40000e03c694002a0e5570001e1ed57c01a23b86b002d2080338307dca4804c081779d00030c80c80ac094005806e70c002408003d1bbf9d480264b14c0003c08001759bee28800c024530005a082e5c001c08000a304740c817a0800e171fa13080026378f4004e080023b0800503006b3100040802195000d6880189952f8000e080357700274480300805f6500062c80400bcf0401f82c4ef4005a0457c800380bfd68000602bbc4000c08052c90004f4802e24b388001e,
  0x8217130000e48006132d380026080c3d3000224805e0801d950015c0800c08002a10c9ac8803052063800206ca88800900ea59800063fe6b40024026854005873092c001a312bf0004e080159b1d0384800a0800071033780800c3419e800720237b4005c080006b08000c108521500ae05aad001f26ae31c0082080595700637880060802309005fc480180803c4f00eebc80200800a9300173c80a010beac002c080102107b3d480420800d817496b08604081a4650000a8801a06b0e400220800dd50696f08024235ed8002c0803b1b012910803005cdd0009459cfb800140801aab0e6e60808abdd19c00160a1d6000540e45b80012080017b00c6b4804e0800653007e18804a080974900672481a8088fec001e080045502fa4880185716f80020061df8006c08017e9000970801602406c003840c324003a08005f3495900802a,
  0x8017cb020238801e08008230219e480140800f4f083edc80ae08002870376e8804c0800175036d80802a0801139025bcc80120800059080009d1fc639001808023f90027788030080926b00f3a88002080f6050018dc80220800e2102c850802a183e04001e08018f5015ea0804808030290321f0825a4c2fa40010cba0840026080749b002f5080060800bf50017748028788f0400500c637110000048022080035b0ecc108390d2c7b000b4043ff80026447c7c000c240784001e080033d04283880300802e390035a880d808028d90020c880a002581800cc0641a000240801421013938808c080fabb0007c08022081706500225c8006080074b0058b0800e3f4c6c00de1f38f800486bf9480088080160901f758802a0559ec00f00800d4f08da2c80c20814d41000c40801c086298004408090df00410080164b6b4c00ba080028d01ec60802071b2e00048080103d2686f080fc0b3c480622,
  0x8009ad4eedc8803c08aaf3f0000508022071eec000e080ecdd000170802808016d3174180818808040b7004c90854a08016db262a7c80080803dbb0186a480241a071c004604b468001a08008f5730cfc800a0639f000542d3eb8000c08006651ad330803608011830098c480900800e171ea4dc80cc08007b50612548006358740000e0800167080044303b94500a2b6fce000180a70900174080063d4de6a88070080f02b002ad88030080115905ea88805405baa0003c0800061080058f0625090038596488000c16da20004c0802fb30265f8801404b8e000220807b8b01083c804e0801f0f010a408066080007f080048104c795003c33d044001e40f5c00098080161b00a9d0801c1c3638022408388bb0000508166080006d080051b06a4ad011c0555a402040800a9703a24480f6080016f2b7d0880041591b0001a136f34001e080017f186860807e0823201000a64800c6e3f6c01c0020f1c005a,
  0x2faa6800ec01a4b001e008009f5085210815a0802fdd00081c82ae08091c1000280800a0703140002035d3800b2080b6330026ac801e0531d800540800dfd31aee080240800137402b5880300ac4880180080006504efd8809608008cb05ba64803e080448f0021d080180801c99008aa0803c05b988000c4965b0000a08010730049d4802c08a297d000074806411ba64002408155570000b480aa080dccf002bc08054049fa8004c08000679420008032082acad00008c80ee1992c0020a0800047080038b124b0d003008b3567000024804808002f500c59480081791bc0006186ee000060804c7f00493480780f986c008a080092b0136108222080016700e8cc80d20802b3d000dd881e408232070004e080c0415e60000244338400580800101010be4806e0800c9d002d508064745ab8000c06c0f000f608013f904973480a20814f3b000b40803201a374000408002411be82c8056,
  0x800dc900ce3c80d2080077316a9f8803408003f508a39080201ae0d00052080429700036c801208002950466988020b58ba80004098be000060800a630016ec80240800dab574464803e0a61d930000108006025de4002208009490224408030060720007a08006fd01764480420807ef70015f8801629ed34007808d681d00003c80ae08000670f3c308026080138b001d84804e080127d029158809a080080501620c816208a330018001d070040e02cf4c022a04afe0004640e36c00381dc1bc003cc1fc64008e0802bf303153080021c628c00124250c80010080009d017928805c4fae70003c096d86300002880280705a800200800481021a2880a21169cc0102059e40001608000490c39548030ae704400122165100020080015d080016f05f9f1000c171568001008000530800419046c0900142695d00016042384009617d7380078,
  0x893ad3000048802a08251050006cc80120800301010e60800204496c00400801387002a9c80060692d0004418ddd8008425864000046aa2c800080bf6d8004e4d8a14005a041708000c0929c000240800755001ee880060802e330717048004d180ec00680800a7500225480ac08006f700e90485f608000590f0d70828808036e3002240803408001e700aed8800208a422100007c80107694c4001a07b400003031e1a0001c85630800784ea818000e080ae6700551c8006080025f080035901ef51005ebb554c0036080260500880880180808d85000f18800c08006fd0e00a0808c08001fdcfddd8802e9b63c4006c29fba4000e04b008006003a4480010108e580024a315b0003c16ef1800f8046da800228a81b4007808041b7028d0480060806e29017238803c03e1f00036be12a406b64de388004e,
  0x800dab094ff4806009f24c900001481540803d79001824804a0ebe980012080161502cd6482100824439000064801208086f5001c008694042dc8000c0801afb000840803c080050b0416e880186f775800244f56300014021fc8002e08011810fe84480260800e4b0bbf00800a080044f049f2c80720800a49716688808a09f98400080860f7f00013c8004080b3cb001bfc8038021c1c006a08002c5057348806c08193b5000fc0801404e208000c081c6f700008080640806f3d0005b88036080259d001764803e270a10000a080013908001a300d32d004a0800c730066c8800a0239ac006220e790001608000ef080013310b66d00069e7348003e08000c5a03c348052cd2bb80038080025106ca488058b83188003622aab4004828a5d4008008053b901853c804660c09001e008013d9001bf0816a068ec4035208001a308001bb0873a9016291cd94014c32b52c00a0080bb2d0082148012,
  0x800065241918800c080531d017b00803a1d2a7c006e0800a99030e3081de088b11700005481c208056f300fb1081b0080005903f930800e081196f00112c803a0a8180000202e0e400182b6a5c005a080125f006718800408000970800101122d31006c41cc88000c3cd9e000300d4940007a1d1a0c011808002bd01338c80b008050530257b4803635c210001620f3ac02a802267c000a0f57c0009203df040040471ce40062a88a9800308730e8000a08d447d00003c8030080085f050364859a080109d003f9080121b4824002699c5e000341a5f68005a051f54003e08075d9016318802a091e140006080032b0694d8800a080051b00a62c804a027040001c2318280024d9ca400002467e0400960570d00004080735700538880c2080268300074c800c0801e8914102c801c10000e30283ec80740800223080034703a50500b4,
  0x803d1f00cd14805008003fb0137cc8064080067900387c80da140fe0002402d218006c05bac0001e1b46f4001c0800ec3028f14800c080178d009b04804e64a5c8003e3b07dc00a208244bd00008882080800853d1d798801807d9b8001808859db0001088056080030519ef2c802a083ca9d000118826a0bcf74f0000048010080e6ef005cac80802d1ebc00820802db500417081880800175080077300c52100100812adb000b4082780803661000cb080284a3e80001e4e5e8c0050080273500093480585120ac009e0800a93002548806408931b7000030803e0814563002f4480160d3368002a92547c0030165a5c003268bc9000160fb9c4004261ff80009008009a90017a0801808017232102108006095fac003c450f3c001224d18800300421080020080d387000548804608314510006248062428998018608318eb000424818495c46c00b6,
  0x581b8005a12b3c4001e0c8a18000e0808f15000484802804ef54001e080006703e700800208c2ced0000148036082475d000430804e0800bb90c887c801c02dbf4005a70627800d2589ecc000c02481c008a08000e90209b880184374d8004205dffc000c080cde7001794802415f3fc003c080290300609c806657ada0019a01b18402ee6495b0008e083436300014480200801813000c6480241fa5540016080123100630080020510dc001008156bf00021c800201aa28000a4ebfac002a08000bfa75bf08018082011d0000c080740801645015c0880d208011f52299848292080a8b50003f0801e08075b5001c14804208069b3010b90801408008510026c8800a049a4c002c0806b11000b2480e808005990f5f7c8006080040f8dafe0807a08001eb00b5dc80c4114da4002c08020c5002a8c824a9dada8001e9cb2440236080075706fa10806a,
  0x3a85400020800071080031d052fa1003427eda8009603a524030208879770000e882f20801a7d1e9f8480246db174000e080280d06f800807208067810026bc804208071d100045880460804aed00e9948020162bb4002a01c108007607362c005a080010d04b6188002080007f0403b4803c082b18900007c801e085df530001608030495d4000640800067080013d0611e900180802b6d0c6ac88096c2ec74002401d8bc005c0804ded00b8f4808e03b28000b0062de002a60c7bb23000004801e080017b03c99880be081b00b0000e4802a786c480002080741500f6dc801e0888c8001048aa8800d8db073800180988def00001880360976140078080026500f81c806e0a2f5002a608029d700bc8481380801877000a6c801c061c740078080157f006414801808058d500045c80066d7130003608002c506482480060c9108002008379190001e8804e0807c8b0002448022,
  0x3f5ac002a08351430005b8802a080355100b5d4809208047cb0027b080340800a9300cd98802a0ea48c000e0a173730000088054028090002e265314005a0800bb70075c0802ca16c68004c283410009c11b9c8013a0810817001304811ed1752800060cfc24006e360100008208031f70008ac80b402baac016a144bc0000a6f441c008cafab0c019c0802acd007d4c80620611d80042a6ce5c002207b5d00096080044900bea4801a6f217002280807d9f012020817a082afa900022c802887275400de080028d024ea08054d02198018ea21b9400060806d27001ed08022080024b2e029c803e0800f7f001b508010080041b003cf0802c4dd00800224668b400b0081910b00013480b203597000c008102fd000750809207ce34008a082693900008880e808011f50054d8801e0800053080016105b98d004403976c0070,
  0x2b317c019a4cade002e0168ba000360800a2102f7b4802a083649f000120800eb9f83c002e0d399800300553380012065ff4005c080285b00fd24800a29b5d8001e04bc3c003c0801c190008f480060800653106638803208002f5005f74806a21f8a0003008003fb127b0080440800ffb0a8278812008028310016b881320801997002a5c8006089414b0000288016080f4030001bc804e08002a1084300805a08002930f120c802a10f03801c4081d0110012d0800a0c10440030042c3c002a08000470ddf5880125bf1f4004e033798005007faa801020803fe900d23483304578d400045ca8ac00020801a3500fd4880160800071080032b02d8dd008408008a5002004800e080264b0a7d0880280805080042080041b0d9464806c1ef9b403021faf4800de3bda3c000608005271a94b08022081b7c1000aa4803c0805f95019a4c80600800dd3093594803c,
  0x81682b0000dc80360a4cd8000a080042500c7d48038bc46d40030100d0c002e08001eb0c41288014080127d003140800a080154001a080683f000a288064051bd00002094650300001c804228a30800900824c4f0002d880d20829147000134802e310fc8001e080030593a20c80920bc87800ae0e899c02d6d555a001d2188454021e0ec3c001b4080030135a498800202eaa4000a08000a796ce40802a0c444c005608250f70002c0808408031a90027888034080be090076b0801403495800160a99f2100000c803008efa0d00006c800603dad0007a0800355009e0c802208086c5000e5880ae04781400480801777007e54803608000bf0f4080815e0800fe9002b9c80d213472000e48dd55800f60801d750013dc8006097546b000020804208004b10235b48022037c6800420800b3f01c674802608004a3008c988142089d51f00003c801e11fc88011a,
  0x369be4001c041424000e0800cb50015d0802204d394006e084589300007080106215d0005408009a300de18819a3879ec052203325000284249e0000c36db18003c08075890005708036080b7cb000a74800e080017f00c0c88028080a745006708801209261e700003c808a080045d013200801a08635c005a03c9c8019e09d384000a0856add000048808603969400060800251064bd0805e080103f06639c803e080d2c7005cd88004095fc4f000030800e08048070052548010080077902b92c80183bcab400600234e400380a8244003a08010fd020520800c08b7551000048800608003970300fc8036080a4d5009a50804e02598c006c08146030016bc80660805b4b015ff080e40800101167e988126276d7404200800c950131dc82dc0802e3f0145ec803c080560b02bddc800c029ed400061a83f800680803b710071c8801e05540c00060cc970001e,
  0x800bdd02584480161000035080004f05fd310024cf9b5800a22c8aac023c01c60c00600202c40094bd1e3c010a066eb003fc08f158003c08027e30de560800a080083f017604807e140af0006c45697800480800c7703c7f88030725a78003208005add1acc4800c02c4ac00b408003cb003b2480340802113007c8c804e0de4e000360f6684004a08149c50001a08082080eaf500474c804a08014b7002a28800a7e927c002a080208900cba080449d3148000a05b08c008002aa9400ee27208800ec080019908001af06605105b00800b2d005550809e2dedd400280800a63773f7c80200803f0b00e45c800a2a1c500002af3484001c0a92cc004408b7bb900003480360b5ba00034045b8800681d9d98007c72537000260621ec005e089513b00001880243058e0009008236570000c0813a01c18c0054,
  0xd2d800032ab8084006008061b50003a4801013139400120800d8b0206b8803208cf9c006403425401ac089debb00008c80d6080115f0030788180080033b0b45e884800800a57001d8880c8080096b0043a8801608010b1029664803019e9fc008008000e3294a8480361735a0003a0803fbf059c048018193bfc00c801decc000a081028f000648802c080d20d000940800c03d88800360c3c2c0058083294100054c8008080044f08292480485f2d5c007e0800a3956b81080f408001b7235e18800c3e05b0001e080ef9b0005ac80080801021004424800c0800679029a94800608009a3002a80806c0802f290118a880700800709005f2882acacb33003f60800329b453dc80c0080009702880c800e08018b30023a880820243fc001e05c9e8001407d3800006080a42700170c801603ad2800140800101095a2080240200c8001e080085d004f84801e080351d05d1a08072,
  0x1ad6c0026034508007c1fbae00024db4cc800ae23ec4401161460b0018c0800a1f4242e88022080062b0092c4800617f028005418804000066b3e1400920800f4d156cd0801001e690002a0804e3d03597c803e08000e91ec520809627b3ec002e12559800aa01ccdc01da0801105005e3080d6201b34000c11010c0084065b140084080013d0174fc8014080027700f23c800a08006fb0505808024080028d02b098801833aa880024b304c0000204201400247d38b40006080051103558880363154cc000a2465b800e60812ac10009d4813208012b50025b882a6080170f0032ec8064080009708000e511109d00fc68328c00420800d690016f8811615649c00b4081e0d300089c805e0761280006da28b4000610a64000080a43f0004868bae0000a027e1c009e08003a10c46908028,
  0x5187000440808df700a7f8800c21db7000480801471255c408078227410001e0db1cc00900b68ac005a08a144f0000408042080025f0817848006103f10007c75ccd8018e6967b4008a024928003c08006a30b6f30802808007514455c0801e0806745000dd48096741648006e426b5c00ee080283d0011a082ae0800a85005e1c825e194678000a098a6c0014a2c2cc00b2080103f49a418801e09573c001e0800c89002010801e0bd8f40078b6238c003608b6ea30000188014702130000630298c0024080238300121c80760b4d50002a0800dab004d04804e080b28b000480803808006230fb29080b4040958002a09c810100001480be08023e306b508829c01e86000be276f6c00c01e012c009e0802ecd03abf880fc08000c708000fb0122f100540800df3004168800408038d500f0c0800c087736f000078800c157a100096,
  0xa488c0005a024b7c004208012730192a8801e080553d005c1c800c0800827003d148012a6b030003c081c41500016880bc08865eb000020812468bb180134080055d0800581007af1016e0801d3f037394824c0805a7f01720c807008023bf0009fc80600b6d3c003e03d960000c08001a3062e28803608385b100004c8036080026b02243080340379c8001208017cb0029ac803c01cf44006e08010f10038f0804e099846d0000148004080dc3f0015fc8114080098901629c8014082eead000424801e651260002208088930010d4803cd2c5dc00060779e800b4083243700087080a208921bf00006c805a080195b000c188278080b6e1001048802208000c7080023903d9ed0024021dd400ba08bebfb000078803c0800371006f90800e1659bc0184080028705f5a481020800841020aa880c2080457f050c0c800408022db02d7a48050080023308e54c80280802351008de4807e109d10000613f1dc00cc08005930029dc804e,
  0x118634004e0801c090009c880060805345014aac80e2350d4800304e0eb8000294079c00240fe434005e08005d1002be08006080098500873c80180ac63b300000c807e08096e500061880480807885003fa8838a089fac04b0ba819c00f6080588d0026b8808c03cc2000300801e01006bc08016143acc003c6d7c9400361719f00002386e54006408008e133453c80080db1940042080e80f002230803c08000e504aa28805408006bb0116b0801e0873dc00340800ad9014d84803203db08000a08000ad017f34804409236c0004b20d3400020224000030080134307e2e080100803b3900c780800e04c21c0114518f0c02640851cf10002e480780637f4027403138c0002082e47700011880220f8ff4002408ea1c0018080261505b1ac8024080060d1bba848032054f100036083352100077c80180830dff00005c806a,
  0x51e948006408061c90018f08114c8b4b8001407cc000090080cf370054a0802e59009400320800c0b5ac820801808000674f4ab080a81ff9a000ae13660c015a2a0b70000c172a88004202b04400203393340046031d580080080079d7a61e8803406e64000b60807e41000e2c805a99cce000dca1590800b664523c0004035b440042ac899000260ba634002a08160c9000f7080189cd7600036104e6c000a080f8810002a0802a100000d0800029afe835002c0297dc004608898f7000108802c08018c100e7b08010281070003c0800e1d009d3880ba0802ec305034c848e0a3a4802c40946a9d000020800c06ea28004e0d822400701c6efc005a04189800080816169000328801e0919f400e8080038b07f404803008009ef1353b48036080006b080013d2900710002927c7c001c162f6c0020,
  0xe8150004005ca90000208000bf7f9cac8012456bd800cc08060bf003370801208011831fde8480180800b890c06ec801c08002a540e7d482f601e028037c02d0600008021bb0003635fe64000a0800d1f0078308104080a4c50006088082080033b2040fc801e04f78800540232e0000c099d68006208062db007fac8004080002f080013d0a728d4012080012501b28880500800e8f01cc788084086d700030046ff0007605466c00b008000971a4c2c806a081c90001808001d307500080386388f0004e0800191080024102ebd500543e92540048082be6b00013c80281faebc004208000e30800301012b89001208ab0910000248050020354006a0693f00068080049d0c48808036080a3870031e4806408007db003b1c809801d6fc004c30ce4c015608004ff1d851880f80229e802b68924f402d601ae50000e0820377000094801e4876180030,
  0xd6934001c18678c000c0806f9b00882c809608021131285e080fe1f8e44006a080153d07daf080080800ac15ffbc0807c08000f157e8f8802a0800f6700213c804e051708001a4483cc01ec0805e3100097480ac08014a10464f4802008004cf0086a4806404cd04004e08004bd01677080740803f8b00398880060856de3000034801248984800240800ab500afd08064080534b001038804208048cd00045c801204b60000420800d3f480fcc801a08fa680022080993b001074803674377800aabc11c401c008002cf00981c826c08023630e455c81e408005996f1a7c8222080024b0dc6e080c26f88b40090969794000a0b9aa8004808007d31ed908802c5fccc000040800ad938dca880860816abf000d6c801072a35c00429710b8000808016c30013a8801c176c40003008011a5001920805602beac00060655b800901ebdf8001c080010f0122108020,
  0x80037302063480623e417000065ed75c00240802a4f00b7ac80280805ddd00038480020804de102a45880300b7598004608005d510c50c80bc0803173002b1c801808a413b00001c802a04bda000465b4d54000608000250e170880080801d63161de88010080fb170044b88050086db130000b880c611791c00580660e40126080002b0939f08164019f78003408001c97b9d808290085c311000260809c080051501a948802e02ce5c00200802a01020c3c81a20801a7b03b08882e4052a8000b20800989001b0c801408007b50489bc803608230f90000f8801c1f851000120807d630010bc801837443c00060b75d00018217a4000060807e6100336c800208006df051ef080400806a7b002370802c2abe280042080115f04c69c80fa080000b40572080ba080081504608c804a0b41e800220805d550020f480fe0fb4f800124a293c000c28de0c00d808090af012a948408,
  0x80401b0006e4836008043cf01e6b4804e08002695d4cb0801e,
]

theorem S0 : RSFrame.seg 52999850000000 52999850997706 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114010514110414514414514514514114514514514514555155555155555545140555555555554555151555515555555554555555555555555145515555555515555555555515555505515555155555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999849991808 0x0 D0 7599 = true := by decide +kernel

theorem F : RSFrame.finOK 52999850000000 52999851000000 52999850997706 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114010514110414514414514514514114514514514514555155555155555545140555555555554555151555515555555554555555555555555145515555555515555555555515555505515555155555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999850 * 1000000 ≤ n → n < 52999851 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999850000000 52999849991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999850 <= b) (hhi : b < 52999851) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999850 52999851 RSData.cov b hb hlo hhi
