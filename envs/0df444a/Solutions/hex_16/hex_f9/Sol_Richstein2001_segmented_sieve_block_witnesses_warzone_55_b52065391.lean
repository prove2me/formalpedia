-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065391
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:44.004648+00:00
-- url     : https://prove2.me/submissions/a68c107d-b518-49b7-8d3f-90c2db5f2f42

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065391. Every even n in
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
  0x20dd04004808000c7080040904fd6d003a08008c3001cb0800608015970020f480245f28b404260816543000f90810a0809ba1004324802803219c000601b600003c40282800140808777000220803c057658002e080006d0454d48002d34b78001c7c7310002008017cb026450806c0562e80076737d6c002a157f98002601a1ec0072080243d00224882aa080112d02535c81f8cc2a6c05220800d4f0117c08020080227f0007008012085fce700011c804e0be64000160800fa7572b5c80080800029a56e8c803a02205000240800eb1001038803c08000711a68b0800e0754c4001e0808f230039b8807cb9d78000200800b510019c0800608010250ada5c8084080006b37a1bc80ba5002d80016d5ea6c002c0a6564007c08000ef01062c800e022120000a06171c003c15e364001a088419f0000208010080031367a04080440ba0381620,
  0x800abd42144c80a808002bd0087b482460255780038080371b002bd8802a08000b3080026b021a0d000c080179f0397dc802ab546c800220eea7c001a9d6fd0006002053000160802e1900081c80120800283019e60803c89d9d80014080a1c5000280802a08b30c0006157b20005a0806fcb00168480de26f1b002b60820063000114812008037f70007a4810208003057adf008008091025500001080180800b5d012ec080960836d33000254803037a294001808024f701a494802e0848731000078804801c668006207ae5400188eedfc006cd7728c0006080052941b940801e08012cd383fe4802a0809985000190800cb78c08001e05140c007e0851bb300016080100516c000300227a0001e06351c003859a67c00f407ea44043e0864e43000150805408002e7080037701ee290014c29000006c2825a8001e080119b06505480180aa4340054,
  0x8005f3021e54806408000c1080035f01a64d001201f06800e004365800fa080132d0081fc80180850ebb0000e4800c0804a7d00b70c801214c2f8002c4937b0000c27a478005e3cc03c008482620c000e0aa223d000008808208038c5000804801254aad0018e01b38c014ad03540025008000350586e082720800dcd02521c80900801f9104ee14804808015670773748040080071f005ff480240f96e400d826affc001205fe50002a0dfa34000e0800397009a00807c08350dd00013881580d38580060080177b099248800a08a650d000054803808008db0933d4801e4dc9c8006c163c0000160b9e440014083985100007480282293ec001208000a303ca98806e7becd4003c080154330cebc80820800407064fe080a80811c3f0002d08228081e7b5000cc0809877ecd000400805a0d009930805a08006fd65a78c801e080157d03936082cc1b4258012a,
  0x80003b080024b0b7319013e3181440086080035b6a1de080c03fa9a0001e5d496c0088080287500e40c801e0422e800020abe440006084bbe3000058804008014d500bb98800602cc1c005a0697680036081cafb00135c8026ac7a10001208013eb0b3c74803c112c0c002a0806607000aa08052080c8f9002f348024066024004a0814ce700062082681764f0004808000d301ab8082fc465878025c08000c1350fd0800c08003cb00c28880300329e8009032d9480116068ca4001e08122390001908096080085340bab48028080da7b0036248012080014b012e1080140b095fb000008801005bc680008358e68000a0800a3103fbac809c3b070c002c0807d4d001fdc802a080da05007d60804209c16c00340806d0f006bdc80320807d0900565080de9b27cc028e080432702135882822c3bac00fa08000a7a05b4081100d5da0008a25394c000c,
  0xa2ef000601c133000460800b2904c3ec808422e03c00e408009590084e480120288900006080230303b6ac8026080021d0098d88012452c84000a08003e50529e0806e13ed0401da08009773b2b1083d87c4ce0029a0372c400220802159007278802a0842aa300030c80304dbe84000e08020770176a8804e0800cb5024f048058c9186c00240479ac004e08020471495f8800c02649000120e95bc001208011e7005b68801e06b79c003208000e322242880300806f830060c8802203954c001208036b90010e080182d9a50003818d1c00064bb6098002a080035510ed8c803c08023350ec7e480242399dc005a08010e701abb08024080008908002930458b900440800a672713a0802e08003970108cc800c023ab4005c074ef40094080b569000ec4806e2a2e700052080349100726c80a2629a1805f0086e729000098809008561250001e88070,
  0x80309500747881981fe83805645c92100046166a94003c0498e400085a754400400801591079794800e08174a1001ee080fa282414002a17a048002a0803c5b064efc800808003a90df4e4805a08003ad007e4080280953d0000c2ba9e8003c0805b3d00d920801e080e6cb00015c806019ae5c0072aff380004e225eac00680800269026134802e0800dab0bea28808c083f27100032080300351400016080055700b9dc8026467438000a080151701553480380823f9900023c803c08001f72ff2b4801c0804db302052c80e404d094017443929c03d424a49c01b42c678400f208a1dd70000508072b73e740036080092b010a20803cc8c318002a0800b6500143c80120752300034083e8c7000348800c080187d011130807408017270009b88082080006b6125ac806e08032b7000c888006080018d0c848c801252f408002e0817d8900018c8056,
  0x8015f700a1d0805a209244001208025970007f880180801337019e4880500cd08800065113b4005204e43800b42e6a1001522b9e7c00a2080b2a9000e9880a8093aaa9000028814403049000f609975f100001481b003caac00521c0680002c2ee5080034080001f08001c9766ec100120cb5ec002a0846c69000078803008002230092888090080120d0fed48806c13a1f0002a08008e9065364802008003ad012dc4814402683c04420bc97000020800ffd05bf7c803a0486780006084a68300008480180800565004c8c807a644d08005475f50000a60a80fc001e290ce800a208005db0234e480080297d40018023ccc005808003cb005a54804e158f8800440228a0002a05c06c005e08b5900024080010d170ef88122082bee30001048012081c0790000e0800c6179480066083272f00020c801601d7f00104,
  0x214bc8035824e328001a0807b17007b2c801271569000660800a1301847c802208002e3011ac080b60800de54606cc820a01cc40001c083dd8006208259490009bc80c414a1d4006010fcd4002c47b9c4002221dda0000e02207c000a080e749000c90801e953d8400300801fb507074c801208299cf0003f0806e08015250126bc80d260935000a6083437900033c808c080986b009f1c805e08003a100477080ba0804337001ee48006081907b0000f0800e600ab40042081c391000730807201ca2c00e2080025f041208805008003371c487880d2054704015457c02400c208009255128a88148419a48013203765c016408007f700bddc80060812b6b001450803408000e50cd6f8806204c32400128b73000040080001708001af0b0581018e0b6f44002a081cf85001550800a025614006208005b349b03880464f662c00aa24f6080034,
  0x99d404002608016c3024e508018080a295002c00802e08000438bac7c800e080f7bd0016b8808a08006bb003fc480063229d8004c08003cb0078908032080038f0befc48076080629f012d80803808003c7072eb08178080011b8104e0801813203000241caad8006008015370bbf0880980862e4f000058805808003d734069881ee08045a301b3c4803a021678003208003b300522484b60819e23001058801608076b700272480300804c79000e94800c092bbc005a948630008c0800e870bd178801608003470243cc803808456b50000c4800608000fb01d2f0805408447800284ff4b8000238101c00ca45d2c0001a021be4016e03b690029e080035900870c803c08015290d2d748012081eeb1000798808ca65740004c0800b990f12788048080004f08000c703ed79009e93c5e40036082c70b00007080b2da4abc00fe0952e25000010802208005810081fc802a19b3d8004801ebe800c8,
  0x80010f03399080620800dd304559c8018436bbc028811599c0076080004305f6408584221d68000a0804e85002ba4800208002e300a7e0803a080085d0028ec80260801ea11886208052080103900d92c80062e1430002c080002f5af5d8802e0803b71000b64802c08001999c63a4802e0800a8500c2588036d0bec40060692244002a375e88001e08003e5030174800c0800af109df74801a08003730c0f40808229c694004a5e98380010bfa31800420db26400261fb2c8001e0800e8f009b6c802a080092b003f3880a009ad5f5000018801408028c1001b4080c40803373003a98811a07bd8c00ce0801159005378800a0f3dec007808027af000f6c800ccc25a4000e0802a01009e50800408001a306526881c4081e9c700032081ea0846cf700003c840401ea4c0024d759f4000a080051b20bf6880440802da1000b60802a09629cb00001c80220805fa100064880d8080f60b000198804e,
  0x7c5600054080ce65006cd8800608016db0883ec8014081d69900079480180805bfd00295c800a5ab580001a1000017080002b3f541d00ae241eb00040080005303bcd0800e09cea9100001c80520800e870025508038080343705cbc081980807d0016808049e50007c08252081a42b000164801008673ed000024805415f24c0024c02a84004808162d9000b7c8048080ecf3001a1c802a08001190427f8802401ca700068bc5d000216081883b00010c800a0800cfb0285c08284080158f01a128801008009eb00b628805404adf00026093a9c3000014801651ecb800120801db302261480320800c95019ff0802a798334001608025730b28f080121b494400620b74a8003acbeb540060aaa08401500800d695081c4801e1fb828003208025d900c29c802808059990213cc806808d2e400460800c9d0291d8804a01b974005201d9700048080715f01caa080740812bad0003388004,
  0x8066070006e4816808001d37da7d48096080031303f780800c04a95800260800a6f0114d48030080055d004b1480a80801f970bfe84804608019331646a08042085a94001839564c0006080503f0004e0803808007bb00433080b4315718010e0800a8b01c64c80ac0801fbb00096c824208001f700cfd080c00801fff00083080d2892534022c02379c00747ee314007223253800225df894002a084bd0008002443000161af4cc005a080059305e59080360804f850114fc80380b374c005e080001d4be1a8809c080f50b0009c0804a083083f0006d48016027600006232405c000a08003290176e8803c270ff0007404ece8001e082f1a3000094804c8ed3ac000c08011150010d4805c080329f0024748144a3351c04de080040900bca080da0800161016e4c82260801231069a20805a08013f900735c803c080eec900039c80060800161011c58801408023dd006f808070,
  0x2407d4005c0800dd50c78ec80700800e6b05e2e4801e1f3aa000240800a6f0034f88068080004398ada880282750b80024080021d00f870808602d2d4006008079af0090c480220800821016b60803608004b102a63c805a08146cf0006c0800e0801a6b004f04800c0800aed6955fc8006080130700d700804003e88000d2080074f1f83cc80ec2358d401860f6068021a08031c30007ec801a0b3690012008001b700fc10803c245558010008009a9004158801a1c60f4000a08000351523708030033510001224677400020803ae100b1b88048080b0ed0002d880300804c1b00060880a203083c02d60e2dd800be100284002624e8600024080188f0029388004080008b065f708048053e80003c03298800181dfdd800183f0cd80074080042d175640800a592fd400360836b210000c08078080011b55755080843d6c380048223cc8001e,
  0x808e7f000dc0800abe7184001e0800283068f10802c090b38002e080110b0014648002084d1670000588010080413b00fdf88018080aec5002928809e08000a7614eb4806c08004bd0bac1c8042057af000400814c6f0001508048080008b0666c08032bc587c0066080230b005b708096080023901d15c80480802beb00088c84540804cfd017c4c8026080034706b9e08066083350b000754815c08045130017d48076080c9410058b0800e06bf3c00065db97800e808000fb02aaf8804801fbd80026159f64003c0805c870116fc8046081085f001c98807a1b3664000a0800a7b930f908074021a18004208002ab00956c802e080f4a30018d8800e080081500cf64808208134c30025c8804e08001af08001bb0dd8bd003e09c630700001081000239100332085e4c900014c80a2aceec800820356c400fe08045490046d8801e02525c00220801cf9001f38805c082d4bd00091081f6080015b0800a2100aa05009e8d27c8000a,
  0x800dcd02b668801e553b54009c26e5fc001a0804ee90256f0800430157800540815f9b0004e080140801183074828800a157b540032740500001026c160001a08009c705176c801c08031a902bddc800208ec90009608066eb000a1c80b80800c5f02a6e48014080812f000aac8046088f20001a080648d01c09480cc08016c3005174813c0804f6d000414804a087586b00006886a608063ef000e4c804e04f620000c07cc68000208010fd001d0c80100808d5f00024c800c0930e4002050b27c00243215d4006a2666d00026088c89f00001c8030080197909ee948070155c7c00200a0d8c001c081d6f90003548020073544003c08168970000bc809c090cae10000148018080b3a5003b4480ba9776d800840c5770001c03004800120801639000b4c800e1afac8003c080097700736080ac06229800080818b1500263882e007dc88005c,
  0x964d8005e0806fbb00fb6480f60802e9700a8c08020080057700ea80805a0285f400780980b8300001c801e043ae00042038f0c002208b1365000018805a081374b000c54805602441800c4080dc850002708006080006b0779ac801e080068301bbe8802603ae64002a673f18007201e81401c806faf4025009322dd00000c807408072070088fc8016051360006c0e7a98007253643c0164653e5400a2080049d00d868809a0777b40006abfc4800ae081d7ad00011480060591f000b408000a30244c8805a08002f500918c810e080024b02965880b61482340030cbf264002a03b0480046090b8ab000024803c7379dc00140803259000c64809c081c3cf00016c8018032b6c006605204800307034f800340801f0100e250809e0804e4f0037fc803c025dbc01ba0801b050213a883960d1fdc00aa084a62f0000388028,
  0x80121d02db1c814a0800d8d00228080d40800f7f006248801c0931e0016a0291bc009a029ef804e80844b4b0002f8801655fcec009e064960003008006f7013000802e08001391b7a04803c01d0ac000e10b130001e08e1a8b0000348022080005302f910801e084f21100005480440e7ff4004608000836ed0c080320d2f6400124b00f800726c21dc005a08081bb001760800607c0f4008204f7d000b448bcb802a260a3dc000a08000df0870908014035c1800a8080b3930001b88012080092b013c84800c080d7c00d2a0ac08001e08037d500049c8094080061f002eec808c09fd8400100803d79035484804e30dd40038a06195c003222b1e8005408001b103b020802e0806283002cdc800e7afe28002808009e307ef78800c1800011080002f74a0c1002c175fa800460801afb0031a483ce1172c00046080cf610001448026,
  0x80110b047ac081f219512c009e096e751000020806a08000830eb61482e40806d2700310480ee18ef2801f215d0ec0062081abcd00088080660e900c00360800773049ce8801e04942c0004080edf50019748002702b00003050206000061b671c009a080052f05e860802a0802c93000bf4805c08024a10016fc8046092ef8000c08089450004508080083bfa70000b0801008003fd12ba908002080010705a604801204379800543047c00138084a33b0000d0830a06ee44003e08003fb014d40802408005cb007198810608192bb0002f4800608042070004e08038121270003064e7d0026e02f12400a438c9240018080152b0b731480ac0804a0f0236ac80ce02069800220800257024384809c080015108004190170ad00300800d8100f8f48014080aed1000c2c801e09cf580028080094f003348802a9b4c54006608005990e3658801a0892fb700002c8018080363b0127348010,
  0x8086b70010f08126080582b0087c482140800ed105ca6c80020eb5680100080013741cc5880d20806803021fe482a2080170f1472f0806008001a3552e308010080101f011a908042080037785df048018081049900027c80720829a01000918816a0802ce90007e48048080060d3d94e4802808025b1004a648032b4e0e000461d763c0078080d7b30019a480560809c4d000428808e08005570219e4800e080f551002cc080f00803a790003e080960827f2b00032c80f0081400b001904826a625300008e1020e4018e08006d907251881322afafc00040800bcf00174c80067f1730005008998110000b080040a969800122670b40050082ad01000c1c801608315250005e880060b0664003808004073a20a480041f5e4c001e08024af0836b880200801d99004ee8801c0806295004680802a0803bc3007ddc80187d36ac001e0802be7041f40804202cd6c001202fb38004a197b9c007097727401f2,
  0x2824c001008016d3034ddc8030080005909f96c80ba080035f029190806015dbf0046806d0e004500805cd700030080d21bb10c0186080003534f1108008084ecbb000140800a082020700111c800e081191b000a30803009ea93f000010800606fa84000a08017b901ad308020025850001e0800293048f44800c4d17fc001c0800089c2e4948072d94be00032cbb424002e08002ab4d6ca0800e562f640024080004f0800065038af5000c0802635003d84805808003b91c2744821eb4e9780024021a1001ec0409e805440801537095850801e126234000c080159b0417e4802008fdc4300001c801c02d6cc0002c9bec000100c88e0007e4213440042030660005a080148d04b3fc80320beca8000404548000140800dc7001b68802e08008ef60cda4807208027af0cdd88800e091c54000c02029c0084024dcc001c080cf5f00012c804a,
  0x800049080013d573ed100140e39080054080006b193ea08084031bb80060080a10b000b1880640928b0000e10777c0036080028102bac88072030064004e08018850075588054538a200022080588d0055d4800217aea8000a2db4b400481f2fb400f2beb3d00036080094f0035ec80521f5540000208001df0375d4807e0818abb0001c080666eb9b4000a1e1860008404a4a800ce080982f000184805e080003519260083e002c6c0001214da7c0058025e540014083d7a100017c83fa0319b000ba337d94001809ec7c000646c3e0000e0800665003f74803607aee80024080276b000fd0801e02935c0016080187113acb8806827fb98002808006070078d880600403f8002008058df014818806c0f2d50000a0800cb96c942c80a808057d3000c54802008000bf080015d05c24d000c0800c6118e2fc802e446688001a,
  0x1d65a400c0073c2c001e8380e0000828c8d00048080001f080049d1937c1001008007f71258e0803608004251f38248050021f940018080062b006a0c8034bce47c000cd6c79400269da0a8001808237370000b8802e34d514009e08070c30004d080f4d907b801b803ae6800100ab2880038584f98003a1d9b2c035408002d72aa26c813a0800565002ba88060080cbc30008788006099f340046070f80025a080050b00356c8010080057700690c80360800d790b6ac0800808070bb005d70801c5fcc28000e699734003a080092b1b24488050080031300507880640800de725cb00833826ac10000a082e7a10002c480449d6c94001008015052ba94c801a28ada00018080085f00c3d080820800b2912378c80ae0800a8b01f350820a02262c00080381a400127c76a800540801ac90011e0801c08007c31ea00883cc0803ab702c8508090,
  0x803d9700103880ce08000e9031574801c08020fb00125480241f7094001a08763cf00002880d018ac38000208086cf0021348016022ab8001408098dd003470801201ec1c004e08273890001f08048bdb5000036082ed2700098c80220800251080026b01e8d1002a0802173011ae48138080390106c7ec803e0801145001430803c0801f9900672881e608082090091dc82be080016109c7d0803003be7004260826029000c64801018fe94000c346674001e080052fce6850802602242c008808031190163a480380800dcd001b1c800408007bb004b5480180808a5f00885c8038080457f001afc80280aefb400420800517015d38808408004cd00cde0804e337584002a7a073000080825361000460801c0817c030000a8801e080370300147c80566af9400040080160f0c3cc08048080004f0800481075b71004a7c849c005ea00da00240081052f0019e0824808009f5007c9080f60c5a8c02700801fbb00223c80f4,
  0x81ee110000a8806008001d3015d98802a056f04005a0800083080083302b2f100800801a2d001330807c08087f70003d8804e08128cf001c5c80a879afac002c0804bf10025f4800a16d22000080801d350162b08076080052f0097bc801408068ff01352c80340800233358e3c804e086fbd70001c880060c0ad4002c08637e70000c480880800239063174802c080187f002854800441b5e4009c1bd70400060801bc50226e08006079644004e08001eb0a51c8805408044290137d0807808000bf1b86a0800652f614001e0800f67008808801e01bdec0126080003d4e879080300802e9d008430804a08010a302e0c4801029679c0260025b7401441f923400b205edd005760800d690023c48006258be8001a064c94003099cae40004080017508003ad00ba0d003008936fd00003c804403258400360802527000628804608018a704779c801e0211e0003208013eb00790c80247f84b4002e,
  0x836b650001ec82f407d244004419325c000608008c375d928803c0800b9b00b75080962ec574011e0801849256f98809808013690fc11880521e02c4015c0818d5700036c82400800eed009b04800e08000971065e080a00803daf010ce0805c107108001e73a9e40018061d6c002e08007c92d74a0801e080049302e2548038783afc000c0828ae3000674801208388800520849d51000084823018805c006a0362a0017608009ad01acbc80160818c5b001308800e080028d008f9c8006080109d00f6a080040800371007ae8806801ba48001c0801faf15bfd080f808013f3001ee0801003e040010808008e11fc170808c02f10800a20cdbf4007c3391440018277404006605cee000140d1f380012080963d008e4c87e0080009d057e3c804c03b664001808000a3048bf4800e4faed000360797ec001e3a17e800240800f310054808004,
  0x80037701f3808008915230002808068bd0014a0802001cfa0019608018710009b481ee0fb258016e08181b10001e481cc3fcfcc003207f90000485dbe70003408085a5001098802a06537c00320804c010117d08072064724003608008dbc6620080760bfe8c003c08034550005648030080055d0185ac8098080015b05701c804008015bb014934801e04935000080801cb5086a4080660294ac001e0800acf0027e880588b72f8012e1d09a4012c08e6940162080220900ef50817e082232500012c80800800209270544845a080026b4cd5208074078ad8005e08002ef0683dc803cbd6e040030278d3c000e481838000a93c7bc003c080012508009a300caa5000608042910004b0802c080570b007628800a9b9a0c002c33e624000c0818f490003d480040816f0f00009c8054080b82d00032480022489200142d3ef9c00c8102ba40034,
  0x803ebf03551c8054082208100014c802e1c8eb8010e20198404940804f7b0015f4800c0803275013f0480ca080340100ec288006080026b0078b48036080064905d30080740801bf71784c8806c0808e1500e5408042ba46fc0286080f9b90000f08170080112d05509080280800c5b0dd280800c09b4d8000e080035f080040f0138a500041b5cac002c080149f0262cc80240f6a4c006408079570145d4801e08001cd02fa60804a0803c4f03bfd4806a080006d0227e88002ca37e40112221bb00030023df000022907f4006c04f00c005808002ef00d2b481ec0420840528019af4000804892c00180859f93000214801e05788000184cf15001268707c4009c60e2340022080283f0420a8808a0801bd90cad64804402ac64004608006b900bca0803808472810000b080042d94f8007a01a05400a2080af570055d0801c57e568003c220b0000c0,
  0x80361102f0c08028080139302aab080500985f0002e080446f02889c817ccb752c00a80815fa1000224824617906001a8cb31f001a4459a08008408001012ed100800c0800185a079e8801a11ff3c0010080012506b1248006062fe8000e080015d28606c8036061600001e081392d0001c4806a080119b006a5080623f23540006081802b0003a0802806fc30008608005570c72d48010080204d0a974c80e008003b948c8cc81189c474c01b830c7f4000608002f508004e10089d9003c54b6c0009c082750900009883160812d6f00041480fe01d4a001cc351288002c1e2450000c0fa3d800040813d0b000bd08014390c58001608001b700b2d4801201f5d800840800509392d30803c080002b06baa88044049970007c080025904f5a8804201c17c008408e397d00003c803c3c30fc008c0801127085ffc805e20220000140b75d80036,
  0x37c78002e02b35c001e31b66000aa082bd4d000a0c8022053bc8010e087d39500005483ae080103f0080d083ba0214d400543b910c00080c925c001e03fcc8003608ebe5300001c80062a0fd000186fd0400004080185503ac0880060491dc008c08061910041d4808a594b80005808041f3006f9080e002ec9000120729f4006aca6fc8000208002a10154b4801809a9c4001008005cb00459c803601a508000817657803a8081c9ab00032883e40800aa902ed9080460309b4009608007c3002958801a08182e1000f148004080175d036b04801a08000e90318f880180800c95001588802ec7c73400e60eb730000a0245f4002a080336700091880380b0a1d7000008805208024f5011bd480500801645018d1c80942a461400a208009f700b29880480483a8000c61c68000600801bbf000b40805410ff08002c,
  0x9f58ec01b8080254f00392c81aa0428b0005401af080054022280002408549dd00009880ae2af34400420a22f0b00000880400807e73000c78802a08008530fb1e4800c0800101080017501143d00060805dc1000660804808004bd010770805c4ccec8002e08949c00423f7428007e571d0400de08010250e2380801e080100300303c8074109a54001601b5d00014087ae3f0000c8801e08002690c4f7c807c08174070000e4807214f8b00036d466dc002402883c01b00802b550313bc8366080033506d29082700ce2b00086084c5850001dc80186352dc001618eec800501b1c480054080013300b98080663403b40054080010d0194a480240809feb0001f4803a080042d02a69080540807edf0001f880fc0821c470003f08026124dd4001e0800dd50c0718801e3eb5bc00a801eba4008206853800c2080701901b28480180801669007acc8036,
  0x82159f0005e480d00b949c009808218ab00031c8396080181d001b8080be0b4fb4002001d0fc001c0800dc7012ffc807a0802b6d00e1f8801e349d2c000a058968001a087b49f000034800a0800209825600804208001cf041fc480540800b23045a2c801a08047710006208028209d9000f608006b903e8148036080e2f3003828842e9c931c003c45dc3c0004080061f041cc4812c38f66400180802923030d148026082b7930002f880701676e801a646574c00760800f5301fdd0806c08028130073c88068080010101a54880040800115168180803ccebcc8000e1e5bc40078089a3a500001c804608020770067b08114081ceb5001b18801e04ca94002a080057700a668800c22956000060831cf7000204800c0800dd55b683c802608000a301765080100800167196c50804a080025902f8c4800c0bbe2c001cd62d5c00aa0805921017a6880dc08000df05586081940b461030000088232,
  0x935c4700000c800e13f56800841f4ff00004080032b041448808008149a50001288052069b64004208007c302b5c0803208005ab00878c817408007792427a480522766f0003808064db002c6085640800eef0012e8800a4b396c01bc08004ff0031bc8024087fb4002a08083a7000330804203cc54003808022030f15d48178080343701d6dc8002206c48002e057b04000ec201d0000c02e8280064045930012c0800119080023903652900120811ed90018fc802608023d500bab8802a080013d14fcb4804c437b2c0018085a58d000054800c01b93c0008080020b0133dc800aac15b00032127ea4004c129fb400420801b731172d08134089ccc100008880840800a21008ba0824a080738d00021c801231f0c8004a99c28c000a2ed04000504413e0000c0801393024538801c080442303c210802a178bfc004408001cf0186ec802a080312703d8a08012,
  0x5f7e8003408037490130b08014080085f0052a8808e20000072c6c4c802a08002c50e53c8801408053150013f0802408019a900638880d00800d810031f8801e08006c50021cc802c01b89c00c421aa4c0246080006d08004ff05fa0101f20235ec000e0b2a00001e0800e8705032c8006080096b008698800c084ae3d0000a08078080002f08d1d0806c08066970008f8805e2692d400a20800a9701591880568875fc03540804d3302b0cc800a084338b000150803c080f731001c68805008009430063f8801008004c1193f38804a080391d066b8c801608016e11888f880182aa938003208009550048d485e21aabe0006a04ebc4000808273f10000c4807c0800ab500252c803c080dcd3002b74803256c0c8003a0800089070b848030027bac00720801d4100bb508014337708001e0801feb023e5480340814521001794802c0edb740022471e2800960800cfb006bf480060434700024080076d056e98805a,
  0x986b04002803e1e4002a06a6f8004a8fb2c400540809299001354808e029c70000c0931f110000188056048cd4002ecf92100008080067f371f80801e08001c104147c8028080152b00690c806c0800d8501188c8018019e5400080cbd285000004806c1c5304031e08f94c300003880660a3c3c0028080188f00a6a48054080061fd1e404809c0807e790008ac80cc91bf2400143d0cf400a0069b1c005408010c113e0b481a005b15c012a080d745002c70809e080004f04aaec801c080110500aaf48020bf0b1c005e080060d0080a0801e08001df01875c80426d2ae000080803b71008270803c08046a903e608801008006d900346880240850c690000f0806208005db022504803408037c001804605c002c4db61c003604229000ac0862a310000488312082a76d00012c80c2080006b08000e90f9231008a01c7540006080403f0069b0800c085d680030,
  0x80037703339c800c02dabc0062abb8000030750520013208011f50707848114c9868c0082d8b49000180801ec70e0460807401af18003a057204009602e308000e082ecb700031c8058080001f07911cc05077d404042441f1cc00d408108d900040c803a31ada8004e02499c003808043bd003ba4801c35844c0050602104005209a50001220800fbb14e9248060414efc00160800f170576f0805035b07000d0041370008c03ab8800ca08029d7050d54801a141f70002808c4285000060805018c4c0000408033470207a8801a08001bb033eec80d20e746000c007ada0003c041b18003a080057705eeb48042080d513006e70806e08068bd001ab48022082bcb5000210802a08001610800727010cd50086080023312e33081488a83a000ba08000f1016ac481da26dca802240800f6b21c37082bc08002a100b0b88026,
  0x1eed000014162d7800a208000bf0ab11c81621da07003600543100028327cc0000c080017f080046300ead90002073b7400160800e59082e48803208336a900028480100800a7b001cd4806608000a3027708806c0800a1f01509080180820ab300012080aa0800e6b00d8ac813e509cf000d80817bcf001f60802a0800f0d001f7c800a0802777002328806208024dd00e65c8226080035b0059288098a44c28002206a65c000e081a96b001da8803408000b31a6c10800c067668005a080759100777c81500800551061fa482640f9894007a05b80800ac531e100008081b4f7001ee0805806b0d0003608064a300c35480e608016e5002df8806410001a308349080380801ad5004d8080040801da500b778802608005771cb3f480e8a1f58c0054044c34003e1a1878000a5c0cc400b608003370a20e8806c100000d08000c5686e61000401a808000e041774003c084fcd30000348034,
  0x80002f6e0f00801e1f87f4004e3afa180034038f40001208025730f4b248056080047f011230803c081293b001138810e08128890000f481d410dda40030080245f0ab52c818608032d1000a2880400800313d64d78802608040b1000574805809153c00020800115ce22b88016080380b003ef480360801ec111f010805a1b513c000e080008b1908e0800a0802acd03e82c808a1b1cc802f01ce118027c08072a301be60810e080b3090004cc80220eac00001e083ddc500018c801408003b919e3c4805a0800977032a388088367d58002472bb50006c0802cad0005b880ce0c799400e208017d5008a78813408006f7460d90809c01e218009a080083f47b0d4805c0a6abc000608000e343ae40800a20c9340036bc574000560800a8103640c803a03a920005a0b0dcc00d80801c730a8b04816291402801b008001f306a06880aa0801e0706a5f4801e0800257c6fae88184,
  0x29421c006608008ef058350808008aa7000300801583001870800c2460f800040802d6502301080740802a1300836880720802753001bdc80060801a210017488168080139f001298811808001854a0bc8806c0800f4f5531a080382714f000461eb57400f008038e101f8cc8044081435d000a548214080101f010a3483de090e580018080e8010050e8800c0800b150bc43080260800f250021a480903293ec00ac080187100183c804208001a301d5388044080eb0100124080245dd2b80024964790004808008235da120801c085a9e90000788002080061f002914801e08034d3000608802a0384f4009a0c6f60000c078258001402f620001e091d0c0046080c0bb0007f8806e08008f52abaac80d208003d1006428800a08004cf5252c480504638f400480c4f24006c18919c004608017bf1567b081b008000a31788308348080463900120080020801f7b00907c80423bfe48003c,
  0x80428301ad6c802408003df1fd6948030080487900663c808a5c2ec00026030cec004808bc5f10000148040082942f00015c80c8657ba4003c08013570039a4802e080e369000780801e0800623005c1c800808126ad00197c80fa08007bb15abc080780724b000380800359037ea081da0828d050004ac82d6081186100338080e21139c4000c0800dd300624c8080080045d029324801646f15800846c945000b408017f30111d88072035c7c0048080007102090480080800a3900254c8028080c2a700081c802a08002e72af4e0804e08007510042fc804204e9c0005629f3ec005a080208901dba080ee0a94dc01ec37c04400cc02058c0026031708000c3b3290009c182888008224aaf40036085e1800080800815004d9880240800a31023d108016070e5400622c584001cc66040801a418ac20001a05df44004e080be27000d30803a,
  0x80010f1e0c3c80482efa0400368920200072080268100671480420803ae5016038801e4fc434000e08010f3003aa0800c32d72800542b68a0002e216114004a0478d0001208909c009608000a71efc20848a44141400060812d870025808032080079f091a1483dc080521302c5bc805a086430003808097c3000d40805808012d104b450805014281000dc046ba80038081646b0010a880400b38c800120812faf004344800c0800065033f848002515d98005404fae0002eacf464000e08004a3003478802a1c703c00ca01aa00008c08022850148a88084081a75b0010608328080bb91003bd0801a0810bbf000df48016080017f073050805485f00800260805b490041bc80100807bd300da648048080116f1731e480441cfedc01da08468cd00007082b80802e0300bc60806ac715440006080000d278d00807202e764004a01f1180046,
  0x9d2250002a14302c0058027d8c00060339600054a90638009e08048f70071fc801839cc4c0054090794002206a1a0006e0db8fc004c5e9914000c0fc8dc001e0811da10019c8808a19db44001804641c003c08518cf0000fc80664c7970001808007ed0aaca080900807151000240841608023290006ac80ae09e1f801b027fa2801c008072c7000df8803008000c11b0cd8805a080181d028e24800222dfc000160b60ac00240a977c001472db5c004e08007c940f02880220800ad90494ac802404fb54002007c6b400b823a08400e45b431c000808731e10000dc805808002f5026934802a0807303002df0804404ac98023e01fe54014a3de2b800064669d400ec0350140120345df4007e08020e3014368802a08000dfc3602c804019ba4400ba08009d90764d0808a,
  0x81e13700058c80401e4944006008005fb023ba4804e082950300072080740821d67001238802e201d2c000e0802add02290080d21f4624002240ea680020080038f00a208804632b6bc008c02c72c00664432a800461f3584002636425000be080051b009d4480c201d1b00114080a2f7002198805a0411a402e8028f1c014e02c2980032812fbc00a20800557010ea0805208003c70462b4801ebe8cc000120800b3f001c5c8002081645d000548803c79552000a6020ab400423887d0001e3d9d6400060800d87009fd8802617d49c002a08052730019288052027774000808051d300079480700803599000cfc81380800b2302231480ba080ba530013b080fe047ca402940d717400b208002830b2758826008000df08003f104ac69010e080144506b5e4809a0592380012080009708001190aa5bd00b615c898003a08010fd00216c8032,
  0x239b80026db6424000a0c61380020080134f0799b8801202deec00540bd28c00540800f0704997c8078285c3400d20c56e0035e082a0e3000294815e080052f026d68800c0804c67004df080e41475f800283331c80012080127d0014348090113c3400202c60cc0046050fe80026080083f017c6c8016081a353000150801408080db004c88809a0b424c0090080f7b100108c80bc095b0e700001480582f98a400184ae194016a62a4b8008a087ea930000a4810e0800d8b006d4880d003d5180062080033bafa314806608006cd01d1c880a808003ad008948842001d4f800220463a4002a44ca00001808005aba3f410800618ae84008ab43330001e03828c003e0800a9f09deb88004059fd0010e0800a8544603480960802fc304f728802607dbc4003446f49401b63e1eb8001265b9a40014,
  0x8042830014688040072738001a08026dd0447048154032ed40146049ca0004608024af00666c800801ba0404de1203a801320c54540086080018d08002bd01941900064d7ed4000a1a2098000e08007d301227480040c542400421d7690001408000e901dc98804203cbcc000411f9ac0006080c253000ff0803c0800fd9015f18801803ee98000e9043840018080089f23f59480b406a60400ca9caaa0009208006ad007abc81660ddd3003d805f7c001e808000171ca4d080040813a99000648811408489230003c08036080ab5b0007a4800e1f6e5800900801b830064d8801e74fef40012059a3800b401a950000c0a44ee5000008803c643240002808073c1017eb0801e045abc0012080016f080044f00ab91000808a238b00008080280816105000ed080b003b35000642aaae80024438b4000ea0e756401f2,
  0x80177700f71480183cab3c003e0802a6b01bb9080100808f710004b0805c080028352167880788c86a8004e03f8a4001c0800083080047f047d6d006e0801ff302e468809a47387403720848439000120813222b99c0002080041b0974d8802408267c50000b0804608021af004554805c0847c6f00008c800c0a304c001205b810005e764b2c009e0dc2b800640800ab50015308110080657d0002508030080110b00751082c823dba00018080025f01881080060805fe70154d4803608010e74ef3d8808c0802afb039ce080608d512000ba5516e4017a0800d2b251f68837208dd61b000064800c0e7364000c081af17001cb4804001afac003e08003b9347b28809017f0180064274140006c5c152800300806fcd003a9880e00829f6500008880402e0c380050080015108004810353c9004608305270002c4803841aa84000a0811a3d0001c880780a87380012081627d000144803e,
  0xc0629400620808c89003368805a01d36c007c08001c90229a4803640ee700090080078d0227d0815c11e338004e080236300834c8032c0b00800400800a8b037008803ea200dc00249844b4001e080020904e7288012171644002a080fe5700014080b408380390000c8811808000f108000fb024a6901e8080baaf009638801e0dd20400643ab0fc0038b8564c00300802a8b000f04802e0252a8005c028cd000a2116f54000a080004f03bc28800208023bf00839c80120e1e5000780746000030100001da81a608018038510001c056f88003208016130f82e481d8083ca5700062481140803c4f001194835a08000952fb4e880b408019c7000f608054080017500a5d8806252f88c002a625d60004601b144004e080201b0043088296a5672400960720200046a6bd5c00020800bfb006c108036080285d0b3fe4805408014d5002d7c8010,
  0x88e5c0012454bb00048080031d017780801c03bcb8000803b0f8000a08013af0deda4803208be969000040802a0f50b40046080028d7cede0802008000bf3c5660803008001bb27ac408078080010d90b0f0801e174c74015c0805fa101e0ec827c0800a8b22ac2481d4636cf4001e08008bd460a8080701bb760007e0da19c003008006f70027e4800c0805b2500047480c00af674003c479a240032093590002e080a49300561c80ba080139300480080b41d8a8801e8cf2ca8000a24300c0002048b50001e1088d40082080007108001e7037bf1014603a3f4002208008ef0235208056c9aedc00e808004cf127a1c808a0800de5005730812e0d504c004c0806ca1001f14803c08007f7001d348038028304008208019ed001bf0800801fb20001c1769e80084080022300e22080bcdc124800d670698c0072080098f001a888036,
  0x804a45001230802a25920c002a0824ac1000a08805a0612cc009e080421f000e38810202a7040252080061700281080121ea03c0070082263f0000848078a8540c000828b2fc002808231350000b480360800d8704b8d080423eeb6c003208009552f79e8836608000e3040e3480043555b4004e295ae8007a099641100001c801017594400548dd44c001e0800e5700342080f8624d70012c08a148001c080036d0800469011b21002aaa1cb4006c080ece90039e4801e080bd41000ac8800c0803acd006f608002118f1c00060d3db000181cbaa00028080615502769080420802e1f03258c805a3a74d800f82fb808012404416001980800fa1015e1082f40801efd007338801a0809d6100ba7c805206759000de50234400ae0800959006dc881be49f7fc00dc07125c002408106930006cc8062080b867004d188018026918005a,
  0x8853d300007c802a0b0978001803fc08007607f86c003008045c701d664802c46969c00ea080010d08f8f08018080232900e5008012080ac09005bcc8022c9a368007e0800bb703a41c8032080022d03e918800408196f30016508036080083300513c8002080001d08001190a38410052035ae4004408017770d0e1c80400703740068082b4400040801c550c0eac80e41263e4004e93d968016e0802e9709102c81f80801ba71350848122cddcd80006080c1150058c4803608001bb01f250804c133f6801020801b3102990482f46577d4000208001df01fec880480dbb38000c0801a2d005860803008049e701c6c0806004dc000028080002b080002f0cbcd100a20585fc000e021370001c080285d005478801e57aa34006e080300d002b0082a412427801fac997fc00900800c73002b0480060293080022080045d1062b4805a50bb60003e01ee9c003a,
  0xbc6c400120800251055d88801e08007ed5bfd1c803608000a7042480801e08008bd1d40b4801208000e308001c1019aa1003e09c5b400a23f6620006a08002f5090aec80aa0800b5d0f6dd8801e091e4cf000014803051374c016009a43400e43d211400860801fa5002048819604e4a4044c08050770003bc8202080240b000fc0802608018850096dc800a082a2b10001e0800809dcd00004108558000821d1f80004080005913e9f080b4080cc430001f880c80267b800060815f3d00044c80fc731954003a080220f0279c080323eca7400900982fc0042093a5801740801229001f10801c219eb80012080035f050c648036058068000c1af670001e46c2fc000808008dd7d79448016ce2c08006008035650061f8805c1e388003120801e4912235480160814e870000f0805c080a9a3000ce8827608003770253c4803a080c9bf00016882e809ea35b000018800e,
  0x15361400281a5be400020816cf30000b88012080029504478c80faa776f0000caf5b58004408003fb2f91d080460800727002f9480a804b48c00720806965010230815c081275b00034880ae0805cd1011de481040780bc00e430a16c001e14d7d000240802419001a78802801f3c800a203da7c007a080080500dd2080de2ed24c0036080556701703880160809241000744804e1779f0000e080ab9d000a9c80460253380020080092501c5f8801c139170003834072001960bb1f400f802378c0096aa493802be64388c003a08020a1046d5880060d34c401b052515c001e094d40003c01c098004a42eecc028608007c3005e38800c08071830074d08014080238f00ede8808a0800a49214e2c80361db7380036db967c003c37219c0046043938000c080385f01806080de08011ef095f94806c,
  0x800d8d005d6c80560800c2f49c1688034029520003008001f7c858c0804a0800d01002174800401b1ec002c080010101ae048048080006103d79c8004081f6f90005c4806001d01c0044080357b00047c804808115ff001d0c802e0802875042900805a080385300c0e480b6080010f036b608214080735b000978810e258984003c080083f0262d4800e11cb58007e0822577000344806aa482d800300800f4d5347088018080509f0247f88042b60e5c020a44df90004a3f1fac008a08000d3152e18800c1eb9b00028924300012c080366d001e48803614a3e4001a080064900242880540803e4101b92080163561b4004a0800dc70033a0813e08012410cc50c83940800edb348f84802a0573780008080878f006aa880640800397006c308084080059f047a188062036eec00180800a3d00be3480060800137071968825008064930025f8801e3a5e94000e29ed50001e080038f5995dc809c,
  0x88509f00008480543e634c002a01f71000428bd6ac002c080037306a27c800a08006fb0178208018777390000e081270d0003148084041074004c08192af0000b480080815f790002cc805a0800dbd0010f080180802ccb013e8080580803a1f00dc50800208015b500e51c80065e654000100800e090056a080420808f4b000294802021fc04003c1560140006080008b0694a88072080015d16542481a2080021d0098d08438080006b08000a7024541001e169dc4000c0809ac3006294808c046804001224cc50002a08003b309709c809c47227c005a68f930002a08029d5025a44802208112270000d8800e08007f70e73f480040861d710001d48032401b100060080383301d6908162290ddc00461d1240003c0804f190268c8809e251584003c0800c410079f4803a0496200018080013304c290832c0800da30530d8802404ed9000fa08001c100a17c812e0805fe700440082e6,
  0x15449c002a08292010000b880160800ce30213b48012081ad170005e8802a080332f001fd4806c09fe64700000c80c00800083080013903ce65001a0810f7900020880b20801b2f01e4a481a6080014b284f3880f00805f6300075881840802983006cf08042080348b00afbc812614292000320800e210016f483ba08156070012b8802408005276f28c080640903bf70000488032080095f681f4c800602eb38000a081888d0004d4801e08021f1003288803c081d9ef000cc0804208001df065694805a08008ad0b6d78800805e1a8002e05e6a4004e0800e750c7e0080a82eca70003c08013f9002238802648166c0006047f60006c08019cf030cb8806009da32f000008803629e0ac00ca080011b00d0c880320800c3117234c84b4082ca403c208044ad001838808a1bae640010086739300006c8074081dc4100035c80341e2c3400062ffbc800063899940026080003b1726d0802a654d240076080006b1a52308042,
  0xc5e000016ca731c00320837aad000410802a55dc9c002a19fd78003601b5b400cc104eac079226fa20003a080004f08000c11aa54d00020309f8001c0803533076590801808025010d5e40802008001f7080068500748100240b06f800ee080afb700303c804215b208005053c108001c0805273002100804490d64800be0efb8c00143aa0d4006408020c309b94c8012084985500010880ae0801345006ce480441030c4000a08003d719c530802a0800c41003504803e3df2a0001c1d7d9800322c519c00100eba340020082588f0005b4802829ca84001e08001c105abb880480f8aa800843d7a0000540800d8701a958805008000c529df98808805bb780024083d1bd0001e0802008020ef0045208058140cd000500801021278990807c0826b6d00022880ae08055a902d84c801e0204c0003e08004bd1c2d3480120c9620002a,
  0x2a2268001e0dd87400140c52c4005e438cd8009c6f42300008080588d0183e0802e08001910c471c8030080090501e324800608512ad000048800c0800089080016702c101002a0801a3501392c800203de68005808004a31463b880420806e0300036c8024a992e4001409c94c0010080005308000590e946d001e04e048000e5789fc003c080071f0130e4801c0877da10000248024a8ea9c002a081306d001a408030019ce0001815cd50016a0801e3d022fe480a0030f9c007e0824e950001e0837208001d300a82483001c35cc003608000c102bd708018080a2790008a0802c01ef08005ac01e34001208005e76c881080340611b8006252024c007c0800c9d01704c80a4097a4db00001c801808012cd005a2c806c0e0434002a080065b040a6880121525fc003c0b44c4003a5b64280038080009701ceb8801805a9580004080025900aef08038,
  0x1420d001f208005f30647148064080c89500015c806e0802a73000d28800a02c6ac003e08008e9011878803c7ee320000acb136c005a02f7d8000c080059902c340806608015830ce01c805403018c009204e8a8001c08055390115b0803c132b280002348c74008a0801c090020e0801e080cfc00700a28d7b00000c8302080082700d4c0828e08012b900912483543350540028084dfcf00021c805423598c000e080004f129f88800a080051500e874802a0801c8d000f0080260803e110038e4803408062ff00191480540bb20c0044084ab40016311fd0001a5305ac00460801159001770800e84616c001e0844d7300030880420800aa9005c6c80520800829747f30803c5a439800f8080015b062638837215c0a403fc080e4f500043c80d208030d1000c888006999acc005e08034450009008060035640004a080460302a1dc803c08116dd0013e48076,
  0x80136700444c806e0802b7b00ec088060049b3800040355e002b8c36630000e080f7f10003bc802e48ebf800627add3c02c824db3c0066080233301fea88078da1b58000218a124001e0a3298003608001d330940c8042080064d012ad880187f5478003608313d30001948048083b1f10001e4804008014a102efbc8002173248002a33e75c0010080dcb5001074805a0517e000f26c8fa4001805f63c0162a8cba8027c10e53001900800e5d002b50802c0802fc300ff6880040272700006080023971fb8c802a08000ef08002bd02dff1004819e960009c0816c39000b888020080056543e838805a34c2a400640815af100290480b6080038f006c8080e40800f53022f88808a0800f17016a0c80e8080280702934c80860800d2b0051588130080026905b2d8805a7300d4002ac4086000140805cdd00f668804008000c7333a6882660801bd900097c80de,
  0x8002c50249ec851c08044d7003f5c81561a6ba0000695d2b400340803275000b7c80960a5780002c080019111f0c8800480a960001e080027706decc80020825ac9000320805a080011b06df9c80280c7f74002a2c49d8002608007d307b73c807608091db007dd0802408137050002b880321f4b64004208007370a8ca080300807a9b000bc080521534d4000c080049d0117cc80445257c400040800167134fdc801e08003c700ac3880360809e2d0030e4807a3296c8003a09397cf00000c80d8080146b381dbc81345adfc400300806a7b0217dc85f21a5488004208003b906161480a208059db0003c0802a080023b00894c800808026ad000884802a0b4ce8001c6407d0004802b2c0007408039bf003f588072082af25000ca4800c0227ec00060800c613164b080580835cc500006080740801cb7004b68809021ad98008865af4800545ba2e000a208011d7063aec82ac,
  0x14b6b4001e080b66f0006208088080116f1338f08054080010f02b3c88012080e915001b3c81b07e14c4006e0802b130bd8c88064080018d08001b1018541000e0fe864003608106bd001a4880460800511178e0c802008a022900001c80120801475073958808418c1c0001c080931100dff880d4080b3030049a0840c21fe58018e08fd00900004480360c23c000480800425016bb0802816836000600eb6e0003608014cb0d6554803008084f1000d14808a43bfc0028e7351d400140800223143dec80060800083080015b580bb1001e03c014001c09be0c900000c800c08017cb046adc803203b60000480806241004a3080160801c3d1486448006081a1310019c88062080517900cacc800608026f50184d88010110238002c08515f30000d0804002991000240803749021f78800606e76c000e080009707a9008046082ed9f00042c8024080606b02925c80aa0b08d8009408001fd08002ef00d0b101ce084cce50001a48188,
  0x384b8003607609c005e080529d037ef0807402da48000a1ebfc40014045c9400ca0b3538000c0504c0006202bbc40034087414100009c8038182d440136625518034e080aa83006264813e7acd60014c08003a9205e98811862df48001a08134d700085c8012711b80000a080013708001d30202bd003808024c5000bd480be08019790067808056c5662400162c4df8003e0802c5900d23480240800043080009d10c35500580804847000edc801a048700004e08010a50bd794802a094bf030000108090080083f004910803408001df08008f900877900840800dc701578080b60800185080033d0178dd01441a90fc004008062fb0211148024088944000c08030df007c74811012cac403d00804e0502937c800605d36000240800b47009768809e549bcc002e08002957953008050019ee0001205153c01000805f35002fdc805a092e449000018801808054fd002688803e,
  0x8000bf085690800a04713c003e045ce00018748b70006a39f15c0096080267b016ad08032080007108000b5411e3d002a4ceda800160b17d4004e080003d06dc50807e08070390020dc807401b4fc042a080040708e968801e080236b001a0480440873d8100004c801e4b6578005408000a708001390e9b7100e4023708005a1061d40004080191b0da4fc81400808d0d0057c48036080360700056081182610900098019b400004080264b0565c880300803e65021768803008197830018d881400837187000578802208001d308006fb00825d00420800e572f1cf08012081075d002c1c801886ea7c001a048958008279f65c0168080051b013b5482c69cdf480118080e351003948813a13d3a4004688c518003c3de2a0004408551d50001b8801e053d2c004e080044f01634080100800751004fe08038080163d000b90808a080df990008a4806015a46c002e080059502670080a4,
  0x80729b000ee4801018da04000c01a70c003e01b470001608fd8400e4135b7c010a05d7d801329fb444025e08320030005c8813e12cb1400b4080179b00db5c802208024df0d35c0801a08559f70002ec80880804bb500408c801a080425303edc8801c2ef0b0009608a959d0000cc819408075bb0021448084195bd400245624e400940755f4005a0812ed1001530809c175a8800060f2db400300823c6b0002648024172c8c001e081b5bd00088880b403ff0000300800a61013b6080060a73c4000608001af195828807e4b2ea401ee248770038e07464c0024208cbc001821194400420800053042b5880260800d2d05ad94801601b4e0002008001c903da20805808078d300ef108044810568002a7a022400120f24d0005208030fb00963c80362f65e0031e08001f7080074500b85d000c0800f5919392c800e,
  0x88deb70000c88034080d37b003300806e03171400582a12b400c60792d8007e024f6c0144081be1b00048c80cec31d98006c0801f9d0d5f10805a0bc5c2f000004824008043690016fc802a081654700048880b208016eb0fd6a480200803d1b000cbc800a08022a30d5b1081708bdd1000a2031394001608000ad080050301dbe1003e080629f0015dc8028d842fc00380800a97001964804608004bd40918880fe0801499000b7480640800a8b0ce1fc82160800853012c1880360500ac001208003710217c8801408004090165d0804008001b708003a901cd710014172f8800d801eb680234bfd490018cd1e22801f2080007f080069d01f17500340803a27001554800c0d1604002002c7ac00127d809000241001741001df880520cd53c00800801a11029e9480100801241058e0c802408001a50800355010af5004808058970168cc808408071ad000264816445874c00e83f6da400fc06f18c0008,
  0x363eec000a0803f8b0242d080422742b400d44e065c00480801837089884824014fec401a801ad0c02ba08062d7000bf08006032b64000608e4d800420826b49000154805208d7761000030803e080ada50003dc80723f1990002a080002f04b794805e59a3c0002c0828d65000c8880341000043197580802a08002390254c4809c01ee7c00842000005d6bc5480860286a0003093718000a20800f7f0131ec802e0800fef38766080ae538a1c00420b31000054080033500eb08801208021a10fab3c8030080003d121a4c8078080098502f184801e72c0180012087152d0000cc804828e72c005408015f7000c3c812208000f108003fb04bba900a001d20800300a876802000c0f28006a01dd6c011a08003e5408ba0800c0800fb5084d9880eaa96644000208000673ec65080841fd338002a0805471004864809c0294dc017e0800c9d5723a080bc,
  0xa2127f00001480043b136c002c0808957000ac4806a0800161080021d0280f9004e856b84004804f1f4008608050b701bc70827008004b12fea5080f64be3b4001e9eac580034b311e0002639c034004c080f87b0001d4800608993890000f0800203cacc000a0857cd10000d8803c0d6320000c0814075002c28800608000fb0236f48078081a9a10000b4808a08ed737000018804808008bf016b488018080006708002512779990030116538002a26cd9c008a08045c7000330806e0ba85400480800e71002efc81320800ce50326e083c0093da002bc108fd8000e1fa09c002e080001d08001612fa7b10002080075501a47c80100aa20b900000c80ae0830e6500009080561381cc017e08003a906d3f8801809ae765000018801208002091fcddc80325dc770002e08002c500a3bc802a0e9ca0000e1450e4003a240cf0011ac0c1440042080032b06c138802c0839485000040801e,
  0x31e60c006c9e51dc007e08064c9000f48807e10956c004a01a6780112082c7403120808c5d000c9080020859bed0000648040064074000e546f10000c0319e800346b7db00066026ff4006c01d73c001a0aba29900000880220800305839a6c80ba105060004a0800185015484806c08007e117500c80c02d801400100803d97001efc802008063b300a58c80ea0808119004ac0811808008830247b08152083684003a09b028025a0824c7900007c820801c22402900800989007e4c800a08006fb0f1080802a08503ef00003c8054081604b00018c80140801d2100436480100802149032d84801231ab9800660ec5a4009e13f990003403dba8002609b7dc00181f613c00300c3d840052088d2a10000d8808408000c70ef3a0802c0803277003358801e4ffda400ae07295004e03b957000481c9e200012,
  0x802a9703c4bc8008028654001c080031314bc4480d808000ef080016f2b3bcd00aa080319900341081bc08011690222f881ea0800fb502156481c20852441000240811c0804a7d0081988060020d3800d208011452de804800a0812be3003ab080480800ac1003c0080a2082df40030080010708001e7132c85001408002090104b4801ea8ecd8007c836700003208aa9cb00004c80060800c2500433081ea08003f1542004802a02cc88000c03411000500801fd30067d0805408029e3004e58816208f8b4022e62a9f8008405cb6000281d06d00042080005304281c803e05497000280804789040ec0801408008ad011a588016071e5c004e080346d007ad080300800e7519cfb0802a07083c001e21f2a0008a04101c001808001a303ae0c802008074ab0009ac8130080017f01f26c8168127bfc003808138a7000484805e1e9a8000420802383014f34802c080012500ff448072080046936a9408142,
  0x8008bd525f00801e09cc17b00000c803807216400720282b0000623e5c4005210efc000020800481024a4c809408003b900b57480260afca8001e08001252e7bc480400828ebb00023480f608019b502b7a080020849003000074804648d3b0006e1a861c000c0858f7b00007c80040808c81000fcc800c080007f108dbc8012983ad8001a08022bd02e364803a0f42300080090f84300005080580807ef1001380801e0801a2300b994804808008830b0acc803608034370014b88092021584003608023350072e88096080f97700196c801008014e70025bc809604b3c0004accdd6c001c0800d130017f4806005207401dc0890c6100004483100800593026e8c805608608f90000708046216dd4010a08026d50059b0806cbe731800a0080031d4b11b8802a0800b3f0067d4800e70ab28003a08071db00513c809624efe800e60827ee90000ec80300c4acc00281e8afc0048,
  0x83dfd30003f080540830cfd0000a881aa3a326c003eb53d08003c784600003608dec6b00001c807c05b80c000c11531400260802d7109a318809601af5c006ad147080120230058002a45429c013e080028102f2088278163ef80018080541300317880400801e6d019db88020122818003002fd0801500800df307ab78800a02202c001a5800002bbe622c126080116f00451c801608030d7002c88821e125e24011a0e5e3800240212f000040800af100d158806008157d300016882840800cb9004300803a6c648c006c084d4970000b4800e08004690d2458801808021fb000a88800c081b8db000eb0803a080017b0c3a7480660801ca5051f90808c512ea8000403c210006c080619d00604880061123a4006002076c00180c16d4002a69fd98004a08004a31c545483ee080019904c8d8803208006df0497b482580806dcf00544c8022,
  0x8072d70005a0828208146870000cc8462c83bc8001e100002924e46c80500e78cc002e08004d5a18ce08044060698012c08003a10358c0800c085e16f0000288040080184900397880900f79c8002c577b10001e0376ac000a8ad3e00014080015dcea6e8800655a75c00600800557011c6c800408000c13be1ac800c08064c7008dcc80021c89980064077e80022e080137b0428c4802a0d92300020d9915001960800a2101442480307ca25c00962814d80084080016f08003d100e1f1005c080416b01cc4880240355900046d77c0c001a0801f670007908072080293f00190c8006080188f029a20804209e65f5000014806639e17003fc0805d4100251880f00800b5100ce08819c5730c000b402eae80018189f18003638673c003e080b8b70005c08022080157f0019a4803208e7ec50000688016086989500003c80bc181f4c000a3234600078,
  0x20218005e08004c1719e74801e0800265080050b00daa1002c08016130035f8801608000e3011d24801406b32c0042735550005808002570084c0807a08007c33617bc8016019ce0003217f3d40034080e593000c24807e080bb5b008d18801265478c00b40a5a8e500000c806608029ed00618080bc0800599014c68806001f5f803820803929011d9c81a41f9b84025a080758008a2d3724001c080335f000654802a6c424800262daec4000a08001071f80d8806c5125b000022dc92c002a01d3780012541154009a77fac000060800bb900c06c802cb96804005a299308001017fc28004406fd00000a0801ecb0337ec803c0804f19001cec805408006fb00dc5c803e08090410008f080060806efb0008d48040074e4400a408011590ae85c808408015c10d7f3c8046080031d8902388002029104003c082271700043480601254040106,
  0x8000e5080050903799d008a083022700068880be08006070360cc803c6fafd400840823371000654809010b174000852361c0016081cc97000270803c0800ac11242a8804a08002652bc09c800c470144002abccf48004e0ae8bc00b8178aac018608004690b10008560080089b075bc081600801e8f01ff80803e081f0f100007c80180806d0f0180f48054135064002a0800dd30fb6d8800403c630005608421ab0000bc803c07deb400120800595024db8800a9ed30c0020080089f185fcc800407e0b4002c080a7ed00cfa4806629796800462b7d6c0012080102b01d958805c9b67a0002e08003b9a24be4804e7fb4c8001a0800bcb07264c80423fb6f0001606c0e402e41423f4001c244d340062080009d080074f019c01001eb958bc05f2080037700bd60801408ea2e7000028802808001af0093a880121ab4c40014080d82b00025c80400db0fc0002,
  0x8021e501413c803c08023bf04542c808c7ccffc009c08fd7c004e100600007eb36f6c001c08001c103f2f4800602acc000240800bdd05bd58810a08116b900215c800c1581f400a601dd00005c0801e2b000898805e0804c5500aaf4803c080063d063ffc800806484400a818205403780fd0040358023d6c00145e38f4003a080064d00c43880923e3f74000406137400021c4c68000608001a513801c802a0c7828002a05eff4000a080008b01c3808038080660100023080b2067d1c007202941800c80248f8004e0807a05003e6c80a0a0323c003c08010a300765c80c007a7fc0584090b2400220ee008000606d65c000806499400120800989004768805808004070061c8808c0801af30638f08150080ce2f001d50801e08092b900acfc800409d524002018fa240040db11ac0038,
  0x514bc01dc0800985024e6c803a08035810253688012080003b0e5434806e0b213800221406c40042080035511a6c0801222b0240038057bcc001821a3b40082024c780212080023908002b300bddd01741376e402820891e110000f880e20800257162b1c8014081d011000f4c800608a5b650000d0803c080033500590880040800dd31b19b080ae094bfc0012080166d011a30808c79326800182eb5d80006080013311105c8016080183b0038d0801e71862c001210149000540807d8002c0801343000f70804608d65400ea56997001fe2579040192084437500039082b208567d10000cc828e08003370ee9b0802a08000b50a3674807a08017e1000dd8802408005d10140808006862534006a023fa000120801d9f0dad9c800e080574d0012a0801e0801bd701b5148084ca22ec00364d2a500048093b20001e09d63400180800e876cbd8c8028,
  0x80041b233db880fc184e40007808045ad00af30801c08a7267000078800204228c00100840d4700039c80060800a8b011bc88086318014002a080023b006e788034121aa000380cf8b0008e2d10a40078080040700f03c80c81b9eb403643c4d7c03a469d3cc00160800053c6ae48801a95b72c001608003cb10588880800800107080010f0bcd3900400800dc9008bc8806c083f6950005a0801808045bb00a890801409f1683000008802e080685d00567c802611a6e000363e3a4c0024080155f297bb48016080026b02094080ae086b3ef00006c8060084f877000294800e343a480010a12cc8015208682a500003480ae0802947013f488294a385c0000a0800a9700225c80f0080384b05af9c80027cb65800100800599023988801821cc780030bdcf48000c95c58000e4080138b0017b8801a08036e90014d4814a0800dd50c2cb082400802395001ab08028080377f0438608036,
  0x70cbc000e08027a700119880460654540096081040900054080560df10c003c6f8ad40006241c10001c0800a8117b6688054080743f000570800c08080ab00175880140802a7300a310807e0800ec3049f34801c0801faf04623c80180804e4f00caec802008022f7000a4c801e0801273001990804e0c5a04004c08008e109acd48024022ddc03061f27f8001a9b0a1c01b4080290501316480120801a93005ce8800eb89ccc000a08025310008288050104c18003008001c1095df8803a080007102e6d480e0324734000a080017517a45080b0083a5af000530800408014b704a8688020178768004e76222c00760803ab7003de080e02005600148081750010e0801f9d022adc80d421787c01320800ac100e0388046080359b020814803ed3a620004e08019311c8f2c801c04a2d40048081f421000294815e080016154fb00813008001fd599760805a08000e3252ec4801a,
  0x8302030002208046080399b0271a481fa08004630598a08034080027700aa28803208c115f000014812a08000897548c0801e8e10040038057784004633c94800620806ff700094480241396cc0004080028d00a314801208017e1017d9080ae080127d02b614811408029a10014dc804e080a4c5002b508098237f8000d0080002506f2a0821608006df100a94804e080279b0136c88044020bd0000a081177d000444801a01ff7800061b310400720804bf1008918815c080048b030da0811e0c774c016e080013702db88800e088192b000094800603f0a0001e05d8d4006a0c2d300080080008b08000e31ad41100f608008bf19da7c8010022434000e638488024a04ae5c00180878c2f00018c80445a2fd40184024cfc00140fdd2c003408005c900afd4800808000a7080042704f13d003c4f8224003470e87c008007330c020a06014003a0377d000036,
  0x800b656cb3c48006080020915af50803e585f340018080ba25000214804217750000042bcd58001e1c3b54024c0801c2d023454806208023dd0786e0800c050c98000c1414700006097e640070080772d00048c80c0080151f062fdc80542ccba4001e080021d1147e0801a0beb74008a084bb4b0000b8802ac35174005a08009550022d0806c3bb058022237e56c03cc080009508000977bae1d0022058a58001203b12400204bca04001c08003d1469ecc806609c7b00042024a2c003c6062c400da66f98000240814e4900141880060883f2d000064803608004453d85c0806a2a01d40068082866700005c80ee080238f0015c080ec081ca8d0003b881180800fe93eee48801803b5f80026b69644005e03e100006204d12c00580800313006e6482b208003a11e25f8832008762c50000c8801e0801e2f075f44803a0802683006498802c,
  0x9fea0000609a2fc00680803ebd0005bc802808001676c1c44801e684b28003601b3fc001a0800d010063f880ae0800d7924487c80940805afb000ec48030034dac003c78591c00200800d1f0210d4800c152b0c00280800ffd0da67c8020029c9c013e080602f00029881f241a104003a08001610349808006080d5350045fc801a0800f4318254080040800101048b888108080d7270026588024080184d000ba0806c0922bd9000018817c080abc1000c5081ec0512180024080214900e15082f8080368f00a500802608012370046c4805a080db3b005c00802408035dd0017d8801c0800ef9115980807a0800907003f94801208038c50006c88052bddac4001e08000e30f18a880062c739c003208000bf090088805a08007c916e1e480347666bc002408011a7035d0c8066080b6db000348800c08071e10105f0809e02824400160830bb100064880240800277006060802a0808e010003fc800c06a7c4003c,
  0x6d586400060800617bcc5e0801e0306fc00860850105000188801c0800029080008b0b89210090d173c000060800e3b06525c8012405930002a080c85700747c802a08000e902c6b880302a65e8000e08029d7020a2c805e09d4d00018080001d2d3f00801a08010c90024c48010104cac00360800df315f3c08018080566b00e13080a80802d0702ae40802a080eb3f0005ac80420800de720fad8801e0801b910032f48048919a4c014008001cd0184ac80401677240060173f7c003e08000a3388d2080460802c09001aac806608f0b2f000018806008000bf080030501fab900843939c0004222454400244894bc00d2614370004420c16803300802c870180f881923573ac0022b37f000026080509300040c800a0d01a0000808013573458508030d6e13000400802f4108a45081340800c5f026ae883160800e95041154800e08057ef00e3008058227d30008a08ae27100003c804e,
  0x8003e50127ec80cc08000ad04569c80480802ab900acbc803009e31e500000c80f0080181306588c825e08e276300003080e60800623092f0c8024080122300481c8022a087f80014b09cb000101a33d0005a292df40020075764000a022c3800200802b690324c8804c081e38b001590803008067cd00063080320680b400180d264c0060d2d9fc005e0823603000840803e0c5ccdd000004830a088e30019808001912fe680803603e7fc00ae09b7d39000018800228a294000a08001cd3631208018080083f04c8f08008364e20002a052cfc001e0952b6300001080183964a000900808ee7000580803cd73a28008408000ad080015b01e1010024131b1801841bf2d0002a9b79cc007a080025f0080a880c6a79dec023a080ca5b001fb883de0f42a400902951fc001e0813847000170803a084d8970000e4800608039e50009f0803208171c0040,
  0x8033cb0016fc80b4041e8400460338a00024080067903b538809001ab38002c0800e2700f6a0807c08000a7080029313dbf9000c080040f0daa30804e3a4bbc0012025e90004a080357d001e4c806419fc8c001a0800089080091d01c701016804b05002880618200090516a00007612d824001e257178001e080015d02a8dc803c63a7f403ce080227f015da8801c7088d0005a080685700062480a20803b2d01ed688008080020b00e31880ee08048010030848026215120001008015cd051000801e08023ef01404c801808037a302abdc8078268c74008c14073401380802fe70a72c481300c8acc008c0801fbb000f5c80221115a000201f7b60001801b2f0001c08002091bd21880321ead2400ba08032f3076ba0803c641cc8001808002c508004070079d9001e04d75c003a27f588000c08054e900033080620495ac004ed00ff004de,
  0x800fd918c2d8803008fbaa1000028805220b614002a0802bf900c780802c08141290001a88066081d7a300125c82ca080050900479881d40800b65004120807020334000143894b8003a217fec0026080112d00d4f8803606121c01483fcd2c014c080974300239c800a08007c3030c3080560800e6b2f9d4c802805006400020800b99004750800abcbfa400b01f8b84004201ac18005e08000bf08000d31f90ed01ee08003010216a080340808ac100cb88801e7045bc005a0803e09041928803602121c0128080930b01137480100b499c004e1c491001141e64f80026080004f0800059a497d54168343e1c019003a01401a62ddc60002408028df00a3488046080317f0015cc801408099290026fc80b4087c80b00010480340827d4b0001d48012cdd9d0006c08005570123a8800c080021d01a7c0801e0800bc31e774c80bc1190d40228080105109e4bc801c08544db0001d48038,
  0x32298001402ebe000580451b00050080373f02baf081ba08003df00c294800e024dc0001e0802dc50069448090027ddc00a00560dc0048809484001808017f5000ffc8200bf4d0c049008039ef038bd480142db354005208031610024188026735afc0010080025908002870189b5005486985c005a081c9d300009080380808411003c40804208021c7008da4802a0802c8102b148800a339c3c00380800acf15017c8016080c347001518801e092f24d00003c80620801df500cb7880d2326e9c0022603d5000e4084bda9000258804a081aba90003bc808a03b9e0001e228a6400a2080021d015b608012730c4c00a6080033522e3f0819208000b5080014b1e3da502be04ae5000060803a4b000aa480b008008f51aa25480580ad88c024608005290fc018801e5ec53c00ea6a1e980014080276d001cf08042032af400360800469200c8080181254b0003c,
  0x804be90049b0801e04fe3c009c0802285001494817a08003011ddfd880ba081116d0004bc80fc092de8300003c80180803e770009fc801208a3cd3000048801408005952815a0802a247c94001809b78c000608015bb004a308010080069d072150800e08005815e8c8c8030113144004e06f478000a02718c00080800e8f00915480d808027c50014cc8018080bb0900137c806010522c00c40805a4d0196a4803e0800115080023b016311402a05027c008a080a81d0003b884366ce724015cbf0c1c01820803605023740808878dc50007208077c5007a04801a080ec51000b68803a16a39400148b076c009603017000181bdd60018c0f51e80016b7b4840036080b3a50059708054d5f8e800480251e8000e081296100047c801e08214c9000260802808000bf0153f080440805e27001c18806a0800fd311846480840800b8d004074802004537c0034080026517829c801e,
  0x66602000281092300002045404003c4a0f0c003c08f3bc00062af4f0000c04391800ee026cc4003808070ed00208480b816c0bc0066080004f319c50808c4db7c8026a029d3400f6162578019e08012c100755c812610000a74add90805208005cb03e0f4828462a9f4002e0801ce100e6b88012c52bfc002a0800a99009690804208005030069b480540811269000c3c8036080356f0011b8802c08003d1b8a960803a0803fe9000474801eafccb0002608d068500002c80241833f400041da9cc00200878d4005402bcf40076080130d001c80803808030ef046f108010080760f0034b0800626a4440072047d00015c080106902fa1883900800a9f00a27880080801d2300ec08806c073dc0005a02cd1c00400801d9900144c803808323ff0002e4802a080085d0037b8801c0800b8901ea5080128a750c000e08003cb08f8708010,
  0x8003fb7c92c0805c0cec0800d00803d91006378801e0800fa300450c804e0801d4102f85080863533bc001c080146b0016d480062586c0001e0800c731349f480b40801ebb03d74c8032080b40b00092880ae0808b930014848016080028700585080b408013eb00ffa880360f8b8c001806e16c03000801ef70112ec808c0801a2f007904801203d0f00054098278008408019ed0c22c0805a081328f001c4c8006547b800040086d00001e08000e5262c8c8072080085f005520800208001af10192c807608004c70063f0802c080040f1535c880100800b2912ea78803608002b3080069d00ba3d005608114f50000e080a00803299001620822a080108700219481ea08000a308001b7036eb902f4182490009c08001670375a8807801bf18002406cde0008a0495e4001a08252770003b880600749c80054080201d00b0f0802e1fcd04008033781c0006153b6800463c31a4004e08010030088208080,
  0x80004f080014b0386590116080c2e30019c480a24cddf80058128ad80174081333d00258081ec0804219011d18818c6a55d0030c0804eb300376880ec08002810170e0806038a0e00066080018d00df6c800605f81800520ad19c003c3f69fc00620eccf80010091a1850000188024210840008c0801c3d0f2378806608000e501849c805808019c7001734803205e268000c08008bd003df0803008010f31d80308036080045d01eafc805e080266f0021a880420801d230270cc806e0800b1100f6c880180801d7106a688803450e830007201a4240006080007f1890c080263b9a94002a081005d00532080341905480080a9c6a80072080fef300243481180fe1cc002c0f8ac40330082d2bd00043c807e082ee8500019082b60802795000a2c8068080358f0061dc8004021e7c0006080122b06e52080b6041654007896823c0076080004908000c10a9519008c08019490013c08040,
  0x80008b04d508803608013df00c41481408ff84c0168080028d03655480e4179a5c003a08021b3011580810e0aa9c400120ba6c0000c08518a5000168805a080b8a500021c801e0345a800685014180010080013d016788804e080011b08002f5010435003693f0c000800800d790071c0801c080429d01072880144797a0002208059e90003248030080567100524480480801669014d24805a08027b900811880320800a49002f9c8028775e3c002a0832ffb0005d0827ed0330401a408529401320804d510138e8855201d7f400040800a7f00840c800e080119b000e80800a08001f7045c9c8002080c91f0001b88016080269b02ea1c805a08000bf080031d064c9900120560f4002a081c73b000990805c0429f8000a19b8940074086412900008c800a17df1800780800bf5a20fa8800e021914000a08364ab0000a880308128680008080013938d3f880e4064d50001865eac0001c,
  0x53c6cc00180cf46400540800ae51e6f44803408001fd34b69c806e0800e0948d168807c0268b002e80887e1d00006084267340c4005c2379ec007e08007790258e0800608011a7003c74802808004e114aa5c80560800329011f08806c08026050014c08052080014bb42f94802008024b500691c8010080b2fd00015c800e08004c10a9460800a083bb9d00009c80020cb2d8006c07caf0009453cc58004808ba6dd00004880b40802ac5002eb0801a0801fd301cc6c8096081ebe7000bf0800c8cb88800725be66400a808006855b4d7c82140800da300522c80e6139c700256080015100c87c8132080015d02cfa0806e0806ddb005da481a40800f53010bd48078080921500221c802208007e104204880080c0008001825a1f800040801181050ac08054080051104f9f880140814aa9000170804e744b2c00403874d4003c04485c001e08002ef0053a080c60ef85c002a080179f0104408024,
  0x83c49d000084806802052400941cc7940032050f50004e045a6c009a1800007d2138081860481740308d11ff40016583c98000c0801565011be080480801619045450824e0800709320fcc80b40be3f4000401b984005c08005ad003df4801c02777400060801273002c58806008000a7027fd8800c71a6f000804e13300046080032b00819c8014d26694001608070ab0003f0810a0822d0f000bec8048080737f0054ec8046080de7d002b20800841851000ae081ce5900013c80a60800a990140e880c804bda80556071ea4032608000e90a1fe0800402a7c800060937bd900003c800e02273000123dfbf400460801e4d008b8080b408127f7001cf8800c10b90000380800dc7706d90803c2edc1800160800185042eac802a080025f23d708801a0801ec7001a54803a080079d003090801a0802c870677548078021c7400120bea980012,
  0x247b80150080102b0010a8806a0815893002b5c803208009fd726aa080a8ae499002fa0800de719f21c812c1ba0e4017e0801741271e7880800801021010838803608027b902f50c801019592400360800b29009870800e080076d0ef7ac80040801073043ca4800c0802a010a8864809c0831ee900012c808a084964f00004880320803c7100862c81380801ebb09d274810c2a2a3c000c070c74000c080188508ca9c80965e008000aa080214109c92c825041031c01760800d3f06376081c82673d0000420b0c8001e3f3b7c00240800a85bd0bf480ae8b4f28001408415430001008034080d70b005208807a296e3c004c0801aff004224802a0341e8003208dbff7000014809494b66c003608000fb01224080020814ced001154809a0727f800426acc5c005608456850000c8801e080013d1ef51480220803c890006a8801ea8336c005408acf8100006c8048080128f00ac44815c,
  0x1bdec01da080013902434883300ff5880198080468d04aec8801a080135d3ced64802ad74b5000282f6ca000a48d9368000a0801b9100089480440802db5005804807003003c00260655d0008e0806539015aec800e08416150000b880420800b9b002e9c805407a14c009c2306e40018083680900022c80961c49d800dc0800b510143a0800208005810b7f5c801c5c04b4003e6916a800660802b2702d5ec803a080050b0831a8800e080006105440480360800b11ac336080c01d56a000587d3730002a080080500f474811c01ac240108079084006608496800fa081a78500029480ea080027708005cb00930100a408185e10000f880cc020720022c080163909ccd88018080061f008988804208bfa400de11dbb801a4c589b0004877148000205f16400006b46f7c001c3fbb74009608002230205b0802c03c4e80060,
  0xa271fc003a08002bd12f798800c08011831652d0802408001bb6399a880cc0809e27004590815c0800cf700ef58803803e528001e080021d20027c80727e0728002e33797400a40ba454002e080019901e6a8803e0800fe923c29c801e0259900054155ac801a80800f590cf2e8801812205802be522a8c00741d5a74002a16a930003c0800d2b01a938804217174c004c0804faf000e34835008006ad040fac8076080006b029310802001cdb000ac05143800542142f0003e0208dc0046080016f00a488808008017f500114880ae11e1840052092e9800080dbc98003a52d85c008022c09c0042141d000040080217300a380816208132f10002ac80200800ac1001d6c801808000830e94d4807201d66800be031d34008c0800e0906862c8100080ded700084c800208016a900145080460a206c0086d53a8800be,
  0x8000951a1b58801208339610000b480da0325c00018080266502bd508082080108500249c80026634280030080146b0048e8802408966af00002080780804625004130800aa9d5ec002c08003ada056dc803a080013901aa9080200804111001fd0804808024a1049540802e080395b00a08c800e085b3390000f8801208037d5066d1c800c2170f400641368cc00421dfc400014080083f004c18c034295dd0001e2997fc008a0800167080019914b0e1002a081e5bd0001448066080474b02694080960802c59000c84809208009230750d0801c07a86800ce267f0400dc0a3411f00000c8006080062b0056b8802020d08800280802851027f18816408019511a92008160044340042e20768c00f408016af1c7fc48032080023b032d3880460801ac9011fac80242ed31c00120808b0d000ae08036b656bc00742cf504006008168f1000c14806c0383fc000c0804d29003d6c804c0800ffd004efc80a4,
  0x8007eb00d980812e08af8c001c08045a3000654800e08000c701cc308094100000d6612188024080160704a5208230081d297000700812c0806d99000458802408048cd00a3a0800401def800242736f0010a0803c89014d5c81080cccbc011e08693cb0000f0808c90edb8001e0800949aaa76c801c0a632c001808023d500dc2c805a19fa40038660a0b40022080060d1a16f0804233cfcc002608000c10399a08142082a301000084803208058a30002988088260e0800c608008db00539480c00800e09033aa4803024fef40104471d04000c0802b4f01d81c802a197d58007608012df0026ac81227c0628004e0c7924004608828b3000030809008011d700ccf080140a7d68001e080a5d9007ab4801e08000f126461080340812a8500154880361984a40056109e50001c0c6a6802cc0c3fe00556947f1c003002940c0014080fbe9000824800a,
  0x80dfa30004ec832a0800a131d5290811a1ceccc00381da2240054080c88d004034800a53d1b000f02d05d001fe0814e5d00183c817c16881400600800cfb001214800c06e4ec001801bcdc004c2a73440002763a480070080013d01c84880ce07187c009650f7d00072080067900d1e4806c282c2c000a080990d00114080420800971001adc8002b57ae8000acb67cc0062534e6000103c24c0006202805405884d665401080f1d0c000a08d3bb5000018801e08002772a97ec801e62ea70000c2431980062d0d23c0034350e5c00142fa07c0028080e4af0000fc80360805c51023aa88056910ffc004c08e56c0170967c94009a08004930037b080420800ce581266480e6080016121800080160800071c384e480967f4b08000c0810f7900015080420800de708a4ec800e080223900b5108238,
  0x89678100003480882e032c00180a0fb1300000c801a08039790012288022080692f000eac800808063e9018c7c8028bc38ec000809a1e400040895881000024802a033048000607022400540811a5500042c803204ebf0004201c26400662ad540006a080038b04920c80562f5b400076080201b0032f4854e080895100098883ea080202d00214c804e08000470b83a880040800e6b05d6c080060806593000474802a14d1200050216040001ca545d8004a0c0949f000004802405e8bc00220800281009438804208006a301271480120ba3c0004a499a240028b4a5cc000208003ad00788880460800959b367fc800608000350ec040805a089bcdb00003c80080800335006424800a0916e5b000018803c080187d002f708014080872b012608805a08000bf080015b02c7bd0028080ea6d000774801808002bd016c44808c13007c001008046e500e364802a24d30800720800acf063a148060,
  0x8018b3000af080363b2b5c000608004ff00327880ca08081890004d48038cc6e54004608000fb0ac6088024379f80000608072cd00369c800842f68c001e0259e800b45fcfc0002408029a70aa3088022077d5400480b0d9c005a170250003208085a90099d481129e9ad80272103c7c0144081284d0004cc834c100003b07f644800ecbda28005807d3e80050088f839000028800a0847a830000b4800c98b5b400780a4334006217333800720858ac006a169c20000297c22c002e5ec500000c081d03b00025880b66133540064121734004e080006b08001991f015900187f61e8000801c918001e07787c0052759a08000808045050009c881900890ec30000d8800c71d390015203603400a808001eb11461c808204d41800f80801567002d9880ae021d94007e0421900522,
  0x594f04000a052950001413ff5800160800c410013748062080123700117880520804bdd01b6fc802a01dd60002008002dd047ce080300800025094000802e2218ec00568e56680076080020b07fa4c806008003370085148018085a6410001bc80c854dfc4001e362ff0005201b2f4001e080094f18075081b8313900009449f8a801e21c013c04f60831e530006d88074080051b006a4080180647500004045b58002008002c5189ae8802a100000ba5f124802e0bc14800b627df94000c719e8401180804de10004bc800c360e04001a075c38006408001df0d1970801408001f7b94da880040800af3bf502080062a26dc003c080205f0447b4803002a12c003e080210d000dc080460d61dc002608009890017688018062558020825999802dc5c4ff0014008007db007af080d8080016f9c02c08052336f840026,
  0x8000470baae0800e080015b087724801c0dbf54002008190cf000f3480c408000610ac92c800e080020901c268804204beec007208017b9001840807808228c7001150802408027b90007a88034c984600024077f5800180800cbb0136688006080d04b0077ac80420800bb97984f8801a0808f71000c9482e86efb4c02560803037007b1883f2091ae4008e900eb8003601fa4c000c0800eb1014ba4800e3159c800061619bc002a08458410000b8800aac5414001a080416b0003e080d208034e104113480480800d0100592480121e51380010a26288005408005f3107400801408001150c5fd880060800d690dae7c800a08038c90050b8800e08309c00527852f800f208132830000d4800a50c700000821b83000ac033e5800660800fad0ed6b4807480708c0256032e68035c13138002fa13660400460800095080018d074401002c478fa80072,
  0x800ce3001be4817a0b5a88010a080476f03d68480040807fcd005f9480609c281400080bb28d1000004801008007bb3eefd4802a08000590564788044123890007808984fd000040802a139e1c00300800f472ae9fc80fc080946700562c830c090ac402640800fd9162694816e080bacb0020788010080dac3000d68802418e430000c107448001ac3f6dc00d20800fad003f80803408001cd6295f8803698c16c000608006b900672080662c3f3400aa0801dd7001780802a1ef904000401f1f40066082665f000078808c0801b9d0033408016036744003e08026830007b8801013c24800020801271182d348034462a2c00066bfd00001808001d3018cf08024082252b00007880120800a67003c6c80d2080373f0009c0811c06d1d8034608031ff00693c82e808000e5021c6c812871ea6c00528005c8001e02160c00260bc570000c0800295070438801c,
  0x8001b7036104829206f540007a080611b005a44805a12cd1800a815b8780016081f11d000264800c766f44001a0800c115a82f08004ac4a480018080ee4f0011e8800c080008318d08080360800f29308f4c801a0800bb9305b60800a01dc7c006e0803d21059830805e38b53c001e080164f160428803619b72c023408017630018b48048080159709422480380fc1fc0036080180706afe880eaca2b0c003c1adcc40022080033d06c79880060800b0300711c8024039a8c011c0801ac9003d2480ea06ddd8012a89655c040a08005bf007220802e08013190033cc800c17fed400b4086cd850001bc800208013eb00968080040803ba701a448800c03dfe0004e5ef8fc003e7b9f5800460801ca500ce04802a081d81f0001c88038080018500b458802403299000460800517025aac80a40800355040b2c800a1de128001e0333cc0086080011900c980803a,
  0x855595000240806e0b767c001e039d58000a0d4d24002419cd3400020806be101af68803c0802c0900b9508004088073b0000d880447f2d40000a0538740026082e46b000aa0808402e768000a080080507ff748024081f34900051c8038080134904d98c805404df540024045a34005a080bd6b0004a88018083a5230002c8802a02abfc00701d99dc003804fe9400460803af3068e38817c0f83f000c008000b5080037303719100640802867015108802008009ad0051f881ba5be0fc007e0800871616cc8821ebbec14010208008410f0a2880400809dc30077b881220809c5f005fa4803c0807ead0026e4805a08e018006a0800aed1f0fa4801208001e72334f0805408005f3018138801e1b066c002a4e001800b008088d300da48801608005770235a48024194dfc00b608018fd0be9d880520801b4f00426c8078d59d4400ec080127904af6c823a080243d00704881da,
  0x30a2ec000608038330012208036b0f60c002401d61400122493080070aaed58001e077f4c0002080fee90021b8810e5d1d8c002e080040f00a95080b41548a8001a080f661004994814a0caa0005d60805b970098cc8034716c7c00781a2f5c000c024ec40044080904100373c803a0800af31c8a98804a08024dd002adc804c024b3400b40d4bec00500803d03010544808854a4dc00120800ae500df80803c0bbbd800480801c0900a8d880080804c0d0155c8800c0802fcf0087d0806a318abc00320256e8000a082d24700021c804e0d70e8001408700ff000040808e083c79f00003c80440804a8900045480180800ce51009ac802e080023b00fed0804208054a90050348032081cb730000b8808a08504bb00005c831c542d5401bc0bfae403cc053544000e01a750001e067dd4007872f10c001e0800b29166ac88004,
  0x5bcc9001ea081c24f00060c807a488e5801840238e0001408007c301b92880460fbb74020605906000b21250940066080028708003d101c2f1016a084be2f00013c80280801e130010bc80262aae4000720a27e4006008016e1001d7480468f313000d40800d0f8277c880b41a7b0000062f300c0052080e9e70006908012080136d04b0e480480800a630e79b4801203c1c800140802b4f002890807c373308000c098040008a0803ebf00147c84ac084d32900005c823e080710500e778800808021af01902880340800fa306d62080324fa2840034019ac4001e0808af5000198803209125df000034801c4a44ec006608009ad00a35080320800cf7001bf48054080260b00bb64808e40030801041007c000040804d8d000468801808035710005e8804231434c008c6fc9c40046080103f480ae0802c080263f016108804608d02400901305cc0098,
  0x82068f000bac803208071ad0055b8821c08000b30f7ab0829808003f1c7c380803e03ed8c001c19b18c002447064c008a6726f0006608103f9004dc4819a40b2b0006c084197500003881ec0802af10005c080d208005ad01f00c801008d72f100003c807208000f1969a988008080b6090003b880300805b4b000f28804e0a0724004c08007790c2d548012080017b7eda708030080006d15d29080d208038570176c481040800089019d5c82344815dc01e6080a1290014f0800a031fec003c082088500012c80aeb6deb8001e1589c400546d5294001402401c001804a21c00a050f574001a08006850027688048080089f012188805208a287700002480a2080006505c40080b40802dc7004728803c0805437000720801a5d1934000a1c7118020a0abe80300000c800208009f500644080120800757007dfc8006080ebd500017080280303c0000e08030e5023ad480480800e170059e48012,
  0x7549140018080033d13ec8480180bb7ac0068082d301000124802e028110041c02ba98006c835dc0007073d160018808003a10060b0809c08012c100b738808808044090008b8800608011150cee8c800c080574d023184800218cce0001c08191dd00019880020802ddf001b348078055d6c00040db44400840800095080013d0ae3e5005008016132ddc64807632b368000c08011a720e68080122391cc006008030fb000534802401eb7c0032080019100b590801c080003b0800119099d99001a0bab67700000480d8080016f01f50480c6152198030c097330038e66d7dc015e073d38000a0808eaf0041c4802c080017b39f3f4801c0831775000834803e083d90d000128802a0dd164000a0800a490796508026080b1730036648012080008908000add37b6100160803a6d0009e48032080062b01313080880811e6f000540800e09302b500001c803401c7f4001808002a10338648006080082786f700805a,
  0xeef1c0042080013d047a088064944640004a08b25530000a4800a08004d50188b88050061bf8020a418fcc00240818eab000d0c801e1b3e60003a080022d0304148002100006509c8d88064080283d0c8460801e112e0c005419056c001208003df0193688006d4289c000c080013330852c8054080015d13e384800608008591827c080260800a3d00a4cc801609472801e2adf55400781218f40094036eac0072080289f004458808608b2f2700001c84f6080006108003ad02e17100060804c6701fd1c80320999d15000020802e080954b003cb4807a0dda70007e087a88100007480d6080395b004248805630512c003429d984001404874c00789b67ac00220800821038c88806001dcb8000e082335f0001e4800a806e38006e1ad004001e080285b0031d080121db3f4003c0807211002384804e08001d310277880dc11cc4000fe715c4c01b4,
  0x9a5b40018080698300bd3c800608000c108003a102b59100729d8204003208040a3003d7880de0804cfd00030480d208041cb007108802e0800bc3022164806608012b5072a208024080480b0092588048049cc800363417fc00500805c7500640480541f1f5c00a0084ee870000cc809c080010dd26f9c860008008e18f82848026505010005e108da4000808000b5080075501d90d003c06985c0054080010705a3948036081578007c07818000800826c39000c80803458b8e8004455f69000be085e22b000294802665c0f80150080009d02b29880101975f8006608016970079d480a80800035080003db72d8500120281880090080019169a4b8803c0612f0004e08fa2c700003c8020365854006c433c6c00be08004931b3f00806814539005e6080011b028a34805a0800755007e30804a080024b0637ac8040083c97d00005480560d7ed0001804cfc0003c0800b1b028678801e,
  0x3d0e4001c080283f0ceacc800c08044230009e480080800b1507aef4803a08003fd02b3808078031ad000981a0c2000182cbf10000a080406d0004d48018081ec0700062480c206bac802100863da5000118826421b480026e81d074000e021c9800c4080003546590080440816ed70001888046080007f07755c80121dd918002c081e121000110801c080472f011ef8802408029ed0178b08048080356f015ea080960801d8701f82480305e3c8c00140800bcb01388c8070080ace70026ac802c0800265050e6480cc0801a0300dbac811e080175d014ca0806e1a3fa40054091094006a0800a9900247881020cad4c029408076df003a8c80060801b9d0017d0800c080006b08006d9038ec9000825baa80046084c41d0000848086181c10002a14a65c007e08016e500190080b408122c90006b88120383ea8020805b8a800c822d888003c0800565011140800603aa3c0004,
  0x8011f50890888026080071f0214ac8076080004f1bc150800808001910c1180803c01fe580010080a0b50012d8803801d5d8002a723fc4006a080025902199082ae0801b3705bfb48064080043f0440dc801a08003734db3188184080004908001b133231100a208000950c7a4c81a40e112c013802ea640002097cd000180e6a40000c080341b012cc8805408034d300310080d808014b702d0508054c76fa8003c098192100001080041232b8000c086b2a90000f08002140dbc00524bf798004408033c102e960807009a200000608104b300137480aa037460001e047d7400ea08020ed001330800a080bd8f00126c81d0736d8400ae08021e90cc68081c0080003d13ce0081e808001070153508088705f60001e08332ad000714801e08006b90c94f880625d3b54015c080074f002ddc80de020590001c076bd80030156a9800240800a3907317080600800e6b1590f0803e,
  0x8006a362541c8012083ad47000108802a08073ab000564801eaa7918002a12912c044a33987003c00516300020080032b64c6d0808808626d7000060800e08030d10792ec80520800ed1001aa0800e8ba5b40078026f140036080013701a138804c0a23300038022ae00054080276b00059880240800f6700227080400800cb98912d080020b971c0058081018900588c80900800eb7038bec8026173090001e07ed9c0012080011b019850805e081d8c003e091388000a08000ad8c20ec803801b1ac005208311b300021080440805e210247e880b80828099000d0881da10d82c01ec10d13c0054118ac400da01a3f0004e036b8c008a082258b0012408082083cc2f00006c82940808717000d44801407d74c00240d47340018760b8c000c08038dd01d98480ca0697c8002666cb14003601f010003c09dfa490000088028,
  0x411774006c08003fd080043f00b8750026080f2bf0001788084080024b080048101d2410022080422f02fab480540805b4b00561c817c31e2ec002e02718000960819913001f44808041faac00c60800fd15609c8800a0800647175ee480300844c350001bc8084080057700d944805a162768000c046380000c0820491000a9880144870400030a593e00714054dd80010068bc8000808041b700554880160878f2900003c800e0801ebb02e940806008001f70c1e80804008000f1080033b014401006228730c012008209ff0008d480040800fb3079c8c80181dbd4c0006ae79f80024080008b859e90803608094a5000c0c802408004250418d480a20801639001db880080803ad5011288800c17f770004e080220900af3c807602e0c8000c0b31f0001e08002b30800329018f25002093553c001012741c0036080e7170007c8806c041af0002c163c1800600813531002be8803a63c2f400fc,
  0x261a5c000e5a91d8000a20dd44002a080062b01e57080b4080f47f0005e8801a05968c00285076fc002c075b9c0090d2cfac0046080015d08005290298e1008c080050b0151e88078082cf170000b8805e081478300087c8030087f18d00003c80541660a400920801a350aded080a0d98a50000e080c9cb004d0c809a8e0ce00182080477100838481da08023f9002e88818a14d33c007ea5ac3802de4f9b2c00482f476c00043994740072138ba000147648a8001004555800481000025080002fb44039006808094c300099880468d012c00ce08006d3004510804604d97c0096080b915003228802c1def4000f06adc6000400800b8d07afa08006080026b202ddc801a080083f0fabe0808a03042400068cc980006c15c20801060801aad01340483921223d8000a043bb40084080014b36045c807a0807fc9000e0880be,
  0x6bbaa40024047404003c085aa4006a0800a390b6e6880e61f1e0401d835baac00062b09e000240800a8101e10880ce0800065029324800408008a5a42fd4805408003fd02c70c8036d56c600078080025f061410813411a0f8006c082b26b00029080640280f800245b81e0008ab43d14002408008bd0387b48110570454003a083018b00099080d808000d30d7b808114c059b8003e08382330003dc800c090acc004c08050fb03654c812e8b72d000d0080ee0f002490800c0800a7f5d39d880140218b0002e08023ef002b4480a408ac31b00004480fa08028d9003858803e129964016e033e0001da80e48c000a08003a1009d3880320807441003c4480900568840028080163310847480600beddc0012081df2700018080420801cf90186cc80200800679002abc808e9eeaa001dc0b6f4b50000088132620024003a080036d21f150807e,
  0x27e22800f00800eed03b49880b20803533000b3480381b2b3401aa08107c3000320808e9941f4001a2f6950002205cb44007a08033ad01577880280803e23027cd88024080062f012c00807808017e900195080ae2f63ac0006080a6e70023288026080006708000b519d1a500464d0af00054081234d0033d8800608ab5ff00006c806608031210004b0809e22852c000a080115f204600804808007d305ae10801e1e2db4006c0997d8500000c811a0800257176358805a08001e7016ecc8002039e5000a613de1400ae0802b8d000e2880260351c400280db7a4001408001df84d6f480120802029004360800a0800fa30165248078080048105c61c807a08003fb00f1b8803a0802e8500258c8024033cb4002c0800935007084801e08006494f4618803c08b07f5000020806a13df34006852a9d400cc37022c009c080156b08257481420630d800e4055c2000146939b803de,
  0x80a057003a2c800c08000bf0559ec80120805a010039908024080835300343880540801d7d000a20803c08004b1090108802c0809ba70015b0806408006df0080288014020020001c227298006604c65c004203db48000c0800ce3250bc0804e0800c4100159c80423b082000260cbdc400100802ba300069c801a49328000580370b000963d4ae400200bc5640010081223900029480500800be9002ef481ce04c16801560bd424006cc8eb74003a0800293993630800c080514902f0b880300807e2b0036d88014080020b007c10803c0942c800040c4bf0002404a088000208d180f00002c800a0800b7b568ad0806688e6fc002c1b19cc0160080260f00102c80123a012800480800b23003c78805a082a185000a8c8018080005304c254803c0c063c00c2080147500b2d881620c51bc01f204b9b000281a8560008a085f0290001ec80f2,
  0x439a64003654b70000320801b05001774801808011a100119c800c0543ec0022080039700a83080140810b890001e88150082380900053881c0085fe7f0001c880a8080018d010c9880260f74ec0040035dfc003c20ba94002abed220001a02353c000402847c004e2d47580044080004f35f48080b8088137700015081b80805ad3026e60820e080006d0766ec823a88b7b000080800593003a0080163a401c0014084a92900017c8016080c2050001808014081762d000728809c1779a0000a080035b00516c801e2c877000145265b8000408000611a7c60806c0800fd93860588084025a40004408000e9080078d010e290336281f74000a08003cb0582188014060ad000600802e970010d0802e0800821003384806c3b13b4002616a8f000ccd98c38023a7822b4036c08341950006f48022080007f03d3988078443da8001808000fb0800259078769001e,
  0x80026b14f590801608869ef00002481c2080102108b02080440800ce5406058801e01c77400420b10285000008815a080017b63c99c822e080037302ec08843e0804c0702f3c4805a0801bbf006288802a2517b400c8080015d23af8c800409b4cc00180800a7b0038c4800e080c45700062080420800a2101eb8c802a0202d80018080024104b838805a08397550000ac801e61d018001c08001f30cdfb0816a080080f42124480600800133033dc480e4024c1c001e0b5fe8003697640c00a802a6ac005e0803983000de0800e19c0f4002a08106eb001f90800a05bcd40008080417b00040c8048ce91a400040804f3f009cb480420836dbb0000f0802a080036d6a814481f20801d3f0097688216080017f01c2248240080010d02a24c8212080993d0016a8800c08008e10842908006083c94d00022480246e7eec004e080253d0031a080c408c0880086027b2c001e25ed7000300801ddb0665308022,
  0x5107e40114080274d0dbe5c80784fa614005813fc74000e0f7028001c4f989000306a18b00018081550300090080200803167021740825e113bcc031e08887150000f8800408000ad0381c0800608559c001a0800355015c80802808003c700ba308042080132d0b0964808408002ab03471c80600b1d5c003c0802fd100204c80540872a7b0000848030081423d00102c803c0800fef00c24c809801c4ec001e080069d032980808279a3f4001a024208001008000650ad718807e30c294003608002b38af6c0805a08088610003cc801804ece4004a93d2e8003c08054eb00031081980807d1d0006e086b808003350a1310804408037c9001a3880601527680024080113909ef2080643ca1b8002a0801a93193b0c807808010a3272f1c8012080052f00ed30802a02c52c00260801849069f50803608005ab027d64802e0912a800180800f43001a2880300800209007fc88014,
  0x1a913c07b611a1c800e44bd2f00014143368003c1f2a70003608089b900cca4805808052b100122480aa082f8cf0008608052cf4e5400141e93740012080283d04f61080349879d8004a0831d8100040c800a1f55a00002080151f00f1cc801e0800049059f60801e1000011a82b54804e0800ec337d85880180ccd4800421557140090080343700725c801c08007c9ac86cc80140812f130000dc80400198b40042081f6270004b0809808037df01c7e080a80816f39000230808e081d8a900026483a4080e6c500589480120800517002e28800c85385000460801af3000b4c8194090d3c01f025af7c01160838d0003a08001e700b1e4805408005e71152b4808a338400002a020424002c25874c002a08001b173e1008052080074b00c1ec803e040a20002202a1ec0054c6ecf40024086ba400ec0801231406954808a08001f70f6940820a,
  0x80cb59000b28808c01a71000580800295c94e60800808254350000d0800cd3ad88003c080a7bf0008c080040809a5500187880a40800851003410813808157c700050082aa0800d850162b4802605212000a2080a0c9009b448094080321d0024cc80da13fdc000341ae4880044603350001005bbf000da0800f7f001814803408061870011f4801408023830010948010295e3c000c019fd4001a1dd98000c445ccd8003008004fd002c28810e9e474404fe080021d75dc80811010efe000460820293000f0c8002345b900006080266500adfc8016080161900571881220800f2926990c801c0b00f40062080036d00b4e8804808232690002a8803c0809ea1001450801c0828a8003e12b90c0054080079f055b648060166d2c000a0800c11025da08008da053000420823a8300025c800a0b584800064693bc00020800a850a4fa8804c3309300096,
  0x2fb97c00420b0098002e08402c50000cc801a027b780066080430f000844802408003b3018bbc800c08020470026fc83f6080033b5189e08072275944002a366758004001c4b80036d8d65c002a400b7800cc636f90009603485400304d5bb40020080cd9700013c8018080ed6b0019cc800a0803e570084c0805c62cca80046080614b0007bc803c039ef40026066f880040a9d1a8001e0800f4334f25486860800ffd0495b080062c7a840016086cad5000168800808004072242a8800c0800c77001a9080160800095080009d351b1d0024097e0c000c08071f501b8dc804a4644100090080011b08004cd037151002e08004cf006fe48026a80ba8000608027a700695c80ac08020ff01df4c80306f6ffc01a4080015d08005b3021b65000c089b49b00003c801e09d9680062c72454008e0800e4b308388823c087170001c081a797000258803227c4dc0016,
  0x1e3bc0174d8d85c008a2943f800e4b0950000accffbb8004205d36c002a722e50000e020b0400280cf9b4001a080010f045d30805e5adbb4007e08000b50208c8802c08006d90043608004171918002408011a70634508120080d09f000570805c080094906aca8801e08008210d5404805ea861e000666914dc004e08049190014b880cc08009ef7a586084260800d8b0117cc805601d128004e09d894011e0b967001203ba4b0008a0801c4f06d524802002737c003004c16c000a177ac80002387a7c00062189380018038a280058080001fa0a028802c08029ed0014c0801e08020b100d7cc804c080045d348dd4800ed7f95000d208016d910c954804c08043b50031ec801e03fc78000e08006cd02d544805a080bb43000278805aa5b51c004c08001df091cbc80080846bc007004ae5c0020,
  0x80026b04efe480081d7e4400f008c560b00005c80c409de59b00000c801802877c002a0effe800f6081e58d00099c82c008002a506c71c803c2f765c00d608b89c700004880a211097c00860a9c63b000008808808004e1049ea882dc0801105009a80800629c3dc006e9f0b38000a080170f00e76c80200802e790019dc803a0cf81000060806965001bfc800e080078d03b7f880221ae55400b6130f780012080048b00ed048010083143f00015c801a51088000901e34a00078080236b004df080405e7010036808004cf86456081121f8e7c01220816c0300161882340802a6b03a9f0815608023f3002ce4803a08014b70278708014aa3a08000a080002b1cf4ac80aa0803cb5000f20803a08170ff002814800208001c908007bb00cc29002e08002f90065c48020155374005859940c0042080020b00fa08803624aecc000c080b9ad002cc4803c180000d118dac806808058a90105d480e4,
  0x4cace00034357ac801620802c9f07f6a480c81ae894009a08001f307e330821602f31c01b871a814008203e310002608003a9a4cfa4801e100000dc05558802208097eb00b9948086080b9dd002b18804c180a2000c20804d650003bc808e0cb34000680808963008dd0803c66e25800240800b6f021430801c13048801688c7ca8003c08011ab132750800e529c54001608020470c97f8806e0c8714009c0f7864001c080481d02f28c80ce08002f526aa00801c0800c4100439881dc5ede10002e0802bbd00b01c801e085f25b000288803002c688003e080f6dd0002cc830a0800b1510216880ba0802f8102964c80de4c7b380036022d4c001a08003df9847488082080195b0025bc802c08253570000ec8054084cc1f00003480603be334003a14da80014602dbbc00de080025913d00880409581b8002c8daf6000fc080024100abb88022,
  0x2b22800660802ff9006ac4800c084270d0002cc812a080008b080037304389102ea9e4c94001603c690007a08000f108005cb01a92500340800059080010139d73500720801ad5005430800208090fd006cd480ee040b90003e02ab8400402e44fc01dc07c3e401720236b80008088456f0000388028080051103e658802008001f7080049300cd79004e670144006408005ad0a1ae48066080065302884880786378d8001e08cb0e100003c80621635b8000c0802f45001360800a10e0b40014032564007208df80007c080028d027f78807889a978006e023344048c080021d05962c80d80e399c010892e8f40006081d8130002c8808808051a100046880566380e4000409bde4300000c80a80b2d3400140801867000d1c8016058e90002c02b91800223d3854001e080004f3e50c8800271edcc013c080027701d5ec806c13452c00200a477c0012,
  0x801de100134480080803c35000a54801c084ff1300021c801e1846b0008a06adac00243b71d4004208005ad01e0f0801e034a1c002a0d2600009c080006d05ebd88068175da8002e02b7ac004a0803ee700686880340807d77015060807801f0500042080a079001d4c810208089b3001db8837a0800bdd00130c8034080026506237c80180a97d3300000c80240474b4003c267d5c006845f124004008e43f10000248002082f3a10002a8803008006a3d38958811e0849373000084834402acec006c084af40004080178d0057fc800c0801b730082a48018080006d0fdf2c800258c208004e024fec00c00835f830001cc8040080194513ec0c80140858f91000094801846903c0004076044023a236a7803660800c9514877c805c08206350000a4807208000834d69e0803441764800320800b29238e9480280800ceb366834800e2d47a800460d164c001a,
  0xd022bc00720800e0912611880e40447d002be0243d402c414df4c01aa089ea8b00009880040809635002550803c08000e508d8b8800c0801b250147c08072083891d00063c801842d91400120800443a7d7f8800c9b775000989687400030082b7f90002e080160800b9b009ec4804235ecb00030085b5cb00003080b014d31000a008003ad04a7f080120801871000c3c800c02f3ac000e96cb08003408027d100537080260806ffd0054bc802e4133e80012080025974e20c803c0a796400060801a890008a081441e3ee8001e0800107073464805a98f028001a020644009608015c51fc7f88018b721e8017408019310024b0838a08041b70003d482a0080580f007de480b4080013901ecc480280453fc0012080006d080039703b1010036080004f1c260c801a0800577005e60810208004cd0044ec8004499eb4001a081960f0022a0809a08082cf006714809808002e301801c8064,
  0x817c2f00194c81a805f724011008003290800355021e4501541e3084001e245388002aa2b16c005a08008f503d920800211ed5c008265ba88003208045ef03252482160801d75003bf8826840dce80008080155f0573b8805208327bb0001148054343d4c002c03bbf40030080934300107c801eb7374800180804c15023cd880120802f4d00f394805808034c9004ca4801e0695280030061f98000c44c910026ca2780801548cbd10003658aacc002c082aa5700038c80160d7280003608015410507fc80b00d50d400d030e1e401fa984a60037e0801c330026a4800a092ae25000030801e1a607c0036080a2430003d880080a7e18000c080085979a1408052080040904ef3c80080832e0900011c800a082cc0b0000d8807808055b702b998803c0800f470038d08024126198001ecd63bc0006851e80003202a94c0060,
  0x803d79011c3480140266d400100ed7d4008a08008f903c2a0819808000171857908630034a7000120253ec00060f70e0000208000e50516bc802a08010c91198e880342d3060001a692314000c080619300109c80068fc228003c04dbf0003402f9b800540800c0b006f0080180800443041c10802c0c5618000601c384005209efe8006e080406d01104480700e4dd4004e8423d0002c13b33800060add2c005e0800125066c90805603850401420841a0b0004e080ce0a4b0c054608001df3b6dc8800a071f640164086fbb30000f48166113610000c24f3780062589ebc0016080c0d3009978802408045c701a4008020085a12b00004080100805c6f002be0804a0628ac00249d3dcc0034080002b08000677a90f500027f9628000a080052f00ae0c800c0804f0700186c801e0806b5f0005108194080738d000a888006,
  0x80102b1ec708802c5263c0002a080763f0063bc83460805f7700a260812231ba6c005804cd4c001e0802b7b012930802c061708000408026cb087ab0801a081c445000aac800a1a3148000e0553e4000412687c001a08002810088f0811a080d469002b0c80b848999c00500804eb500040c80960800251477040838808006f14a35b08018080b3cb000a808014080473901f9a8804c0fe1c0003808126d70007908040293bb00020080393d007030800a08007c301a0f4800e0834d350003e0837805887001ce0800b1500909480a60802ba5027d08805410e060001208007ed002eec803c51f87c0042080265300f6c0802a5ea664003e08055fd000490801c0801c3d00e538805c08001990d0400803c08197bd00032880600781e8005e0801b91028a1c804e02535000362e58dc001a9c883000520824adf00024c8096081164100210080b008007c9010120816e38b7140004,
  0x1ca040014163e8c000a08007e10d5f78802408025b1000d20800c088818004e0802b6f003714805a4a55d80002024ebc00660570b800462064fc0182082951b0000c880ee0840f9100057c80b40931a530000248588089ad2d0000cc8036081424b000468800eb5c9c400247963ac00220806c670002108020080004f08000a35492910054080008908000e301ac190004083db9100024080320b96ec005808bc83f00003c808c08006df0d107480c07a0474001c080030503f1ec801434a22400960804681000e38803608003e502d0ec805408016f901030c80161489f800f2080770301544c801608000893760c8800e0c0bbc001e0802c59020ce0802a03aebc0046118c80003220c9fc003a1a9478008c04b6b000ac08052c3017ef88012af608c000e28436800480804ce10061488054bec04000901af7a00460022da0001a080079f092c9c800a,
  0x80035b34f8c481600800359036d14801ed5a8480038163e8800b2080575f00cfcc803609f7f8003c08001d302958080120806b9f0007bc8008b41384002a0800125d782c8803c0800097020a8080c624d8ac005208019970388b080903bd93000789c69c00018080112d001d70801e09c99c007e0802beb001968806802259800182d42f8002e080040759907c809608003731d89508054049b480260ad0408046808047fb0060e8801e0815607001d5c80604a24d40096080d03d000350800a080006702ed0480ae08069c1018780800c1b5b98004a0dceac001c082a3c7000054804208004a31f2888801408002576161f0801604df1c0066080157d045078802a080047f00e7fc8030080727f00096c801208045530010e08012097c74000608013eb1ec090804402823800460709d4001e08d2a0003e08072d700110c80100801e7100dd7c8036080335b0098b8805a,
  0x250100024032668001c08004cf0044108096080f54700017480420800a990bd900800e080bab50017a48024080131905f4d4814a080f2b900201881440801387283a80801608008dd03fe1c800c08002ef0ddeec808a080116308e5a8804e02d024001808508c007e1cfce0048e088727700002c82a602a8a800828cb14c0006694ff80032080179500c25c804c531bc4001465b8a4006a080edd7003930802608001af0276ac801608001bb080023b0a97b9004808ef3800300512e8002c0808f71000670805808430b1000180803e5b1edc007c08086c30092ac801e275070007a08a2dd30000dc803c2af22400780800a81225614808ea8f738001204770c000e0b505800120248cc00a60819e770006488036080207d008b448048099294006e10d39003b20254f400200804e9b022564801c07013400fc08276b500024c81f417a44c00f0,
  0x8014e309a4888168078378002a0b6bec0054035184001e0800409013d10802a080024b006b94802c08090850001c480640800419009384803232d298008a034bec03dc08032d1005334807a0c5188014a053c5c004e0800edb007378800a01b954003c0807bef00558c802a0800b2d09a878806208084ef00a3fc80181aef54001ec068c8007c080007f0510c0800c38c868003e0af3240010080006b1e32c4800e08001a500895080301d8670007802792002ac611b18002808001f7009d68801a06ae1400ae0801b7f030c68802e021d2c000e08032e907ee30800427f10800ba0800119080028100f0fd016e0818f950025f8808c30368003c001c70000ae0d14c4005e0c2658001e0812bbd0003b4801808006ad0041f4804205d6a8001e0cd3a4001e080972b001f8080540801b4f029e08808c01c540001c602b38002c,
  0x8011d7001bd8800293b99c0004089a8400380232540046070470002c023af8002a0803b030019dc8022082ca670001208008080344500a270800c03ff08007e05012c00940811827001e24805c081848d00044c806c080075505f1ec803608dd98300003880108e7d78002c0a3d20001c3457380096080abbb002904813a08068e10022a88006080e9ef001c0c8076114ed00038027620007c08009d900a6c8805c45281001fe8e98ec02f808000c1466c5c80685f984c001e08fdb0500003880967985cc034808008dd0217c4801808003d1080051700493d006a0805e2b006af880120808e7f0005ac8032084326d0004f0805a0820b5b0007048016a2aa1000540b3e080006069d2c00260800b65002ed0801001ab50001e0bce74005a08000df01bb40801808001cf080029301995100602f00100018065e200048087790500009080aa0802e9d0614fc8292,
  0xb3d690000e034fc400280801319069f2480020803f910015e0801e0806f110042a48028066d8c001408006d300256c80a20420c8007622eda4004e1936e0024808bbb000580800883243f608026057244005e1803d8024208004a9018ac482d0b8beec01380801de100916c800c08785650000bc800a5ce5d80012d66ee400c008001e70800257020a0d00e6114bc8006a022c2c000c08003550058a4801401b70c00340801a5102f994803c080444b0009fc801a0802fe701004080040470280006080004f3eb6748036080e7610006c080140800d1f02d81880602d1ce8002a08007eb0a7c2c80ac3a6a04016e080712100b31081bc11c598013e1cb9b4047403105c02400800647046f5c8014080026b0c3ed48004080358100243c803807717c00180847fc00060420f8000c0819907000500800c08260ef0003b8800c058ff0001c,
  0x80a8d70001e0803c0808ac7000528803c080089b02ab70802a43175400d80e9bbc0108080033708004c700c3e501dc02fdbc048c0801cf30054bc801601c1a00050153bc00060080018d093d008078031f1000549d58a8002e0813c750000b4801e02265000680802543005e0080100800971041460800e08551290000448030b3aebc0010c5edac0068080201d005d2c804e0801fa50a70a880340802ed300f750806c08200dd00007880660808a8500093c80022422a800101504c8006c080337f000b7080745a14f8000401aee001bc133cc801b0080083f07108882ac080076100969081bc3a6878001408177e90013308024080183b000c9880be084f07b00006c81803836ac00f00405fc001a0807859010f8880360802f0b003d6480660800089315400803c462b680006080189b000e9c801e6b56c00048090910001e18a2440048024f8c000a,
  0x1b0a74006891a0e40058080006b432984820008247f3000e5c80100814d79001524805c0802231006cd480040800cb5026334815e0995e0003a091944006e201b3000c4080366b0031688014257aa0005a08032ed000454809a08002650800779008f290024080363b00075080840c93d8002a41c784000cd5cb94001808000e50800137030c250020978cf4001ec4b710006c080040f007678800c3aa660000a080c5a7004524809008598c300009c802c08002090bab9c805a08005cf03596080a2080422300231483d20800a570233788510080044f00bde880061c6a74001608aea000b01bf1000036a799fc000a0800c2594de8080140812c8f000c28801c08004454538a08072c37e9c00120801e2b000b888048083e77d000048801808001af03ac98800e086badd0000bc8046080147516c410800c08018f50c067880122380ec00061a34180020181118000a080103906705c805a,
  0x80163301f3f8801808326b70000a88014080010f0124008030080d597002c60801c080005308000f1060739003208147dd0008b48018080074500756480120801115015c7080229ab9b4002c08018d100a34c801e08000a707b5f8800c048bc0010808218ed000c50803633d7ec001e0802cff001e88803c0801a030066b0802a082af010004c480820801a3f014a78836008009eb00457881e60800e270026ac810808001b1019e0c8072080a53b0012d8800e53ae9c00120385180048356c38003010d6c8001208011e701cec48004080009508000fb0bf1b500bc2aee640070a7471401285a5e94006408bb57d0000548014083ca1f00007c80280805fe3003d8c814a01aca000900802a1d03f6c080022a0b6c005a0b4bd80012080007f02ed8c804839f7f4007817368405103329e4000a1000013c54f90802a0805ced00039c80481589dc0008a26904000a08000e301516880600800a6f1183688096,
  0x196e0006c080634f001818801e01da0c002008021b502da3c8040703f4400261599800030080329f0096a080cc17a9c802f208034e1000abc807eba0d98000e222ac40054080033d00c69480520c56400026080119b042f4480060801a2f002708803458cc8000f8033dd0002e34c29c0056080069d00d6d880280800aed001d88807a06491c009408038e30023dc83b6bc543000ea08016ed090f94800408007cd08009c7001c45005c05846c003401b2640024100008b8627dc801418c7cc00165ac288039c0802011004c208056ab2bc400128c1850004203c124001222d22800300d8b0800580902fa90000188054081ff0002471d678005a0a7c6a100000c80ba606fc0001408e678004c0b8380008c0f4ad8000c0802149147890802a024f5c020e2198a001b6080277f052764810e,
  0x8008cb228c8480325eaf90002e08005e708007c300266500140a011400363a634000100803979028020806e3f2404004c08001df0871bc801e082efcd0000908012a9a28c0042080db430023588110aa7698003401fd40001e0800ae500306c80120800047146220802a43d934002608032ad0006408012080927100074c805e080dab300012081ce042f0c049a86b67001cc080443b003dc8800c43cf20001a0881d6f0000648054082f02900011c803654a1680024080079d050570800a0d25940036959af000023a267c008a08168e300126880040900900026064474003c08021e50020e4801c9e2c8c000e08073c9000958804e080030500d034803c08002dd039634803409dd6b500000c802408085fd000fcc801413358c001e0801ef70054d0800602813c000645b1b8004802ab08003a080096b002274806e5ce92801420808c8f01191c826a,
  0x11be8c020e4d4b700020080181d000af0801204768c001022d04c006e4fea300046080040f03261c802c0800e4b00248c802e01cfb000620803f6506067c8064080a3c70046448006080064d0ffee880360800ed10011ac80080806dcd001aa48130d0071c01e808005d5732a3c80a80ace2c007608001c1008e508308633340007e591c1c010c08010e700888c821209b97a500000880640800e3b0474c0800ca9ea98007808001990beb18803e08015670027bc802e069120001a0ac09c0006027e20001208010512f248c801e080017f080023300fac1005e080fa3f0037d48008080060d3578fc8028080bb09000e4c8078023c1c013808000e308001c10257dd006e080006b06c4b88034080042501cc808024083316f00061880080800fd10018088126086260300004c8132bc9db8048c080063d03efe080100c3e40000208070330005b4804e080444b00056080d608060df0017f4808008127d30005148070,
  0x80377500193c80220800aa9026a60802621ef8c001e0208180088a7665800f20804d5902240c800c35abcc0006080004f04d840804c0804f7b0339188014083402500008081480800fb5034d7080e408001a3029a18806251b294002808002ef07e99c80560850c57000038800a2694fc00180872f4000e0842d850000588016080001f2760fc80440f77bc026a10bf80046208647c5000034801208189550001b880d614cf7c003007011c003208088910023f880660801cc90895ac80040800aed04e8948006080179f002f88800803a828002805a76800ec03ce5000480803b39004880804e4bad3c003408001150685ec800c0b0de40032088aef5000100800603856400c40820555000c9c802408014a1212eec805ace53b0001408024af110198800a08001010725c4809e08013ff007c58800a8d23dc00d80931b5100000c8044080406700115c81840800e8f32f0dc814c,
  0x80059f009ca8818c0763b0002008001c1017390800c220988000632d4c4003401abbc008a080028300f9f0809808007cd4e8540803c04aa88007823fca8007205e2c401965e3a58005c0604d0004c07c6f8001808fde4d000018804816f75801b20801b470017bc827c08014b706440c8042cdacf80078086ea2500002880400801d21000d08801a055b7c001849f72c001008051070311dc800c3c6a5c007e080c18d005850806679dde401200600b400063ac0f8003c1509c000261cb214002e080411500055880200819b910011f8816c08000ef041880802c08005511bf4a8808e082a979000834806c080286101bd74809c3252cc002c080157d0100b4801e01e9e800640821745000ae0805a0249540066080004303f2a0805420d88800600273a8010e0e13fc0450084917d000054806e080033784cee0807e,
  0x94a29b0000108084656d88002808210a1000e58800e07c91c00281b3c54000c482fc4003c080049d0331bc805401a82c0018081d1bb0014f4803205fcc0004205d9d400fa089cab10000a880ae1fcca4021e08000c50162108124066d380134080006567b3808328080006511b3508128080189d00296080108ea1c0000c0211f800740801ddb0280c080240802c69054b4880103f9fa8008a092e88b00000c800e080545f016da8802a080ce4d00593c801208036350004d0802805a720001a082e8eb0003f4802a0359f8000411ce50003c05bfc80024080c9970002d08078cecca00090080010f02790080fe0809f2300023c82c20bc28002f41ca8680068d35d280004080199901a94080361c662c005c86c974005e07d52000a28e0bfc00028b04d80030080119b01619880300a2efeb000008805e080017514dfe4805a,
  0x1000049080a2081d45a2548048c049ba000280808ac1007470800c2e6ab8000608a0c930000b4803005a1bc000c09b604003c08000efc1893c8014080112710d86c8022298cb0007e080111500a01480688c3924002408005b3002f6c80040996d5300000c802c08007cd144c34806a0b32c8001ea9db740006080004351144080da14d57401001193ac00420808963001d888030074f58008c0800a13004c10804008003f100c0f0801447708801240803b110013e0802c0976d800409e4c18000602d504000e2e44a0000608000a3171af48016080038f0096788084113ee004f8080006708000e3826fb100320809ba1007d54800608a980008409b9269000008800a080082702ccc4805608000bf0535b880660800c7315e384801c30c7ec007808001eb080026500ab0d004a0335f0036c1364a8005e08099f100129c801a2c025800340800017080003d675c010098,
  0xcf57d800448026d00018081b4a30002008030ce77a0000c0813f3f000508808e8a92dc0054080ed8b0044f4800208019b50283c080220804dcf015f0c80182ff214008408003550caa1c80bc030d6c01da08004c701068883d2080463300094c822e0b48f800400800335006498803024bd78000c080c133000a20800601b5ac000c162114002a10000831d45b8800c0800e750133b0801e08000b308001c10261fd009649186800300800599021948801e080021d080045d00f025000c0269c40054db36b400560809f8f001d208042066184008e029e80001222c20c006c0804bdf00126c803807d20c003c481784008808369910000b48012bf6cb8000611ae1c00380801849004fc480160867c0001201b594001e080a5a30001e080080801a21031130801605e704006608038ff0007c8800c0819865000cc08062cf07ac0042080069d002518800c,
  0x8039a10240d8806e745264010201dcc801ce08022bd009874817a064f18000a0802b6d006c9c80ba0744c000840f1ab800fe08005bf0031f481da87d0b8001004f18800bc0842403000110801c080010d08001a503b8f9001e080051b0ad82c802a080050b11a5e880a8297a9800960800dc907dc9480e003db5c00240800cb900ccec8018102c5c0012090fd1d000010804c8c70d800360800b8d00efdc80140800a9900485c80be01d688004228694400720807e0500144080323ff84405da02b5480014080017f0d3b808004080673701ce78804e059b2c001e080115f00e3a080060800f530026dc807a0452e00160080096b027720806e086b5b1000134804608047c301ab3880260801b9100ef24801e77b2d000d008005cf008eb08014080856f000c38823e08016ed001cec801aa0560800347e0f90003c181c0800d4080f35b001cd0801608004bd00543c8006,
  0x81205b001ea8805c0f6730009c08034c9014ed8800a080010d080013700e6dd00300811f63000144800608017f3001f98802c0800eef0027808154040db801c2100004f0800083046315020c080b9f90022cc803ca25ccc0034045e1c000603bb5000540800295146448801a08029d50010f480040800dbd19a7fc8006c7d760001837eff00108dbfea00128054d70004c07aaa80002080057719e404800608021e50d12488054080157d004480801c080e5750013388044080438d03fdc081ae08001e708002ab00771d01b03893ac002c628d6c001e080794b000d10803614557c00d20801e710009a0809c7a8a9800b808b6ed300001882728fad640010080fbe3001284803206e6900046080059f09d8b4801803e8bc005a75b6a0001a0e91ec0030080263f008dec806608000e901888080820800e1d004bb4800208006fb002f988070458f28005608008230026d480701a48dc002a,
  0x23dd90001601cf8c00300802e5700b34c8050080016100e98480220534c0000e080100f0be0fc8034129a44001e08032e9000780802a080068319bbdc80020804aed002618807e0801b2f0060a4801c080015d2bdb2c800e081500100072880160802b55000e1c805a0802e370072a880060802cad0038f4801e1e537000c8034b200070038ac0011a05874c03081b6aac00a8051fec000608b603b000020800a0802e010094a4802c370a5c007c8e145400800801e25001cac801c01dbbc0074080034703f78482c49e0a9400ee08007bb211b78801808004cf043908802413ac4000983a92d00028080013902e4408012080006d07e2ac804801a0ac000c0803121004a04802402a42c000e097190b0000108378ce4da0001c080006708002ab02e9c9002a09b454008c0800517080052f004f3d001c080337f0087b4801805d204012808008217e598c813e080035b0065788040,
  0x3f155c001e0800a7b001c288048a19978005e01c8b400f20800c25002288800c10d78000460346a400de080387101ab98800e71264c003608006d30272f0800c04965800400803bcb00040880060552cc006090faec000e080098549c7b080d6080079d07143c800e0803497000968838233c2dc00860800647004f488088022998029c083eb03000470801808000c701d5a080160802f8300075c828a092065300002080242ccba800300800107080033b083c69003c0800685421b80802e080018d1134cc805a19833000301d9d30003e13c18400220834ed70000908066080227302b0d480544d7bf40036317010000c08004bd010158808a0517a4001408285df000184803408001e70ddf0484407653dc0006080d8670006e8804e03652c0006042e800034080036d00a758807a082e4b30000bc8376a90f0800e08028c80012a5224c00d2,
  0x8a4d650000648004ccceac007208002a157ef10800e3636dc003404797c0006134e80003e080a5cb0004f480300800043080022d2cad1d001c080b10700090c80065314e0006245aa8c0012091438000a0808fad004d948012080003d13b54081462b733c009a08000ad080048104b481007eaae3d4010806647400020800bdd004970801e25e70c0082099750001e048ef40078080087100a884832a08484010000f0800ec248e40010030ffc004aaacb6001e008006bb039ce08136086ca2700002482220802ccf03b010803208009ef0c7cf480480801e1300412c801005cd6c002c,
]

theorem S0 : RSFrame.seg 52065391000000 52065391997954 0x451440000111550115400115510001455451415451514555555450515555451454555454554555555045555550555455515555455555554455455555555555455555554555555555555555555555555551551555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551455555555555555555555555555555555455555555555555555555555555555455555555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065390991808 0x0 D0 7629 = true := by decide +kernel

theorem F : RSFrame.finOK 52065391000000 52065392000000 52065391997954 0x451440000111550115400115510001455451415451514555555450515555451454555454554555555045555550555455515555455555554455455555555555455555554555555555555555555555555551551555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551455555555555555555555555555555555455555555555555555555555555555455555555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065391 * 1000000 ≤ n → n < 52065392 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065391000000 52065390991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065391 <= b) (hhi : b < 52065392) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065391 52065392 RSData.cov b hb hlo hhi
