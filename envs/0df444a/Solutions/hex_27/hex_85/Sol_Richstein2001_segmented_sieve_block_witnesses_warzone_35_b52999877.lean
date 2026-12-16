-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999877
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:09.017156+00:00
-- url     : https://prove2.me/submissions/5ef8661b-b931-4aab-990f-0f6758fbd895

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999877. Every even n in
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
  0x806caf00b638800c080970f002c6080040807f430004f8813e1e3fcc001e08002efd73820803c0803b23001f38807e0869a6d0001d4800601ff20001408012df0010a8802408285bf000550804608012cd002a6c80f2dc88c00012041f14002a0800139011e78801074581800660d299c001408214c9001144805208038e3032490801e0805cd70152c4805c0405d4003a163ff80080080064109468880b8080007f080029515dea903aa0800bdd166ec4841804f0ec000c03e124001a08027550612c8807e08001f3080023304af3d00c609cee000a2086d96f0001b480041722cc000e1abd38004208028bd0d34fc800408020270ff984803c0830b1d00005480300206340030086dcc002a0802719008ca0805a08001eb00918c8032080047f993158801e02c54c001e080006704e070807008002090800407021c310038080051701b400800408018f510d7a88020038588000408009f70331b080ba0800239080042d00d55515e2,
  0x2628d400840800b8d983c54801208007570049c0805808000c716dc70803809f3200004021918000c080843b000f00800c0800cb3005c88807a10a42c00220801bd90016b0806008153550003f08126080029393d3a480740813dc90004fc81e60805d47009fb085980800d2d003b4080260803eb9003ee480360800151056cf8802e07de74004a0801c4b0040288036080375d0016b480180800355018464802e08001d3007aa0800e0b2894001e0b13673000008807808003b302cf08805a0800b4700a214802e4352e80072428a54004e9f445800b40800d130014a080e04032e0002823bf50003602634c002a558b10002c01b928000a080130d05316c8054080518f0014f4804879e99c004a0801da50aedd8800a3b625c002c9cddb40018099a040124080adf900336c829c4835bc055c080c29f0008948006338bc800023350b40012079630006c,
  0x800d8704f494801802e884005a258f4800740800be1005cf080540836f37000358801205bb44000c027bd4001e0804561000850802a0804445000c5c808a1a5048004808274d50003b8809008066e301c0188040538278006e080220f000cc4804e31fe2000720915403000044805857dc8c00c80507ac007e08003a12c140080100aa3a00026080035b034aec801c0803901000a1480aa080b65f002cd8868e08003df05859c800e0801931092ff0803008000a7022ab080280b5c20000e2cab9c004e18771800960968a2700002c80ac0800b1b92970c80f80341b4001240367000040283c800180a73b80074022a5000040817a3b0003a88036b65c8c001a0814fab001378800a04c67400060297180032185fb4001e0805a5b0007888006080068538282c807008002a100d1dc808008d5b63000014803633d130000aa0128c0038,
  0xbe1dc00a808002f9dcf5548024081960f00039c809602af78000608017410d4c64801e0ca3e0001a0804549016c4c828246049800de30dfe4059a15969800405c5f9800122d2e2c001e0804429001518800c085d05b000180802608002ef01223c800c049564008e08099cb006f008024085b981000078808604c60c000a0813af50003d8801e9eb1940092080cd63000208803a3bf424000c080009d04d79c808408029210057b4806688f968000e08078bf000524805408015970013cc801e083008000c080138b00f3408028114b70006008001d3051db0800e3b76f400040ac7dc0036203160003c088125f0001088008080233500e5d880a20803a6700473c800c0801aad0038b480640802d9d01a3f48132212eb00680023e70003a080004704b504811a08006d905f62880300ca30800260805b2500733c8058080172300abe480660802395104dc08012,
  0x4f5380162080010d0d00b4804008fe3590000548072080611b000f9080020210a40078d01464004c461694005001d164002208027b3000a208030080010d0800493012e4100480800067489a50800608001b1b9c6ac8012080433702400080240855fd900004880b00c5198018660f20c000a080015d0217c880260804a45002674800a0610980006a9a364001a08041e700552880280801a7b009a388066db762c006009843c008c081eac900034c80821075e00006031dc4002434803c013808a3ef50000e480060801af30340b0800c0800043080017b200e6901ee081068d0041a480d0246b64007e044dc00086396eb4023a08002c50246408028080807700f750800609fcfc00200800f7f06cee481808b5c8c0004081967b00009c8066023af0002c09df28012a083dfb700006c802a0a72500026080148d005a1c80340829c9b000114802c17f56c004c,
  0x14095c005825560c028e080002f0c2898807e08000ad0a3f5c80020800a3d0251a8801e080f4090018bc8006d88410000608014cb0047fc800a08078250018308032081091b000e6c8024080011b08001250c088d0076091be2900001880660ccbdc0156080106937128081280808b13001670808ecc845403e008003c7009e3c80960a038800640800f6b0049e0800c23dc4800620bafbc004c08003fd019e8480200ebb04002a0800f47164eb8804208ba21d00002c80420804643022c3081e60cc86c001611e098002a08004256bb614804a0804735005db08018315440005208015bb001e24805a08000f115ac088024080336b00096080ae4f269c009030f0cc00f0416cf40278080017b00ee0c814403a27c00180801e13000bbc802a08001190196b8806408006fb796080800e13fb74000a080009730d2f080380803841053f20800408012971bb3888014080229f00c9708196080496d00b43c80e6,
  0x217938001208023dd01077c8036c9b17800a80859fd5000168802c080050b07df2080100801d39006cc080a21632540096021e7000de06056401821a0b3000360938d40088080006b235f8c8008080c54100040c803c0800f6b000ed4802a49dc98003006da7800160816a750000b480e60809095000fa0819c0808dc5002d1880080812c01001d3880b802419801ee09265c0150134ecc00820857b800240800293080037301cb6100260813a6b001ed480060ace380046423b04001e0803761001bc0803008001eb024f60803808001e70e3d708090315ef00052085de4d00006c803208000a301827882d4080062305d4e081940809e33004d38801c036240004808005cb02feb0802064cc70011e08160330016bc801e01dbc8001804fcf80026080311903778c8028080079f055fbc804e197df00068689e40003608000c110a68480400856bc00c8,
  0x80047f00708480220800125025ef0806e08406310000f480100810ec5000774805004735c0018080bcab0008cc80662069680006cdd9bc002a08199bb000248803c08001b1011ec0801208002f90f98bc80c608111df0003508072039524009608001a532f800800a03e0040002087b78008208ae040072329a00001808013af001e30803808024cb003fe080520240cc00b453e74c00f20808fb90042108390b483500094080d783004ed8808004f498007008012290076f88084da1b40005662a41c001608000d3014f58800c0802afb04d970800608000e307dc1c801404e7b4003a080f79f000108803c0801e890ba1508294095a549000018805616022c00ea0800c73021758803c7da770004208015d7000d94801e080359b0062b0800a0804ce700510c80740527ec0054082804005a72e5a803122a8f8c0292da889000060803ee70536948006,
  0x85342300002c800641c050002217258400960812983002dc08044ba11980030989b1800520800e713fbf4c80180216fc002408009e32a141c8068080215f0048a48006080152b33a5e0807808000890228d08202054504051209be88700000880de089ca9100001c801008019990030fc801e0801723000e108008080004708002ef08572100364d2ea4000a0cf5a0001a032264006a0895b7b000018804e08468fb0004d481700802ecd004dbc805a08004c178f6b8809a1f8b3400181585d4001e03ecb8000c061530003008001b100d77080140800d870034188022082a4c100045c80aa0801421002690803408005c90c1e18819a0a761400105791bc00840801a03000d8c801a17f338000a5f59a4055a088af6d0000b08034a0aa78001e099ad400260818653000a608046080800300033c801e01e3a8000e089026500001c80e44d04a4000a080001d08000e508aa210116,
  0x8557510000b080360b3e24022c0b6a9c001a381bd8001208c14c00460820e2b000138806e0a8b0c0052176658000609108c007208001cd8ddb18816208000a708000e902cdfd037a17ad6001d80800059080023b04ffb100140801d4b144bc88018080458f0005f880100807fb500a5788126097e0cd00000c80fe081aa5b000530800c07f058000c0cb600000a08028d901cddc8008080faed001964800a080860f004c68803c080e7e90068108014080290503a68880be08003b9ac4964800c0800265008904801eb1649800245a1dd000c80801273007e80805e080089fd3a064809e080003d0e34688028080e143007c38803c08001df08003c702184102460800d8b03e91c81dc0800cb3001a5c82021f4da802be7177a400081006ac001608000bf08001c125cbc100060800b8912096c8068080e5750004f480a80883dc001208008830034d0803c0d71b80018200000b2905a8804008058030002b8805a08008ad0b7a8c802c,
  0x85b3c002a0808c810038e88114080001310b5d0812e08050ef0018d4807008001e708008db0088d5007e08001a302a73880501b51e800960800595062f0c804e0ee6900022080050901b84c8084a35b9402a88330b402ce08a5245000048815201cffc000408011d7002ed4802408015d70079a4801e08011a70070f8800e29993c000408057b500240c8002626f6000303ba280001ea292cc001e08003f100941880540cfa6000ac4575780030098eb670000188008063da8016c0d6d4000969a8f9c008a08000651ab680c05601ec4c003c07b6d400280800fb50cf63c80e008003350c3c5c801014c64c042e08029d7014770818a0811d401160800049080041b04d8f100160800529080064700330d00060385980056161434007c0814e87001074802c22997c002e080013903ba00802a0822865000b0480200202dc003004cb1c000c0803c8502d5d48042,
  0x5e9544001c05c964001452a17c00820cfc1800ce08066070092b4811e08043bd02b68082ac04efd800200807d5900138880461cfee4008c08003350418fc803619f7d800b208002e3027d8c813208002510109b0816e3e2674001408004c101e9dc80361ccd600088041610004a08003fd005da4803408002f50994bc8026122788004c082eebf000090804a10803400ac080759100029480140966f630000148016103c500062080015d01d074803a01fc680020080547101f4788202080026908d4d4808c080018d035aa481e00291c4014a0805b97004bf8826a080232700387482220800bc3003a9080040801b9d000a38802434a9a0003c08001670415688038080004f033488808813af88001203f63c003e0805bf1001f18801c039930000c0800445015798803e02eef4001626f13000562e39fc0052892440002648f8b40034,
  0x8000ad08001190674ed004c0396fc00a40d5b2c001c08d1d400120800b572be8a0814a08003fd00efc480440773b400460fb418003c08005ad73b9c0806647a5f4002c080674500057480ba080d2fd0047688034081ba070000c0805008006f100c9208178080a74d00c630806603ca14000e084cb050001d8804608005e7294c9c80720819a1b0001c8801a080335b00055480300499ac003a58ad900012028c74002c6ed47c004208028d9014cf080220802a4f059bbc809608001f3069f6080020bd5140046080413b005850804e7a6db40134080004703604c804e080018d08cb7080fc0761d8012a08001d31b363c823613b0b800dc080013d0165c08134c13e08042c186c80000448a338004e0801a690079148006038730000c08009c70147a8802c08045af01c06080180a615cb0000108004080074f4e193880120805a01001fa4801e1c19e8005c0d2e30002a,
  0x2f56401960812413002670805c660d58000a08019ed1ebe2c80500804d1b00077c8010c9894c002408011690056dc81940716b4000a5c1ba000ae6485040006064068005618d9fc00060800955039d0080162532b40008a664a400360a632db000008801208003a901e05c8052080007f0d07108018085efb100006080f0081574f001080816a08005b3004664839601f580000a0603e400180805d55000d8c802408040250003b4802a08001bb1d772080da0801a930014d48174080181300bf5480961457f8015c03472000040e4ca8000208066c5005b9c803c029bdc0046065eb0004a3aa6e4010608002bd006bd0800ea69e7c003a080bdbb006de08024039e58008608c662b00001c800a080b7130006a8801e0ab174001e08000b51b900080120800a81031f74804e0800fd1009540802408004fd1e23e8807e0c5ea4012608004450dbdb0828a,
  0xcbca28000402b410004a0800d130020148034080c51d005334809808c9c1900001c800a0803aa5001d7080420801327017f4c805007bd64002e08020b900d95080183eaa20001adaf57c01ae0840cff0001b080680595000004080062302db8880380803cbf032bd880ba1525c401f20800bdd37061084ba78f054003c158ebc00500848b51000164800a9b4ff0006c0f9c18010e2819dc0012073ba80014d5fb500042061244005408036cd00a7fc806402a984000e03af400030049de000280800b9b0c5df0801e06723c008c0224fc0078080316100f35c80280801a3f00792c806208010b1000ef8802a0800be90038cc803a0801a03000e70800608031db00180c803608248f50000d880a20841c7700021c80121b519000180aa6a00098080013903b930829a066b8400a81c2d1c0196719e8001bc0802405001ae88056,
  0x80092b00b254801008e9351000054801e08052b100225080a2077ed400020291380028025d58006c08001cd0139208030a88e80001a559334000a08609f70000d880060950c400300818d570003cc8024081539100126c80a808077f3017574802a08a899d000060805476b6d8002c024ce000b2080031301575c800e5ef5a000dc13fab800ba080063d0038f4806210ad500042080399b002344802802b9d4004e0803941001800803099c5a000440801d9f0009088010080115f020b688036080033d6292bc80380802b3d007c6c80780dc93c001808016d30014ec8084081ceb5000e248046b826a800800800a3d0017d8808216269c009206404002560800515034014807408c9fc008408020c313836480d010b9b4014608fbda900005880180810b79004d38827a092bc4100002481f408006bb2ec9fc80060800ef9006e6080400239a00030080024175a0808014,
  0x80028d08002dd018d01001e3dca6c001c0800e3b00c1a480060800c7303ee80800208092bf0007e4801c0803c1700ab248024080134900cdbc800608006b900c030804e27215400840800e9b127cbc804a02ca2802a60f638c002aa2fdb805fa08005cb021f8c803c080130d0033ac8024083554003a0802029007e30802014fb900040085908f0001b08030b145300026080015b04243c805808008a50049ec8072080003508001071982110012248574003608003c7132a208054080774b005dd8801804aa78002408004bd028a4080500800241008260807008010a30468c0813a36602c00229f39d80036091439b00002480321472480028c6c0a8000c08001a3161cd080061ec3b4000c0813e8b0000cc80b6149140001008012c101b8a0803e08002dd1bb5cc808208021dd001620807808003b3cf33308020080a17500229080f06b225002f40802573000988822e17352402b2259b98019e,
  0x43710000548a16980008080127303b758802e0800c25017c1c809c0d0dc400f6080028108374880d224eeec00660800a1f02e1e88132080440902be0c8038082ede90000ec8012083bf590005e08024080127d002728801815fb1800120816b410002bc821a082277d00009081820801c4517887c80120f6e08001c204f90005008000e5020210802269dc5c0030051774003e0813d570001f0808a080739f004a2c80fa0800239006468821e080033d214e74807ed6c9f0016c080040707e8588170085c999000038806c02bca0000a020274002a07603800960811b6f00354c801e3b085000140418880006248a64000a0802531001818802008866cf0000288136080026501737c811608001b7d861f081680802923002ea082fa0807b4f00853480de28cb500010080063d322e30801e082185700035480f6032538007e0823209000ec4808031ad1400c4a402440032,
  0xdcdf68000a0e3a3c00ae01f5a8018e21c80c00220802f29015a98807808008bd00e02880363b1f0c003894a1d4002e080006d080061f024db1000e08002cf013a5c8028081bd3f00009c806c5a221400ec06f64c017ec9547800c2090d01b00001c800608012df1ad448808a3f971c0048dcabcc041422bb6c003c23411c004208008cb6fe780801c080004908001b70398b900020801a210bc41c8054085094d0001fc800a187e4800123844bc003c0c7a0400383486bc0016080092f0020d0801808000652e1fa0803cddc8c8019a080162500187c821059f3ec008e411738004e0803631000624801e081762700036080060800e6b066f5481040800a570027bc80403672b401dc0f448c02ca082537900008080ba5c2c6c0034115d6400268626b8000c080838f00a640800c08004cf00af888028080539f000378802408abcdd0000308048,
  0x81313b000aa080160838a4d000234807804bedc011608101f90020088154080008b01eff080b602183c0028196cbc00140800dc700218c8070474eac010a3ddd5800e408b3ef9000070800a0342e40006080d565001350804e071ae400f2080014b012d708240080025701ef5080e40de6c800240801529125120801c0801d7100f0d880500800869004438804c91b2d000360800c8909960c808a0b51d000300203100024080002b59758880126a69d400240809fc7003a2c82c0080586d027b5c82740800b110024cc80140524a4006c08007610037e48042104ed0000a080478900117c804e08004072721008084022b48005a031f440068080055d040a6c804623c2f80006024dbc002c6bc134008208002e34bb580801e080316d00051c812c08029110a6dac808c082e87700005c80901056d4005a87fd0000dc0800335019a88802a080c1db0035f48086,
  0x84d8df000138805408000a7017af081820815d49000c2c801c08082c7000714805c119b04006c080850d0026e480be08031c7000558800c0817795000db08050096c7000460800e7d007be4807e08013070074b88062443aec0040080ce65000a4482ae080010f00e37880fa388d7c00b469dbb4000208171430003988028080032b3facc8809808b355d00003882b80a8b3a900000880ae081e58300025c8166071bb000fe08002512584648022080b417008c10804271571c003808000ad08003050641cd000c06798400307fe1e4008e0da5f8000607bfe400980804f0902040480221bac980212a0f0cc0280cb84f4004e080c8950003a883980855b79000188801008001b1982608800c08007b5009060803e0e0174000a0800d792410b080500824d070003b0801202c1dc00940800905a9bbac8114080007f0361bc800e08043eb000a60807c08000252961a880080801981000b688030080bc45000748800c,
  0xd01a0004404fe98003408004e12bcc50803e080050301f174812a08001d317a36080da087b91300008c80a002e4640044089e11d00007c80100826939000084847a0800eef03ac5080aa123f04000402979c002c08027c1000a7c8028c4c7c4001408010fd1e7de480100829ef1000114817c19f4cc00b208003e503a7e880ce08038e1002734800c08006c502c59c801805ffec00b40fc52c004208032d1003c28805e080024108002d704404d000e0800095080010d070f01000a7b1e54005008007ed179e6480461677c0007808095b1000ed08084080023905548881380800e6b1caf28827e080083300687480d2255878024c080035f17f4e08022081911700048c800c02e1ac00060886aeb00007880e6d83fc40018088aae100002c80c46b7eac008c0801ab9001e8c81b008002e701663c80d2080035529cd38804626b32c0066113f400012084e3230001bc806026526c000c0800427005a3c8036,
  0x2afac0006389ce0009a08001c908006fb00b01d005a2eb8e80060b2aad800a402ba9000ba043004006408008339124ec815e080032b015e1880ae08029a109f044805e08028bd00d560800c296b68004208499450001a480e00801025005ca480820800053080064d02c341009608009e3bf28e4803607051800560800133052064801e08000a3198440807e265e1c005e08107fb0009a88012080050967ba448008037514000419b87c001a08016190012e88082080055d4bcd14802aaca04000480801127001a70804206327c003c0800043b57dcc800c9071dc001e01caa00014080f0a3000178820a0802d4d044684819836e55400280800107135714805a0840e9b000330803008001a36f8b50803019f650001a08016f9001ce4800a081fe3b0012788012080529301b03c801e061638001a080fda90000ec800a08008f50075c0800c0698e800540803071002100800605cdb4002a,
  0x800c9d0ee43c83ee08000df0cee20808c74f7280018621c98002e0800abd00a11c803e080059f72a880800c1159a8003a0804e3d0003fc803001d364000208000c1763c708052083e82100014480061733a0007e4ba1940068041e6400ea08047fb000f40801608020330399b4803c8cfe4400180800f290016a4801408246b50004fc807e0599a8022c0804bdd001ef08018051e400074371108003a0634a4008408009c7001c5c80c80829f99000a64823a0800c310020a8808e08080c9000264821c232944001248000037961208020080624b000620805202549400b408000c5430494808606a5980016082171b0000b480080800d21009544800608079b10073c0804008010790032408038031d500036081381d0001ac802205166000480546300428080121f08c6c0803c08001df08002bd057489007802a088000652eefc006a08069e5000d9880020800fd90a45048024,
  0x801253001ea8809e6e1e8c014a08016eb010bf8822e10b3f400ca08361db00052881340800883007c7081c8080b0ed00740080d2b1d33c009c0813bc0048081b905000184808e08006f12dd8d88008080335b006a28804881c3980022ae582c000c082be5f0006548030080010d0d9c148054080016f468d4480120d683000e423a37800060802f81001a6480240800f59365c04803608013690a8528806c9ede10022e056bbc001e080013d08006c50182b9005c0bf660006c052918006c08015832a761080d608007517c4e2c8066222f7803a80a138800080800b8929cd28800c127f00001c0804de10021a880920845c550000bc802408b04c0078081945700017c808e08330e3000090802a0801f85000dbc801416447c00100c597c00620804a5d03c3d0807e080fb47001474805808004bd03b64c806c08000a7056a5480440866a6900002c8010071f64008c08073c90167148198,
  0x80009708006cd019641006608012b90b1ac480120367900052061884006c08001fd08004e101145500a8081569100023480200f06a4002a08026c9097790800a0800727002bbc8014080103d022cac809608e317d000038801c080016185bc90809008001f7260df0808a080006b80760c810e04ea8000263d6a4406e80800259006684800c0933f7300003c800808033c1005f6c8028583674002a6d25b8008c0801a7b00de8080160806c9701b474806e0601e8006a2ee5ac0024080059301070480505cf624002208001190eff58800e041e840006028f10001e8dca9c002a080068500fdc0801208024a1044d348028be158c001a1b9188001c1d75a0001e02e10400200869b9900007480120811c9b0005c0800a082e8cd0003548008080100f00808480d608086a500027080141948e800120f8314000608034e100b8b8800a3ccffc008c50dd1c002a06d9e80070,
  0x8009ef0941a0815e08047bf00188c80582182d400120801f7514dbd0803208443b70000bc80240801cf910d5e480600823be70011bc82d4080cf0b00063c80ec358acc02bc08314630003fc805c08027b300646c804c0c6edc00240800239cf887480240456b4000e068270003611bc4c002216cd400056080041b08004b100580500966f9a18009c08f6ab100001080107fb1b0002a01df7c000c3d37ac002c0808ddf0016fc806a0802467046968801207f0a400de0803a6306541880c242c9d400040804e370150b4801e0802a8905757080241f9c3800020804205057224800c0809e2d002eb480ac0c474c003808008050e52f4801e080446f01344885320800d5500639c81342580ec00280c7dc4001808025970014ac80c67a98b000d2cd017c004a080316100fec8804208f4609000014800c080175d13a794805808043e702a954808050b64c004c0807861000a5c801a,
  0x834c240006080031d014d488008080276d0016188060161fc801aa914e0c02980a6294500000c80300a4c4c001208059f30005a08026080ada100097c804608015650cccd8805402d420000c08001a500ac98801e0336840012030ac80026033b4400a208a7fc3000088803c080713301d260828267b154024008088eb00aa1480220800f7f076cf880080800cf166c238802e03de240078080c3250002dc801e07bb40006010908000080800de5065350805808000ad080017502f1c1001447c6d8002a18e26c00d208189850003a0800c1cbc58001001abf8008a0422dc00ce126158017ab3dfac00e41ffe8c00283d23cc001e0800049080004f0368d100840801bbf0073f88006095a1a7000024803c080144500b724807a1224b0009a08000a314691c809c1cb114000e03efc8000a0800125080017f01dd8500720576f000560800283007e8c80b2,
  0x80042d190d288050028948040c080027703dbf080362461440020418bc400040800b29122b44806803dfc4000408002cf04628480840802eb10198e480cc02301c003601fa8800740801d7b0b3a70800a08c27d900002480362414d000020801fd303e1f480b409b3440010080467f01836c80720800c2f0063c080380f70d0037e020b6400720804859000850807e084f74007c020cdc003608172f1000390803c1221a8007e08013df23112c80a402c84c021c5733bc01c0080039709d2248002286b98000c660b00000a06087c00360804681000d8080064ca3ac00180803f8b00194480068da8a800600800bcf018c1880081a79b8004c08030a900cf908026040e14001008027190fe424807ab7c7d000045e93f80038086410b00002881f8080319900ca888256080097704844480f008240ad00024c80ecbe570c0010,
  0x8247d30009b080183c11e00012072e2400e247df18003e0815d570014148016080337f016ef0800613e2c4002c08000e5b15794806a0311b800200803c430006b88012713a740028083f93d00036c80200a2fe950000148070102ec4003c0802ccb0540e4809e606a3000e40803ebd0046a8809c027f500418080065b0a1ee080ce16567c02c20801ab1007d40803808006bb0028f0800c0802a4f04cd98807608008bf07b00c801403eb0c003058cffc00340803d1f001554809602eef00066228d44002a02a930004208010f100300c80540af374000e4ef0f80046080a3e70003cc803e08010a502d14080040800eef0020888008522a58002a080311901aa7480a60801cf90035e880cc08004b100c570813a0a8f8c005208007130898c880cc1bc0c00212080406d01da0480240956b4001c622d4c000208052090032c88022082f6d700036c8036,
  0x2e017800640801a69009a20803008299ad000e4080840802333005658801e08011ef05009480440800577016ba481a424704c016e85be3003e20e94fc01a008211400b817595c00240823bf100015c804a080074540c700800c33fae80010080618700dbd8801408009711154e0804610da24006e27daf8004608000df01e21c80320801f97013e9880400a38d8004e019e6c0006080e933000420802408a02290000a88006074f7c003c08015c506c2648012080a4ad006a50801a0fee6400544c6fb4001001e3540026045f080016026b14026a1a3a78044c03f77000960bb2efd0000048006080038b52b358804208021490f5614806008c03c009422578c002a0822765000168803e0879d1d00019c815008378a100037480460431d0002a1abf4400720800185033d08801a080259d004c548012081227b0019608010d152000038,
  0x4accf800be1c437c003c081195f00072c806e20c01802ca080078b070b6480de080029508004cf0070a900b26ca22400ae050d180062035b4c00a80800e2f004ba482da08002ef006ff0800c0804ded000528803208022bd04c5a4802a04c9c0000a01b99c003e0800685006290802402e29800220808df70043d480320b6d40000604aa4c00641837ec003608007db00a38080cc0b968800a4080040f04252083ca0802d1f0005ac804403f5fc02b0080160f1ba7ac82540815e030011d48046158730002608003a902cc5c802e08006c50022c8802a0507e40002045e50003408015c1016f3880381bec980012080189b00613480360848167000038800c08b93000e21000007080007f78b875003009c24fd00000c802001cfac005e080800f0009f0805406bd18000c050af0002a080062b278b8c80389242ec00ca1fd628006634a1cc0002,
  0xc78ba0000e0800a8b20f1748024080df09000f4c801608001a59da0d080120801583006b7c809c08006f1146604818e080026504e7b8812012dec803c00800167080022d079bf900a808000d3014c48825e1ecbb400c6080013d088d80801208257a500085c802a063fc8000a08011051b3dec8008128eb40022080065307656080363e873400060812a87000138800608002f51e056480b4080007108002092ecd7d005408229c0012ab9fd80062080329f005384800a080008308000b36fcb1100d40802c77014f1880d00800d1312e7d8826c08059db003a70800a0aaeec004837c05c03800ebd6c00a60800115080026b01ce010054080273700424881d0080011b080016101dc79003408010a3000f30803c080008903df08804a05defc002e08012cd002718800e080e68f000c7c80400800985014d9c808c3bb91c0006c362d8005a14d47c000a0893691000120802c084c17d000188800c080023b011e10801008004695921d08102029f94010a,
  0x380d8007216f21400d208004cf009e008024080096b00af5880400800557007428802a08002776c49a48054080006d08001af2c8a0500600800161049d7c80080800e59008d94801608014e31faf4081221e894400ee080008b05e86082a20802395005c2c828809c16c003a085fc3b000048805cca076000de04d504000a14c9d00044a91f780022247794000e082657b000178802a0804db3002ef4802201ddf00150080e22d003cf0804802ffa0004e080004904c89c802ab7ee5001280802a25065020804235eb4c001805998c00160800a630e5b00801403a7c8004e05fd8c04c6083141d00087080cc0804729002928801e08001cd317de48042080009d038748803e08004b101ed24807ebb84a0004808003f5003bb080222e419c000e0811a91000350811808004430bebc080200800fd1421a8080520806b950195cc80021b425800100831ec7000078801202eb9c005a,
  0x835c530001088008080023900825880ac0deba000140802e03000a58804608165bf000174800e08002d7022fd080461206e405ae080026b084628817a08006d90c0544808e8544a8001a042d94003c068cbc01260802bfd00236080b2081b4af0001a4809e0801c990457c0801008006172701e0801a0800cc74e79c4800a06c7c8002a080006b080058105a4bd000c080065500384c800e0a7c50002a1fd1640016088cfbf000030800c80f0280038080283f00075880720542fc0046080016f017f2880060800d4f114b948062080820900063880220800935006a148078080402b0457ec808a080025f01d4c0802a08001750162cc80660801843001260814408117a90015d88140080017500e968814e3b5c5c006208028df001ec8823807984800ce081259f000acc811208e0c41000018803c4e55b0001a32285c003a0acb7800e41b62a000b47bc8e80008080a60d00687880a246029400ae,
  0x3226d40008a07984001e03850000060ac36c003a0801f4b05cb80804e0804d3300e40c80bc09e4f4004608002cf00eb20802a2b28ac008a08001390176e884da0800cf7102174802c0812889000254804669b4600038080011b00f7d08016080280300ce34803208249d10009e0801e12571c007e0e807801900802d9d086298816208007ed0029c4804208000a3115ec0802c0576b800a2b8ee54005a08df6c700001080780801ca507a000802e05fdfc000e080903b0099c8805a089393d00005c8024082c26f00008c802801a16c00020cdb8800521dfa0c00b408001cf042aec833c08000b307a994816448e23c000617d620001208051b900465480c4352af400142694dc000c080007f080037102a0bd00460814c65000bb8800204828c003c13f4e40012029e7800040804a390032408032cc02bc00c42a759c010e08016f90433c88018,
  0x835ebd000118805e18a5b400089a64b4004c0804e6700062484380862fbf00015c801422792c000608009fd0066e0801c0807d1b012738801408003350815c080601b1580003608029bf000694801008000c16da964800c4d1ffc000c081bee70013a4802651be18005a31b58c004008001bb022be4803208002a50a32208006080023b0d7b04800a0800935021fc080d20800b8d01e3848018b7d53c004e01bab0009e08000431afe3c826208194bd00267080860800e1701063c81080842d402b808037f1000614817aaab1900016080296f00e2bc802c08006a13e0e34801e08006c501be30801e0821fb3000584802e0805f5d026208801403a4b0000a080074b08916c800608009ef0c4590803008015f70029d080ae0802fc30012e4800c615f54001e01b2a00054312bb8002a080013926567480f011ed4c01fe05ff28015e56ae3c004002a9fc001a0800133cfe3388046,
  0x4c4e80314080b2fd0002e0807807b670003a0805c0b010e3c8026081fe3d000830801008008cb030a508030148d7000de024564000603a45800a408118e5000fe0804c0803fdd000e88802c080b0e9001030802e080019101fd4c804808004fdb52c6c80621ac5c00094088f38007403e470026a18b0d4002e0800d4f3630008020033f40006404e13800449143f0002279176c00e408086cf00a6a4804e033168003e03ba7400043bd1ec02de0273b800a601c02c01f8080325d01c34480e61361800004080062f279d08804406b3f000a8080205f0846e08024080080f070ca880600800e59005b18800a2302bc0050048544005e0800f530018a880060620ac009e08084650011608040080333500696080c808007e1401090800a4452cc00420803ee10033a8800c08025810646e0803e13e13401d8080089b0047948326,
  0xca530009008001331629f0804a08006d30064ac868208008510410b8822408015cd006670802a58a2040058052f2c002a08366a30001c88018087344500004880180800b8933df68801208018df00a1f48020592034000a08018070099608008081de5500023080ae0d0b0400060804735004358802217d8f4000615b5f800300816d270000d880ec080092f4d69e0807249e1cc00100a5524b00000c80060801de1000c30809608096fb0007bc80200530a40012ae59c0005807e7b001d601d41c01ba1ea05001160805a7700a6b4811408000c5bb391c804c087f6a900003c803c08e3140014083a5af0000dc803c0800871004844801608004d50270c0802a107184015c063a4400f62bc0f8004a085353f000344801208008536e0410802a3b920c002e080df4b0052e0805a0775140032080dd530019b88246a81574022e86b3a0000608004e1b99b548046,
  0x8006fb143f808042536eac00300555d4002e026c40000e080caed000274802229d9600012080078b0023dc808a11a4f8000c080068300da708014dbf5d8000c0800167016c908034031458001208048a103309c80440db31c008208002d7034a5880360b8e5400241a601c000e4f4d980114080768500064080220802b6d00e79c80560800a9f172a5080120806f1f000824801e0808f3f008dd0808801e2a0003c0803341017bc880e41ec660002408445310000d88246080ea5f0003fc827e081e205001af0830c080582d0086488178080016178f67880620816057001f64803c080878f0001b4801c0802051044bec803608017d5015468801a0806ca900204480180803d7300712480780e66fc005e057bb800540801fe100093080144911b8004e0800053080083f03091d000410461c00080801bd90019e4800c08003f1004e8c805a12b7c800400ca728002402784000d8,
  0x226d8017a0800c0b00d26480340801d9f13995c801208006470bfdd880680800d2d001918801c08005813ab0c08012080017b598c7480e40800335004554807208037ab000ed0801a02c30c005a178738001e0800923198db480040800827042684804e2f8de80008095c080064080072700ebb0805c70ab48001c0800d8d0012608050081cdc30002c0808e9de1bc009808010a503851c80ac01d58c04560800bc30132f08240022650000e01d1740060998f5400160a5768001431cb400078300290000c080628300dd3880183f8548000613bc4c001008001b10800655008ebd003e087f40f0000208028080071f0102f08014310e5801140803145045d40804c188ef8004a08349930002a480ea080025f08002a10078410006053464002804215c0072080103f029280801e1bfeac001a0804d9b01e130828c08007eb14e5d88002938da40690080422300151c802a,
  0x800905017e30800c0800641070ce8804c080040724f66080fc08002a54ae098800e197464000a56c748000e081e4a300011c801ebfd0a0006a080abd3003c248012067ed800ce0800eef024794813608003773887a0800208028030143fc86e208038b701009880021002ec0018da786c005206edc000200800af304be80801e08006fb2530cc801e0832e87000298809601f0e4001c082a7490001a48050080433700184c801208008270d30a08088084ba61000330804e7450bc00381ae1b4001608000df08000f10a7419002c1292c000040833e5100019880064a1ef40026775ee0006621890c000408020ef08c16c803602e9e0002a08004c1446ebc808c087fcff00003480365315980106bb227c0200977ddc0048734534000408001e701eb4c8032c9df40002208539450001d480240d080c00500800bb901b5a4802a438dc003340808ce30102488188,
  0x800d8d31a6188124080326f00090081b80800c5b828c70801c05fec8002003f608009a4b2334005c0296440034080aa59000354807403f604003c06145c005e09c3a8003015c4f801407440c8021cb14090005a08021b30051048054080727700025c81ea0801d8900216080320802345006c4c803608019990acc30803c24cab8000a57690c004208000c13d9380806c08383930000488024080078d0127e08018cd15b0003c050fe8007e080f8cb0015e48018072c24003e5f4e500028082694d000e4081222fc44c043c17964c009c081d5c003c2f8824008a080018d21edc0801a0801f0f001e4c800a08006f7003468808c08015c5063fa08022256c74003808383890004dc800c08003974450848036452e8800360802db5075464804204f8c800460ab1140054b5e954001408001a50280ac80060805f630002908060,
  0xaf3d440292080bbb10003a882a01d70d801e078fd3800267197040030080014b04ef3480300854fc0018069cdc007e6a2aa0003608017270546ec800a08001a532bf20803c332298008019ade8005407c04000cc083177d0002d8801008046b10285a8802c083aabf000130800a080959b007fa48036ca97d0004ec76d3400a208004fdd88c1080d808005c9153d2082ea08155d700023c83c00bf92c0006250e40001c0979e1f000018803e080017ba78fb4801e7002b0000c0817311000178806008051d300398880040800ad9038010806c10ba0800128dbba40096100002f099d9880020800d8700fba481420800be90042c0800c0338e800360478440056034f70002e09522c004e08d5a190000188002d612e4000c05caa401962cf310018c08005bf010ff8804e08002830066548030080317f000924804a685b980030,
  0x8002a10091c88008341378000a3aa40c0006725e08000801e5d8000c50f5c00040083e5810000c081a00800c9d0040008010080008908003c70835e100303a5780003e0802335004ed480520779a0008008001eb0393a080160801bc5000b9480320805a5b003830804e0802cb70a7bfc80405ec2cc004e0801aff005358800c080004f46590080541185d800660ba0cc00b611aa60014204e5dc000e08018c10021808042c81d04067208085e10079e8804c08000978cc580804e67278c0002080285d000e6081200800f7f001520800408010251cd2f8800608012970deccc803c1ad87c00320808f710014908048080060d0a9a60800a08073bd0008ac80300800239245ab480380701e40024080345700a5dc80280d6614002a02a0f000080808a0b001f4080be08005270564b4803c08001d30e1384800e02653000180801115002500802208012bf00107480b40800125998c7c814c,
  0x9bf64001409e489b0000148022080368b0005108036080065300590480548cfa84000601dfd00042080006708d384806208098090003688282821f3c002e08020fb01ef7880360859905000234801202a408000c080143b036a20802c8495d8000c080303b02e130803a20085c003806ad140004d1cc1c008427a704003208bdf804360800821a49064812608006f701fda0807a08003e519946c80400800a67106cbc8018095833b00000c80209f8a0400225eb858002a1e5d84000c0801aab00f0848110080758b00e4f4801208069a3018f08800a2f577c00448f7dfc00160805723003180801208997c00961754d0003e08039bb00340c804e08121210001b8803608299cf0000a480a808026b300473c80e404ff2400d611b848004408003b3186620803a30cf3c0134080f7910007f482f419438c02b60801bef096d50800608003cbb7b6c48006,
  0x800cf70188988016080629f0040a4801837241400020800de50016a8804e87a90c0016080163d047c70800c96e658004e0800209057e7c806c03963c003621c3780056080e37500010c80180291f400240802f27017c5480460800b1b009408811008031d5007328803a080009705280c82760a8f18002a3c9b6402a0080074b0066b480140800f4d109e6480060f90200078080253100b0f0801608001a508001c1064975000e0819237000268808a081dc51000cf48030083a88900024480a018414c0048080002b08001bb1acf7d00303ad52c0002080a76f001c408094100000b441948805008003973cfc588198080008308000a7074309007c080019901d6d08050cca9d000422a27d400d20800251012ab8802e0814d41001e54805402082c004a3fc4900082083cdc00aa104f3804e00800949091028800a5599d4000c13170c008008007cd01700c80300803481003acc80be0800223137a30802a,
  0xf472c005e080103f333eb880449c722001148ecb88000c08017f303dd60803c082f2802140336000042080bea900033c803605781002460800aab007e0c846e772c3800540803235064b0080500bf3e0003a0800d3d04284c80320802c0f0276c8805a047824005408019db04990c801e0800265007ab0801e078afc0022080ca07007b90802a0748ec00f03d1ea4000e08001e70188e0807608726d30000848024080ab890034d4801a0c2b18002476ecb0001608084e301598480120800eb90e15a080800800c5f018fa080840805a0100453880de08018130cdd8c8150069c4c005e0802333000c008038080a379000590807008025cd0937b0817608066cd01af2484a408093010023fc802e45f360004208637570000fc803c0a8a40500000c804e023f58000c0802c41000d5080d8080043f5d3cc080ea05621400241705d400320a3840006608022b7000bd4801e,
  0x8045310032dc80aa59231000043232f800b492a48000f8083899f000070831253879c01bc08c234b00002c82c408010a518d3dc810212c838008410fea0001e08004cf03fcdc800c08068c501a18c802856e1640002134f6800063e0864003a0566280054080c7ff0005d0803c0bcda8002608046c902dab480220803c4300be38800608000fb01101c80027a8858005a0800edb02b07c803408167b30000fc8054082df130000548042277350001e080309104edd4805401eef400360800409006a20803c0825feb0001f8803c067350023a080413304517481fe2be18004020980d3100000c80560806f2f00ca70800608029f3003e6c8022080044f024a8080240800a7b29ba58801808020ff0475388006020364009e0803c5b001fc0807825f6d000348ea508008c3fd270003608351110002d4802408000df01a3ec801208013ed2076e880160805539000c6c8014,
  0x802acd0153e080120801697017af4801008072e301b7d4802a080217d004f3880860825bcb000814804633be500006080d7cb00012c802c0800fb50a196c8030080064906946c802e0807a1b00453080180dd3a0009c085152d0001f88002118bf400340800329010e24806e6f1de00058080062b08ff7081c20f1d4c00666eb0200024080392501c578801e080084101f53c802a80518804ce0800b1b0c2b8c822e181c50006008002bd174ed080320800ad90cc80c8042083eeb5000118802a08083e700aabc8006387a2800060d003c002e08009fd001fe0805008008ef039440802a089671f00005c800c1a74dc00180814545001c0480420800f53001a2080b815ed30001e080061f00d37480200800185032a8c80960804633006fb8801208024dd002b9c802408002ef00cc7c8108081981900257c801e08000b308001c1020bf10036080f595002c3c8016080963b0002e88026181ffc00520801a2f001128803016ad180012,
  0x8001b1808b9c801a11392000041012f8008a0802173004254802a0800e17091cb0800808016d9276e60814401dde80082080eccf001e6c8078080700f01749c82cc080004906953c801c0800e0906a38c83da0c02200046083ddf30001ec804e080269f0010388002059d4c001c0800a630058448006080571f002970805479b8e8003008000957ba5488030033dc8002c04d1d0001c080028745481880360800fd9004d4c8036080f2b300192080c216aca400ca080d15d0001c8801808001c927b808801e1af58c0042042bb800363ceeec000208008f91cae5880580800b570024a8801e08003cb005fc4800c099444000241fae000880801ca3028590801a08904db0000c48018080015b0236bc80e808021f5001b6c80020274a8002a080079f02b484800408179e10008c48048619644001e080150b006f9081b2080100313fd8c812c9a136c056a11c060008a08001a52e6c6c80f6,
  0x2549c02761ab95800880578280072080663b0182dc803c0802fdd0019d480fe0407c000cc0acef804560800e2f0ef24c80dc042cb4003c0c72240024080077901812c800e0556a80094080d69d0021c08020083d705000100801208006fb01237c800408000a7087d148006d009080018548b68010e166c5c006c0d8b34006608000c101fc68800e0805a0d0090f4811803c6240014080228500103c807e08a9519000058802ec3567c00143831140012080715f0013c0802e14055c008608001f701017886880800443007698800864b1b8000608157c30022b480040a7ffa300000c8014080033d0075ac80520800133201b88801208005cb06c8dc80600872c40062023d50000c6c86c800b4080036d0721308004401a4800240809ea10094e08032102b8c019e0862905000040800408006f12ec7b880980804bf7015a488004081a32d0021008036,
  0x8001c9080068300eb65400a01b4680026080ab9d000c2c800a08e963f000048803e370fdc000408004c10176f4800e0803c8500cfb8800408edcd9000060806c0ff8e80078082e46b000078801e0822a870000b4800c248d84001e08d424900001880481e1668000e14d4cc00c01eb374003a18e208000208001df00b7348066080232708a328801e0bfd1400240802da9019034803604adb8005808002e70fa848803c080002f08000490666c10666080017f01305c82902061ac001c08063eb0011c480260800de71aab30802a0818c9d00016c80666706f000b40f2798005494e0a00004026418001a08189cb0003ec80340800b15005d848026084c97f000130803c08024c501e098802201b4d4003c97ab2c0020060fec00280800443032724800e08117d100017080240800edb24b48880040a47000020082f8310008c080b802b8300036b1aa64003e0813b1f0001b880ea,
  0x507fbc00220805afb02253080380959c0001c0804273001bd8801a080e48f000c5c800608006b900f028807c491eb00008321bc00078080232f019630805a08005f3002e3c803c098e1c002a080322905dcb0801e0814ecf002d3480180800b658d8ee4816e67a64801620800a6700803c80220800cc7006d8080080800bcb50f0f08066080f8f900043c8292082c8004d00801fb50378e0802e5bb45c004a1fcbd0000c080008b08001f309d5c9002e04716c000c08006b90540cc806c08000612e8204800c0bc9dc006208033350390d0801e0816d5900132480580802b1301dd0c800ece8328001c31b0f000185cebc0005414e518002a061b840012082ddd5000060804208004bd08008210045e50030128c1c002004d11400d808000c1212dd4804808000ef080037301ea25004e080002f08001fd0ad2a1003cca96a8000a100a0402128766d00504080705101923882562b91940080,
  0x80123116f420806c04d0f8004001a4480122c48694003608006470105288040405378000609d644007a0daae800300800a5702c28882c204ec6c040a5e4920000408003a1016ed8822e3898d4001e08007e12c6640800205c77c00100805a0100c6cc803e06536000660806997009584803c0f4274009408040a3001cd480020808957000cb080100dc1d0000c08004cd0216d8805a049c140018080811900d47c801a08001b74ac4a0801c1120680090a1e7880002092220700002c80420800049080052708cf0100180800eb7014bf081440b21a8025c08080ff008fd0811408060cd02a0788024080006b0800107037c21001a0800337016c9c80360800c77039980801004cc2000083327100066094465b00001485080916735000024809c18cdd400260801517173150800a0e01fc00124cd088006614e9740080cc9a8400160863400026,
  0xce558003a080043f264fb485280800f43023ff481c20800e6b019680803808003b313387080ae08a9d4500003480780c3cda500000480060800cc7005b8880480ac378000a0802d430276b4801e0901c8002c026380002401bf5800d208042dd0017848018080023b0e4274801208003e500a9c0803a08cf73900003c802608009fd03c38080720850f5300016c80a653e3b00068333b80001602d534002c0800943004264801891296400580802e7f002f9480981b4334004808012370086a4800408004bd00413480240801051009e948030080010d0561b4806008952c02720800a3901fb6880ae0807b170138c485d4080205f04bbf4802c0801b3100e4448006121f600082080908500030c801e02fb20003c3deac8002608010210d381c804010a454000c0cf7bc001e080328d00eb38800808003fb4b5d88804c08015430011a080141a0fd8004c0802e2d0197a08072d0e984000e,
  0x8012b500d2f080120f58a4006e13a95000482fc420002a09b164012a080095996d63881d0cbc0f8025208000fb015d6c80060804fb700708880960820dbf000524806c479684000a2b6950006270781c001604c9e0008ca45e8801e6080f367001a9c80240800295007a8c8088080229f00227480120800de723acc0802c080003b0800397119409001c08004bd01707080de0806bbd00eae4808a0805b190010e0802008022910008e0811e0801f490057fc80d802e134001a080026b080033d00640102f2697c5c017c3954bc019e2fd0b8000ad835f40060080146b02132480300b0db40014080067f005f9c802e08189dd0005d0800c01c09800620822a1b0000a4811408032ad00e5cc801c4232ac0056080975d0006f88042080221b02ce3c8030082234f00103480a6031fc80018080029300fa98800808002dd02c3f8805e0e622c00187cf97400720800c910392288020,
  0x81458d00149c801e08788b3000040808808049df02edd08104bb7b58009427480001143b93e800fe0800da30015d481b4040e6c000e080bff3003fc881ec080067f3da980801801aed0001637b84c004808001f70aa01c815c0801ef7004ac480081e64040028080353b0039cc807412072400760761b80002025bdc00584da804005c36cfec00040614c400d40833ebd000104800c0800d4f006c048028819e4c00200800c5b0a117c803a08000c106afb080980818c0004c1869d801f203cc9c0188080c3e900076c80460808edb008868801e0814b39003264800e08007d3057a708018080254b054160806a08085d50004d480b00815e510003ac807808051cb008f0c808408202c30002cc80fa7e9a80036c080160f271f98803808007550cada8801046f75800200804e37001dc8800a0800dab609084800c01bad40008081069300296c800a08002a5012d38806c,
  0x84f8230002b8803089a70801d630173c00660800313021860800408682390001c8800c0800bb9004380802c0b97b801140c9400008208001990dae4480a808006fd12e91c800608503ab000060802408dcde7000078800808002dd00fab880600a40afd00000880062ddfac001c08132f100314480204c23040016080013701eb8880481e3a6800320800e714c869480425d5020007608000f1038d0c80ec0806d3f006fec8198080563f00299c804603daa00242171d6c00be01ad6000fe080732b0003148120035924008208000a30920a0818e080161b08767c801c08019cf1d6454801e462b10003e080010d0be744801208000b50c407080d6063ffc00068f83f8001e03f564001a25b9c8002208060850003cc802c0800c111732c4801c080057712a2b48030ad895c006608009c7023e38811c4462700076085308f00011480660808891002fe881b2093f09900001c803c,
  0x800b471d3eb482b8545dc400c60800eb10544608064da67a800261cac3c002808060bf001824806208004e1bda11881120800089107f64800808044d70043e4805205be6000660800de7061d7c803c08006a3005a24803801dd4401262cb16000604fe160000a0805e13000c6c800e0811b81000df0804601b96c004e4993680006080fa9d000114806606171002760800923061044806e4f1668043601a79c00021c9e68000a0800fef0030848008080358f000a0480a601e5e800785c4eb800c204010c00be0807a2300c61881048b2650001e0803f5f0479ec8018081317100013c801c06219c003c080002b08000352a64bd00440c8880f00000480a20800d87009038804002ac7800900800083047d488050021ba8000a081e61f0003e480240b0f4c00085ab99c001e100001330350085bc048dc8002008002e7115988802a081070b0052dc80be,
  0x9bfe80001e051a440048b80e84004808005b300f5f4813211acc0000201fa2c01260800c0b0039b080101ddb70000c0860c7d00004880240800c2505c910804a080fb8f003244803404d3f401d00ad5dc011407958c00100220ec00120831bf700079880182619a800300801e2504e7c8808a22f4c4000c080187100af8c801e0770100032461b6c006c0801e6d033ca480dc0800107080019106d02d00c2080052900aec880a80800fe90e8e6882da5150f4009008022e100b6048014080015b02faec8040080c49900015c810a3aff8800824ef4a400ce2645f801120803ec30006e480920b76b000660806a93001a6c801c06e514005c38694400d008006f700aadc80b6081290700072880a8080c893003098803a0d38e4001e0800305027708802a08024bb00e9348066080016f07a088803ea336cc001c250c8c01887b922c0054,
  0xb2ecd802d208070ff000934830a6c3ae0000e1e1e2c00f4080038b00c93c800cd2a44c000e554f7800420800a63d1895480d6241248008a08d7059000084801a2168b0005a2dc2fc004cade08c00aa3c6cb0004c0800c31093be8800c025aa00030080028dbe66808050080008b0a50a080ac080092500a8d881523e52ec001c0543cc000653ad20006841f290028c0807e6701123880362d5124009e31fb1000f60805a2902cfcc80ae08010b1059b1882f4080011501e3a081180804d8d009b10802a7e6abc005c080041b4a51e48010024a44002c0801fa500325c800a080006d08000dfab0ee90026080bdb3001ff48012080a351000268807c08035990102308008080dd690006e0805208008a50073bc80060332d0011008004eb0800607003bb100ac0a897800200800745184028801e1169ec009a080017f3907688162025c5c000c08010f1023e8c8036,
  0x8000e50111ac80f4081753d0020ac8026080364d012bc08012080c311002c9c80485341f40006082abd500008080180805bf3000a10800c0801307052e8880104bead8003005f62800180806fe3000b58802a0800be91188e480ba080c1970030c08044080254300a41880a68f690400122e4a48007a6a6ffc029e08007c91459f8812c9f5640036011e08000b0029f60004c1446780026083d08500029c801608004fd01293080120a1f3a300000c800e48941000480901287000040801e08000a301be5c800a20b65000422ccf7c0008080006143441c80340800d8100bf7c800e066de8006c08001d3c556008024537ba8000a083a63f0001ec802c08011e70ef08c8048080ee4900151c805e08002cf27e400804a5237cc010208004491448a882e2080013701799c802e060768003c044c70002408008590e58a8801e0800281005ba4800c08008bd7de5fc803808057a900eecc8016,
  0x2ed4c011a4a2f20025a024224004014ca840002083319300075880460800c5f00dee4800cd69c440014083648d0004dc801c2101ec0026aaa748002e08004c1004c1480680800c2f0021bc809c1bb2040046080247901c03880420802dc5008bec8054081eaf70000848152080311906f878807e23249c02526d5118038a080094d44917c80280801b4f1c65e4802a08002a1019c808072080097700f5c4801208002e708002f902d2e90008790838001e080177b002b348046ca5c6000023e6b0c00160800043100650800608039bb00047480c006728400c608016e5123018801408003590d81308004090cc6d0000188030ac6de800200820795000098807e0fc88c00ee08017330045308054032058000c0800a39001bf0800e08008ad067ea48034080127100675c803e95b130027404f99803180800269020298817c08001a305b7e0802a1ab05400d60803a0300a4a080b6,
  0x47b790003608020630e53048004b2452c0044029c8400c014fc3c028c08012310034a4842e0303a0003a0ac1f400424c7628006608023450008348002080139d076c88802a0801ad5024d848010bea8d4006e086750b000028801c08585ad000030803c0802267059598805408022090006f080300d3ef0001419a61800340801337016500806e08158c300011c803a08001c901df10802a08004ff3471e480260801e170014f0805a08069e500157c80b208002090d786880b408004197f6ad0820c0803d1b00924880ac0833bdb000060806e0681f4006c02b27c001e0833bdd000130801ca40808009e1cf39c01aa22a04800d8080e0450009888022080a7ab00240c8054bedf1c0024186c9c002c21acf4006608003a108004ff0091a1019e02491c009a0807655007a70806008019810b7690804e080599f00042c804279b8d000841ba0f800122bf3740048,
  0x80857b00134c801cafdf9400140a12c400160be410001e0805117031e84800eab5618001206459400161f0ae8000e8e5efc002408096d3008b948040a85d0c00420343800054037c68001a080006b08000c709e655002808096a70004d4800e08016ed00b4b882260800685010524800c0ef6dc00022b8550004e0a41dc001608c4285000018836c08000c50501f0827675e12401740800e5900a4c4800e08001e70800223079e41005acf48dc00120803f41013838801c0801c8b01f7708026544de40004080ba610008c480620857c8009a080903100168c80f60779e8002c01bce0001208308030006dc80ee0230a0002009e320002a41decc0204080014b024644804003135c004a080048102cbd0804808005930272e08028081a7590000f0802a3dd99400380d3c04002a08627590000c8801c0808b21001bc0800c080080f009a38802c,
  0x4fc240028042ccc00020767f800b40432d000403bc7f0002407e8b800b40800f4d004020810408118c7000928808a0800469006a3c803c22893400eed25910003c1b89880066080120d00915c805608002c511bc4080540e95b800160a5750300000c803005403c000808009230ce6e4801208014450177988022080073705ff94806c08001a300d8cc81681717a401d0080010d00e28480a608001cd236400824e0806c670079f482bc08008290071348050080d28900062c801208f750500003880040800ce3005ca08080080012508005f300f4610094080025702de588036117a8c000c01b54c004e01d328003206139c003011489c004e0d475800040800cb500acb080022489cc00461227600024080008916bf48800c08012bf002e80800808003a90f8930803608057af00e23480ee02377800c80822b4d0007d887060e15dc013a08001b10c1b58807e,
  0xc1d5ec00021766f0003c9d82a80136080276d001eb481b8084868f000064825c31b0e40030082108500105c800808013f30238ac800a2d67200044ced518004208116170002a480100801915014eec80d235b290003c080028d4701a88036146d54008040bc5c002e083d7e7000390801808000f10911a0806c0800c610b1af881b81b44c800ea0800e8f138dfc80600f19b400822c4fc000180859bd500009080080801b5500da80800a08006179f1914804e0801709008070805c08010bb00668880420f421c00060698680054080132700232080040a7868005c3510e000a61cb36c01700859e0100005c81960277380132a4ed0400aa1856f0001c08014990019f88024080b3e30035d08026349ab40066d981480022080614b000504832cb602c4011208002230931f8806e8173ac00601a208400460813f610002d08002,
  0x801d5d0846ac801201b4a0000c088c34b000028803c08007cf0032f0800a08006f100adac8068080357707147c80460800d0f0013e08008080729500263080480832e91000380800606d5ec0018caba6c0024072d1c00662a04d000e208001510362648002080b609000208810609156c00c00827d2d000abc800610d01003600330f00032075b74002209224e5000018800603cc840014053324001e0da79800720801b3701b1048004043f2c005a10dc5800b007d7680016080025905427c8314acda5c00fa080023b0f50708066032424000e08074e100b28880760c57cc0020080028300e67480060804d1b0025d0805808001f7064ce0800647febc00a4dd21bc000402bb84004408024cb004e3480040957a9f00000c803210cbd0019e080263b00085482fa0801bd1000e60800c09b648001016489800060e13e40054,
  0x8fc1c00026d8bf8007e080006b12db44800c0a79d40078080d8ad0008cc802808173d700026480060800269065088800208147310009c48016080ef4d00121881380292f8003c080107907e15080600800a7500375082fc0801f670010e880cc0800d21002d80807208019511e8ec4833023c4dc007808025810efbe4802a080011b080017b039c39001c09b340000608238a900045c800e0813679002528800a3b619c00963dbb880072080f9cd0002f48044080def5004a248048082c1bb000bec80dc08044a5000a448084099ae7b00000c803203ec18004c08021fb0166208050a820000040080029300b58080d808ceb000ae25a52c004e08078ad000a38804e338934015e075580002208001b1011fdc807202b998034e0804919000cfc808a080273707b1088120a31088003e0805461010684804e06a6d0003017aad000840800293033b0880300802eb1053f08803c0c6eb00066,
  0x800101080051b0381d1000408033470015a8802c6577d000166179ac007867238400ae08040bd0586f8819e08f1e59000024803e1b86e0001e083f1a500017c804e08016db0a605880040801ba7000cc083f20e8264002e1fcf80001e080bd410013d480560448a8004c140a00005a08208d9000384803208018fd0032c8825c0800a93097ad080f808b6d11000040808803b43000240edee801260a3b6c003e04c72000340828b2f000a08804e0800869d115dc804a080f773000658803603249400702be06c000208006bb473d6880306ac8b8002a01f184004c18ab840038ab2bcc0306019e7002aa3b1fb40224106f54008473461400040800cbb011874800e0800b03001cb88016148c8c00080800b7b01c634807e0800be110e5b080d608009eb023afc8054203634006008003ad03b49c80540c26f4002608001a316abe8808e,
  0x437ec004e0b300000220604bc005c086970900002c800608001190101a8804008bcb7f000018802401b5d0002c080013308fa6880880800df304549881b61e8ae400fe08001010175608258058e50016008004fd003c30817c0800aa904bb0881361278540024080008b08000ef215ebd000c136f7400380801093045e1480a208039a702b9a8804e30af6400f0285b1400460800f5900e6d0805c080013708001c910781900d605c04c001e187110002608049b5000aac804602db280002240a1c00580947ad300000c800203824006fc0d6f7800dc0840bd1000090800c2a6a0800780800593006c788006081bc3b0003fc802618d9f00036314e840028080187703093c815201de70001c083bc8004208086750006e4800ecb69a80004036bd00042b46354002c044d1c002a021a4000ee7f38cc00560e03780084,
  0x802bcd000900806008068ed00b7c08014021728000a82367400180816769000234801450faec005a02a548002201f05c006609df08000c0803f8b031110808008000470e96b081f808001af2070e0805ad197d4009a0800d8d010d5880660800083080009d02c13d004e0800b5174ba7080200d3c70001e0802531018e5c802878738c000c080202d015654807819d67c0042220848001802b968000608023e303570c802c051d34006a0385b0004203b21400bc0cbe04017e094c3b300001880ba8be80402a849ada40034051ce4001e20d5700062080153d0021ac80045524ec01040800dc92482dc806407593c00085ee9ec004c01d1fc00a4080111509dce480fa05ff7001a405aa38003e08000654a481480240ffa6400160803991027af8810408051170012b080487b1ca0001e080021d05b8f48024,
  0x83a969000048808a080496d021b3481400f7c1c0012080139d001130800a08025d901c2b4801204a8c8003608009e30038648152080045d080062b0086d900700800139018348802608000e908001bb00f9c50004080151f000cb48024310524000e026870007e0856b630002bc80d2080010708001a30f1db1008a08018c102ca6480a2496088002a1d0014002e259f08057208002b33fd474801608011d7005928800e01ba64001e08008ad0206e08006054764000a0806155001140800e02df740016080009d080025f0246a900d4080008b0cbe108016080022d0b2194800e154238007c0800301004f508008503200016008002a1010bc0810208001f7042dec804a0231c8001008041bf00223880320803c0d0008d480dc0800fd304bd5c800e9edfd00010080b07d0002d08030045b1000481d9ac00098080387d000ad0810208003011192ac81ce0eed3002460802e2d0050248064274a7c00f0051114001e,
  0x6b5ee000c0061be000120245a4001808042f100189480a893f22c03a80800e6b2107ac80185604c4002a750548004e030a94000a0847e970004988030080658d002b98800c027e40004802937000b008187af000230805a5c49dc0096082d5530005508004080348106b358802408000f10dff2080180798f00026080bd3500815c824405357402d202ced800043548100024080da9f0054188006080a7e300029480140802c2f0005148106080004708005ab03c7c900065048dc012e0800137080047f02d28100840800335ad8f28810c96e6a0000e080127d1c85e48024983e2400580815b0b002c9480d40256ac000a08167630000f0801e08023dd08a624805a08005950054608020719de0006606169c0028b21f94008c080065500854c807c44a954000e0800a571c6e0880f00e42d805140312300012080a3510043bc804410000473fac9c802e,
  0x49315400c6082ae1100009881c803222800b4080067f0035908186082481d000344802e080474b00f4c8800e08b9c400180800463008edc804e080009d08000c5034121002808001150388b0802a1dd1740042080663b01ced88006080141b00ef04800609a560010426487800a2aeb0bc00a807e7340172bf7a20002608003a903c61c800a653280003e080abfd0020bc811807766400c008026b30d56e4806208040b1000b90801603756c0066082bded0000d881b61c6a34048008000c108007450142d5009608001bb03db0080142c046800300892b2d00005880160800a3900816c8032080bc8300a918802e08018b301e47480480802a6d015624809e0814899000140800a08003cb1221cc8098039b44001c37b7d4000e08007f7002438805a080314500441480420800b030023f0803c080223903dd38801808025b101eb38801843d13800d608008ef0122048114169a4c00d40899f1f0000dc801e,
  0x424b1800360807c1900150c800e27fb6000100471c000bc0803805000f38801e0880c2100013480060823419000b80800408006b9202d888066080c68500024c80ae080496300969081620817645000264805c01ff6c02740800a99490d4c82002970dc002e08008152573d08018080008bd546e08078080c277000f3080501081d003d2059a3400240800edb03ca54800c08005ad037604805a08004550548088064080392500195080540801f1b00235880360806d0d002f048048080385300191480720dc6080026524d64003a080059939a788804e0800c6123a264800e68b7f0000a080732b0002ac800c0800e3500357c803608a4f9b0000188002049a8400fa08001a30dfd40817a086989500008481c20800517263808803e0800095080016f01903d0004326c4c002437c404002a0766680014080035500e900800a082e6b100066c80500813f0700126480c6080065309b8c080464c782c007208d150006e,
  0x80038f080094d003f9d0024afc9bc004a138638020a080029302704c848cb9bfb40132089b837000028818608016d90a2134800a337bd8005429d300001e0804d0f01cbb480bc081a3050007dc803c65e77400820802da9039570801e0804c5501551c8002080783d001790809a0800db700129c8006193170001208003f100b37c80020805c51017eb8802e0800f0d1910f4803c08008db136f8c801e08029c300a2a8801202121c0036083da75000498803808024af000a4880f41c8b7000080800175027a60803a08001a300c264801a0801e2b0013e880100800035080060d09ea4900a4080143b000e3086ea080281f000c64806a063588003c08005ab99e67080020823a8300019c8030083b999000064808e4d6af00066af3f74004e08001a308002e7057c790066735a440038110fe40084080e8e100309480280669fc000c097e9c00361528b0001e25ded4002c085a42700019480340800e0921d2e48006,
  0x8001370448c0825c0805579008988801a080058f0cd62480100801bd1007224817006ef2400060a40a3d00000880a80804025003b9880600801181013048805a5155340004b9567401dc5bce04000a08003e57880108024080a6f70005e880740280000076020dcc00200803f6703e1ac806c10be7400101310c4000632e650001404391800c6088e08d00002c8028b2245c00ba08003c700a21880d80804a8900250883ea055a94011a08006410029a080080814c5f00367080662ae71c001208337150003a0801001bd80005a80e974021cb6e6140126289c08003e34fc1c006a0802ff50008e880440800c2f001250800c01a4c8000c052cc000600827fc500008080067bb884000a0809a4f00d4a08018080002b25cf50805a0e84c4004a08055b700df28807e0f3b5c00180818c490000bc806c2f48740028080001d08000f11aeb550030,
  0x80370100079c816008011a5002c4c8090312a14041408000650b4a448038460f24003008001dfd09414801e0ab880004c0633d8001e080064105520c80060ae36000080802f0b03ecf0803408026c3028f0880cc080148d023a90802c093fb8004e0805fcf0048bc803c175b4c002a08002f900f010801613b8940044070d5c006608003b903d0f08006180002914639c805a089fe99000050802808003cb150cc082640800347dd689884da01a9ac002c0ba406500000480e8b9db4c001205542800563818a4004e08001b1058cd080300801a890014f0804e0803fbf0073ac807ec289d800220c34a4000e08061c90012c880600805ca701ef38802a0800fe9012ee48058034d340036080e59300319880b40a0440004e080026504644c80e6085b61b0000c8800c4043c0000cc18e1800c403462000c6080074f007efc8072ce6b50020412a2480074,
  0x10009ad0018e0802448d4980024081806700287080421ae064006c0800eb9404f5480642a6aa4001e4c2a50000e06ef9c00ee0824d3100007881b0080078b03bc28805a03729c00120800071080015b05c94102be5af9cc00a208002570231008044080017b019dd8800c218aa0000a58cc8c00380801b310d62a48048080013d08002a100d3dd0030080007103585480340801741004b9c800803e29c003a080044f020a0080320e728c005a0801c1900ce08801e0803121007444800608004b10075e080ea01f40c002a087e3802aa08000fb01056c809801c18c0054092474002a080149f02fbe8810e08000b501eba4802a0432b800765df2dc0054080099b36c3548008080207d016cfc802a0804bb5003bf081fe08045ad03999480a608030fd0080e8803e080170900a9e4801c022bb400180eab34001208003a100ef4080060807fcd002b748024d3c0440008080a11100046c8024,
  0x80335f017b3c82560a2db0012036e250008c180000708000ad4e8d39000c16442000480800c41333770806c0801a87032408802408001b7018a90801808004bd052400803c1012b8000a0800773001e8480060800241032b088020081678100039880781525e8003444d6f000424c1e740048c04b6c011008004e178c43483dc452d24000e0800dc70eef28801206332c008e08002bd1bfe888236080c92f00015480187b8fe40006080019102b660802a089e2e500004c805a712fb8002a08053990003748060d4bc3c000490999c0024080006b04af4c801e0b49d800120800c5f19167c80fc08001cf0a6824802008dc3c9000034802eadc880002a0800649005064802a08030d102b308801e0800a21016524832c0803e5700608c834c0800ce501187480ec182bf40094899a6c0048383e7400620419c80012524414000a080002906ebe0801402f5a8000c,
  0xce94ac007c08000590800269036805003c08010a30013a4809c01c2fc001812c9540038020aec002e08036e901c3b080080381a00012092f68b0000148016035c7005dc0819a3f0000d880b0070c4800180806ca10031e8803a08000e501cee48026093d77300003880042acc00001a24d84c002403c86c002404e23c0046080123707d550804820b560007a0c9e98900000481f208022750046d8803ca87070003a03116400260823869000c508078682b20001808005fb035a50800c080b885000a48802e1685dc001408008e9d11bcc802218fb70001a02478400b408022e10018c4803a3800003c2780080380800b2db2823080d6080124100423c801a0800aed007bb0807c0255d800380f0db80058080006b08000ad021499011408000170e44b0c08c0800a93ba8b1882260801afb00d8b4811a0800eb9029838806c08052bb018900814c0778a800220800f7f32b7c48014,
  0x7650400040802b99000ad48014080c6130073f480180805ebb000e4480de080010704dea8803a080dac3000264802601e75800589fd3f8010808032ad000498800626a8c400180800e3b0ff0fc801a0800359038b28800408004d5034f20806208088fd0016e4800c1a6d1c00f603bd68002a08211c700049c80e4080e6630020ec85b60800b990078f081040381f80004080080502e740801408002e70063588030a7caf8003a080036d08004630047f5019e025cc80032020614002e01df880066080119b00510c80920238a8002e081116d001e0c80560412d0001e08c181100008c801c08003e5590dcc80060d9890000e020d5c00220637b00012080adf900aa648582084cceb000258800e086137f000044803c0805189000c04818c08006d9003df480be080023b722d6080c244dbb40064080f35f0023c4801202c13000380801c55001e40801e0688fc00163dc4580062,
  0x4c888005208005650058bc85060d0a0800180801d39195f88801e080061f5aad6c80340e105400f00805a1100b49c8006080215f003f48807a07c7d4001008252a7000c0c80ba0801ce112879080440806cb3010618800a08005170779f480020834c070000b0800408095bd00259880980df3b80022bdad64009c08020fb0d5f0c801436f7040016080c07d004de8803208107e7003cbc803c08045610019ac801608708670000c0800e08328e1000074800a110970000e08005ad002cbc8052805ef000f0a7e470001208009d9017c94801a228578004652c11c00021ba238005416a4a000241b1138001604413c002001f0b4004e3c1bb0008e0aa50dd00000c83382a70ac036a080067f0d1a3082300801d7b0007f08046080136904a58c802008007c9007b4480542d03a400283e052c0006080180700c1808018081dbbb00015080664d358c0068,
  0xa6d94019a08044c9005d40803408000e5080030508b5d90018081a5cd000588800e08019fd0020248024089219b00005c801205fea000ac080154100f2288030080343700c3188066cc3cb400140806a9100be9c801001feb4000c142254003c08000bf0578f4802a06bcd000f892cb00004e166cdc00640800a13a7bb9c86300e4b9400e408009ef083c1c803e0a935130000088010023b68000c0807879000240801ea9350c00020804e9b00038080b404dcf8001c026a6000060803d970005f4803e08003b303e968806cc7aa8000360da9a400345ac23400740802e850011bc807c2bf29c00e404629c006208004e179cfc0800a0c0594004485652c00466e3f5800380375b800043112e0001e0801d1b002acc8066080037100e9e8801e080013902349c81620800cbb5a2fb8804a084278d00004c8006071d58011213821c00b6,
  0x8673010000c881360bba1c041001e58c00ac080010f080013901db7501fe080396b00517880600802beb01d6588002044c3c002808003b3013e84808604cc58001e0807beb0007c4802e08016d902a990801808001370800277060781003604db8c00200980ae50000148004080e22d004ee48006609b40005a08007c300774c80b6080074f00a2e0801e080107900443c8078081a57900158c803a080004f087000805c2206e8001e1154e4001e08079cd006eb08006a40aac019e08004490068c884fc024b70033e1379d4005a15cd60001008000890377408018080033785695080144a9d88004204460c00281b0bf40006080ce99000618803214855c00184a50640004080016f080023901dab500565483c0001c161b08004e065acc004acf7c48002408000c703b15080460811b630003fc80480801fa500ee2c801203525000e00220900024080015129e02884ea,
  0x6e04ac00060817d230000b880524e83c400480772d4004808020a10442ec803c080345500fc3c8026abcb30002e155e44000208004ff012d90800c08022b7003508806a086c9bb00002480ce080298301454881c008021b30869288014080017f0310c0802808abd000440800c41010a68801e039d3c00e808818ed00006c81700401b4005e0800b470051c08086080be8d003784829e08003b902b3c8828e084fbe900024c80120800059055668809608015c10c97d4801e0458d0002008006c50381b0800601d4640072087ebab0000e0801e080139300473c801c1220dc0032080035500cff8803c7eef50002208032f900363c8030035e740024086715f0000248014085727100023c805a0801ddb0f4508802208026050a6fbc800830c94c000a40c0e0001e080348b024234802c0812ccb0002cc805a080026b169aa8803008025f70044f8805808006fb0405d8804a05afbc00720ba4d00084,
  0x4a6188001008d6a8002a0802333033984802a080044f0055e0806003d860005427061800440729b0000680ac4400360805e39009b6880420309f4036608018c7002f7880520800d012fe9148020241204001608008ad0ea648807e08028d5020f1c803c21d4dc009810477400ac493f74006c081869500048c80600818d5b00153c805c0281a40022dd287804560805e8b00135c80145c8d4400040799440002080156b000f28808a0808c810068cc803c064904000a0801e710012a88018082a499000318804201b09c001a08002b301ada080120800e8f002704804c6cfc540398080305500090480ba0800c6d005980801c080629b00640880420800aab007d4c805a08014e7008310803e080908b000adc801e0802ab9066ff88078080970d000e38803a0837e3100026480200946c4004608011830057a8802a08007cf0ff7d480d8080023301e1ec801e808a5800c2,
  0x80bf330019b881de05288400e6080d82b005530804c08024b5023fe881a608004430074cc802a0805dfd00774880060804b4301d1a4800a080930b0001f88006033fb4000e080100f003b508006080052701564c80460a1ad8002c080030101e22080540800e3b008c38801e01a4ac0010080f4ed00110480aa3c95c803a22f95fc002e02db580018041838009c08001e70414c0801e081c71b00036c804202a30000020d1f3c00762825d0003c080075543d5c8803006352800fc080016f080026903174103ae0808b0d0001d4802a0800e590d25d0801a780604002a0801cf30053f88046080020908005ad006d8d00300826b6d00012c800209d3047000008800c0801549070a00804c08004e1009b28803258ba240040c7137c0014086d739000194804208000ef06aa1880660bb204006c124f1c03a2081cc79000730800c08120800060800a1300205480640800d8d012fb4808408002a500837c804a,
  0x21dd0001608045f5007fbc800e08011d1052c7880887c35a80054d1faf0001408090410004b8805a080022d00c0ac8036087f16500017880425589c400b40802f4500187c801e01aba000040800acf01def88036089e4f50000fc80660800833099420803608022b701e9b4801887e364053404e51c004a06b168004c0c45f0009c080217304a4488378071508002c08005b329d9d080060800bdd00a5348060080017b08005990160cd0018080588d00046c8034198f84002c0800cbb0018dc803a080246b0243c08038080c3850001d08036081693300028c80244faf54000408190210010d4800207d8f0003008263690002b0801203cdfc000a13fd580014080cb710018b08090083f4310003508004081526500046880500800dbd00144880a20805cf90002bc80540800059075304803a0721f803ea1473840032146e30004616d36400b40e2224000e0441a00024,
  0x80078d3089b48012c3de980040080045d05bbd8817a01c2b40020c459940070335664003608003ad03bd18802008010030516f88018080043f0094a8812c08047fb0007f0801e0802b6f0086bc803052bc1c002814613c001408233c30000ec800a097c08037a08007c9043b4c827609d6c7d0000088150529378007c04e4b0002408048a1000af8802a8cbf2c001208b39f300003080b4080161b00145880540816c370017a0801238681400860800a13926db0802e0800107049c8c802a08002c501410080080809d5500041080e8af5c6000de084cf7900006c80560818eab0001b8802a0800bb7015224800a63d11000ce08009e301b86c801e080220f00167880160800b8d23841c8018247734005076ea34047a386788036618c9140048084f4ef00016c801c08000710800119050155002a0807e610012608012080035b00a9ec8026080792b00fc70808201d2bc004208ba6bf0000a8802c,
  0x8079570007f8815e080b1730075bc8154080002b06f0cc8102023c70007404ec6800dc0831cb10000908038ad6ec0001665462400120801b0501e870804402a248001804ac9800a008034d30014b8805008255430001888058080035928b1088086176c8c000621467000161f1d9c000808003472753e4805e0800599004ab880360373a400540801a87171f0c808a08010c102c01083d808006530068408044080abbb00d0788490080139f37822880121bd23c000208034550028f08028080018d08005b30131a10026080006104780c80066ff9f8003c08014a10010108004080030102d2e8801455c2e0002ea1fe2c00740800455003afc803c080004f039a1c8016080008b0f058880060800971009cfc800e08000e510aa70802a0803a6d001d3c800a0353e800f6080127923580c8014bef2bc002a0802185103840803c0cedf800306644c80058080247d076b48803206542c000c,
  0x30714000c080c31100135c802a1a43f0004a8ab80400e8c41ae4000c0800aed6d80248048080689f001524803c081910b00206482246a667c0084089f5b700007c805a06e4e8004008001070800209022789003808012af00464881140806571007210800a0800bc309f63c80360804061000bd0803008011a1019950803015cb1000aa450ed4018008002d76b63d4814801a15402900687ac001603e940001802c370000e080368b0582d480880d4424008616e4b8032ebd5154003e026b00002208021f1001e0c801eb76a80000c0800b470b6328803608299c900006c802c081a0fb0003748060096d94d00002c8004080040f007d9480180808eab0001ec800c442df40054080c29f00135c802c080a81d003ca48066218318004e044fec0228080103f0039c4800a7a4d68002c01baf0009608041770040dc8006084df6b0001588028080534b03079880d8,
  0x80023302deb880a409d230900001080162fc1b4002608001c10571b8809c3aa2400172080079d21e8ec8026d11b5001740df1c8018608001f77c237c80f008395a500013480760633900008080008303ee408058080d7450003908006080b0ed00018c801208000a30181e08006080c39d002874807a0804a5d009a608046134fac023c01b7cc00424c2a58002e0800053080015d2d2395003c036474008a0800b5109477080de080cf4001a19dc00014a01a9b401b6080004308000a705920100400727800030159d20003c0d92d8008c080017b1d0fb08072059d2c003627fbc000520801f9901683c800c47732400240800b1508de94800e0863600010080052920a900802a0800a971fdf4c8066082658500036081f41c5d4804ae01af7c000208000f10153f8800a08000e501e27c803808075f50001e48010021684008c08002c5367e7480060812bd1000410800a,
  0xda66c400ae028f6801283dd5e8006049a8b8020808017e1022e48807a0a798c006c0ae2a401ce071830002e080001d2188bc80ba270900002c0f65d8000a080475d000354800c080422f0004ec8062250408000a0801bf70017c4803c0221040002080042506cef8801c0873ccf000090807e080061f1425fc8032148e7003d808597490000e080340801d800120802f83001404802a0a410000120800f29000ef4800e1154c00060081c3c900160080ac080683f0002588054144000012202d8e4009c086206f000244808e0804a810438a881ac08003590800859004c91021408000830800101027409003c034dd0003808000b50e6300804008001c104608080d80b8770001a08270430007f4814e080069d172200804a08010af0088dc801e09a2e0b00001080240801565001e68800608003a9022e1480420800175054538801c034b60029008001f3012d00802ec4e4740036,
  0xc63bdf0000048022080012508002e30243a90032080686b018adc826aaff190002a08027b900325480340800905001ee4828851fe4c013894b69c001e080017b18a5a88092056edc0046080052f0091c880a253ad7400e4167b14000cc45c6c006c37cb0c0002094bf8006075e588002408337eb0003a0801828a510007eb4ab4c001802503c002a080040f003bb08058af86c000360804f19001224802008003970bb424806a04e840028ec0a944025e080010f91aa7881e20803ec9004a54804e08bc33900002880120803b45004edc80460800c5f224bf8806e2c206c00060800f310a619080180800709a426c0800408021dd000df880024d56b4001206c77000700b9f10001801da00003e08007f7007c4c8094080034700587480140800529008384804068af3c001a0804a1d0015808072080035508003a100464d001c08005bf47c6c480c808023630046dc8310,
  0x8000a30ee00482228c6c6800220bba7c002a08077d50063f080b0080c88f0005f0800a49b27c001e080038f50b0e08026080310301793c800a021300002cc42bc8000c18011000588275e0001428c9e8001608becc001208004192d4ed8801a2c80ac01240800e3b0535d480720800e1764d5c880560e5c04008a08009eb006cf8801008002f5136e4880186d71480018080cc2b0004688006080130704125c805460dbe400969e0dd80024089ed83000060800c080010717f2c880500802d4d002648819c080217d0007b080922852a4004c08053810002ac80245ca3b400aa080025908002b301191903ae0802b3d009f04803a025e18003c0800a6700339080ae0802a6b000d1480e0aead8c002e08005cf0753a88006080b80f003264805409c594003003531c0008c24c6400b812639c003808001b71de124800c021bd400660312d00072,
  0x92f84b00001c8426080227507274080d6080a795007e9c8206027878009c08002e700db50809a0800827001b5480300805d7900de6c801258da48001408001b100b5f080400800d21241950801ea65b7c0080080300d03b59c81ba080029300a5c0801a203ecc001808065ad00505c800c04c3f400400800bb700d5b4800208003a10698c0811818000056e9a9080f20800281034d9c80940800b5d7e73a4805a080033700a7d080621044bc0390062f5c02ca6b52f80012a668bc00460804973006ca880420823c5f00033c802046058c000a59bd7000b4138828006c080232f0a4f7080380800ae70077e08058080eacb000db0801408025430012b8808e08018550017dc8090080292300087c8128091083f000044800a080c6dd001308802c0a36b07000010800a08aec4003202354800c408038e10047708060080028d008070803008037f7006030807e08267d100033c82060800f4305df888150598ec8028e,
  0x4ca7180018080004f04f968801a08ef240082129b40003e08111b3003b248094080015108001fd00dbfd01b85b185402260278a001b008005cf684c00800c0800e7d0141d880aa161a64001e080010db1675880061245ec00048ff13c0024080833f01083c80383a7b34001c08081af000504807e08203330004688014757af0002e08000610977dc8026465f58001c080015102e950806c08062e9000a68815676724401ee08427cd000110809c080739f002e1880480801bc500356880a2367bd402a6454fa802f80800779001f38801208030370004ec800e080565f000428800a080006d13f32c8014080220f00214c802805a75c000e06c2c000340c58c8001e01ad9c001e08004630041a0801ebeb66c00320265c0003441b1e8004407a8f000c6c67fc4002808008dd4a3f0480960a6668000629841c009e080059500a60080ba,
  0x8004099235a4800c080d4b1008844801e08007cf0054c0802409d4b8001277ac3c00180800737041274803cd544dc0084080007f0206948014080098508308c804e0311e0009442c6d80030080099b43f8a8800e05cb7c0070087769500018c801ec29b20010e2be984006e08020a1040e68804c08091ed000e108188082f50700088081200800d8d04e3408012080dbb90024ec80460710d00050080467f01c3f080100800043043bf080605442f000180800dd3357f6080f00802bbd003600805a080006115cef48056080004708001bb663be1004602637c050c9f893c000a34e948005a080cb05000c84807e204d0800740b1c70001c0803455002c28801208000533673748036086a4ef0000488018080170900f768801422cf30005e080269b01ef84806608002dd0d98a880260829b7900014c801e12896001200b95a0016202d64c0256080079d40d6d080140800c5f0022b88010,
  0x80ac9300030c8026082e0cd000418801e06d7ec004608007bb1f43d08024081d3cf000d3880b40800409384480807807f7700060563010004a2c5a2c004c087ffbb00012c801e889ed8002a0217d4004208049e10007508018080307d007fe0808a0800a613971dc8104a490d401cc03a7dc009e080246b030b30860a08000c5080013d016a4d00082f98b40006080025723b64080047bcf4800560803dcf00b4ac801001a304004438ad84001c08002a5009eac802a444b58000608014b701a0c4806090d6ec000e35e390008e08035a100099c801408000d3080020902dbcd002a0809a91005188801c080006d0800095065d610026083d2490000f48082021450002009155000180800c5b1ae6a0801008007730279c0800c08012fd002e08804208148990001d48078b40234019428462c022e161c5002d02c867000e40803607001898800a04c2b400243ba834006c,
  0x9340600018057e50001e06f42400b404024c000a4a9a78003608038ff03558c801e0800f5b0059d0802470699800200800449007418801203550400a01f6c2c009208000bf08002e302b1c100e40a0be8008208052130003cc802601e898002a097bd40448080a2290061d480c020439c00c808043bd03f494803c2c13340016094d6cd00003080020821ca10000ac803608016750094a0802208007cd12081c80024383280054043f1000e8032be0004a0801b41005fd482b00802a01001d0480d41d60bc000a0803e8100df50809e08007e101575480060802209002908800408029d7031860801208002dd180024804802724c004208065390032e8802c08277cf000070803a034ecc008a086135b0000a881c4080026b2e4b40837233352c000a158e680014080743f00026080340800a67011e0880080803a87000c288034094740003823fa500046,
  0x88981c0072086980035e756e3400bc081336900100c8024091e0400780dd30c0070d504bc015c08001c100ec64810a8b46f801d408002950703c080882ac390001a080154318a9948036080903b0023b08006036c44000409c1d7700000c808641dcd0000a0413f40084080d10300015c803808002e3091f3c805411b8ec000a080001f15b928803008005951d9d78802a0801cb50df0ec807808003a10fa31480440807ead00043480e40255bc003a08003133fa140802c880678008805cd1800fc5bb8a0007a0210bc001008015650416ac800208000c50676d880520833ba5000084816a0813d1d0035b081ea470cdc013a082a9830000588208080092b5b6f68801e08000490385d48006081725b00153080600800e9b008070800e0800e17001c4c803c08420d9000134806c1f9d8c00ac084e097000054806008bb1e700003c802cba97040054080320900e4ec8006,
  0x804ded0092888080080c51b00065880300800e594ec2f880be0801c73000b7c817a080016f06d7888366080ed3d000aa48504080028d11676c8012080cee7003de08008b327b000340800427098f58805008017f313a9988036024cc40082058668006203ab5c000c3338b4001c080141b0025a480200803d2d0176fc802202c580003201dbc4000438385c002678ac580012080a8e500023c800453b62c0026cb6a10001e08014b101138c805a082eb430000a0824c13f0e80016082dac038c0222d401f00fc30c00e0949ba40016244de8001221558c001e08000dfd23d38806008001bb016068801208058f100374480507845640010080dc9f0001ec80360801da5000f18802022a64800300800c3109d2288010081889f0005b88020c1d6f8003c0e9c50007602319c0090080689900287480261d11180016080612d003a748074,
  0xc5c9800580381d80048088e46f00010880140800097026e40866c0221d800d81e5428013c0800355058d40804a529f0c0006025b2000340800a7f006b28c096080b54b000174803c0ae6840012080115f001b308030080031d025a10807e53471400380604b40036026488002e045d4400260614b000100803079001830800e08142370005ec8010080103f001944801208008bf005b50803208004190b60d4806a08009d90fd78880ce0c05cc006c0579140082048ea000960807faf0003b48308c4c4a4058e080730d0024688064080001d080002b43fbc10026b1f9c4002ac3bfe000180292f0000408003b900f10880140ee6c0000a1f125c001e080025700651080c083c2500018081abc30000c080440802c39004b58800a081b17900024c803e03b7980006cd0b2c002801d31c000ed38550005e08011c30049148006,
  0x801e3d0008c480020e6af8001801abb800480800ef900a7a880408e3a88000e08497400600ddf240010796fbc003e8518a0001c0801471072498801402ff80001e026df4003c08002dd00e36c8022080a493000a38803208001af218e7c800a056250001a0857c73000064800c082db35000074801008009e30022d4818801eb2c01f2940af00024080fe5f001708804c080028101a4f08020080771d0001f0804204541c00161b22e00012180dd4003899365c00b208595c30000d881b81462d80438037858008e01d88c001a080f475005ac88046080ad810043448026025ba00054080268f08d66880788a4258006c08034f101cd9080220a527c00ce0800653043490801c1b6618003626553c001e05007000121000011187b6cc018080399b042594809c02dfb4008a0800dff026e50805c082d980018,
  0xc9834003c8aad1c00506744ac0034080032901a3c4802a0800c8303b43080240801ff300c8e88024070b000030080f233000360804e08005ad00614481ce08000bf04dfe8808a08003d101df4c80d207c0b000da10123402b6d09110008408006c500a5d88026080f02f002a2c8046083c10010a080009701b6148016054150009801e440000c23a3c8003c873f50001c08046c7004e188002080098f149e248042083ed0d00055080a208031610522448084435a64023433b3a400a60800095a1ea108006080fb7500012c807a0a581570000108064089a11500001880620802bfd00404c8018041194001e026d5800780802881005888800441f400001e0805897003b04809c08287a7000edc804201baf800f00801f01011c888020054bd800e423a820002a565abc0012153f38008208003d70097a48300081531d001074828e080867d005b988276,
  0x810cff000578802a440c44000605c588000c42f6d00040080a0f1004e90803c080993d0016c880ce0332fc018a0801105020c58844008002a107b8c8805a0231ac000c33da140036081fff7000a30804808000951c1ce080046f9d6800362ab3dc00cc080001721836480120800d3f061350800e13cbac00c408003a109603c815e080038b0050f080dc4e4ff8009641d174000c0800be10afd64800208009a939cad0800a07596c001a080019901ed4880180813b8b00012880d208005cf28bd64818c1000035156724831e097de0000479e588000604bef4000e08355f30000b0800a08028df00075c80120832dcd00007880da5f077c02ac0802ee705401480120a1c98003c0c5cb0004e0290b4007c080bf4d008484806c11d4ec000831f37c000a0802051003d8080200c3dc000520800305014d54803815961c004808145f900017c801c,
  0xa62e8002a14c6cc001030bff40032137f6000220801e070e214c8012a0165800b457f7b00032080035f016684801e08001f7008110807008001bb08003fd0153f1003059c6d0018008b2ded000030802c1d5e38007208073c10077cc80a8080071300710c800c083c2fb00032c801c080006509531c804804d51400a8342ccc02960800fd3003e78804e080ada1000604802a080024b080075700aa690070394548004a08009f500386c802408e94c00300f59a40088081a8c30015fc80540801f0d03bbd4801a0838c7b0001d0802e080b45b0014f483260802b4f04e1d88094148ec002000800abd1c00c08090080276b001520802e0cf4a40018043854004eb3b998003c08040db019980808031e9800118080003b08007510674d100480489c0001e6101c40132387c6000960801a2118a1948036089bbf3000018801a21a1fc001862dd54000c083acab0004848042,
  0x801bef0043c880960801a4d000c0c802a08013070018d88194cb1eb00024027038000c0800f290051708064084ee0f0001c8803008000671ecfa8815215704c02203806c400aa08038a7005e7081022106ec026219d0e8003e080017b03394c803c080dd1500089c8010406e3c0054051b6400424ab128004205b29c006802b01c005e080068528c66880aa0800305c0b03c801002d354008602a2180006bead1c002e0800139166470800809a1c0000a1017e40062080378d016c888084444fa0001202a2ec007808006551485d4809a080118d00da8880360804f6d017a6c81ee085aad90000d081ce065d04019008059db010dac80c82379bc002208698990000c080b43e69e8017c14d8200006d70a1c0064d399d4004208009eb6eec68803c0802363000690803008e1100032080065b027dfc80100801e7104005c801a,
  0x800833298f7480260a40e0002e080006b0800287080c4d0044080cc9b00095c802e14196000241b13c8002c0800c8307844081380807967000730813623f5140134328e8c028c038f7c00cc080067902d80480120839e110004c88074080d4330001c0800c1d6168001e081f4ad0003d4803403f234003e4c8f6800040b7d8000140802fb302741880640479d0020a03f804016823bdc40002039b7800600800c910068c8800401afa000080200300084a9c8c8004208015c12ce574824a080127101dcd080bc926668004e08012d13d5fa4801e0801e0b019fa08072080184d000cc4807c08000bf07f9ec8038080068300297481c2080553d034510801808001af357560800407a898008a080cd9f0001a4802a080214912f6f080b601d47400760865d59000108803e080116f14a61c805808014bd01365c813208017a5002958807a080351700080c80c6080224f0018088028,
  0x8005e76dddfc804208003350370388002582e74009608f318012606f1cc030a0806377002ad881a05a2498002208013df00dfa4806608d84d90000188056141f7c00302e57b4001076440c00320b0458000a08029ed078ffc80120803d1b0003f0806c08000ef02e7e880025a01dc004ed56178001608001eb123c3c80a83f599400660813a8f00021082a608052730380f480320d55c0003425f7b800260800455071584804e39bf30000a08002aba0e924800c071304001408108430015f480340800ae5028d4c806e07efe800f6080120d10bafc80ba8186d8040c123ae00066080eef10000fc80480809efb001224800e0800871001a988052a8b22c0018094ab5700000c8014182f74003a0800d0f01b16880240cabf0003ea4f4ac001c086ef5300006c80562df9d0001208000590800427037f350006085457700026080900800409011600830a,
  0x1c8a400343b306400920806901004b58802427da00036c0c5968019801b7b8002e0800f5b47ab6480804b21bc003c8d3b6c0028080033500cbc482b42b162c00300803541001e2c801cbd6474004408840eb00010c804608003fd030240802a01ad24006c08139970005f480200800dd500544c803c0804a1d010a54800c080035b011da4801e0ca0e8003a07a454002a03dec00012080d68500012c802637cf1000a23db544009496fe040518115cfc000a08002a549f920804414f078003402f61000060800d0107c20c80020806e930006e08034021588017c080007101f9408120175c000228087c879000170800c37f6280018295b88001019d9280030080a8fd000468800805ecb80076080625f00284480140809d9700065c800a08032630064b0802a02f9f400540807bf10013d480188fc0f40054,
  0x807e2f008d68805404058000060802a830011bc802a080025707e020801e082893f0002248046080038b0170b880080802f11044f988052477d1400aa01a9b0000a0802d610161f48032bf2b08000c03f140002443bbd8003c2acb0000120c167c004c081293b0002648032080496d0006a080220b35a4002a0833631000438802608023c904d68c8096080058f002bf0802e08000e911688c82d608001b107d5c885be0810b89002814808c08025f700358480782068f4001e0cec98003607e0340022080007f08000c107f0990014030cd0004801c8e0006408002f90902b8802c7976800004081de55000648803209c05a100001c806408183430019a4800208086390004d8801c2ae73000320816f1f000404801601c9800044080de8001e080108700128c800602e010003c08008cb01919880180816ecd00041880280b965800ae0b543400083c47cc003c,
  0x80103f04856c80520800aab025c50800608033d3042834801a03faf00006080b7c10003ac800a08003fb1c0c5080a428dfc800040e61c0000208036ad000b5480b408022390028b4801c236ebc016208001f702cb988024051c90001e071c4c002a1cf20000260800e9500452c80040800eed001bfc806e081f85f00085080ee0800e4b32922c82de633fe80300081040b00024881f2084d3c003608b2a590000688180080010103ab08803640f7e4001e15b2400016c8d09c001e080015d18835880300838dbb0000488044039e90000a04994400301c6af4003673c4700026055d0c006408001f300fe4c80c808001a508008e10098bd00301afe94000a08009850020e880200e594800820800779002c4c800c6b511c0048080b07d00024c803c080958f004cec830008033c10022d480600813019000ccc856a080012526e2008072080378d0005f4806008059f50036cc801a,
  0x530480018397238005808005d1002b3880d80800101204468802c0830df70000e0804208013f929692480047667dc0020080d1c001024a0a4000893a73c012c08180ef00065c8006085580004e080d6a5000bd48060085bb9d00004c8174080066505530c815c6e6d4401a802316c0042082eea10001b080680804f6d007e2080640802e9300a69880780812e6b0027a881c808296c30005b88188080009708001cf0ffcf900ac2045d000140800185019108801c085445d0000f0802604c8dc0024086239b00013c800a0801acf0905e8801e328e0c00244fc284001408000ad0b6e0480a008002f500a08c812e0802d430384e080d00804e3d02f1c0802c081bb9f000598805408020a10694c080f008000ad015f2080702f6e8000e61093ac029e08007ed015a68813e04fbfc004281d0c80096825f0c004408094630002a4802e0800f470c5538801a0800c5b004a6c80f601fb58005a,
  0xdbfa88004e0801b7300f4548160080135706d1dc82583f591c00440bbcf4009a080715d0044d08002081a57f0014fc803608c453d000020806602c18c009619098800187efda800784430f80024080062b1a5180804608052c3003cb480480806b11004cbc817a080298f002c10835404aef800ce08003f1035a6480160800067080011b3a980100080808cad003dd0802a080236b01b1fc803c107d0400520800e17100980800c08005c9013248801a86f25400b204d13000385211e0001808031d5013c30800c020788001e0839edd00067c805e080e2bb00282080fe08001f308d9448004081794d0001148014080e045000c0480480800dab100364803a5b785001e89552e0037060054001220dac3c00760801a7b008b5080240800e6b0b6fb880740801d89033d608172080332f05580c80cc082211b00060c8032080028702fc00801c2207e8001a2934ec0004080038f0ba9548062,
  0x80033710a8a4800608012970097e0802657d9b400720800cf1002ab08052a3faf4002411108400f00806ebd00a71c82ba09bb14300001080c40801aad126d6881dc080016f020d50819c0f4608000808015430012e8803c080813b0122f0804808003b9022a20800a0846b79000114800c080927d001524812201f070001c08077cf001b488008019e88000a667d1c00a23babd0000c09300d900001880560810a8300242c801c086a30300014480320801c2d05cb1080040800a3d01be58805c08000e9063d10807808a441300004082560801b2f16d43c8030081e4a300012c8156d28b680056bb8a0c017e0800a1f00636081b0080de41000c0080ba0759b402180801cb7000f44802e080011900d2008020083ba6d000040803a834384003c05a12c003008001b108002ef00e4e50002aa02d0000c225688002804ff08000c0802fed00a3b0801a0a2ea400660808dc50004d0801cb146f80050,
  0x8f15400267641200016097f7cb0000248008083888b0000dc805a0803bd702459080280803daf001fe0801e08008db01737c800808077e10018bc80160800137014d48803e0361cc000c0fc164001eb8a1b800601729d80022081d2c0042088eb710000f080300800d3d05c3d0801a21449c00127862080006083346300009481621a874805100869a610000888004080020b313020800608019cf011e44801a0479e0002405340800c6080c5ef00086c80dc080023300f5f480064d3868001e08a7aa900002480420805227000348801e0802573025ddc8012077bf8006e0802a4f000c4c804cbd204c009608050fb00100880180c63d8000c3bad80008408054490245888026091e85500001480160807669003900806202ae2c000a08013d904b6188012080050b0054b48006080953900580880e0082b6f90000f8802808053410227e8801a47ce7c000608068030002a8805e,
  0x492a000221d11ec001a080d711001b5880a08d13c80014afd5c0000c1d3548001601fc8c002c0e3fd400900807fcd0048d4802404902400ae080048120236080fc3fe15800121a46ac001208003710f38e080460857bef000294800808092cb002714804804aaec011a0800d01009ac0806a0802329000c0c80ba3ce6880230ddb4a8001008000b53838f8804860ee6800f642c54c029a0803b1b0292c88038080071f003e088052786b7c00320800a9f00a8b080060800d3f0b05e4805405f8e4002a5fd8c800060206d4000a080011b080061f016d29003217440400580811be10002648098080173300175c800c0804c15012ab48076080122b0d9da080e003a5e0009408084610059e880440800265124d5080b8080047f7c3c80819a08003ad013bbc8006072c400018080007f402470802e08038d70078b481ca2a052003e82909100072,
  0x801b55007854806608025270c4548801808004e1082278805405bdd000e408003d100511880660829d1d00036c804e0800065080018d45e8e1002a0800ed500447c803008009074aaf9c802a0810ca30002888050038df8000c1bc260000a068bbc001808209c300018c80680871aad00013c80420b497bd00000880600826580096db16fc002e01c5c0003c904f9800180801345006b88802401f3b0002c0aa1b3b000008812c0800a9945d5a080040907c3f000018803603369c00143795d400420806839002980805e080127d00b4e4802a0ad37000560cef5400183b011c00180808333004724816c0803637012a74814a0d96c802be08017c910c9a481c8080003b16a2ec83180825bf50004bc80243d11e40002081e4f900023080044a2848008c08002950419f0801808004fdade8e080103f7200006e0268fc0006355a48001c076fe000060800a1f008694801a,
  0x801d9508b7c4802a0805e070128b88002080198102126c80300809f37000b2c80040e27c4002608045d900373080600c83f0002213f6ec0012080002f04d7d880080804d8d00590880c00800d8503d928801e08000a30800133046a3d017201b19800b60800833dcbb0c8006dab960002208000f114cacc8120080007f022d948002048458004e05fdd400a230632801f00c6dc801f414d5500204083d9f1000188813e2d61cc002a0801297025948804630e04c0012bef8a8003e080add5009df4800a08003731fd32880560800125010964805e546270003689b47c0048080032b08003710263f5001410249400700804bdf018594800c06540c0068065254002434022c0022080197901525880426e3b8c000623b338008c07b1100156070a740120080010f080051700ffdd001c168e94052a141248001c1eb2e0000c0703c8002a,
  0x800ddb0060c880040802a8b00075080660800cb52d3ad48032ad5340001e01e8840016080060d028f388048080230b0011e88024080021d0f3c00806208005c9009304803c39d3b4003c5c516c00180339ec002e080183501164080060751bc004a080040f011f60806a08072f50004bc801e01cd700036080d7270010ec804208005290066608060080004708002a504c0e100320802a970019dc8046080011901815082b4082650d000908802e080187d0011048018d392840012d1c92800360802ddf068db480145f01c4004e08013ff01f28880420800f431713c4811e080035545f2288222080263f00198c80a40bcb0c00720800ab50119f88202454524016459f69c00284e203400021440380004225bd00008080061777ad408012080094947a61c80340801615009d2c801e080ca55002718808a0800eed00a5b480b608008590141c8824a08004fd027174817403483c02ac080468b00330c8054,
  0x68cdcc007208042e3000480806e092bfc500001c8048485bac0046080534700043882fc0801ee3015a7081002000005604770800e0835b0d0002148012081951300025080be080166d00114c801e4f29a8001e080060700a8cc801e8210a000060591e4004aad5880005a085d4a500004480ba0b8dd800a0084ad91000138806e1642c40034c41f940026084820900005884c008121d5000eb88044080271700628080120805cdd000424800a080285b036fd88036083cb3f000054804a69c0380028080008904ee8880d408b49e500005080b202b89c017c0800a81056fe4806a06dda0002408000df0313f88050080009d080035b0505290034081c3000f81000067180920805808003777d62b0800608002ab5fbf5c80720741c0000e5375ec00f003e35400240221e4000c5057bc00041073ac0038080417701bf1c80fa080007108002230ae859004409b0b00556080719500057c80e6,
  0x803ee7002c4c80b4080005307371c826a08011c5258eb8800610aba4006208023ef003c888012b1385c0012082dabb0000708036496a54000c08016ed002474807209fd180078580b080028088c77f000048801808001cd3932e880140803853001c1080306553100022080011509dc14801404a35c005e08008050800851002989001a0801e4f00188c800a080f827002ca080a40800ce3003ff880160b5a7c001408006b90029a4802208690430000c0804408013d90e3e58800672475c040c08004814bbdb4833208037f30013908132080260f004154800635c840001e08f024001e0802a2f0008d8802408027b903d400802a0800313016e4c80520800df3054168802408022f70650408032080082104f664802802c0c4000c0801e2501794c8030080016f013c2c80c608cdb7f000018810818c8e800480800e21001d5880b0080b7d3000b18808e08044ab00d1ac833208000fb08002570171390028247ea80026080135d02546c80c4,
  0x8003552f9e0082c40b23a800c008057d300b5b880820837f3d00029480a42f737c012a08039eb00ec28802a09df56900000c803c08000530800359108fb5002608002871361c0803c084e54100003880a00831a390003d88024454140017c08009fd002ab8830410000610279c080500801a2d003020805829d27000180800a1303234080420243fc001819acf4000c70b60c00609ec85c019a08000a35e600081d411aab8018c0800c2501894080400806a7b013a408018524430006e08540c100002c801e0bfe1800be211e6c003008088930003fc801407fbd4008408b525500007c802a3d44f801900e34a8009c69b7c0000c6c295800240800ed1023ca080fc0800d3d009ee8800c08006ad007ef0801e05a63c000c08018c7017094805608006fb057fd0803c08047fb01227880720801597001b2c803a0800dc918a68080fc0800c1100280880360807d4d00054c80b608013190041508136,
  0x25a730009c6efb08002a080074f074cac800c0550d4006619b2a0008c7ddb6800780800aab13bba8806a0757740018a598c402120b251000d655adcc000208005c90eb780807608f8bc001e080042d0c3cd8800c080051b02b5c080500acb20005a08010510202c480b40b1cec018408002e701f1dc804a038678025e36161c02b8019e8c003a21f678001206ae3c000208116db001e20800c0800c311d7278801229e07c002808007e1007d1c802408003b3007464805a040cc8001e08694e100006c802a4776d800ae057e1c0072900b5801082a9e8800bc04cf400184027be800ba087376b0001bc80080801d690126a48094080371b0168b48084daea7c003ca5984c008a8e2ee800985aada8001e08036f701cde480120800f17010dd8802808001fd082cf8806208039cd000574802a,
  0x1f95400e8176c7c005a084d509000078803252088c0172080018d038c708018080c8f90047a08012027444003202d448001e0801517055994802ada6978026a08009e30019c48016022b480056080071f4bd354805808015c10b4cb4800c2a6bc4000c905bbc01dc17dc44028e72dda8003a08039dd00765c81ac080065500529c802a0805b190002f8801c0f3c30005a0811aef0047c48032080041ba32dd8805e080c7bb0019a481340800449454bc4801e3eba48007014e698007e08005990336fc802c3691f4001c4e258c001408000fb00ec548016102a68005add6664008a15e1900086081e5150001b4821601a99801b00fb6a8000a080161b000ec4805a0801b55000e1080300b6730009c04b97800560801a6b085b4c814e8558d00176cf32fc009c080154111267c80ae0807d1d0003b080280800061080010d0345010018,
  0x8008e10098c082b640ef3c002a08075b501ab8081740800ab5009f18803e061f84001002225400120f4908000e04c624001e082751d00068080ca0972e4100000c80060800f310e916080183d9c50001a08b60e3000014800c4d98840006031c5800405fdbb80030082d00100016880183e4fd8009e34c4ec006008016b503fc5c81f00801efd002cdc806e0800923004db0803a10000890ddc7c81d426792402c041797400940abb10900000c808c0298fc005a0f9400001c08000430800269159ac9000c0db9900044082f7a70001b8808408000250bcce0801c08021c105548880ea0812fc100024c803c14e644009c08001fd11b5848014199b1400221ae7e8000e3deb4400a0cdd2ec007a06173802ac02d9d001682ad580007208008e900307c800a0803091005868801e0f3e6400ae080006b11d03080a81b5ee00062,
  0xb646200294080083f001cd880709d05a80008349df800ea080107b0026448078080018d0d1e4c804c01bf84005c080ecf500274c800a0b3a6000360458c40038749bf4001c0800cfb001c2c8006080d6af00480080724b450c00f60800d0f006a50800e080266f0ec4c4802e080e8e5000108800608026b30645b4801460d394004008020c500483c81f20672600372080063d1a2a64836e08002ef02912080060802ee7020f248042080116900de10801809166000a0080a0ab004260800208006cd0029a480220800c410e1a6880300804adb0003d88056063b5c00180800a39038f8c800c09e92c00040800c6d3575f4801a1dae18001e6e5c7c00880d875c0054080214f09102c806c2b4c7c00061103d0000203f91c000a9328080012080033d0c45b4806e60825800961c32c40040039744004e08009ef0368d080c8080059f1438408540,
  0x1cd88046a2524b400220804337000ba08042080b4dd0054fc801a73a0d8004c8d9a500068164a80003c08015cd001768801008016e101015880b601d3d4000a0817275000be8802a08013df008f948036080561502ecf881440800d690328e08120080232f003de0801408028f7004498800c6f2ea000060841d0b00022480480803745074b6c8040394aac0072080002f08001cd1931a10014080e0f9002ba8803c38d80000101bb5e000e05ad120004614c8740014080553d003274804201aac800361c96e400060801273007d30806c080d8cd0006588070025488015c10200003bc01a188000c08008ad020ad080120af7b400a60800fef095d0080260b1e9c00100489e4003c0800a9f06344480020814287000fc8800a9234fc002a08017f3046a70806003b4f000180384c00020b8f78000101ab26000326b5814004e,
  0x43e6940058dc97c4005a08447bb00004881fa532a2c022e0800d0f08418880824baa94000208004a3007720801003048000840802cdb0bb2a8802405b6b0000c080024b5b07e8805008001a5024d88c0f008004690051688078171e98024408000ef731d60823c0830be90002d88030080050303ba38800a08083e7000a8c804e0801a110b23f88018020ce8006c023370000823ee8000ae080730d0008cc80280808ed300207c807e0806c3101645882de081725b002264806027fee4000a08016d3006ee8808c082c3dd00007080820ad5ec0024032fac008c080e91500209c827c0800463004984804e0e0ba800100801a3f189618803608005d1022494801e7da030000c0800445014028803c08002394e3720800c0c0a680060080082124d2d880140810da70002208118080bc3b0092708098080091d02be8080160917c40008080008901dac4801840906c009c2c8f6c0292,
  0x80b8a50006a8823a03923400660800223033d388018028188009e0e7a3c001218a9e800160800d8d002a9c81a40800cf705f13c81920800377004c208068080cf7d002c90802401c50800104a35f800200810c5b000328805a080cad9007c0c810c08a1ec014408285a7000414804a0808a5f0002c08024080011508001a303fb9900902164d8002408172b70017908006080451301cda480489776bc0118080148d188fc4812c08037df0013a4802457b63400740bf0e0b0000048022020ec8005c7439c00084845c48002a31b56c006c1ad064002a0345c8003cd87b40000a0800fd300fd44809004a97c000208808ed000028805408028db006ce081c214b24c027a23e15801b22cf1bc001c0807969001c5c803c0800b4700189c80660203580006080e4e90062dc8038039aac006a080013944d2e88002080067f1f892c806a080019100b5208002,
  0x43561800181988e8000206314c00100815493000294800e0800f4f001eb8802408013d9003610805408032b70328a8816e246cc4008a35e1a80006081fae90004f480a6568560000808026ad0014b080160800611370cbc806c08048f701bdec804a33b9a80016080c0050018b48092080878500d6888264028a2001ec08013373931d8814a149be400043fcd1400600ba4ec00060c31e0003008000ef0171c0807a028eec0004034f2c00a80800c077069ec80241784940018431d9c000c19746c008a0851b8700003081a00801279001750801822fd20002e07b4a400203d0b4400220806a8d002e8080720a5ddf100000c801e0388e000420800e6b0191c480fe08306cd0002e0819608027370102b4801a080260f00898080280800829035bb0803e03803c001201e190006608108c7000a9c8010081ad4300009c809c200000d24fd448072,
  0x1185f000e0dccff00018020c8000100800745005ee08006364c14004e04e5580006080080f0b4f8480121800007c692e880020854da900002c80c60281c8009c7c84c0027a0f9aa400301f31dc003208000d3080015d130cb9008e67f6d4004413c2d4009408142db001ecc801e08039a7002100826cdae6d8004c0801511000c9080080803cdd009f80803a0800ac122ceb480440363dc0010082671100036c80900801ae30009cc809808002810620fc81cc2ce23c00140809c2f00026c80160800191011c58808a082834500029480120801e13041610800e0801297011074800a043a40002008001070c898080d60800ae70216fc802c080bf3300a2f481e6031c3003ca0802cad00197480d2569b08005c0800713102ac080367f773400060801253001c48800a08001b708005ad009f2500a801a454004a2335900052086aa5f0001bc80120802f6f001a8880420987cc001e,
  0x80dc390005a080aa08018351ee9d4803408128ff000fcc802008000f105bd3c801e08011c50324b88012080205f000a84800c25d5f4001eca8a30001c080089bc7e3a880200a7797f00000882da14d3840086082affb000088806008007db085ac8809c080a2b3000500823404c11800b81a47c80156080007f080022329ccdd0018080017502c85c80560339a000160825d3f0001bc801408021c700523c800c08051df0077fc803a080614b000cc0801ebb80cc00fc080134300386480b008001af015d9c804809e45c002e080023916a7c0800203262c00ee08000b313bf60803804f0f00258080011907034080360eb41402ac0800083080052704008500700495b400180802abb02f76c803c2284bc000c08005110e220c80200806be101a53c802804aab402ba04b39801ec09ca00001c0dc758000c2a9a500006080f0d90026948072085463b0000c080129aaa2400844bf3cc0012,
  0x805e7301e7bc80865d4060016638e38c019a14b0a003640827329000708812c080580d00258080b6057f64005208038710664b0800e0800269caf1e4800a0800233080028100e941002004a600003a11fe14000e2068d00066507bcc00780a0a6c0004080064d0041ac803284f33800226f0e7c002a09c690001e098fac027e032ae800420802ec1000554806a080f5f9000720805a080394100c5f4801e0801b6b018f30801e08021c1000ccc8026025538017e080078d0792e4800e08017e10b78f0805e080b5af00a284802408132cb00123c80960806023008b2080148e7ba800780800b6f00eea883660b8d74000a028d88003c1000067049470800c08001af00a0c8801e024f5400e4080028301ecb4801a08179b90004a0801c0800b931f8e288042080035b0800509007bb500560f52b8008208004fdceeca4803c0ea3fc00063c7ad000f0080080504fdd08078,
  0x80000daaa00085fa21cfb4008c0820db50000dc8016082c680008080121d0130d8800c3d9c600030080a35100424080c0087c400046bf8a64009e160dc800ac080d4e7001ce0803e081e73100149c80580d2b4c001208293c3000690803e029264002a08025e100098080360814e0d00064c800c080138101f52c802ac978c80052174e4c001a0805d55001a90800c08059b300185880340819ecb0001b0801217d6fc002a102258002c0a778001361ef72c00142fb8bc065e0803b7b005b50803609d00a700000c80022dea4000941a4c48006e4443c40046080052900d5308014081e8ff00017880b2080023306bb5c806608014d5213ac880626ed64c004087bd0c00084a3c8c00480ab5ec00d608004a300325880360813db30001d4803c01cbe400260805fe3009f38803c0807dbf000e6080961cc83400360843beb000038802e,
  0x800071080042702041d0004080061700414c8042150990002a080014b08005fb00b7fd0066080062f00db30820a15c81c005a085f6470001c88012400d64005a68be30009e080238300ce54802a475e8000120800a6f0a68ec801c080022db9cc04801a0e9b70003601ba4c00c001d114000c080224b00167c809c02fb940060a2e3140094049f14005a081bc9b000288841a0821f4700009c808008048010018ec801c08006b90043a4802008007bb0021d4804e08046810033d0806a3dd76c003c03ed2400080821b9f0005fc80300200bc005e0adbc800f601babc000e0801051032c50808a08203db00031c8006311150001e045f1c002a0800a7b0348a0803c033ab801201465280084857e6000040e7228010438413000a608015c10b11d4800c08001990389ac800608256c700006080368cd564001a08e012b00004080a20800f4702397480be,
  0x800d2d06593880060804bf7000404804c080038b3965ac80800800ec30036bc80a004fe5401e255faf0028c08006cd005838805a0806f4d00ff248002099280002402eb080046149a9c003c080b213001734802a080015d1495e0807a0800c25054d0480900800139017a4c826e40f470008408271fd000a68805c027af00024bda9e80040081894100010880244d99a0012e4f634c002a081ca8d001ab080040800eb7023748807a080004f352154802a080050b8c3fe0801c080015103379880300800329017f288074081b12100092080182e8190003636c0d4002823118c009804bca400f408162070008c481be080095fa07ce0801e0800b65525a6480420801ad7001d60800a0800d0f1dc6948030040a34002428446c00e60806cfd00044880dc08004b112c12085784166b0006c0800935004a08801202443c001c0800c3100f90c80140801bf7000a548034080030135f0ac8008,
  0x805345008fac801e080462502a5d0801408105230004888076393f9c036208003b901cf88802e0876a1500003c800e0814ae90003a080d82df73000700a4df0001408468cd0000e880120d62f4000a2184f0000c080167500f8b8800c3dd340004e0801df9063dd48042080259705a06081b01881c0013408023c50064d8800c08000d301aa4080940bbe7800380803e87001b388054080034700ae808088085511b000030803c0bb5d801340808b570013f0806acb06040056146fb001e608002f93e204c82929661e000600809a9d0076e0803c1de488007208007130217bc801a084e2b3000070805a080026500dc4c803608c030007c080009d02fad8800c08000c701c620806008001b708001fd032821004407760800220803a7900066c809805375c011e08025070126d8806c168ed0000208014e3048ea4801608016390dc260801408006d32340988030081c9e70006b8805e0800115080013902804501b2,
  0xd9e5dc04ce7b175801fa0fb014005e0231d8000c08002938a7020802c2ca1b800180803637002a88801208006470051f480463af548002c3a3eb0006c894b38003446eed0001208000e502841c8012bc3dd8002c0801b5909f250802e055f14001e108768002a0800ab50553bc8014080051b0c1904801002db4c00980800049080004f04ce1500fa081bee70019c8803c0800d810010e080f21f955c024414640c0050625744019608015b509ba48801a08009d9047c2480180c6c21100000480420800fb303cb008036d7057c001812ad0c00c4142ca401faa41c68006a0d472400b408545cb00012c8008218b54002e8313c00108080044f88e7b08036080127101d3dc80141bcfa400064654f00048080f99d000500803c08006c500467880460808333007d64804e080010f05fd6080380800827002f908252392ecc0070,
  0x29b38001e166b3c0020aefed4004607f9e0012208016af0024a482fa080a0bd00f238802a086418900010c8004080048b03c714805ad171c8001e0820659000354800e378400004c166968005008106c70002988028a70e3800de08004cfa2d5b480e0190b5c00ba08001df080033b00dd6900160802e5b01491c806e0823b79000080810c21496802e420ed600028081230b00087080200800ddb331a90801008007570054308054088398004208007cd00bc4c803e0833f6b0005c88076080146b00c35480060804b3b0007b0800808044290011c080a00800d0f001800800c080006d080022d056d490054080008912a440809c0802e390af9088032080065b003b5c804e12e4f801aa71df8c0010081ddbb0000e4801e08010731966c88054a8d0b0007a8b4674020a1909280028080137b025f68801215723c001203e5b0003802e8e0004c080e90f000708806208002bd47ae248040,
  0x8056ff0007bc802c0802947000a2480d0235e6c00e60f3800009c080143b0047d880b80800fbb01bc4884c20c114c00260cbbb8031208126410009a48054087a64500002c804875853c000a0801c4b039738801e080067f84581480120805c89000828804a05e95400280808a1900c12c806c08020c30d2ec480142d170c0016080887b004a288002081250900115c800a1ad6900092080016f029c84c01e0abe500012080017b00db1c802206fbe8006208325db00085c800a08029a100087080cc180000db576b880d808004199e2848800255329400c4044454000e40000028d8306c09601e914002a01f780004002280000ce0dbf94003a115fb000320804d2f0012c480ac080017b024864824c0d6c74007a0801ddb007808806c080bc230001308024100010134e3f8802a0800ac1b060bc80342d671400b008f80c014e8e78b000c088c9500054,
  0x2ea8d8000a080222b0131dc80305202cc00a40df9b4035acb0f48049c08000b5105ea0808608be5e500001c807e080092501772880700803a03006ee8801a036eec0046080ded7003eb880660800737007314800c9d70940030080002906507c80200800aab08cf2480820802273037dd0806681f294000690d3c8003c14dde0002a29b23c000c0378b400129e47500002080052f014a1c801e0bd61000580800623135de0801408011810eeda880122e2c8c002208003e5019e90808c059078005a08000b3080011920e9cd025608115f9003d08804818298802ba08b7d5100001c83940805d6d00075c805408003ad0116c480420800d0302e8c0800c08c7a800660810f1900332480020804bd9008fd8804c023640000203b62400ba0a13ba500000880061e16fc000408005f3002ba4802a6b3460002008049450014e0800608001b103fc7c80660270880082,
  0x5dd3c000a16b900000e213d0c000c39527c00a87836ac0132081429f001b68801e05ecdc008207c78800960a14bb900000c803e08000b5080013302e2710040c647d000360800b230019d4803c080aaab000a2c801e6668d0009c37c098002c4ef50000f460c94800080805a2f00309881f20800fb5002744809a4c7fd00060402e10005a048b64000c080788b0006cc8018080006108000b303513d001ab48c0000400e928000320807eb901279c808ac6674805984ce1980132080159100dc14800e0c64e8006408002d700c39080b40801e711a44c88030080269b06910880300805b0f000bb88002080602f00130c80060802fdb00ac78807c01fda0000808004a35b29d0806c074278001608201790001a48026080061796bb0080c4080122b026148800e64ab9c004808129c70003ac803c08003a101104480d22e6030002a73b94c008a,
  0x2cad58018a08040bd01569c808c06230c01e6080083307c4c080640801b4f004b78802a1819140006080b0410026288014080224b0065b0846e0801ca30043ac804c1c281c002c08018a700442c800a39afb00024080020b0123d88042080067f009504805a0852edf00003080384065a00120080017f37e0a0800a4069d400f22a6368005e08052eb008cf4804a744a18004c0800425044580801e093444000e0802d89001538800408001df0194a08024080694300c7c8802a48a92c001e083e9d5000348803c1ee1f00210080315d0408f0800e080010706319c802a080013900f34080b80800a1f10719081b008008bd006f90800c08001a3080046300b4a9003c4f58a000980800c6d133970800654e00c0016084d2a90000a880020800337025b8c803c080149906c31c805e080067902a3c080c808001b708003ad010cf101f00865299000090826a037f74002605c7b000180b6d80001c4a0328001a,
  0x80098985d554801e08049e1004f10800408004bd036528802c0a44d0005202fbd400722b4c5800504955c8000611042c0046041af00012189744003c080002507c764800c07353c003e080075107e520801e9917d400be080010f00e11880120e1fb4005404014c009c0801459000b04803208007bb0166c08052613a3400560a6d3004da02563400040800277025f5c8038081cafb00143c807608003730083888266080197900322480fc2d272c01086b56b4000a080006b26c79080540801d53000cd8806208938c005807518c000e0804955001918801c0e3580006608001b7059a8480141190440058ce4b04001e71cfa0004808003f5003a50803e081e6fd00013c802e54bd480018108e280006651b340032080005916866880160800d3d007824803c081729900048c801401c7cc007010e57c001a,
  0x52ed0005a0c5ce2900000480ca081385f00010880321ebb5400460800b5d00898880ea0820ec90000fc802a1646d0001243e9cc00020827b510006b88004083d597000180803c08003f10050b8801e05d06c01340825fd9000ee480ac080657101a85c800e08070c7003a9080224f6ecc00309aceb40026083046d000700889a080049301354c802a0802bcd0005f880060801c3300614c804c08039a7033b04808a08030850135c08002080078d043754805e0800047080016f04890100560801aff0cea4c801c080044f00ec94803eb13ca00058086f0e900003080141ae4c80016080a32b000da480540360cc00188c442c002408002a5080052900bdfd001401db1c0046033a080074021b20001e088c1430000f480a608068590021488014081890d000190802a09576bb00002c802e080062b378d8080908b31a000060803745000aa481140814c1d00041480140801e8f1189ac82520802ab90024a08696050e640024,
  0x800a93298650803c08005e705638880aa080202901cdcc80480810123001f6480700748140006973e48012c08000f1080010d251251008c080954b0001b884360804e530178ec801e080e615001b90800608003fd003d8c801a6077f0008e0800ed1020d2480240221ac00140801ef70030bc836008002b301535c800c08000ad8aa874805a033398004c080020b08c0a08002dcc114000c4f21340004073ca40042080016100a1e8803204cde4002203f630001a2679a400460801f1b000c908042080008b0457a4805c0294f40076041f2800da01c63c016e68dfb8005811e8a8000c080044f008b50801a01ba940034080d7fb000f9c801e0739f8004208024af02bbfc825a08d0400564081646b000fc88070c6343800060800d1f0046bc803808434a700007c802e0800049160bc0800e08001610f2494800a3541500030039390001203c744003e,
  0x8097b10010e0800e0e764c001807b77c000a08279a10000c080380859b430002f0802408008ad03dfb880dc71f61000da0844b4011806e8bc015808017770028ac8118088de6b00008481ac09f0b3100001481de101dd8000e0800a7f001da4800a0981a8006207a8b4001e049fe80048080454902d838803a057d14008c0800f950ca4cc81ba0d47180048080034708e6c88008082455d0003f88046080084153a5f4802408046010006e4800208003d70097408052080189b0017f480020677a801ea082eb110002ac801e080d1ff00019880260472b4003c032354001e0802345000c68800c531370016e08043e1048db480e408038a700202c80b8dac6c4005a08009770b76a8806e08086b7002ad4804608001c9013a40805008019ab078f20801e078b7400c408001eb055be480069fddd00036050e2c000c08000d303ab9c80080800dc90c316c8046a82e5000c0,
  0x800b0318f15c800607e390001a08007f700413c80d608040eb003990802481e778003008353fb0001c8801804a928003c033420007408000f1080027704d1b900060a5afc002e0800557100ef0807891a820011c08047510066888022306cfc003e01a06801b60da5b4003408014e700fec4802a0802c81004f8080660604a4001a085f2d9000280802208003df77097c81b8080317f000994829a08001df00f2f8c09427747000ce624424000a1ef9c0003008003d1026be0802008004cf0801e08028d6bed0000808008e9005d4080280800cb315de30801208002e711b854803e092360b0000108076031fec00120802f510009c0806e0800a67002ac482d4a78fd4018e0aaaa0008e0c8e44002610000a704ca18801c080010f05b38081460800f17001534806a6be0e0003c080023b1eb0b880020800bcf00253c80e864704c005a082eb13000120816e0802ce10006cc80d2,
  0x30170004cd898e800302e9e4801920800313829434804e04006800b6264cec001c08024c5033e7c807a080065b956c80805a08003c702e3c480ac08030d7001704801a10804000240cb978010c08000b5023ee08128081bbd5000530802e0814707000e7c8042080008b080014b3ced31006e7adb54005408010e700112c832a080292300402881b4080058f03def081520800b57002da48052080010d057fa8801809d293f000018801e0801e010154bc800e08069f7000920802e03ae840026080bea9001b68801c0800593190140802c669d7800d00375a800780828c430003d88012050f6400800800167080016f1c7bad00821ebbb0008c080067f8cf9f8804608050a1039534800208018430077d8803a08003c739f144805c08005d5757c7c835a08068d701931882701294a800160ab51c001a020288003408001a517028080ba08070ed000354800c080020b016b84802a0800eb1000f60803c035a780006,
  0x8003f100d0bc803004e63c011608000df012ea8800a01e03c0002036da000b408010af0b63f8807608029e90040ec80cc08004bd01bb1c802c0c56a401600802e01001b6c819208020c50b377880c803d8c800480b3528006c08003b908003f101a5c100de0379b401c008cebc00080871c7b00006480340805e8501353c80563248e00016080563f002814808c01fc34005a024bf800cc,
]

theorem S0 : RSFrame.seg 52999877000000 52999877998150 0x410400000110510514000114500114414514114410514514014410114104010004114004514004104104514504444554555155445555150115515515115555555545104454155155555055555551555515505555554545555515154155145554515555554555545514455554145115555154555555545555555555154555555555154555555555155555555554514055145155555055555555155515555555515555555554554554555555555155555555515145555554515555505555555505155515555555415515555555555555555115555555515554545515555555554515555555555515515515555555555505555554545555555555555555555555554555155555555555554155555515555555555555555555555555555555555555555555555515555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999876991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52999877000000 52999878000000 52999877998150 0x410400000110510514000114500114414514114410514514014410114104010004114004514004104104514504444554555155445555150115515515115555555545104454155155555055555551555515505555554545555515154155145554515555554555545514455554145115555154555555545555555555154555555555154555555555155555555554514055145155555055555555155515555555515555555554554554555555555155555555515145555554515555505555555505155515555555415515555555555555555115555555515554545515555555554515555555555515515515555555555505555554545555555555555555555555554555155555555555554155555515555555555555555555555555555555555555555555555515555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999877 * 1000000 ≤ n → n < 52999878 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999877000000 52999876991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999877 <= b) (hhi : b < 52999878) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999877 52999878 RSData.cov b hb hlo hhi
