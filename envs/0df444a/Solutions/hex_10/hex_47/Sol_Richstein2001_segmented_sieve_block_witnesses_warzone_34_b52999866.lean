-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999866
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:59.929602+00:00
-- url     : https://prove2.me/submissions/066a13c5-4c2f-4000-b53e-245919bcb41d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999866. Every even n in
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
  0x80f07900414c804a020f00000c066e6800047001a0003808b01000180805f5d00304080540808747011488804603882c007a08003fd080044f003ef9003a093e1c003e08021c701ca98801c0ce8500006027e7c00120813a3f000cc081f4080155f0160288490084558027803c388006c0800e59010c7080040800fa15960b8808a0696fc00060800a8b048d68800e0326fc009608001eb080048b00c381001607086c001404c5dc005e08004a302d3908038080020901480080244c9bb8001201d94400040cf3e40008080018d069ba480301ca2fc00060803c85013430807601c794003c039a140020528aac005e0bf490005008462650000d080340802513006798804e0ae654003e069d7000160d944c00141156e4000c02c1f4001008002a500e5ec801e0bb3c800121240ec002c080832d000574962a,
  0x80303b00de3c8002591aa0006408005e70044e880020b770c0078d5632c0042080142f0a2860802808000b5121e908002079d24002a02412802560800151022074826a4df208003e092559100001480340800e5d1d29ec80140800fa142e5848012639728004602ad8c00260811cf9001910801002e83000ae0801d231a25cc8158080dc9300182c80660cb6f800240b5db00012080860f00dd9c801e08035d5000a30806a04edd4019a08acccd0000688094080193300d260825a99bc8c00060875c5f0000a0801c080094d008388808605b04c001202b8b8001c0800053080009505ed41003825c0d0002808001bb331380834e0800d3f053afc806c08003fd008784803e0873927000190800c0800ad90753f88070063048002452b1b0001e90789c0194080013d08af7480b43a9f84005807f2b40116035368003a0800d870017f480b68f8f18009a,
  0x1dd68005e08091c100033c80480c7b6c00060804807008bb080124ae404000208234370002f8806408000a3035ca0803204379c0058081a3530001ec807a038c4800a0080274d0019c88026080c9970007c480b4080305b003404819c5d30cc01b80801a3500123480ca0801af30465d88012083b0770000b4810299c5400420080565d01878080600801d63005dc080080801fbb0c9ad0805a0807b170002cc804809a63f3000014802289a6d800560801f1b0137a48016088c54f000030804408010c900467880483f33e8004208005e704f34c800c04683400220800d0f0033488036080616f0126cc805056ccbc004608003a946524080de080565f009aec811c080dc49005fa48072080119b046df8808e08000b329f96480a43aeca4002412f5d4001228847800280801d091770d8803e0898ffb00006480400800841014bec81ee0803e6500283081621e198400520858dfb000108822e077acc0024,
  0x80076d01a544804405caf4001e083628300008880600624e8007825a638000408000a707a460806c08002bd065b08801408006fb0c95e080b2081d2ff0000fc800c107a84000208058a90069e0801208031090042f4800c686b4c0010c9e04c008c8aa4740072090d78002e08000b302418c802c0659bc004e08351af000488806c08031b1024560803609459db00001c80961c6dc804740803a6d00a4208046080e62100054c825a0680e000820804115006c6c8006080008b041190802a08015b519a4548012080016f080020b01f6f900480800cf7021f78808a478524003c2c2914006e08007c30059608018251b700028483f60006e080dfb500046c800406ceac0002080125f000de8800abc6934009070a8d4006c08041b7002b44800c08005ab00354c8018073d7c001a07f630004e0803a310094948076384348003608001b10e5644803c08009ad8ddbfc800e,
  0xb16cd8004e080014b6d7b4480660801aab0036c08020080015103170080060806cb3002d8c8052710490004202b7f4002073a8340084080783501642480c60804d830002f8804608045d9000384801e038310001408009710265488070080177702278880380800cbb02e4f880a2026ee40018081ce73000ed4803c0800f7f0018d480300804729000ca4804e080019101a1d080460707c4005408005d13b39ac80920b51f801ce758a0403840803277065b048226894ac80006d5ae24001a080010708001fd057c09004c08009596bd0f08012d937ac006008006d919d2ec814a7894c800ba1af1e4000204cc40004c080348b001098801ac2e8dc0036086378000408670d5000180802608034190010f4808a9c076000060804e2b010fe4802208013c33a7010807808007bb00af2082b4086cf9b00002880340f687001820800c5b1263648096b6e1e003b20840a3b00033c80f0,
  0x8251c000606f0080001008001cd0497a0800223ae140010080205101667480780801efd0b12ac8020080ecad00049c80461bfa8000140808f1d000398803009d80800420801c270364248028080101f43ad2480060ad8680096085df400486dba74006c092a5d100003c811c0208f400ea5d9dd8006a0610d4006c08000830cd58482ccd3783402acc5eb34015c3ce36c0022083ca0002c03a9b8000a08000c702cdfc8024025f2c00780800503286a34800608acf0003008046330427b080020800301009934802807e234000c15aee4000651a818009017fb98004e3ee11c017c1f85ec002a080357702a370803408769450000488024080063dbaf720802c0800bcf09630880e2080003508001af13b4ed009e01c79802980c2328004808000e3080022d089a49001e818f340134080010f023d0482320811a55001c80806c,
  0xa8ed24000cd9961400085dbd5c0016080f709000d68805008001df9ce308800a080f85900036c808a08009073858c080660701dc001a0800083037b40811208043b5013cec8062120de80060049fb80672080079f00737c811a88388000ee0801391002d54800608101c9000ee880180806fbb0002288036080081505bb3c80020f528800060800e9b089d1480281c8e6400141000293015a54803608184c7000818801c9c5b50002a080040900d59c80120802a5f00ebf8801a080e76100159480645ad11c00cc0820647000b34809e410ca8001801fe38001c080011b08001af017fa10080080001308000652292a100460800097170d54813e0800f4316cf6881f8028b7802420800eb9001acc838e08000173bebd8803c080092b009e708026080102500393480100806193005cc48024abc444001e0800a5705d660805c0843bb3000088803c0972633000010802405d7b800360adb040028b875740056,
  0x80061145adb8802a080128f008d3c801a380fe000280802ba50267f0819a08039eb0009ec819c08005cb003894816e0801c810628f8800e094a55300001c8006080065b008320801808012df001910803a08009ad003e1c800802da3400a6151aa000423384840044077bc4000a08021a10116408056036cac002e08002e323548880da080014b00b29c80b40800aab034d8480e22872f8002cbee700001608004ff00567c80a408346910000a4801c0808fef0002c4800c0847bc001a0938780070066f480134048940001608010870447fc85be026e6800140800acf002e108048081460f000220802808009eb005c10801a08029690210d48030bd935c005e08002e7080038b00cb41000c56c6b8001e5163fc00ba080089b10501880680806295002228802e05ffdc001209937800320800065033cf4803c4179bc001808000971c09f4803a04b9d8004e085c05f0000848018,
  0x2b46c40018081c4dd00153c8002ae0338005e05f96400182d30240032072c0800c65a436c01da0800c7702643881aa01c19c00181b99940012080f0f100034080661e799c00045fddd40042080012501c96881680801d23006dc8831e0a1d84001402629c008808016e5000bc48048080b3c500290480ae08067e500bcb8801a173cd400300804bf1003a94801608015b5020058802a0871bc004e084d5910001688030088d0410001088050081dff50003b8805e0814bf3000eac81a001f64c008808004277a5794817a080042d01e01880380d5ce8004208031d50107a4805a191b60000a080065b0040a4805009271400ba803f1800f4080422304e99080260800b1b02a8bc804e030ea8006608005db0146ec80d0080094d049e6c817c080023301177481f6080119b003f188008080076d007be8800a0800713004524800c08003df0b4f0c801408011a703effc8046,
  0x8007b52342048098080107339bb9480167bb760003cc49f080036080049300a4ac800607f6b00032080165507dc3c8010080031d0abf548096080233300b040805008008bf1d3c60802a0cc5745000004803008099fb00b75c80160800d1f07fd408062054164000c2f3d6400fc01d60c03c0080158f0025fc81b608bb35b000080801c084d92d000258802c0284f00010080122b0103b0806c080618b01fcf88020392e4800f4811530003801b260008e080155f1eb244800c03a7ac00120ebe48004e07f38c0066080004308003c70b00a100c82974f000107022700006080166900abb480120800af30077408056494f5c00101b6c8400cc080055d00381c801a0a01a670000088022083e3d100009c801a072eb0007e0901bf90000148028080903700189c805a080002b07b930804a0806f79002dac810c08012bf0022bc80780a73c0d00000c8282095ec4d0000308060080006d2809b08012,
  0x8029650020f084bc0800eed005758800a080848b00594c800e0807ce50008a880181947980042080112d0101ec80360802dd30aab48804cbefe30003c080098948688880ce08012b903e29c803c083f5401f2080006d0334c08004a309c8001a0dc72400420800d7901d980804008010a3011a0080181b9870006c0802aeb0039a8808a08067df00027c805a0811939000d508140080011b03a0d08010075c30003c080094d04e648804e0800527051e34800208168530001588010215958001e083c8f900003c80502787c4000ab723e80002082672500021480100c32ac008608041090012b8805808003d1131c58803c081f2d70000f08002021d94017a08009c7113ca884c6083dc090000e4819807cefc000c9a91f4003208069b5009860800c39cd78004e61555c004c0800aed73668c81044127a400100802303053a9c801a08000c70544e8801e080a58b007ef480640800a9700bcac803c,
  0x8018d10752dc824c021d2c022808a0cd900002482be08002c552287080140800ad90042988006080202d089e0480dc68a54c008c080013900e68c801c21be74002c3eeb8c003008002a14f487c801c081c0550000e480060807c490008288032b99e54008a05d2600006080041b00ecd4803c48ef84001ecc80e0000a0808341000684813208006a135e7e8802c09ef61f00001080040803b39001b4880f80801af30a7648841e99ea8402ea31f498002a0cd9b8d00000480060801f670c35f8807c6ac9b000143e56b8001204bfdc000c11959400481f7284002408018eb0234ec800a115da0000e6090f4010208029750011c0803a08000490800641051145004e13d310002a0801d75030f0c8030080048b0072fc800608000a304b750804a01bf74006608033f1042b30800a185c04004408004d5611efc801e080064d04be48805208164f50023dc80e4080044909b28c815e,
  0xe9b28001808058f901f2f8801c0800071080011b7ba98100c2047f6c00400839d070000e480a2080010f3027a8806c08002e708006b9005a61009008001eb0414c080922a69ac0016087c30001408228830000c8807608118270001bc801a08fe780004480360000c08000adba9258806e080de9700611c800406144c001809c5340054932244006c04428c0008174f2c01f608009490035e881da0801e0b0098ac804e08000df7b96a8805a080baf100af5c8014080575f0002fc801e0800de500319080460800f0700d884804e080028d06df3884c4080a83b00046080700805c0b01b9008146080033bd60cdc8048080e1cb00535c800a1329f0006208013c300331c8010080c0050001d48068080269f03a2ec80223146b8002a0802e7f00069c80627229c000960802bfd007a54802a08108c70002c08024d400a800348312d0002408dce770000488024080031d0800593006c010050080125f0cd0608118081d08f0003f0813e,
  0x80052f00753880b40818edb0000d080160800f174a2524805608008e101c228800408006554dc6d0807203327c002413b75c00120813537004080800801fc70001e01bf44001c03d71c0084080060700b004808008001eb5d096481d207fd7000600802c93028b90805c36ed3801b40803b9b017cd0838015b0f0005808005cf0131408002ceb1bc000608017cb013510803a033fb40060087923b0000cc80240800b47077b8c80c20c9b5000542616b80072bb80f400be29557800060800fa7005f04800c0800083080025108424d00120800d130a8420803c0809ab7000198805c0d1e7001f60800ab5213ffc8098080ec7b0007c48082080037304cad08060080004f08001a3154f51000208007cd0026bc801c68013c001e0841e7b000078800c12a14000500216a0004808003b9006370815005f7d0002a092d3405da08518a500016880360800dd3050c7c802608004b134ec508024,
  0x80018d01f94083400800095080016101f741001e08036cd02ffac807451c37c00160800b7b2fd7b08008cc7360000a844eb4001429098c001608005cb00af38806c080056502bf20802c17e3b80010841bd8000e023c2400960802f81007de0801006d74000143d3448007612a7c40156080011508006a100f781010e08098c900102c833e08003f52291d8803c059470008e03df5c001a080009508003a1017e61002a42d1b4000c0c9919f0000048028080cb3b0003cc800808016d3088b1c800a022740003008024f5015a208018668a30012208024df00682c8064740634003895830400660800281005f7880cc08143e1001b7081fc0808d5f00b05880aa0f53a40088080004f1142dc80140b693c000a084079b0004f8802a081dbfd00021c80200efa7c00ba08588f7000290837c947a7800123e3a8400aa054140002408093e5000fe8802e08097d9004c2c8002,
  0x8b35fc001a808f900076080314b00572480b008b512d00002c813c08172790015cc83e6173f80029808da2f1000030801a080c8570001dc807008000f108003730104dd00201d74cc005a02ecd800340800a8b01a460805a0800eb1079c74803c5b0c74000838c65400ee080006507ee288018084148b0003a880240800955074e50800e0372c400464acb6800260811c03000584807808031b109b2fc802808045490021b48002081d1cb00017880b208005510086348050d8715c006c0800269620b9c804e0812aff0000e080420800841001d8c80f408003050d6464807e08001e704315880a408011d70044f0804044c67001c808008e1005160801a08003a1696574804c587fdc00140259cc015403a58400e40800dc712fcfc83e403d65c0008080900d000d04805a0c9a100076020e2c004a08235cf0010d08004080628000e080a37b0062b48030b0127400122e60780144,
  0xbd96000b40800c6d00d7e8802c4d9ce0001008013ff13f800807e464bec0006035c280018081cc490001988030118a5801520899d1b00008c8066080c83f001fd8814257b6f4012208013c300149081180d740000540801ce10bb668804808000a301fe7880440802e1900c5c0801e08024430035a480340800347006c0c800c080202d13542c80a2187ec0029c0800265106e5880ee08008230a94ac806e085e56d000190802808000b301e00080a408001390331b8801c08017e100228080a8081fc030004b0801408016bd029c98802a01fd3c01320912a7700001083580773a0006008001e7030de0804a0388dc001204d0c80024038ba0006406694800ea08005d570b20480c808c846d00001c80286036e4008c085a8d100004c80a2089ed29000068802e02088c001e080004f0800305140cd100480801f670017a080201c3b20001e307484015c0801c4b0034fc8010132eac0024,
  0x7f4fc001ca99df4009e0801565002920802e08005bf006d1481d4080015b41cbbc8026087cc3900005080220801915000cfc80080801b9d000aac801608451000ce83b7ec0084035b5404ea2869c8006c120b40003203f694001022bb640044080327500a124803008010730024f48034cc69cc0012543cd800c63202a4000e0820ac7000220804608002f99ca8cc80128d85b00002509dec00300801ebb000b548012270688001008dc295000018804e0801a230022d480200805fd500683c82b8080723b0033048096080775d00f37083240805efd006a78822e026044006c080151700a3348124080103d009834802a08001cd018be880081cdf0800a699c45c00182543ac001204be88006204507c003408018b3000bf4804405572c000a080aee50005408018081970f0003308048084d8a9000300804e08110c9002b748024043dc4001e,
  0x80023908002cf018065000a0800a992ae328802608226bd00091c801608000530800685044b51023a0801ea1000b1c8120080205f008cc481b624243000c6082fe510003e4823a59c610002a080060d03fcb480620802875017b488078080722500029880240b4fe000240801b05000fc880300802f4b0996f8800c080038f02936080943efce8000e0224cc001292c9f8002a1749ec002e0908d79000018805c26d8b0000408003d74eb7488140080445103594880360ffe5c003c73cb4c003c7eadbc02ac0e087c00944dbaac00200aec14004e081a8d90001908012080585d01682c801008023290006b4809c08210400960800977066558811a08053830019a4815e08009eb004f5880660805e2100f18481c0080669500654c804e080127d0020d0800e0801b4f00370480282fd954008c080014b3dd47c8072080109103af788064b092e00032080013702ab8c8004080062b1a4f6c80060fa5a8004a,
  0x80004f049500801e0800f5920075480ec080028d006ea480060800883045320800a01a634003617bfe000560807c930001e482220873229000050816294aecc0090b483ec00ac07f9a4004e0800199080022d008ce900200cb458001235e03c005e080276b000ee8802a164a0c00387fa5e4003a085634b0000c080fe0801d7d00136c818608080ff0070e882d613ddac005e01b75000a20808fad0001d48006080010108003d103a981001e08000670e2b6c816808004bd059c7c800e080062f068b18801c1fb360004208001b723a5948018080019906141c80500800c2502688480160801b25021420801832c550000c023118005408019db00c63080366c6a1400020800119ab11c0801211e9e4000c1c8af4003a080427301af10800615c6cc004e095cab7000018808a08009250031ec80180800fa10f7b2480ba0801675011850806221946c018a08006d901e5b880027c5c64003c,
  0x32ac001b20804955000d1c800c080028762a464800a080d315000510802c036638011e4dcb44027e0803ae105eea08468024a9000183cdba00004080018d022ff8802a080002908000611f7afd0020081f85f0000d480a208002b3019c40808a080e831006224801e08009fd019070800a0846da10002f480020a4108002e080023902f364802a0838eb5000048807845df6800120c411c002c087646900005c803c0c120400760801aa700d968806c408300003e081f03d00065c803408003fbb95d1c804a08039010172188060080013d15bab8801c080153d22e330800208082cf0087d4813c08104bf005244804e0a33c800920800eb939887c810c0cf7a4003801b7cc005202dca8000c082187b0002108078060de000240800f31002748806008002dd217158804208052ab02bf5c806608004e10218e881920806f0d000c0c830208007c908cce0802202a00c0002036e48006c080046308004eb004a810040,
  0xd595800a8080321d0004e8800a87a674000c1d8c740044445b140046adf058005c080096b31fc40819c0801f91007548835c0b0a50001021dbf000020811a73001f54800a1330f80008080994100db28800a080019933330c8032160ed0001808001b10094a0804210139c0006080099b88a9b08006695b7c00281cec9c0072080005906c69080080800871009d0080240800133080014b0274b900289c84d8000201f3c4001c0dfca400060b1f6000720c10a4002cb5691c00480818a9100025480304b8ddc048608000ef0691b881da08005ab0095fc80dc0800137775b54807e024180000e080d70b000b44813e080998500044880e2a21a1c001e0297780042080671f0005f4800808074e1017ecc801c1b22a4004e08032f3008b80803608013df01530c80f80801b2f01b6ac805e08016db002298801208058c7013ecc801a41def00028,
  0x80163d1ea000801204532c00161b05d00032080042708006b9005885002aa3bf28000a23897400620c3fa0004e477b4400a00808da7000d2c80a2080002b080004308610100080440b00040084005700033080200801c4b0946f080cc08205090007e8818c0805cbf01a780812c08058d50074f881620ce4ac0004080b443000c248006080f74f000ed08054024498003008009054710a8803208010c90a68c480160201d800601698a801042fc95000d602d954010a080b639007e508180023210023808000290a4c40801e03ba240048080f2bd0002f4800c08742210000e480380896d81000064802a0ae2f970000088028080580f021018806c0800da303b1f082000802a1d008ab08082080299b0014f481160842bab0001408064034d28002c0802a65010f6080360e948c000a080266f003720802a01d04c002c080fef500160c845a0800cf70042c0803e082681900010480040825b29000504801a,
  0x80422301ad54801408063b300098c80405dc0fc000625fec00014d726a8001e06e89400240818a9d000374819e6442a8043e0800c9d006794807208010a31a84a8803408009a93db21080020ed334001e57f1d001000801a87032c10804a080ca5b00406481021ec238007c082860f00054080420247d40062080aa830072f88064026970000c1000011080003d3f24d9005a8b796400322ada0000dc09d698001259f0640054185a6c00140802c9f0023a4801e080831b00095880520800277080065b00c47500560812ac70002a88048080dc7b000bf880b22bb2f4014c08007f70101d483340cfdd400f605a9a8003e08011fb000d0c801c0805135000684800c0800c2523436c8036ba99300038a16bc0002a08004cd06dfdc801ed0d0f00010080032b2ed910805c080500301aba880549fd610001268c0b4008e0805c2900039083c0c617100038,
  0x800dff11fa14800a08000c52a46e0806c080004912fe588048080011b080023b0626e900601437480228041b68005c08016a9006650804e0800f59002774802a0800347740000800a080021d080040f00a465001e03f5d0003c080044501bb88827c631bc000ba080b2fd004adc81322028a8009e080a3e5002054802a0ab068000c08003b30083c0801617f69400140807d1b00159480360de40000f00c60e000c40800481530f5880720277ec0002080040f09f290801808001010500808058b43ab00026a06004017408000430cfc9481840800e87294e4c8140252574000c02ec6c0024732aac006a0362a0000e080121f0c8804800a080018d1463d080360806ff10002dc8008263d7400224da510015008010730037508086080842300ef14803c1b6d24021a08c62801a42c31f00020087d00900011080d2a6361c000a7d6538001e05cd0c0054,
  0x801625003f4c8024085b46300005c809006545c000a06198000204d8ac000040800209080038f00739900140810133000110804601fe9c006e09c9df90000088022080094f062b5c8020080d4c50006c4805e08001d301ec7880b6356eac02b21aed9801a85077980428080044f01c988802ebd1404009c03195c00a81b039c0002080e8e5000910804008005d100c150800608001d300a4c4802a0800043083df0802608007c900d4bc804608000bf03bad8801e080096b19dcdc802c08018d9003f7c801e225b68001808936c70000e880040801529017fd080ec080006b05ee2880240804207000fb080720802f4104115c80280814ce700278480560800175572e3081c2080015103da44847ea053900044020d9800280800257069498803018ea48004a0627a400541736cc0136080141b0327f0801e080015b02c7b4803e2e5298002a9e9d2c001c0a56cc004a06e73801f2,
  0x80008901c9bc800e080024b012478805a2ec6dc002e1869d80078068268000e158bfc001e051190000a0800b93004c5c800e080128f002d20800a01d604002c08046d500f04c80107697dc0188044b4c00be08069c100124885c0083756d000058801e08002e7234a0c824c918a0c00121cacb0000a080cee3001164802a08000950800377051d39000e581e7c000479173c001801f3bc00205d463c001c081aec9000e048006080077300e190805a080052f08880c8078080f56b00287480d20804ccd003af8805035d328002e080b5af000bdc802608005c900a60080f60acff40006a7ef780046103b24007e0976800050080048b00cb20805e36e24400ba595830050c02210802d608418e700056c805e08009eb4eb6d08014080b61b0001d8801608005c9b524ec807e080ef9f00276080660a8e8c300000c802a08037450057c0801e0800241086cdc8044,
  0x80c1e7008f4c808a04297801f4138940001e08023950b6b0c803c08e3dc000c053a2c000a085549f000060801a0840a7b000544804c071c9400560800bcf002288801c083787d000210800e104eb4001c19602c00180800a81018234800e0800b15007d90804808000e908003cb0183810070035e2000b42524680020080035b0106e880280800443757ba8800e9467fc00243b11e400180805cbd006e9c872005435c01c22f3290003a080e2ff002274802a080051b02a888801a0423a4005208001af0de99080c008003c701677080120800f952dea24802c08007c3b4358c800402b11c001e080138b041d30802cae12c8004c83fe8000060802d610174b48054a3f47c0054080a72d000714803e080f779000f08801c0800eed007b90800208013af001ad480040802ecd013dac8042027c60001478bcd800dc2c0d0000143042980022080031312057c8048,
  0x800b3f0115948036080312701a7408022080017508004ff0177e5004899a6ec004e0240f0003e08009d9011a1c8084084a663000454804e08002ef025850801c986a1800d409d670003c078938006408014d505feb080120262d4002c1c7f44005208116b900033080366ac08c008c08139150006ac805208000e339ece882a208003cb10a984841a080a52b0003108054817778002202ba64001a080037300c7d0806042d370000a7b76ec0024023b2c002a0b85c0000608009eb004cd4805608001c10772d8804c0df4d000144656b8002821fd68002a0ad274001209d800005437f15800900800e4b4c3368800211353c000a08032ad001fe0804a0801f970864dc80b40801ef70a9834807209204b1000040808420cdf800220366e40044080036d0071e4802808050450045e480e408003df020274805a080b3270001e0860c1d33b80126,
  0x204c9c00660833dd500025880e60800b2907a60c8034025b3c0002080010d123d00800a083898f00006c807e080064d642f30828e08004810114fc80380a2ecc005a0804a8f0018b0802208025bd01bfb4801a0804a570004d8809008008e900213880065619a4003634e5200010399180002c08034bb070b28802208007c300243c801a0804771032b7082d445fd9800fe032584017808000c702205c800e04d00000061bbc4400420714b0007e0b46a400041f4904003809a4c83000014804e09b420001e0855eb900010c805e080006d080023902ce69005a0807a4b0005ac801a082f425000080800c0804c07004fd8805208000a70d4dcc80120803f590005a0802653d05c001008018fd00df74800608004e10c4e78802a37f02c00da080188f0038e080e483a8780160153df801f804c7b805223fde0c003212af000010084c68b0002a0800602ad8c0014,
  0x80022d08002e300cc01004e08008050036548092319e400082081ef1f00014481bc0802d4d01c314829008000ef0153d48004080358d00a83c8050080071f3496dc800c01a254000435bc8c000e084ca7b00004080480818eb70002f08040080005304659080780808351004bc080243fa0c80038748a38003408008bd1aac60801203f44400140803bb700490c8228659504024a08008ad0157b0808651426400285da0a4008ca936dc002a06b3d800420831c850008d4804e5fc438021c0800049080004f889c71002e08011a7003ccc801867aa6c0002080003b1d0740802808000a3080010f046231002a0805a950093fc801208006a10064c880e6d56f4c0072044f38006408000ef08001a3015a81003c080de97000fd8806e0973ac001c08000470800107098d9d006c08019c7000a8c84ce0800ed5449580800808001330144708006085435900005c802408174bb00017c806c0803d85001474800a08005cf64b930807a080089f1ea6f4801c,
  0x80004720768c80300865f0500004480227919a00002080115f00298480640801d5314fa24801a080004308000e514eba10084080356f011408807e0801c73000ca4802e180000d39474082ac08005a706e8c884462e249c002e0801471043b00802a47adec000208017f329e1a880060b3d5c001005cf640018080049300f7d4801425550c0024080036d1d49a4806a080ff8b001158800e08f5f4005e0801ab104bb70800609f6f4300000c8038084cd630001cc80300812ea7000464801e0800c419e7fb8808e080349d0015cc804402068c00280809073006bdc81d0191e7c00524142a0004e10ec0c000c08316fd000174801e051e100044087b4c7000088800c080022302e51081cc080013700d2a884820207040006080a3010083388010080042702b458807a039674001c05add400020808143000e18805208004b10b919c800e080319f000f38802a08356110001548004080020b025eb480146b5e74000a,
  0x763a3800101753f8007e031ac400da0800089db8978825265107c001608018c703a1e880120802fed006624803233b320001c08003c7327468804401ad2000100815a55000180804e320c7c003c0cb5bc008c0496e4004ece0e2800ae0428e40198080062f003ab480e8080059900669c80060802ea3038c70802009400cf000010800a0ee17c00060800737bebe708038041a80003a080065b00dcec80120800107054a3880a276a334003e058bb801b40fbf4000bc08003970185788006305dbc005402148400be034e7800605e2a380114080164507d910818e08958130000a4816803434c009c07fa7401b40800d810c510c806c08001510b6b44800208001df02a6e8800408027a7001ec0807805d6f0001e170724001a2af26000044a7dc8001401c21000240800b1b0076e8801c08007570cc87080b6,
  0x8008dd042fc480660801505369f10809aa0e4a400960800133080042502fa9100420800b7b145bfc801408009ad8ad7cc800a1dceb0008008001b70323b08046083982700024c807408007132db32c804604df10001e08000df04dc34801a7ee920002805a5d00054080c4c9000b88808c095e5210000108088080025143b3008054086f27b0000d8830eaa6554034c0800095095ba4800608024d7054588801808016930f2ce880240800c41005fa0800201b7ac001c099354015e08003a1005a28802848ad2800260800e8f03273480180e3a34003c081960f00031c82dc9b2f04001208010af1863c880060804c61012fec800408067e5001704801e08006cd39ccd880247cd1f00018ab684000f20800fa702a2e4847829de1c00fe62afb001140800655003608808e56edac003c020bd4002008037f300ad44802a047120003a0800cf109d49480242477c4004a08528fb0001d08024,
  0x8011c305c5a4803609fa945000018805608002e30572cc828e080d559003590803a1000059c9930c80aa23b3d800a008a4f8004e1c689c00b60801e4f000be0819c080546d012768825a0801e13007cf4805a0867abf0000808040080011903bd00800208019fd0bda9c804608002775c9130802c08051d3001a4880c644107c0064ad38140014080410b01083480160c381000189d77c0002a080370700738c8036176b80000e13f3b400220800c5b8fc2e0802607cf9c011a2aa66000ee0802c59003f0c80323e54e0040608001d33caadc840a080366d000a40802204d2a40002081048d0023c88016044a24000c084736900008480446301fc000c03251c000a01da00007e08000b31a5194805c080244300e1ac801e31e490003409e7f6d000018801a153c7c001c100c74001802d114001e0939069000030801a0800d01036f6480640804219013134802c,
  0x7dd6c0038080bfcf0019cc81da080206302c2c081ec0c4e2800780802ccf04d96882100800f59159bc8827039cfb8004c08000efc1d6a08054063d980006080157f001adc806608080650001e080180800101080011937da3100240befc8005008016a9000fc8801808dfe8000a08001a5043cbc800802466400280805441000894806c1383b401760804f630034608024080263b00cff8801c02646000240801877002ad8801a03eabc001c0c2e44003e080326f00b1d0805e08000df01407c800e28961801f00800359009fa8809c080006d08001af308f41002a080bd9b00015c80960216c00114039d0801a60801d9f00931c8276065fe00004080040700451880360808eeb0001ec8036080036d0b2800803c08002bd1af6b8800210dc84003629d1b80054080afcf0076f080789d4f8000280800295005f7080e608052090038bc807e0811359000718801699d464004e0800eef1b1e60801e,
  0x525f0001e080959f00d02c8090033624008a01a4000084047cb80012080009d01b3b4804a1906c000760801aab0041c4804e08001f708002f90072d9002c04ad2000367dbba4004c02cf34007e08000970800119030a21002008018c70108a0803c0800c8307c828802a0842023000134808a0846ae7000040805a02eec407a808027c100c3cc803808014590045f4800adc276800387d13f80088079d88003222da94001e880748005857ae480002080141b064834803c0e7e140012080b8af0006f880040801115056ac080781a09d00024a9f0f8000608004cf02052c80600800043080013d04d79d00260982843000010801654edcc002a08001330e02b0801244a00c001208001af0146288054080032907188080260f481c006c080d6c7000184801602a3f0002608016d3000ff4809a32f9d0001e08137c500084c807476e1c4000c0800065146b948148,
  0x8011c501f2d88036466b0c0048080b903005e748002080078d003e38801c0802e57004470805a080011b09a68c801e0bb08000504d90e00054083a8e30000e8800a0800fe9002c1c8018080002f077ff4800e0800251008c48803a080b4b50007bc801e0800955905358803c8335b0003c08025f9007968800cda74e0000c080008908000e5920c29001808000fb8164c8801809fd18500001882c62bb04402080d037400b608000d372aee083a602712c001e08030bf002e08809c080297500372080681da310002a0800e9500107c800a43ea68008c08676a3000050800a0806ae700021c802a0829a53000108801208021f1012d2c8062268240002e11928c00240803145022f7480a4026734002490982c00a208002a1a7835881b4b426a004d008035c30143c080900800125046de0813c9547c800360fe55c00a4080c0f100014c80180e49a40042080109d1ffe408022080132d04cf8c8006,
  0x2bec28004241485c0046665718001808d06c7000048804808005111c18f8802a01f95c006c5e9fd4002a093b28001483f560003005ed80004e4c020400d20362c00046080e5750019d48132081948f000210810a86306c0232080e747002d18806208004d5158f2480546bda94004c0800eef019e9c801409012df0000148054b35f7c00305c104400f6091888000a686184007408018ad007f0c8072850628000608374090007ac81aa0e17a800c605999c000a0809467000588802a02aabc003c08334c00860800905019d0080a80813753000cb080340392580096080bafd0005ac80180832e7500081c800c081b9fd0001a480a80800a8b00429c803608026c9004908823c080092b009fe0804208004bd01e10483de08003b910126081b601a81c0016080026503ef588012095ad7b00000c802c08002b3063c5c80460876c0000c,
  0x5b0e000d208003b30277a480ea0f06d803bc1e8390005204395c001ace3138009a0800db700b91c809607282800200807b2b004a68802e08004cdb60d3c803e03fbe00012020d1400460802c0f00a7d0817625f264007808297d100052480280800d8d04134c815808050710051c480409d55040066ccbb0801f40801f0f00a720804c08002094b93a880149730600004243f180008088f099000088806c610850008a6a97cc0022080024b08bed8809608028c100e24480b6d9370002386ee6b001c298e3d4004e0807a150002d080b612c74c003c02ece4001203ebe8009a083029f00006c806e7a8bf801ae0765cc0134c96a340100204894004204ea500006080099b7d067c80309935940014cc6644008e08000655762a0804808004fd3f02d082540ffad8003c08004090b1d70812c,
  0x80082102c380801e0310c4001808027ef00340c80104e096c00c20802bcd00f0d0804c0800557660fa8807808046c90008e880120800aa973c7dc80a40801391000c14805808004cf080afc8002032108002403c3800006080016f068b0c801008024f5015cfc8048080a24d00d5b480660804d0f004db8802408001d3131cd080500801ab9007850800a0800283023dfc801256b068007a0800445039724803a08fa52f00003080661230cc00120800dbd081180814c0818df7002788805404ec4002e2105394057608008dd00efb080a20283dc000a3a6de800140e1a30000c02c7f8001c0e9c400060080085f07aa00800c080092f012408802a08022390006e4800c036d8c00080800f170195bc802a07397800185abcf8000c0803821000f508052225c3c001e087024f0001508006080ac370001d480060f65e8002408046e5000a50802a08001c9021f54800608001af01ff508048,
  0x55f2b40092080652f0005a8800408001330ef3408006126d2c001a0403000018547690000a0a9788f00000c800e08009eb05bca080061c85e40082b3799000380826ddf0003a080366a4ffc002a022e20002299cef400321bee58006caa86a0001e081e547000f7c805208001af892800801e0801fd3078aec800804c934001e0868d23000148804808000e308c968800a0800ad90097d4805608044db04c88880b49946c002c40398180298d9a658009e051a7c025c02112c002c04aeb40016080547101ce3080680810d630009408018080035f0e1c70804201cb8c002208468df000138800c032730006661659c007a080003508000e5b35c110072084a7890000448010080457f0036848006080038f0097e0805a09720c0018080138b009cfc8038080095f6672a480e80801c2b0018cc83620806a9100e6f881083cc57803700818bdd000dc88044,
  0x930a200066083ac4f00057c81087f5ccc00380807d63000d04802e08000d301c2788014425b30007602051400200802b6d00643c80a808004a3003a64820a080cbb3000140804801e5b000700bec5000300808f83001290801e08015c12d879c80ba0810933001440808c0800d4f01395880163169ec0096100000bd89690817c0803b5301d128824c036d4001440800b570018f880462fb0a400800801d7b1b83d480362e63c0001035a2a00020080b119000260801c01f7e80008080253d00ecd88010515f28000e082830d000224800c23d124002204fe000012b085b40060c39c0c000c0804de100486c803c080018d0125ac8072078d6800aa091b6cf000034800a080051505cdc0803c080064105f53880080898a8006608000bf018f44803a046ba8048608003d1acaea4845608006d91f02c08014081561f00039880040806899011cd0800e23851c0004,
  0x3508ec001e2801e800840800649004650801e08000b3ac047c802cad64dc007c080224b000f9c8032c121c00018080875b000250800a07185c004808001a3804b04806208015050507c88046080e5a30002f4801a0a67d800721d1c7c00ee08030710093a882b2321e6402f0038ad402142191ec00e60ba47000887879e000f8080870002e08003a9297c54800801a83400060802b4b038948801008005276b1fd88036080064d97c524801a2fc6f8008a0805f09005a348012080061f0145008016047dcc002a202980003250d9f40042080b7350007a88018cd2538003a0800f4700183c809208006df616ff08088080074f00f6c081340800de70181a880460842df900039c822e0804db303255080e609f350500001480eeac5df802fc0804549000e5080100c1830005002edf0001e080762d000274800c08016d9262dd4800a08038710012488084,
  0x100001708000654a040d01380800815024bac809e79d0b0004e514c540064103fa400f20800ac14249d88040080f9a30019f8801a02d76c002208053e900cf90800e08012290209fc804216651000c605fb940088049224018cd853f400fe0470600004dd0a48005c0806193004520801208023950023e4837802577400f00277f4003a082d8e9000b28800602e4c401160831cc100068080a6080018d02a21c80720bfd30002a030b340026080a51100a090801c080048b2f9dd8800e038ec4001043f1ac002022555c0084080224f0536a480220800b9904aa9080145b5b18004208089ef000374806a9ca77001980803f3d008400801a080c4eb00171485e6639000005606971c005a2e58600030081d3870002c080700cb520005a130344003212063800a20cd5a4001208043c7003f2080160801b7f00237c8060,
  0x80cca300049080120805e450161d4810608020b1000900801e08050ef00c7a4803e080260f00d208801c086542f00003080629736dc0018080233301532c80760800ddb160950802658451c00360802e0d001bc8802e286734001e080927d0001e0804e0800e9b00140480980802f27029b9480be03e6e8006e5920cc005208d288030e08002cf0577ac804c4add14025a08001b1a7b5b080880a66e00042080445100309c800608008c324a3b0800833730000d23601f400100800eef016f2c803c3213e4000e0a07269000008805e823c74007a01e77800d60802c5701245c8002a0dd68003c0805b0f0007d0804e08323870001dc818002d4f40046080abf1000948805c080009d2883d0801ca00278025a08125f5001ef4805ea867c800380a0cd800040512100090081112b00135082f408002f9362e9880180800bf5003918801a01dd4c00e20ff7200042,
  0x333c4007608011470d2660802a0822069000654801808003b313857c80b0080044f007f94800403a6d400180d17fc00480df23c00081669c4007e08418cd00029880ba04d0440144080678500833c80a608084910023a080260801f0f003a7c804c0803b71027e948038085d92300006480940d9824025a080006108007e103f61100043d8e280042bb86cc003613f4b801e608113b70001a4801409e5eaf000014814e2103a8036c0801a17028f508008736a00005e08002870088ec80260800e4b0e2c488004080265301fad0802c08064a3000698801805f0f8002e4572e400aa7359f80040080ae59000738802008084f1000328801c01d7c000140833f29000158801c0479a0001402ca88005e08003010070d4824237a18801c0080406704aad88008b5232800420809e53000fc48012d55bc0004c0816d770000d88272081398700064480765808a80014,
  0x8012df001b8c80100803ec901f404804a0de2f0000669a78c0042080d981005f0080e808016390056d0804408002590800595009039000a9e3cac004a91b80000880806cb300e5b080c040a8b0003c04d7a80030080008308000ad6a0ba9009802250801fe080010f0800185190775004e025a3001f6025f1400c00372cc0090d4ea94008c08020e7000bbc8054080071f04ff3c80960800b3f004d78808ab1e4dc001c08066970002dc80a477111c01b008004e11adee4800a080239506cdb0810e01a55c001a080042708006230055010004080085d00388880620800d3f02db44800abd9ea00020080667d008d20806a09ed54000c08003f1009f8481e2030cb003fa100006b0f1ee4810a20c00800060800dfd001aec800608003d70872308046080121f00bbbc80c29e410000061410040034080006d08000a308e7ad0008081b1810000dc804608000ef0179d0801201d5bc0006322a40001a,
  0x8002bd156cc8802e0800e1703c4ec800c5f622c001e080314505c208800c1d9940003001a460002a0248f4002c07d714002208004690230d0801e6981cc0006080008908000bf030e29000cab0450000e0c3ebc002eb760d8000c061680001e08005fb0faaac8030080035908003b300ea25005a080013910e2d081047b9b98010e0d2e9c018a0d9e7800b008004195efee8804e08007e100af1c8004ce53a4001e083d285000138802a397a7c00060811c3b000438801e08002ef0f945c80c6082f47f00021080980800a7b01a860805ec74334000e18a5f8000608021c1001d848072084a7c500008880280800065067698804a144134000a08003010563a0801a08022db003d248258080149903ce448480080100f080ffc801c09d7dc002a03ac5000a2080b01b00015c803e080296f097d50818a1e402c001a0a57d83000008800a088e0c00300280a40038,
  0x20138001208005db14eb2c800a0804955000600801e0800a7f0016a4801a11cb30001e3bcc3c002a0801e7100230080186225b0001c063e280084080006503b550801ad31314005a0507080082080c4cf001914805c0806467007844802a081d7a10000f880c6081bfe3001a8480fa080d0bd00019881ce07b81c003808b808b000014804608076df013380826429479802dc0800049218a00805607402c005a08014a100b4a080300801b3b00b24080c008002f5017840803403cfa8001201e744005a08001d3052f808066303c9c0006080f88001a080063d03e36c8012080201d09c4708016218274002c08021af01cccc80180f6ab40006080015d571030807c08032ed000738801402b79000700801d3f001290806806344001ce08044bf003584814435a57404568c3dd000100359d0000808009fd1292c080701dc9a0000e08057070252ac801e,
  0x59b6c400100801df507cb548002082b17b000208801601e174001e0abd80000608200470000cc8096026ec8000c070170000c0807267000948808c080035f04a8008184073b1803380705c80036776dc4043208000ef0474088046021c84001a05aec80022024654001a278680000408001af057d98800802109800a01af1a8000c088d81b000030806e08013ed2a3cec804608437b10000a8800c080490d004b30802c0801697194a58802e080020b0191ac801a060f680090727e68004608011d1006a44806e41bee0000602b624001608005d10fb1488030080ecf5000168804805bbd800022c8994003c9edae40010201b4c00c8081018100553c8184080007f02c37c805a080057721861080060800a1300597c805608001cd0153388054080b91d00197081c6d2b0940444aeefac00e462af3c000e0801e8907cbe880c0,
  0x51d61000280801e0102f8e0803c0805d55009cd8803091d4a800120801b9100105c80d21a7240002c080033d0079e8801c08016d9019230804802fbe0027c1ba03803ae0f6b1c0134bdd6dc00ac0800c9d703c44800e080035b00ef508030080321500067080840a6b98003008004cd00af888028080051b00dc38816804f158004808001e7053cb88014062d10001208001cd044e3c802406df940018041d2c000608375ef00005880f60800b2302de3c800419ce3c003e0800727003278803c0800f3100c940800408045c70010f8800608310c300021c80080806d0d0006bc80400800e21001bb48030c5088c0302087039d00002883902600180084080401b0010f081fe080db670002fc8046c8f7d80042080aea70001a4802c05d8d400885cf2ec002a170f8800786db3780014355030001e0f9ff400480803983017fe4804e03ed38001e,
  0xa6ec2c003c7231dc000a080307d001bc080a40a16f5900000881c80c5d8801420801aad143ebc803e0800bc307cbf8800a023cc400240807885006abc802a0800577003d68805c0806d2700128080100c7260000ea36924001208477b9000320849241ec7c001e08000c1080042d029cc100181009d0001208c1d4000a098bdbf000018805c0309a0001e168344004c02f184005c0d3cf4000c08020fb0036f480040800d8d001fd481bc0bc244004e0800be100ee2080441892a80090322d180030dc3d18003608010c100e20c804e08168bb00191080844f00b800460fd3bc00541d08d40006084bfa300037880420808ec700279c803e0eea6800dc080832d006a5084ac199328005a242e0400105fb76400620876b230000e080960800a6f23fa74808ed5c3a8001a080052f2929948018086d1270001b480960801ec5022208806c,
  0x85d6730000b4800c08625a300008480064eab78004a08077ef006e5c80e40802b4b00e3bc80460ce1300014846db8000408002d7006e408060080024b00c300801e080b417003624801e081a465000258802607cbf40006034a90000a080663b004b24800e080006108001e702e601009a0815295001c8c803c08a0bcb0000cc803008000d305f67c8336215748003c11d270003808015d7275aa0804608014e30013d4805c080c3710012ac829e2a26a0010e026ebc000e0800107018188802e0908a0900003c817408000e90800239057e3500422748600020080015d088220806c190148009a0d967400262c4bd8003008002510234c88024080e14f001a60801e3714740006023ac8002231d04c0074080abc1006f04801805854400181012640022067f08008c3919f0003c97d518007e0800bcf0023a48048084f03f0001f4801808017090016dc800608026810014f08012,
  0x5daa800360500cc00120800dff0031d8801808005ab0028b880820fcf2400a416f294001010d73c006812d99c00160801a35062d908020072bb000100d383000c82a7dc001000e2bc00366260d8401400804ec101f6cc80040800d01027a14817c0bda70d00000480ea03dca0018408009e3070878800e07bc4c001008000c57070c4803c0801acf0008ac800c080e48f00066c807a0801f1b0d9b088006081fd3b0008fc819c08000c728a16c80320807d1b00029080300cd190000a04b6cc0044564bb400e208038a702dd50800605eca4002c08013f301cc2480060800599011080801608003d7006954806e08002c501a94880a82276f80028082d15d0000788002679eec0082bc3cd000f80801ebb03a8e0820a0bb09ad000004802e0800eb1002f10809808000df080013302fbc103180800bb7002b30828608751370000548056255688001e7deb940010,
  0x802291050088805ca01950006608b5e8f00007c80160849e4700004880bc080078d0a09c0802a220ffc0240082afbf00006481fe0800d0100127080540be79800300808423008968800a080130d011c348078095913f00000c8006082825f0003a880240805fd500c9f08068193640002e0803fdd002f7c80500215ec0006080024b4a5b28802832f6b8001208010fd144ef480e002fe6c00d00800c6d0017ac802a08005e774163080060802e3901b45c8006080144d0747a8806e2f7dcc0022081c0e10001c880de01a9dc00cc080c14900498c80c608006df0468188632445c94000a08017bf00a80080380727d00004cea1c800063477fc001408034570026a4801e079b9800d02502a8006e363f74002a06f8c800040800b5701b5408018080202d009c3080500800a210023b0803408006ad007c98807e080003d08000ef2a22a5001408000d309ce148016036888006e08033c10075748042,
  0x1d23bc003c080283f0030e4803c0800aed3b15f4808a08001b1011418801202052c00200c097c0016080082902e8a8801e0801945002e8c805a140ad800204bd508001c080e61b00648080020fc6bc001e0805671001fc0804618dcd400921dddf000ca04d8ec002402e74c003809512c0030bb18c400881b1794004a01afc002bc0bb2a8003012b628003c080017b353e5080f018231000800493f0019c080036d0800679004a8903c008000a3031308800805c588007c094ed95000030802408009ad01972880320806a8d000304802e080028d02053880500807a5900033880360d81cc0006bdb27000460806217023e1480120806521002e8080500801e13016e2080120801c33004de4808401f8dc002827bff4001e08016d3000e28801228cc7402ba080285b0878b0800a0801471001254802c05098c008408a9ac009a,
  0x8000fb080017f128cd10002020c0c000a080020b381e28801a0800ac10033f4805e08015f7021618800808022ed0bff98802a093e240018091ca0d00001c804c080642b0031448026043450000a388b84001408100ab00056c800a080006b043c20802a07e0fc00c208f3c8006044753802880805c0500b63881d408004632e5310825811bde0000a08002a1042c0c801208022e500190882de08003d702845c80840ed854003c082e19f000194801c401acc00122aec70001208163810002f4800c06a6bc002a0812e2f000d808048080016f26973080560839709000064803622ff58001808008f50027e8809a08111fb000204803002682c003cb8c89c015808024cb0077fc803608007ed011d80802e72e16c001a31abf00018028fc0002208002c50054cc801870eb6400123c74b807e20815db70001ac8096080f7bb0006588004080a3b70001b0802a96bdb40030,
  0x810d9b000bac8038910dd4000408003f104c26c80060801e4f086da8801ec295d4004e2ebba0000c0238980018044a7800243a6bf0002a8e01f4003c0800e090013a4800808b8bc1000014803a08000fb080041b01a94100560800e7536001485b208010c9006a3082a6080312d00053c804608003f512c438801e080089b0688bc804809006c000602970000ae0ccfcc002a080112d131610802408008bf015c48804e080551b000f6c803c07ce240006282df80032ba42f40022080249b02cdc08042080026908003fb007f5d00180800b99009ad4802c61c2ac0048081832f0000a480060801763031fd8800410a610000814408000064bd9240004080026b00ae84806e08207bb0003508466dde41c029a68991002223a21a400080803b1b006b2480ba08082450003f88018a29728002e6b40fc003208093110053388024080014b25175080347e0348003c,
  0x8ae7c00680bdaf40048080c77f0042a4801e60fa90005a291f1c02160803be30288d0850a051e5c01620801f7500b468801608018f50064148054132f0c00261e411800640800a6703099080060801697000a4480240801b3701c26c804e08011ab0076e0800c08062a5000948801e402a74007891401c0036cdec30000e06cbfc0006081b4b70015e881420801c8d00b874800209244c9000040801c0804a6b00dcc88084112680004421dce80094059d90000e15850c003a08006654e8f408014080011b08002570fe039000408007510029d080ba0800c910042cc80202476fc0114327a7c02640805a950002e48414085d3dd00003481fe04e8d800784c9d18000408214550001508018080006d0b53e0802a0747b4002608045f7009b808030080507100032080580d25d0000c08036370137b8805408212cf0003f0802c1211f80018059b180016,
  0x19b21c001e036dc80180085a8802545b3dc00060057e0000060801d990013c4801c08013f30054b4803c0803f37000ad4808c1e0cac003608032ad00a340801c0800f17013b7880024983d4003a080017505bb308032080032b0180c4804608000ef018ba080902403000018080135701cad0801408014592ae7c880480801ca30358b8800c080a1110008008166241f44001e080972b00610885dc3cce4000e0080013944978080a808229a3000070802808000df0447608012080189d00774c803208a894d000028801c080075517f3a0800e0cdb5fd0000048024080296500442c802a08061cd00d86880221ce3fc00500e90cc001808006a306760c8018d07e94007642934800e6cbed8c00160802da10015c0802a7b2db40036039d80001a092bf400222eb31801046ec500001050ec20005605916400361d8268009c0802f810005508022,
  0x80024b1d4b14800a08002932f589080200800935008e3080460800f2906983480f80800b2d50509c800608000490683d880ea7329d4065a127c0000ba1e6554001ebe9b50001808050030026e080040800557021cd880240385b0001a1735f4009408060bf003ef48006080035f6e6208803c08012710b5bf080240801a2300877880728852f400728b7160000608026270242dc80062886d8000c34527000423518f4003808002090ec0ec804c19e4d4006e778be8002204b51c004208007db87ca80800808014bd007ff080042ef5480024082aa190000608006080413500a4f480380801337082b2c800a0844d850000f080180804a1d01fb6080080d12f0008210bf9c002606e00001021a71f400b8c15a44009803889400400948e40078080c37f007a7c805a08020e703076880ae20828400083ae7c4004601a040004e,
  0x804897000354800c02e14c005a0802e7900f5d080bc080009701e718801e0f58dc01ae08006857e012081aa038f9400fe02a65002b008002690800371022fb101b00821857000090806208000e303ae94801c08cb4af00006c803608000df0b7ac8802601fcac000c080509300046c8024cedddc0016080001f082410810408028c100840880940800061080077303162100025661ac000a0468480036c45d440062c3b18800d898b25800100829341000858802c081d7890001108060080013301157080240800167080025101d3a901a80800f0b00fc4886d20800ce50aaa3c80121c61d0002a0838f6f00012c805c0809bbd0061b4801603109800620800db7067cc480060841ab30000b8800a09428b3000024801a080d8e9001e80804208065ad001cfc8070080266507ec2480f00801159008eec8012080006108000f1326479004412c3100036124aec0010553104000208179fb000a00800c20d0e80024202de0001e,
  0x8033a10006cc803e1137b00010080062b025dd080060800c25005a9c808a080236300bfd0807e08000490364a48498080a3d500017480aa09db1a1000010807e08021b301a66c8016084137b000048800c01ef30003c0e0ce800360800af154822c8020187144002a0820cdb000088801ca63560001e058c14002604fe28000c0801bbf011bc08028083e8790000f082300802149000cd0805a080100301681480520354780098080010708005030366e9009a091d287000024804a08020770d33c0803ccca078001c05ae100008c1948000c40805df1003678803c08000c72afd80804426baa80166aca90400c82bd66c02bc080443b00e0c48036080036d0a2a9880c6176e74007a08a4d8024cab3f20001608012bf000dec802c080384103eda4800664e8f000904daeb00028080074b084660801e089e70b00008480020ec4a00028080018d080033b00ab91000211f2640028,
  0xb3da4000a0800a93776d90801a0a783c00ca0537d800069c329400b03cbad400760801bc5021d50802a08002b3d6910480120801e0700dff8805010ac68001008033eb006078800c085064d0001e0801e0800f9520c13c8012080040f01aac0802a08012730451148050080616f00698c805808001b1191f3480fe08003ad0174a0800a08192d30012cc801e0801a7d06687080561164d4002a02dd7001720800de748bfac819a081ab810002a8804608055f3000a14804a080817d009b3884481a39e800080803481016e8881ec025ee00066ad0e8400460800c5b0418c8801208001cd0df05c8002087c40f000020800a041d5400920800b6528deb880544af3c000642d3528000c047fa0003008001c10800517021d810048041070006808050830225a0800c0804a7d004538803a080634f0030cc803e080c4f7000fc880460c3ce400aaa7d02801026adcb401080809b59000664810c,
  0xa9e14002e0809fb3000e2880500805315010f78800608021970017d48066080019900fd00805808020330289b0801e08035b700099c806e088a15d000118803a080179b14ecd480185e6d1c000c080464303f45c800608902150000f0801e080085dbc889c801403184400300829a01000464803608487d90001c080280800b1b52ccb0804e080005986075480c008e39dd00006c82ea08005db2d470084ec29f64800340800b51105540803c0800655003d688014af6ea000640801c131f498880120801e2f016e3c80680800dc92a095c8082068820003e031ff40040050dcc000c0802e3f01f284800e0a33d000ee09c30c0002080010d08001df0286310022087fe0100006c806e08843000d8087dab300008080042525b800665e9584008601ace00004a5c048000c08036b9003480808013b88000340a96c8006806248805be083bab3000074819e0801e8901f43080d20414d40024,
  0x8011ef09e610800808004ff080068500718100a2080009523bd748216084effb000070836008a88fb0000b082e808036f7000880802a08007c900911c802e0896cb30000f08054414a68001ebdc18c00322b4068002e080eb63001fa4801e0dabb000360800d130a845c80120d0920000609db3c001e666888001e033774005c08016eb00619480180800dab2dc5b4804008002a1018c0c803e080009d10a4c8802808001510611e88008080a7b1002888808e08004c70411cc801e080d211007bc080180811fc9003c90801e08000292157848026cdfd78003a08016b510a1e4805c21e9ec005208950f900004880b4082fa4100051080561b3884028c0805c890037d48048be5f6c038c83eea400240809b2f00747480240b035c0088082a71b0000b480f8086cb5f0000a4805a0ee720001605076c00360e3b08000e1a4b14001857124c0006089290008208005d1004d64826c,
  0x8150a70002d080620800233081c1c8084080033533a2d481fc0801381000dec8384080361101995c80de08053ef0080e8803269e434003a0800a7f00261081a064fd500154c1a088009cbb37d0004a0801c191eac34804e01d260000cb8ff18002208131ed00045c802408004cdd2552c801e0801505073d40801e081a9d5000e6480260816c99000158800c080099b038a20800608062410004c4801252bdd00022261e9400b60801127005ec080785f9bd000d60806ac901125c82fc0800a2106cb3c813208003553f3a88829e0800a67024084814c0800cc70018748094839b7400a40813b790007c4804608003a1007578804414c35000400800d8529403080060801da5013074803695e7b800060800ffb002d3c801e080006708000a3053251000808001df0800425028721006a0801c3d00168c80360800d2101bd20803210826c000608013eb005950802408000830a5b1880a204fec4005a066b90001089c6d000c0,
  0x80017f08002e3013e3d0092b3288800ca08011c3012ef4812808379d50001c480ae04bc6805f808058ff0184988008080010d018598802e01adcc005608000b50d7050802a0811e6f00019c80420804d4100ba08802e080010f02df848024080540d000834800c080011508001252128bd003e08005ab003140801e0620ec004008000c708001c1110fad001a09e6145000010801008008dd004830801251ea540096095760001862c97000480804d8d00d2608024065b0801ce70c38c014008002e77aa98c800608001a30197f080ba080265900b68c801039fe7c011aa6f96801e808057ef00fa2883ac87bf40000e5a71cc00101efb040008080d289000f34802a7880200036180d54004e0800503046a9880940800f4d00b130800c082c1350001c8806604101c001226bea8003208001b1080026b01be5d0006080beb70008788054928a30001608009a31f0254809e0800cb5068fa8804c08000b301971080c0,
  0x8000fb1af9d8806a0c8fdc000278d490002e08135fd0003e4800cb7e2ec004a02cf4801cc032fd00006080d76b00173480480802dc5017244801a2ce46001c8026d70022c2a14580030085d6ef0002288020080015d4c8da880120800329004a44805e08012293012d8807808001375f5ba88032084b6bf00011c80281155b400a808001af00bb4480547d3f7c00a42c557c020408011a504f0f4824003dc840046080002f5799008012081813d0000cc801808001b105775c8008064514008a1f1d080040080286100091880967b6504002016513c004064ea440066080007f0883b080b6080036d005aec8312237140005e0803b2104e99c8080086dbc007208000f1080014b012221000a77325c0012080006508005150561d90024080013d034aa080020801471110e7c8028080d1590060cc801413ab3c001608341590000a8803002cad8004a0813bdf00010c8064,
  0x831ee9000780800e81efcc000a083cfa30003f0801a17baec0040080572300c11480780777fc001214fce8007e8a87e4003e2e4870002271f874008608872e700004080180808be10039b0800c9dd4b8007e080275f0d44048022085a275000198802c1899a0005a080021d00cfa4801608022a3019500800e08001eb496694807603e928006c0800097080031303a3e100500800065080010103d18100300802f050007608054080e189000548802a08062270002d4829a0b1e9000cad70b8c01341fba1c00d608000a301933880060800dbd00a6a4803c5bea8c001208002f50053a08018084e71f000030806c0838ef1000078800288e59c001e0bf58800881869a8000c08001370101d0803e05078c00288ade0c007e080e933002fe88002081e3b90003ac80ee7714080122b6b9fc017e0802b69023f288122080030100b39c802a09dab0001e5c98f40066,
  0x47e7b400101116cc00660894900018080024106f780804e2f942400420801241012ba0800c0bd0d8004e0805d6d0174b480602bc0bc0074089fdbd00008c802a080034700697080c009bef0006a080013d08001610c6da50014080060d003e44801e08000890d24d880760800c8980ad5c82cc210b8402d40210b4007455f66c0162084c38500022082280800ae52767d080660801b59000a7c80120e38a00022048c6c0024080023b300714800e0800e5770151880100bf74800480ae708000c08008410120908054088fbbd000108800e67bcac003a51fe2800020f5f2c002e1a305800140b55d0005207aa6c0018116c94006e0800061077500808a04927c02380802d7100d58480200815c1300021481840800de50034bc834a08009c70ecce0803c0805e13015b7882bc080002b08002dd325bf100621233c4005408030df0013b480d00800dab087b348012,
  0x9f59b300000c8024080111502925c812e08000670277c08030209ea0001207ce94010008010f100a50c809c08002770312cc82d2081ac5f0005e082bc08047fb003ac880aa08002d708008ef005f7500580801b37066774806c08001b105ca3c80320ea8c800d608178c900222c80c60800259026d90802c0d44f8001808053ab015f28800a08016d3015abc80500807507000be48024050fa4001008016f9000fb48014c3e9840070080023302d1d480500800dbd001ebc8030031e5c005202e92000c04e9360009208000e9017aac80b40819b3d000ab485463d4d9800840803b1b00248080780800649002ab0802a080095902d9f4803c0800cf108d2b4800a07dc700078080605300b4c08078080015d049050800e12535c002e3a4e9800360800bcf01934480180f8dfc00021190480028514e780042085509300003c80200948c4002e080068500781880720a7de4017c023e040168,
  0x80062f0221a4802207ffc800082385e8001e0261c40054080c385001d6c800a82dfd0005005bed0000401d7a8004a0432d4008829d71401ce08016070019c8820c0800829201c10803a081802b000234830e080006b08000e3028901001c080033b023058802a080ba2b00057c805626dc98008a082d413000ae480484afa740046029748000292cb6c002e080065b05e2a8803c080570100e1c0806e08440c005a107b70004001bab0002a08a4a400080801bd700091c80ac1d63640018080ef950041c48086080125f19c85880fa02e854000208006cd118fc081c003a140006002ec80017c04f6480054080092b89db6080701b2700003654a71c02cc080164522717c80d6080570b001050800e05b28c004808051110003f48028159594001a08023ad0006e0800a080024b080035900b8ed0020080065b00271480120378e80022,
  0x805dd70072fc8036080009d080050905166100240807d9f004488803808004a300d408805e4213ec001825320c006e6b9120004c1e48780006080118103ee2c803008003d10b382c802a080052f026ef8802a08337c0030198e9403f2080057701b2b085280837f610000a0801205194c00780bbf0c000608020ab011ec08076080457f00033c801408171770000a4807603b4c0003c080071f1da5888018080016fdc1ad88006080122b463d7c800808064270004cc8034091dac000e803fd800040823837000510803c294cd8003801f598003c080153d0017b08028369b40006c08069a30007988044463520000a08199d500012c803c080386f001eb480182ce01400261b0f3800522598e404ce0265680324090003900003081d6080028709a2ec802a968e30007618afbc000e157a18000a442a0400740801f9d002084804c080029500d17c802c,
  0x245e002ec04b13801e20800cb3005884801254e5600034787ff8002a080095509dc5c800201cd20002e08009f7d568948014078adc006c08004e105f584802808444190002ac80541bbe2c002a0bf8c8004e72231c004e080085d03a200800e0800833002df4803608049e7000cc8808420c15000643e7498002006f7d800248136a0000a080a6f700bc6480204c700c03780801c4f00111485a60800fd3005bf0803c080b32d001778800a08002f5022494805a62dff00014079f28003a20dfe400148c6ddc001008018b900116480680450f4002808015430f408c800c0809e870070ec80120e40f0000c1127880006367d4c0002080a2430012c8801e56117c002e0800aed009b1080c008002c50d2690802a080ba7f005844801a2aa108002e05e20c007e0800029080004f09a6510066257004000608154ab001f088006,
  0x85819300004080b808004fd03861082520810a030001bc8050d3fda403cc0800443030434818c0f08fc001c37c79400480da64c001e432c18003208029c300652c8046031d580036080001d59f4e4800801b8d400d808002a1022d5480c408003d11f2e64802c05dc4c00423dd558007e08000fb0306c480ca088a2b100013881be0822e170006ac806408001b101bc3c8018080064d057354800c371c7c00800805179000acc81cc080d50d0007ec803c0800aa9001c8c800c080ab05004dac805a085fe13000060847c0804f19006398800a08006a10f7824803e587e780018032098007024a7e800260800d0f00e74c80160b991000780b8920000e0806ebf001f9c80303b7b0c0028067914016a0800737002cc080120803e8700106c83cc080804b00124c8040703c74003c080b9390071f480660800137080050b01be41001e08010c94d6f34801e624af800a80804bdf000318814c,
  0x8013f3010480804e28a2c4042002df7c00900b8629900000480e803a65c001808013df07bd8c806003b6ac000608016d3000d988048025f98003e08083e90004cc80820800a852c13188024d34be0005408d2b800080eeee8003a08003e50044ac800808001eb00fbe4800c0aabf4005a28a578007005f41800800800a670c7e98800a2457840008084e41b00011c80640807735001aac80020cf0f8029e0801aa70e33dc817a23e9c8034a08038b700132481244e0a2c000c99c0fc009208008e123dd408034080f8630065288032024a1c0024080016100cdf480820804eb5027c48800e0802f7501121c806a08004490072488020080098f0160a880280804819000348803c08025190179d0802c0800f29020ca880360b7b5400cc0b9ca5500000480a606b538001808003df161298800c02f34000bc0811d3b0002c8800a253044003e0d3048003c,
  0x8041110054e080900800071070a00800c080017f080041b00c2c9003a0800af100737480380803383002b9480ae01db48001c08001bb0098d08176167aac002808020fb050e5c800eba1988009c3da620001c06c738001a04b2a4000c035cb40040080112d09977480241c64340014088cac027a0801ca3002e98825808006cd194058801a0c8b040082080007f01df10837e080058119b9e48036047238002c0ec5d0003c3e1c8800a20411bc009408006b9005634800c0801aad0088748044269554004c08056e700264c800e1b5488006603844c004008018eb017c0480560806a4b0061608036081c69300022c8042082fb630000708006ddbd3c001c08000c17135448014027ecc005408010b10036a480e47b6e5c02ce091ad3900001880185366580044080a26b0011808034080118d2fafd88038080052f044038801e0714d400460802c69056fa080b0,
  0x3cd540028241734007408a0c73000044802eb00d780014080010d058f60802e0801f4b005dfc800232f980004c08d7dc7000048826c88b6b00054550bf8005222de14000801b1f402680801efd00665480060808cb10001c88038056f18002207a25c001a6577f0000c084ec2f0003b8801c08005811eb5e0805a0802dd3000c6c804a323f18002e21aa3400a8020964028a06e8a801d80a5bb8002a0667d400265312180040092d180038081285d000988805202c5d400a80801afb003804805a1576b0000208042d301148c8048080db2300182c80b40809a25001d148060080a02100017c801c08019c704b9b4801826fc040044080d8f5000244802a0807a6500725080ca8b460401e6124e9005be0856d5f0000b4802002e924002e050ad8004a59170c000c0801ae3003a54801c08009d900606c801a,
  0x99c570008035a0b0004c6c3438007a0803d4300e3bc801808671c006c0800dcd002b7c80060800ac10515f0801e0800dd515e224805408009590e5654800cdde42c000a080526d00d740803c0804115003738804e080159702fff48002592c88005a72e89c006a080036d2911208018091a3c5000030801e08e76400ae081437d000138801e01b054000e022c0001ae080006d488a8480741278c400220800da3008268806007d32800388e1108005ab8b2cc063a098be0001a08770b70000448028466dac0012080124100a36880a80800a81165dc88036cb079c000e095b01b0000208006bdefe400100478740032023690002a08005cf0092e4800a181db800480b0c88000e077adc005a08077ad0009b881900836cf500067880e6080955f00061c81ce42e140002246c59c0018080030501e7a4812c684144002c,
  0x9bbc9400a2030598019c0400e00050080413b02c00080280800a4900189080141a40f8000a2390ac00024d1650006c0800abd28c118804c083f38f00060080b0b6c660002208002593577ec80e0080312d00185c800a0dc87800480800d1300910881140469b002700800653022ad080e008026c300e6b0802409d6de500000880062b208c0018080184d012b5c8172052f380440428cd8000c08022a30021b0803c0813b2b002f48804208008bd3886dc802a121ae00010086a3210000c0800c0800029080003d0dba39004a02d03400223ced9000020800ad9002e54801e080089f071570801e0799b40016081359b0002b8802008012c10417288018082630500024880060c5d4ab000004801c092e2c0044080078b1e7b5c8030073aec000406a14c006c08046090043bc81f4025b5c026a0800745005a708034080017b080018d0902b9042808000c7034bb8802e0807183001a048036,
  0xaf6938017a4e85ec0188080080f01e07c80281fa394000608010c123962880020800e9b04242480a202b18000a0080039708004070048c10114080026b040e4880a40a0487700001084fcba5388000c3f8640000c080097109c6d880080258f8006c080c0f10008c0803002b720000a422a3c0002080ad530012e8802a089ef8700004c804c578acc01581ff93400060803541002a208034082647d000ac8800808013c300afa880040d4be0006214c74c005e080011903996080c8037e7002400812193002f30801c06991802000800ceb001fb8808461c990006c080c635000b68800a080fb7d00021c802a0811e3d0002108032054c1c001608000c104788080fe49f60c023238766001d008131e3001d808090cadf2000180ddcb000160a90140012080037300cba08048080ec290005108042027a74008a085968000c08001eb00b9a08242,
  0x83e2a30000f0800225fa7400b2080078b00a84884d02e373804240716a000c0c4c260002c0814c110007e880480800d8b2a258880120c96c0f00000480182762cc000c01cf94009c0805aa900292c8018081103b0001ac802e08010fd03b9e880080800f5328f478808203b9c4000c0809c67005eec801201ff98001a080336704204c8078081357f002a5c8028080096b00e34c80300cf9fc001a08006a3008030801008016e104d9d0809008187f70002708018080007f054480808c0800d3d04ab48810c514b90018e0800565005f6c802258cad0006e52d9e401180805363017514810a0801445005710827a0230ac00ce08007550086c0807008001b706b760804a09c0bc013208d3453000028806c0802291005dd0801008000d308001e70401110006024f5400a2cbeb600002056abc001c247b840012080051b0099c0800ecdbb5c0024080011908002cf023a65007c0800bfb4dc55c801e,
  0x780800106a97a54011608141d300012886785221d8001008002ab08005bf00ecb9000e0809469005d048030087df2100004c803c0805cd700388c8034b2e9b4004e08000df020f4080380800af100577080460806719024b34804209c84000742b3a1800281d3b98003208001e721a73c805808007610d191c802001e884000a08002230268e0800c08053e9000be880f208790cd00007c80ea1a147000405d6ed0008a559a4c017a121908006e08033ad00372485ec0805227034fa480120807057000450802a06c8ac003c1eb634005636f9e8010c08000f10820e081887ac150000a08011c500189c800e8c8ea0000a50af9c0012086fe450000a8802608002572a6fd4801e04eca0000c06b8d8001c080002b933c30800e080b6090014ec801208023bf0053908034080795d009af8801218e7cc003e1cd228000a08020e70194dc8036080d1bd005c88800c,
  0x28a34006c1a5d1c006e08004cf0faa908088080061f0082e08086429704000608012410010a880540800ec30cf86080103345c0001a654e8c00100242ac005406918c0038021a0c000c224af4001e50ae000012080006708003fb05be65005e023760001e028aac0018244c8c004808099cd0002948002275120001e027fd4006408034c900d80c8228b4a164048e0800c25043f308076080e419001b9c80783d884c002028beb40036081c24f000538800a0800f175c1504803c08029e305bf148024089d64f0000b4804a08004ff00d3c0820408001d300d138809a25374c00080eaa94000c0810e8900013c803a0800251008718805004a108001e0800301017f748006068300000acaa0dc00689fc32c004614049000ba0801ca3009084804208009fd016ab88116080f30b00010c803c08000fb049fc4806401e9540056,
  0x80d0e700090c805008e787d00005c803c02540c006401a22c003608d2101000018802a080007f08003590f1e25000808190c10005bc80a00803b030304ec8078040974005608097eb000218804008001fd0800355032e69000c0800e5900c96081340815dd900032880a20e53dc00a683ca48005a04446c00843c4b8401460314e001fe4eaacc00460f93d8002a0f0654003c9b55b400180fc65400562350f0008e028c74007e08016c328dfb8800c468c000018080222b061f5080a4060fe8019e080e6f30004b48046cb4b40006e1e32ec009c0800af30087f480040220bc006208002cf01bda081b0029f80000a12bba4001e068c1000301ff5900018758d6000500ba500055608018df01737c808c029d4c00b408ded7b0000148016080009d080015101a2f9000c0800137014bb080122b539c0012895a580072,
  0x80c93d0001b0805a0c61440014186b5c00100800f2502a3fc805a847140011c4a1a880288087dc0f00002882747a31f00042080120d08e58480120802417004c088014076cc00042142dcc002a0800607069f28801c081aa8f0000908036239a0c00920800f95060560803410a0b800f2080f80500099481d408001d3069e74800c20782c001c08103a30001a4800c0808fad001f74801e0802ec30050b8804293f354001863c6fc00200800ed500ded4801c0800c9d56592c80480817549000d8c80a8020b2c0048080188502f3ac800e86eb5000040804e4f00097880d2d088dc0038080051700877c808833fdbc01700834ed70000d483c00800b5d62e18c801c08000c5039abc8072080085d01a4a8804205f85c005a059b50006c01c93800021e8534006c086646900013c801010d82c009208005ab00cc3881200f663800f60804c1502923c8004,
  0x800a7578c43080240800773034a988054080247d02a020816810000170f4f9081f60d5354000e0696f8001e08001330229c4821020309c00a004b594006006978c003608001c900aec08020080170f00388081180804c7f00135080260800c7705856480460244f8001e08027d1001014802a16b8580018080928d000af8805601c844011e02a990010408004bd080051700af7900308ee41800e808153c5002f5880de08022e1037b6c805003d6340124200eec00e6213a2800060801f49019744808208001013cc558804e5fcb14000c6597e40090080388f00057c802c08139b50000bc800a0806c190011b8809808095270076e8809a32285402e4080023b08003b9008bcd023a037c18010808003fd01f1d88018341f18001c03cb40001803ea90003c080001f0a3c6880720800511882054806e080295d01b2a880180800257bb4488808245c3840012080008301ef008048,
  0x38dff00012081951700099c801208016e50bd0a8807275282c000c64aa9c01980800ac1030edc80422e8918000c0802dc700096080140802d65009268801c080058147ee008078048a50003208038c5026c248018080049d2ba02c80ba08007d3028aa882a0080f743000ed88360083bdd90003b88028152a180044081f7f30000b0804c123df80192082667b00038480620a27363000010800c0b5b58003a02b59c0002080eacb000460805208037ab002dfc80240828240084c08c1c00620801fd3000e688138080747b0002f8808e0c83dc0030080376100549c803c08006fb0053ac800218c20000a63ae8f4001e0808cc50007988024081ba7f00009080727967dc002409bcf40018a319dc009008014b100f504806c080043f1f0af4841016781c000405bbcc00081b8854004e01ec580016080099b004d04800c080b4c7000a7480440802d1f01396c80f6,
  0x1a5b140028080127900957c807408037c9000b6c807022ef84029608000fb10f85885aa08002a50f6d2c801a0803fdd002e708078291b60007008000c10f30c0805ad44054002009e65c003408dc6c001e08000950337f880241ef1e0003eb7b3cc0088080017f0a7334801e0f4db8002a084b4670003fc80320804d270227e0800408005ab080089f002fe9001410109000280800067073860805a01fd340018065f9400e607c4300010080024b0800313010fb1000e1a0eac000c17861c010e01d7400016080202900dbb4805a08000a701f320807403c1a801aa210d0c010828cbdc02a008002b300952482dc01e824013208095050005f8802406e4d000400802ba302e830800c081853b000ac8802a084217f00057c80140c3c04004c11e2cc0006080025f032358805608004a91a9bf48028080092300dfd4803608166c10028b080060803d97011724802a,
  0x91604500002c801008002d7c5405480c054957c00f843018400160fe898001a08117d100079c800a080bdbb009c30804a080a463000b74806009c5ec012401bc9c0054062de4000608001330cc600803602310c0036080048b08008230047e90098063998000c01b2200048080408701ea7080040800c2f0036188104080139138d1c0800c0818757001b08801e08007d30a6aa4801c08002ef02426480fe08001f3116a58800a0ab8f406a20800a4900c4e0803608001eb0d953c8030c1062c0060390ce400320801763000d3080063310fc009a080add100021080023436540046080035f0c9360804e099c2c7000024800627c1380042080006d17037c81d0080028d0348ac80048aaaf4003810be3c0040080007102b35c8018039aec0008080044500af6480ae01a14000ee080322900183c80022313200046080bfe1000204806286261000100802ce3014970804a,
  0x8146e90001d4804e49afd0000c23cd180014099cb13000010803a080202d0758ac8008025f1c00120bb478003408031db06ea00800c0802531000a98806c08000fb080025101bd51000e08010fd08b12c8028081cb4900129c80564e0458005a09cbd9f000014800c080010d080015b0174ad01fe08001a3126610809428093800ae080ebd500077481620800e6b0039488200080406d000c0880de0803b7b000e2c80c40800053080008b1e10bd016ec35d780036763d04003e16b020004e08013af003f44811e0800ac1002fb8803208643db000094803a125c1000bc524a6800d0080b04b0023e8802c08dcca90000408034105fa8007238d2ac0056573458004c0805aa3006db08002080055d01475c802e080015d073770800c31cf68008c080041b2e81a0806c0481d8007008001f3296d78806889058806c008006d3012968800a0c0d44000c0801505022bfc805a13cb7800060800d4f08b614802c,
  0x801565070564800a080015b080026903cd510006080062b91c5848006080146b001f68802608b56db00001c8048080145927b104807cb1531c010808048190004a48128081d56700197c825639afc8026008009050051b88028080349d043788800e08018eb0103548030080052f0bc4a48006080e9ef001ac08052355b9c007a6c87f8008208065c500114c80080673cc006408010871129d4803608002390800509009ea1006e0800dd502e13c82ce95bbd80050082fe6100005880100934c800aa0c6780100000480340802be70768cc8032220e9800160bd5dc0030564834003c0801e2f03e094803e080187d001628805a030ba4006a080019116b6008032b8f9cc005e093de00014080a1ad001358800ccccee0003a08004bd086d9c80da0800eb1041668804e4c5ca404e4080055d010644801e286518000c08000d30147c080200843423000380809a080102b00135c80e009c6b2f00001c820439b12c004c,
  0x80016f382a70805a080077900c24c8068087fd9900002c8006083d84f0000a080180295f000540804be9026de8809608012bf010f64812c0842e63000164800c1d1f8c07002670cc0038080017b0a462480180806901000ca4802e01b5100038080074b1981408010080004340b5a080089299f000ba098ce7500001c80640801da502ea1c800845aec40006233498002408062170010d080100801b59011670804a080d4f9005f6c801c09738c0024080546d0007d480720801cf3002dd8802a080363b0008f48056080064d164e788036225824001e0809b6f007310802e20457c0054080b7f50004a4813208094c3003408834209132c049a096c823000010805a90e59c006a080052f0c7cc8802a0800061083874801203a650000e080122b004694802808011f509cf2480200808d5b00073c8072d4b900000404e678001e080103d52f1648032080042d037838807808aaec7000038800c0bb9100036,
  0x5913c004490906400040dea74001e080ecf30001808024600c18001e08024df002fdc801e0800047043ec0801e080050b013c5c808c081acdd000d64801e7b6b9000061e1ccc002208020330b0e208060100000b2b0e60810a08001910226b480840802fab000a0c8070080019908001f700bcdd01da082338f000ed0800e08072e30018148078165cac0030d2a85c0036080856f003358801e7ffd84002208404e90000d8800203019c0052080011b080082300fcf1003c73f6c800600974a31000018816e07e78c04b014bee4003c08b547100005480120812dd500042080b40c3a38006c07152000023d501400480824d75000d6c80240b302400ae080079f26bcd8804208379f30000dc808a100003b521b70801e0801933002e24807806922c001802a61c00161e7d5800120803a310219cc80f0a091f400480240b4000e081d88002a080147500305c800a,
  0x8044a5000e7480cc08017f500454481d40802a73000c6480640800ffb002f648030081bb9f001c5c802c08018ad004124801803164c001608001d305c9b8801401c25000d0121530006608072cd000654802a08016972fabd0801e080e92d0002ac803c1f86fc005c01dd14009a1dfc70006001b8d000080801e3d07522080be1e264c00380d2124002811d2c4002a30000039b1ef0c08c0800a8107c1c8803405bbf00008214d00002aa92e5c01f60800151059f4083120800cbb0dae44801408087c50017d4803a080006b08000c51944010066025a9400441894f40484618d2c0026aba118000a1f4e8c000808001c973f9c48030157a74000a0654c0003202e3540018ad2bbc002a080db1d000c88800a080060d033d1480320811d250001a0809434fd580014024f50002a02a8cc0088bb57ec032a0e3d780186,
  0x800f3116308481388267fc027632b040005206a17c00c60804ec1003b108144832fc8026a086ce11000084800852c84400480f395c001208005c90dc690804808029110d472080340800419080067f0049c90056b6042c001c1c9e6c006e9557d80004089cb63000030804e06d68c0080534e24001e0be048000a0800137191eec80480800abd1afd9c80a218f450037a32581c00ca206cb8008c32d950003a09669c005cd7bcf4006a07deb0005425cdb802f4060cc0000c821448006e080098f0032bc800628aa40004204930c002208009a32c9a7880140803a790006d0800608061790183c4800407c10400c808012cd0023cc811a080121f3b7ce880040805c6f000b70801e1a238c009cb8590c0020083f24d00020c8016080a6e7003e70805619a014012c0a40ec007608394670001208386,
  0x801c7301b35c80400370d4005c2719ac006c11a19c007608003352f0f58800803e368005e0811d65000ef480240815bff00063c83ba080009d1ad000804808017d5095d9080da0737cc00a03a4a3c004e0497a00044080a10f004cd88072543124009408009f7002184810897a5ec027c0806d31000fb4802608000b53d79988022093b91700000c801a08006cd5bf480800a080ba550022a480200808209000d34806608000c71bf820803008000ef0be000800c01da98001e08047e101d5648058a864d40080460414007813167401901f97f401080b625c0128107e34008408003f10196cc80fc33622c0168081399100014c8070081637500036c801808039dd003e7c80a20803a870018d881040800a610f4ba08022080a8c100b97c80080810fa3000134803a08013d505d048800808002cf00d0a88018080138b013838801202bf8400ac08013f3001e8480b40802ce900072c80ec,
  0x41758006608380fb0003bc80a0080316d006b7c80145de27c00b217052002e42e826801fc080069d06c120802c93f5c8004c080b599002af080202113d0000a0802a2f0465b480320a2008001c162000005608015d70116e480040860755000204803210b9f80096331b8c01920802cb7007238800a080285d066fe480a8758db400360801a6b017cb8804808046d5000d6881760d5bcc015a0897ee900001880604a08080032094c6400160807d7500100880563921bc001e0803605031820800c083d18d0001188048081daa30007188024044dd00024a10e5800b8080095504eee8803808011d10010588478081731100109881c4385f90002a0832d8500056c8028037704008c13852400100812fc10005ac80180f8ba4005c0800d2d001f3c804e2ade5000700800fa301aeb0801402c5a80018080529d003bc8804c08010910029a0800e,
  0x30ff34000408005d1002664806209b26000301d114002b20867ff90000648232080098f03ac98801208bfe5100003c803c08003b900b07c8030080474b0020ac8024d7d84c00da01e680001208001f73a3edc8076080c149009ff0800e01b75400068397e8002e3fb3dc001a3d7048008e8c135401dc16c8c4012c07f574010001c404002cd06a3c005e0803fdd00b08880201f9868001e199d14000a0336d8002c06f850000a080006708000d3038de5001803414c00480800175009e6480d20a9f9800ba08175130005dc849a703990001008005d54746f08008160f4000a60816e830007ec800229a3b0002a19591c000c0802e0d00092c8076080060d05ce988002080161b11c17c8004081d1c1000114805c0800a21004d4480c0080020901762c8076a9d238031a3e74f4001c08013370363248048080f4c300162c801a,
  0x80048100c60c80720800191452ca080928ffc14001c080044903428480560805855000388804e08bc00b00001c86ae08003a908007ed005ba10060080005908001df132be1000c080041b26bee88052080663b00f9cc804809d0a4009e080d94f0008a880a8d33718015c08012230abcd080060cb8f0f000004801c080a65d000abc80120800053225768c01208031b100b184800608001fd389c88800608000b308002410470050048aea2b40006311f70003818e8600012c87ab40076082f0290004b0801808ff7bb000060806e08002d700b1c480220a86c0001a0810d810011d4801c080738500024c804202fbb0001802dae000324c21dc0528068504011e5040f002f40800d4f01561880120844d4700005480960c13c800060802d43025b3c8038031a5c001808023c502963c8010a355f40030415c5c001a08032750025b880a62942c4001208034af005f58801a0809cf100029c801605de58006e,
  0x22f7400440800fad0019fc800408003f1024aec8170080328d000e9c8016080009718475880c6080098f0215ac84da08002390149e880f0045708013e32f94c00d26a4208004e398034005c0801d2108a55c8012181100003c080f18d0009b8804c602b50006e0800c11002c6c801e068ea8001208346870001ac8024080236b01ddac8046080011b0194a0812225b67c008474a3c4003a08000df7286a08006096687f00000c802604b808000c08039ef0147b080c6238654000c083adb70001348010092a3a500003c80025f1f58021c23ecd0014a0248b4038e0800f0d11c40080080ae0b000040809b350011e880e60a2d04015a080024b017688804a0a51fc001804628c002e024078005a0e475c0018096fdad00000c800c08fa2c700003c804e080187f00ff30808408001a30800463012319004e6c2a8400380e41b4003a0801b470d01e88012,
  0x800a670053b480242d761c0024080037300679c803613127800fc08001af00eba081e4479a48010e0810f610011ac811608013eb163630801e0800a1f00f28c807e1d17180040080076d0041e880380802acd000a88801808000d308001c90315c90016080427d001a94803608000e5012c608078039150000e08a09b100005c83a00801db3000924814428a46c00300822a9300015c80080359e4001e0800265080026900a1e1001208057050006148006833170003a9ff0b40030080004708000591b38ad006e080063d00b2c080483edc70002a8d5c54005e08000350577208038080002b056ed080420807c310081c480ee0800aa900c7508104145048019e01beec024a0800a670321a882fc080064d0b2a0080880801273000e70805625de840018cb03bc001e080028332ae4880600810cd5001588801c0c32a0000608006bb037944804214b530001e0800059090fe480120751b000262cac2c0028,
  0x803775000cc88028080003d0800377092c2900421c2f24000e0809949006bd880045e83c0004408d82ad0000288034073d1001860814b5b000dec806c080553d005ab482c4100002959bb0c80ec08009eb226dbc8006080009d033e00800c0801021001c58801201fc34002203cd800146080051b003a0c819e391dc801c80802b970005c880840802e3f0087e0804238f45c009005722c00161e381000060800151074874802a10dd9000060cf57c00a408023f306cb5c82440800eb7113d24804e056fb80008c451d80006083387500028c807c081eeef00008480140806c7300241c8018080c9eb000344801c08045ad03573c8054080985100cce4805a106fc800180802fdb0008888018080898009c437460000c0800e9b0371b88032080543700062c8052081758100084082dc539ec801320805f6300ce0480142cc414004008032170009cc80240800b7b0edd8c80cc506fdc0044,
  0x800133031cd48006080010d080016101c921004a85efdc00460e01c0000c08003f10621d8804a01f274007e08024af1222a8801e5f611c002a080305b03eb888048119e48007c7df1000086080aea70002fc82fa020c0000220b742c0024080141b3176dc804408019a9007f0480c40ec6040018080138b002ff4802a08268ff000060803008008270418808006080998500c0248086040b88059408001c105a8c080360800d6914e4e4805403259c000408006cd008184802428065c006e0800ffb001a00800c0d496800ac1b4fb0001a08091f90014cc804608033cb05985080c8047740001e0806fe90005a480240800fa149c864802e88f4a00036080085f05db34801a081e61f000dc0801c05e84800546e7f60004e080091d03440480180ab364f00000c80424d6610003c0804a0f001ba880480826f87000a98806c082784d000690802008001f300a8d08034080070901c2d88068,
  0x80406700a6c8801208001a5080024104499500020803263003fa0800a0f3954000c09512f700000c801e0b5b48005a0a6cec003608de77f000048802cac58c0006c112538000c31fcd0003a0801d63000b7c801208001cf06df98803e883f9c01ec01aecc002e08012fd0188b88002559e5c001c0800df30076bc801808013ff14025c800c4e6a44006024a64400ae0802755009a988024080112d001860805001f40001a208147dd0003cc80420804c79011ec881700804283001ee8819208c82c900001c80220800fd90e5110803e0800dd50172b481d40800e710ec38c8054079cdc00c0080002f080006506d965026a08034c9009770808208196390000cc80060222c00054057b580092080337300ad9c807008036af007f4480361acf580036035184003619bc90001e4d71a4001208001f71e69f0805408011c3001b78802408001e700ac8082a808011450052d0817e7d25b40024,
  0x429c80030080cee300155881180bcc88003e08008530097f4816608003ad12e40080ea569874000c0804b590004d480140827fc500074c801c0cb79c0008080082151b83c803a0801f0f0a2810801e9e76b40002080001d08001372183b100360805e490168ac801c155c7c0044b8a52400180d873c006a08014cb0918c080363deb1c026c0a6db403a808018d9009524817a0800e170241d8824608035b700076c803c06d5ec00520daf100014080b6e1000838801c080001708004b1112fb1000c3d5e58002413305000540a678800122458ec002a0827e69000090801a0800f7f026464803493e70c0026410308000403024000140827d800101dc2f8000c08002ef0800737009f61003601bd44009c08001d337ae7484641477dc012009a768900001c83c6077ab8002257c7bc003e0800223012ad8809408243bb000e4080120808d29000ce4802a,
  0x800fd90399b8801e14459c000c97204c00640862bc003e0974600022192f84001a1627e8000a090144008608040df002068800c0f57d000960818c9700178480660bd92800780a3f47f0000088058080326b0013388002117f5c00e808007c9020e74809e01eff8008a0800a8142d72c83d20741b0013608050fb00194480e616f628004c08000490800059206941001a08002ef00feec801208075890199b88018080051500fbf880ac0805ced0007e080120871c7100006c8008029f2c009a09c0a8000e0804f490005ec8022415c3800141000095426970801608001390630b48056080243d0529b8800a01cfd400961d17f8004e01ad5400200997c9f000014801e08003b30229c0800403cf48003808018850ba9c8811a0800a99011fa4805a200c20001208319cd00008c8064081844900021c801e080009d08000e30435a90068080767300038882560558540332,
  0x8595c30000e4802a1cc9e000120801a0500a5cc8002080184d004468801e08002f901669480b2085eccd00019880f20912337000034805e206d48008c73c9a00072022b04003034fa6c003a08024d901fcf8800e0801de110346c805806264c006604479000080800013b5d600800a080025710cb248018afecb400240d355400d2080065527f6f0802a8104bc003c08037df03aa4c800202b90004720800a6f011e4482a0080a05b0001d4800608015c11842f0802ad9c6740042494c58002c08016451c72a080306f4dc0000a7699a4000e086223d00011080888d7200003c08227fb00007880021679bc000c0800fb5000f2c80c4085ecd900003c806c08970c0020080a76b000bcc8066080427d003e0080245f9528014e08b15d700009c816e0ebec000480803e1d00375080a20807f5b000fcc801403f454002497817c001e0802a6b003bc08084,
  0x8000e9022ce0801e2e110c00020968e000300a460000340805d65004b48820ac0b10c00240800577082f14800e835420004208002090a01cc805a080413f029a688046088b91900003c80620801f9d00da38802e18062400b05e90840018055d3c0040080c1c300248486960800745145b00803c08b4fe30000a88026047e54001e08008e11756008076cd9074006803215c00060804ac50269a8800c04fae00064083d771000048807e080308500080480cc02304c00500802db30082c480d265b780000c0f0ae800240267a0002808102bf000ff0802a0770ac0012080001f13297880440850d00036082278f00131c803c0c1ff40006080139304af20800c164338000c01a5d00042080503f00b2dc827a080100f0010f880380800c9d01f808807c0800b990410d0802603d2d4006c08089cf00266c83360805d410224c080eaa5c494001c,
  0x8002c5218364801208008e13009a8806621138c00064d577000203197f000180397c0000a637224001a0b9668009a64fac40018080f02b001ecc848e08016ed00a4c8800408001c1327ed0805a0800eb7237264803808a5c8b00002c807e05b45000820803091004e84803c08000e30115448012300510003e080065b479b5480300c210bb00000480ba10876000a60804b49004bb482be315c78001a0faf1c000c095c86f000014804608002651287c0803608cf5c9000054805608005c96e8138801c08bbf07000030800e04b0f40012ae9110000c02a7e8007808024c500080880942c0880003e1f2f1c04d848ad4c000624e59800b48090a0002c1b7d78000607816c0018340dec0088080013d086cdc804208000891ea8d8800e0844bbb0000f4804c0804c55000a448072085f9d70002a0803e0c4aa400660fd838001c,
  0x838b6f00021c8030082ef5b0007d4803608000970cda7080121a96040014080404300044c80dc08008ef016b8480120801a3f025998808615f5e4000a7da768004408151bd0028a0801e08c3b0300008c8012075700057a05139c00de505d10030e15dfdc00243579c400220801e170029e88044081edf90000e080842ef2b80022085262d000144801a0801a2f003b20802408005170800883003e09002808001c10a4e98802c08067bd003d7080460825295000c3c807808010f1047f1c8012140c100032a8125c0024081444100064c8036080b629000838802e029bd400d2c51198001a9e83ac003ab29b30006e36531400dc024a5c026c1046e40124a9956c053c08205c300007c8012080b5a300710080280800eb90042f0806c264dc8003c08000c130f660800e082bebf000134801001bd14000ea79a9800ba08007e100481c80300203740004,
  0x80571301685480183306240030038964002c080dcc700029c802e0800e59584d00c02c18b97800040802d1f0022e08018087ad6b00003080302eb3f00140080009d0fc710804008039fb00765080c6174654008008018d105f65481180800259015d74813a0aa9e001128dabfc0014a2237400280800c0b340d3480060809cf1000228809c1ab8000030080e639001b6080146059a8005a04208c004208092cb007b40801c082244b0000d880240447c0000c0872949000078802677215c001e081dba300016080240e95a8000404b39000200806dc1001310828208173e30014a48024080b54b0094c480c0080686300062c84e608000355afbd880648ce1d0001e08009a3006a44801413fcb4001c0800f6b0231b480261b9fb800a808016d90bb7c8800a01d49c00183e210400060800167063af8801805f86800b43be1700044080057707f9b88046,
  0x80676f001284804e01f170000eac269400f008cb3c00460c72a8010a089bec700004c88e006e49c007a08001f308002a5058c4100102cf8e00054295b1800020808b91004c1c800604c1f8002a3f6b5c004e08043bd005c0880160800329a7e17c800c0808d5f00185480060800e7101e4388008087521b0000b8808208047bf00366c805c0335cc0012376a98001e080103d12d04c8016080015b02ab70806c9ed5280024080483d042b10804208c954100003c80720803aa900e14880720934ec002c01c38400160245a0009c081f0f1000d9881560803659034cd480b002207c006a038b38007e0800293068c7c80200816ba1002c54828c20e494014008044bf00aa2480fa11f700004408008530033f8804e28585c02ca0686d8004e08007cf00866c80a608010e7005520800206304c003a06dde800980809fc70054388030080107b053a58800a,
  0x692d2c0010080006705d3e48050080469d003f4c80a608001390291f0805408005db002a18830608004bd130c4480200379f4004208010bb067d688004080175d000f30800608011a119260c801220e7a0002c07f108000c027bb0003034b71000a208038410023fc804608001c900ad408026366b0c003c080398b000a9c800a08106d900268880320806b95003fbc80240875a4001e0800017620000800c084a5750002f8804008f843b00001880080373180058d615c80284b169e0006401c15801040899f0031c08018df0066a88300080927d0057d88050081dcb7000ef8802a03f5d4002a0374f000280800035080028708e501006208045d90012ac8016080078d0d0fb08020080955f00e63080461f85f4004408067e501e1948010b4f4d4002a0461b8008c08001c9087730801c264888002a0a6f2c00180dcfd4000e433048000c2c72c0000a,
  0x80062f514a88802607fb8c0016080096b03b940806e08021b500163c803011910400161087c800380829d80016080add50089dc8236080222501961081c6080286100606c818e02249802262dbbbc012c032ba40032080041901f5e08004080090507f0388014051c1000120800565009cc480280897fc1000024803202f8b8006608298ff000d54801c085a3e500006c80c813208c00a008331690005c4801208000533b6460803c02b9f800840800943122b20802a07638c001a0726c800127b3d1c0006349438003c098be730000108040287a9001827b034c003a0800b8d017178802008006531e8b78804e08bac2b00005c803a0801a210572888134080082707604084b4783eb80014080e447001510804608005bf0083dc800c08184a9001a1c801a13ddc800360927f0d00001c800a1bf6d80026025504002e039450000e080118300160c803c,
  0xeb2e40008080d93900052c80162aa4b800300e0ef8002a080046301c41c805008676e10001f4805e01bd6801be080c09100328c8142080010100ea188246968d0c00ae0800f4f0d2c0080ce8593f403884b99cc00360800af1040bd8805602a9140004080015b01a13c80320804789000470802808166e1000480801e2d723c000c665e1400060800577002b20802ca90ac8004c0803b81049110803e0801a4d001114801208d5b7d0000508018080026b01f120801808039950692b0809c0804b3b03c9b8801e08017ff002dac803a0807b5f009168802408011ef404d00804a0282a40222908b58051444be000096033834005c06a2d4001e0820a000221385dc002431a75400200acc54004608013d5017838801202c31c008aa86d50001408000e908002330105f9011808011392c3c58801402ab500006552fac001c87bf4c002a,
  0x1f59400120800c6d014a288234080015d08001d30a69d1007e08000b3063c7c80b20800e17002f10823a085b09100027c80982d5ce401a808087dd003e6480b41077e4019a080030100e1408028080007108000ad059bb1007e08026cb023b2c8002057a900028082600f00006080b4080551b00076880080803bb9008db880040804243001ce0801408002d701e518801c0846ce5000240809608006a3082df48098080011b01123480580804aef0146dc802a082e8fd000120802c032b4800b408001bb9c09208036080534700a1e4803c028d6c008245d12800320c0710b000004807808004b10318ac85d014358402a092857c006008000e9080016f162cad00220803c43001980800c080010708006ad00ea79004208001f738d02480360801c130062b88012022494005603bd88001008002bd085c38806e0422b4001008000e301656c800c0800fd9003d4480b60889eb70000f8804601aab4000e1298600006046544000a0809c2f0006c08006,
  0x8019ed000a50803c08013df0025f8803c08004690b05e08066a841040002087281100013080428d368c00180800989020e6480be67ede000ba0837a210000b4805465222400900c7f8c002c183f8c001c080003d0e211c80320801597071750800a08000971d0e5c80da571b2800340800a31026ac0800226797c000c17ecdc00427dd3e00054034f8804aa01fc1c03e408011050437e48006080d5b500875080281bd5000026080028100ab4c801608008f500b388809008017b3020118805a0946afd00000c80380288d40016083d0c30003188006a27cec000212de2800280805e390264a8802603635c00160800515087b40800c0ea6d800060806965009ad480722accd8003c08005d1dc05c0803c080008301cfc88024081f0000565bf6cc0096080ef7100107880e20802a6500120c8012085aa8b0000c0800608000d30178bc802402aabc0098,
  0x5cb8c001e030bd0002a03e61c0030080044500867c809c089f8cf00006c850a0d23f0001a27c4fc009c0801c4500bb948030080281f0017ec805e0801e3d14aa38801a08017bf003074800601caa800300b7189d000008800608fa8c001801ba340052a7a8e8004a30f6a4002e08086d1006df8802608254f30004e4803a8d790800a4080457d00a090808a88265c0196b20d70000c0804ffd0057a8802c08013d91dab80801002b7a00098082e88f0001f0800c08287570000e880c4080a4ff0004b0800e080026b00eabc800a080095f001e6080240800653054498805062e28800407487e8002c080015d05b0a0802a0803e2f01ca5c801208004074902e8806601cad403cc034e8c022c08043bd002c34822a01bb0800060491d4006008000bf08001a51ac89d000a0800259044cb8807408003d75c2c9080347c67b8003c035e50000606a7c4002a,
  0x2c0f4000ba648edc001e0800d1f0fbf70807825f1a0010408000971e48b88082080079d1229ac82a0489fcc000e080050900698880360b4464000a06f1380032081ae9d0019cc805a0d6d60005408052a5000c68800c021620001806ff10000408004bd097128801e07ad5400200a8d84003a033ee800240800617043ef080600801ead013e30800e0800a4901505c81aa038ec002880573b000820f8a54003c08017ff003b64800608044fb000c1880e00587080006b3c134005a08046a900e4f8801601f824007231b948000e0808c81000674818c080051754d45c81aa080d343000410800a080025708005e70083f5002a0800e5d007b1880387eb9080022613584005c091ba3f0000348166080024b01a7f0802ac4923c0090394134001a0b68d8003608000fb0489ac800a0871f3b000048804a02eab4005205db700012,
  0x80a76b0003a8802408001df7e4ad0800c027678006e0808eab000e2480be080013d0e6dc08014080b80f000b68804608014e3014fdc817c080004703b2f4814208016e502ea108038310fa000160436d4009008020b9110e14800e080155f000aa88034124cb000120800e3b398874802ac94b18001e0804067028e2480140800df3004984803a750c000006034494006008010bb38b1ac803e0802a4f000bd884ea0800a9f00434480960bfb0800900800f430015a8806e023a1c003a02f898000201fa740072082d2f500086080460800463011a2480500b18cc0022081f7e100009082300803067000830808a0831c790000dc8018035344005e01ad9000020800bb915d894803006f1c4000c08000f11802cc802808000fb05498480180800dcd4bd55480247fd064005008001eb080023b008da5003c08006a110adec8072514510005808490cd000060802022b76000300368000460,
  0x800dc9008a5c803408b022b0000248056671d88004c65e830001808000fb61d52080023cf49c002acbdd48000c0dad50002808f2291000060807208001a50216848098080fd400520841c7500031880120800043080007f07bf850014080092f03e59480940807c31004a7c800e0eeb28003a0802fed00201c802009524c004c084212700036c80ec23440402c212d3b0004808006533866a0800c136128001a08063c50003d4801e01a068010c135e4001bebaeb9c00a6080046301e8e8832c0800e59003fe080a04f42e0001a0801e8f003efc800608024b500c5208006599c14000a023280000e78fa04004023c37c00241b3bac0074080055100d304803a08000610b3040802a0800557006b1c808409cab7f00000c8030090c6c700003c80d456e90c017208026d5000648818208006a3004c84818c2ee6d400780347b4001e02b3f0001c,
  0x231858002408009e30717f08012083215f0003b4805406194400020812e470006808022080844f001d04806808013c301f094800a0800a3104a98880089b3d68000c353170002489ba7800ca0801b310163148120080039700744c80140801b730030dc800608020770036a0806c09303800480806899004b5880120804409001954804e01aba8003c08013690283c080640855bf70002588032080006b08000b50458e5051c0803a5b00f57480ba1789a80004080006b08000710dbae10006080042d01ade4805008010af00a214801e0800fa100203880420800c77451f3c802a080004703da20801e0827427000dcc801e080290301d7f8805208000c108000f176ae75003808011692ccbe48028080ad0500468c800c328efc0006080048b0059a080140e3b58008808006230768788024080010108002e3029d61006608003b93628d4801e138768000808000e31803f8802813bf78002008019ed005008803c1b070000960800aab02316487c6080160f0031c88026,
  0x8043f1025b70801e08005e71d900c8030080a8c700073480341c6f7400ea5b24c800060abe6400620b65b800240927e002b8080087101af90821c0801f4915c278825808000f101119880301eb4f8000a080207d06d7348042033690003c1eb14800440801979000950801c8f4eb801b2081071500050c802e080138705d138804e081a6930020dc801405ae540060029174000a496e00004e15ff3c004e3f57780048080010f012168807e080063d002e4480989b8f84000c0835b4900007c804608016b50037f8806c08004cd0586b080de7e0d2c01220800ceb2e73b0801e40f67c002e09a2325000018800c02fb20004412c8a8000c080016701cfc0800a0800fd128d73c80ae080000d202b90c06c9b41f8007e99ab6c001e080009703d5c0803c0805d4100268880380626f8000a134754054c082df9d00021c820a0d88b800c0,
  0x800257199660800a081690f0011f480985f329401de0800f5b07ce608236a58564003c03c1c4002e080159700c96080e409ef2800480807f130014b880382617b8000c0206800042080d387000d1c80280802ce100659480a41380340010259e0c01320801727058c2083080800bf509eed0806608002876a33b4806a08029830198f0800c0801ce10022388008cd5788004c0c2f70002c030ff800648fed10002a08170bd0006cc8032080f773000e38808208011c50070bc8008097354004608404d70003a8804832cb9800e00800e2109a11880282294b8019e0802a6b021744800e03fa00002a081d64d00023c8060080047f1e6f7c80dc080098f0060cc836808221bd00065c8060064a74004807e194004617e6980078080001d1c1718802a0ba0e40236084711f00033880280802e850023888036080108503d8b4800608117f70001b0800e080091d0183748012,
  0x800ec3026210842a1f656c007a080011503b228818c14e63000520224ac003c08018d9015b1c815208226f10002b080282d92a000542c0988001e456e040116035b1000160806ef9000504801e14b0080032364b1c00840cc3f0f000004814e023ca00006030eac001285e4b00044085035f0000c8801c0306f0001e08021a102db34800e0802fed000c38800a08003df1a89148038094c040052080004f08001eb3fdb3100b40807879002c88815847b6b801ae027e7c001e57858000a808005090034b080080800fef020620804008e93ab00006081c80817e430020d0842c080045d04d898803217d254003c20f794002e0842cd10001808030036d200008082e45900041080300803b53005b10800608045ad018afc80060800935008548801220384c0054080033544845c8010134484000e04f030000a34908c0044080042d03eddc802a,
  0x5ff78c000a080010d080044301f75900260b6a14000a091cc39000018801a08000496a9d1480f4081553f00170480a80800dab057d1480e0084a70100004c826a290b18020e080e90f0001ec8018080011908004ff015a15004e6a9230006608000c1080011b09a7c5001a084a3a1000430801ea1cbfc008e7e80880012389874001a76eec0000a08f49c003c09abf9700000c800801cabc008e15ab48009e080070947e5c4822818b354010e080058100a3a08088080001326e8f0801814aae000080204b0002e080b71d000534801e0802cb7006c78806e115dec02f4080893900059c814a0233e0004e080198108d76c80160800805347a18804405a8f0004e0ceb6c00281719fc004e08000a7077d18802a08000df018c54800c03192c000608014cb000ed0806008007db66933080180800a97a241a0803c28411800180800047942c78802003aaa800101b65e800a4,
  0x82c7f500016c80360802fab019a30800627df54006c0803c85002c84803a08000650ad598800808032d10107a8800a08007455ee9b4804a08000d3080067f014e01006408016c3064b48801e999054006c0802e0d04cfa480200800fa7006db4802a080019101e61080601ce710010810001f314c0c0823a89db24000a0803db50592c880420801021004254801461e61c009422236c00d808b889d00002480f808003cb01feac80a00801fe70009e481e808c0001000014828208017d50026908082080024b04f0d4803e040e100028080042d0047a080548cb1b800d808037ab00b0e8803831cc4800e8525ac8005608018c1021d9c808e08002d701068080a80801147015e708042044274009005b52400aa081d95100104880460433a40032290f78004202ac8c0006119ab8000c0806bef00476082a47cd2c800380cd178000a0306cc004e75acf800020800c890027ac80b4,
  0x80571f0120dc80fc031de4001821481c001c08010b10ceae4802a0e85d800ba08000bf080014b13d90500960801f97032208808608000e9797014801c0f081c00420800083257280800e080878f009124801e70a9a8005208003d1228f3c801416ff7c007c0800557080060d0041350056080080f18c21880c408017b30554108306080120d008e74803c0811abb00039c833808060f5000d6c812c0356b400a028746c004a082e0c1000070800601f3fc00b4033764002823682c002064f42400580803833001bb4802a08016af001158800e080176300f4948042080046301295880a80800257075fc88024080588d0027d0801008010e71201b0802016177000280800bf509a3208050073b800034bf8bd800140800e35074530800a0804eaf0018e480120842b8003208079b700dc1c80b2080082907e810804e171b1c01800cc23406ba08002870392a080081f0430000a0800329a78b0c8020,
  0xb09b90003a0881a87000054811405d2c4001e08002570564d8801a0801dd7000d3480120e3fe00034080031d0325c880022e123400ba0800ac10028c08052080011908001f30e040d00125a2d48002a0813cdf0003fc813e029b680048081d8bb000168809802a8f8000a737ed40006080112d0015d8801801ce48001e080044f0069fc8006081b70009884b2a0000a3df0a4007202b1e8003608007cf0f333c802028e9d4003408021730038c4830208168e3000770803c08035bf00b7388096080022d00fa94831e1242b001d4113458004c47d8700024020b98002a08004450041ac8012082afd100087080862ff44c003a0800f7f00afb08012085ab2300003c801408415310001f4802808079a3000ec480120800ffb003d50804208000ef064eb4801e7db6b000380801d7108b240803c08000fb08003d1013bc902740800abd0c912080d40805afd0161988046080152900abcc8008,
  0x11147401821ad66801ba3b964c001e0802345001f68800e02bae4002e080002508000b33b9431001808103c3004d40803220d55c01e008040eb00cd24801c0219fc0032178d800052080013300d65c809006294c000602d99000140806b1100de98803a0f0f24013e02d438002a02da74002608031800220800a9f1278e48032080d211002390810208003734cba8483220801337001b4880180813801000108803208020770e501c804008189cb00135c80260fd13800120800d130148e4800c062df40028085ff0300003c80f2080042700398880a84349780124081cf01000420800608003c700423c801e0808c99000198808c080019908002e703a9c100b41e84e8002208035ef00abe4802a0800599007ec080240800fad2141e88072068eec00da0803d370483e082040800191a35bc880a0080163d17bba8805608004c103a51c810eaa9e90019e08005271e349c8088080036d028ca4801a,
  0x8000ad08000d30491c5000c08781e7000024805a68db10006c08001c90444a88036084dafb00006c803608000a33cde60800208ba089000014800c080c839000124805a0800137080026b023711000a03bba4000c036d5c004e0801e0b02464880a8081e3cd000ac8805c0806cf500170080160804bb5017f7c801804df64002c0803b03000d6c80340944040266080bd9500033882a4080224b001410817c0801855171868803a0800bcf8862b4801208194810003c080961ac28c00980800a8505fef480a604f8d8007408065fb003730809a080d48d001494805a037cc800020588f4000a08035990011d0800e082206900038c804e28c108003a08011474e861c80300806187003894801e043cc8020a080013d031b3c800c082c7d9000aec802a0ce8f80032080136700245c8004080064d003e04805008314fb00046480420800b3f42f808803602e4a400d20803cc703bcf880cc147dd0016e0800f6b04417c8252028e50000a,
  0x49cf800062ccbbc001408681c001e8c57a800be0800f0d00198c808c080078b08c03c803a08024b502b650800608003df00933c80360800b5109d848802c08025270008e0805808014990017708032080107323c9548034daa684017c0806ae100f38c801e080fd310015d0801e0804c4b000cc4801c080035ba0b324806e1824a000d0100018d03ca808174080064d104d48826408004ff02c4f081be080220f03c28480d808587630001c480be0803f3d05a88880e60c8354003c08032f90028cc803c0890f6700005c807c080068300ad1c80a428d79400120800cb92558c8803a08000fb87ab9c80140bac85b0000048088080139d1208948042080094f0029b88020416278002e08000e306b694800e08001910a45a0801608013df00192c801e021948006e073c4c00ee296a0001a0080166d05684082a476f0380158080045d03e97880d808357801860c131550000048120033d84002408662c0034,
  0x1b2fc002868bfa4003808079af0024f4803c080f35b00328c80180aec5c025208000490800101549ad10178080e39f004f80801a0800b29004f4c8064080e36300012c80260e47e801ba0808a410006cc832aab1ad000681be9e00024080023908008230093590016b18a9c000c0800bc3270aa4803c159894001208004810d2048800808000a3017318801604529400260912d0001e0800e5700b2fc801608039b300ae18800c08018d100153080a408673e100006880a6080670300114c80560801c4f00875082ca04d93c023a08e76801a802dd6800140a180ad000010802e83f454001a080011b2abde08102071284000c08031ff0008d4801607a268001e481f44008a080006108001af2430d900367ec12c00081004e40046cfd08000240819f8500010880240802d3b0183f081800803565001a70802c0800d8d002798807e43de1c01ec10e3d402803b26bc00ae,
  0x80f175005de880400376f80032021b8c0004081b6c700087c800213fe98000c4462a0000a08f716f000054803e3e49b0015c3e2a9802040276d0001008005810547b080e61bdf0402e8080539f001b5c826e0800241007c38814c08020330010a080340801ebb05dac88056113794001c0800c91009b7c801e080dbaf0001f8801e08063c10143f480548c05440020090cfcd00004c802408020ef0126c4807008007ed5cb98c800c02b6d400120beef00008022d80010c0936780074080353300098080183617f0007006dfb000f2080024b00fa7c857608007270030208160080001d23d1e081a608020a10016b4801c080c3d1008a3c80080845b4d0001cc801c02232c00aa08002690800985005cc100180832ff90007f0806a03caa40002080612d004e98800a08000e9012a5c801825c3140060080021d2f916c802a2aae60005c080d6a5000638804c08007f706b850804a,
  0x8032b7019034812c08399650005bc80be33e130005a32c58c0012080019901501880a20800c6d010b9c800604f3c8004208070ab019b9c807e21e5f800da02f764002a204860006408008591fe8e880441f1bd0000c08003fb0673b88070080571f00346880027b2e04005e080332b0237d880060a98a2100000c803608022910310e080b4080172300f408808c0805cbd001460801e080830b000c5c801862d7540066080120d02d59880120804d0500920c80340800593c73c14802c116a440036619e3800a85606a8003a167f1c00246abfb4001e0800eb10b5230803025f7700044253028006c0239500070787cb0011665272403520859e1500006081b0080033500744082ac0803b1b00517880ba080163d005c1c80080800f0d011e3c8004080013d6116ac80021b1208000606da9c00224709e8002c08060ad0195d0804010a0700044,
  0x180001729a8d8801e095a6c9000014806c7657ac003c080c31700034480060813a6b000440803008b471b000020801008007e1001ec0802c08019b105ee388006080047f04078c806a0836689000828803009b1a6f000018807806acf800140800fa300473080c608001e720a4cc822605b248047601d9740024080a27d00039480060808041006598800437e9f00050080b82d008450806a080023901d6048014080164f11b5f48054937e04002e080035900ec7080e0252a7000ac0449580090080dde7002388800608076b701647c801e173a90000c08150430006a8812802b3d800360800f4f27e71c80e80823d1f00009c80540f17dc0002084f80004e0805fbd000d6c806091f304000606c868018008011fb0017f880780b9188002408000ad08003d7014d210034080cd97000888801a08009eb0114748082080004f038ac0802a080ef7100111c803608006073ecb80808a39e49c04880812d8700056c803c,
  0x5c42002040ac508006408001b70eff10803e039a84012405ef440104082a82900005c80ba080025f080040f00947104b0033770002801da6000080804d6b0189d080280804d8300120080b408015d70473e8801808023270057d8803808eb0e5000058800408003ad0057f080a808003010113a0808a367f5c008408051cb02fc4c8048024e34004405aab400947694dc000e28aa08006008002b3080036d00e01900ba05884c013e080037703ef1880162ea46c009c0800a7f015aa480141f804c00220801763021df88050085a5d50002d880220819841000204805008043cf000404806a080121d006690804a02ceb4001e0802aeb000580800a08018d90703a4800e14b4b00060293e1001ec08005cb28caa883be0806fbb008664816810dd24002a080146f00f61880e40803ba505745080840808423000f78802a0a21a4f00000c8038080f4c300038c804096168c009208077ef0011e08084,
  0x3a844800165e995c00261e4f30001c3995b8004408010e71aadd0805a05106400040803b9b00c62480140439e4000a04cb78003c080b0fb005b20808a080006d091b5480264b6dc000a20800115059bb4804001e684002c08001fd00a5ec804808020c50a7d8c803a0800dd501452080420fcd74001241b4e8001a08920230000d4838e3a6a28066008335470007f880500801fe1048008801808011ab002ac8801208029ab0c221c80a00803ee101d4b4803208004bd06bf50802408636b5000038802e0820a4f0006b4801a08002d71f75e8800a18d29c00440803191000ed48006238f30000a260f7c00120800251a15d28800c080003b080006716998100129c95ac000808001eb0207ec801204cd08001e01a08c000c01af54005ec954d80012080103f00117c8020081dd1300013c8078168934003013cea4006c71913400180800f6b0bd37c801e,
  0x351654008c0805441000e0c814a0801ab90e27b082201db1d000380a016000580e15d0000c08009590083888042080771b0004ec802a080089b07d580801e083f41b00033c801204cfe000200800c412963e08084230a580024080021d15f950803c1a54c800c05bb26800160ed714004e0800e0908adb080aa02e22c07b48b19f40006080001d0fc55880325db02400229a0fe000304ec3000008247d9000180800d8b01f9c0800a029b74003808001514e839c801e0803ae5005000800408163810001088060126b280026083a00300020c803408028d5004704816a080615500797080d80800e17066a0080241d3258002208029ed00c984802a27312000900800d210f18008128079f90001808001fd30dd80878a0d950c001801e72c000c08bb86b00003c8002089148f000020801c08003b301d9e880b40800517015180801e5dcec4003e,
  0x9f668c0216080030571ec00809c08d2967000038831208002cf0087dc80041a15640030c31584001e06e40000022e684400a60800115080044302a3f10020148150000616960c0010080d2170004bc80602d9eac001e08016390218b88008080bdeb0010888022084ac210002dc8066070368007808001851ee988819a08013910125e483466cf28800783e1a3800840822e7d0013808024080319901a83880120eef44002c0802b33002f3c80ee08000b3080041901a5e103420800e17007464801208145ed000228805c080b9ad000b8080360253ac000a0f3900003808006c502cf50802408002bd0761d8800c0813ddd001c90800c2345f8000408015b5183db08068bc2ac0007e080629b0015ec8546081e03b0003c8800a09f87c003e082d8fb0006b8800c4814f000160bf79c003008002f514f934800608006790ca758800e08016eb000e5c800a0805d3d005298805a3628bc000c,
  0x80ba5f00846c839208dffd300001081f80800f67002900813c0800647be963880809952e800460801ebb001ac4805c08004a3003014801c2d357c001e0363f00012080425500038480500a27005000014803038a3ac0016064c800048080096b01e6f08020080cd250008b08078080cd93000740809c0800265025648801e09c4cc3000014803618dbe00010080456101cd40801228119c003c080050b006f0c801e0803445001758803e0a5a6400ca08003c7006ca886540bb650003c01e7680048080b1e50003a8800808028bd0b5898804201f4ec000a0800a5700378080680613d0001e11a3f4000a08007553c29a08008080100f003d908012046e8c001e09aea4700001080521a09dc002c0801087393c7480463726a80008db4498001c02e860001872bc1000a42f151801cc080032b03c9f080207faad000180bdee0004209fa2401f8,
  0x8006852b809480c602c36801000283f800b61be20c008e08002d7164520837a30af5401420806c8f0056e8819807f6f8003e0b128c00280819c1f00020481220800d55006238802808008f5026ce8800608053ab02ea0480140808d230028b4801e080095901f798801603c9e400120800335038838801e08023f90232448044037c24007008020e300812480c80809a5700f01480120800989055e4081da111b2c02820802bcd0045c88222083be2b0002bc81fe080a4d10001b880365da2740022080011500f048801838bab8000808907af000118803608013190520cc800417a114003c94f3ec00b69cc2000034323da8003c55f62000120802d430007bc80184abb840024651594002a080199320ac9080bc0800c5f004a3880be0815155001f2c8002080015d100fa8806c08000590b82e080040f6258000808009a911c82880100800f070867a8801e0802e1904a42481ec,
  0xf6190005408033eb003158802a080ac150001f480160800a7b07fa2880020a267400e4080147138698481e008004d535f19482d608053950029b0836c0800e2f361e5880a818eeb8002477dc80001808221a100017080300816183002b70801205f234002e03f7b000060803b450004748078887214004e031158007210bb9400ba02b680002a080017b0dc974803c080044f7ea464804808015c1093a14807809de2400060802753004578800c0220b00012081d8eb0006fc814a9a3ea8006e2616f4020809012ed00002482d60dfa4000180800191be89908038088ce390000208006618fdc00900c4b640024080033b148f0c8004080009d0197dc807e0800b51053e0880140802795002080807c028098004409f70000a819aff0003448ca080002d6bca4000a08503410000908032080d34b00025c803001a7f4000a0804819001fc880f2,
  0x80a4b90007e880060424cc00a20943e3d00002880661dcb0c005a028cb8039408000b3080010d104851002a1ee7cc030684abf0006e1403740006080059906e4888012356f2c0054080088304c3cc802e080134f002ca080f00d78800162080625100798c802a0801d2300262880240800107476b2080500aac8000160c656400bc08028510098e4804e103f40000c080111549a278800c100003b0f3470800608000c7080062f0214cd0006080e83300068880720801ec5002354824a080006d03d980850a08434a700005480ba080035b810768807a08029d501682c804608021f500b5c8801a0d2a6c000c6f5be4000a08013ed026d188014418cf000483b4aa001020501a4005e0802da1006f60801e08043e7007e9c800603a188005013ad580076080aa4d00041480020801a3f019e88800c08008ef0180d080120803ae100f3d4809008013bb0422e480d20800a97003c08802e0801253021444800e,
  0x9183800160a673400180800185a52fc480427eaf68003208003b390f3448028330d74008a0b2950005447b2a800384a753800188f0998001c080ae4f005730805a0800b890681b4800201f82801840800e35004830803e084866700022c800c080826f00e8cc8040080f20900075c8072c37908006c0800359227d6080a20810ed900204c86ce0833800022080025700a82480360801345075390809611213400140bcb7c001208006bb01137880220800dc90e708480060801aad07636880300801613006048802c081dfa5000110801c08002a1124b48802a08046f9002424806208011054a150080640802e57017fe880e60e7cd4001632a240008a67f67400620801bf700e0f880ae111fec00c60801c81066080800a0800a9f5a873c80ea080f5b7001a58805a08002b3020d2480cc08004ff02cdfc80067e7bc00036080018d1daa2c802a0801cf90b74808050020120000c,
  0x80179b0f7a40800e0806899000a9481560803d9d0277e8820249011c000c0801fa50011948008080f9cd0016f480ae0800b23039050800608959f50000f48090067f7c0042a66c400004114918008a08026ad012f0c8068288e7404960484c8002408038dd00a0e0805604ed7c001601e918002a0743ac000e12aaf8005e67191c00480805551001314801a0805045000488801268e38400cc1b3fd4004c66813c0006080e0d7000108809e08008bf0d381c800a7b328800f6080413b02f33480327a12d8005a49a954000a756a50007e07babc0056083e7b30004d885da0801c2700b6ac8086080ad5f00c3688006107d5c00247d0bdc002408001a301174c80540807c73005aa480301778ec010208000530503c0803608325ab00037c81300801b7f000ef480205af53c000a033360001208006ad08006b90045cd002a2d82c80008,
  0x83fe290000f0806c08cdddd000018800eb615b4001608010bb01d430801236b9f4001408029e90007048060623b3c0064bdb3f4013a081421f0000e880760806f790014dc806e08002ab02918084a4a5983800f00e9128021608032ed0461ec80640809f3b00627c802655c8c80004080010710a670804a0806cc700050c800a77a9d80006080332b02febc80300805ae5000a748080084a4970000dc801c14d38400c80a3bf4002a13952000160aa880300000c800c057a5c001e0800493011820804202952c013e08037df030d20800208002090159dc8090524abc013c08009a901890c803c0802f4d00cd14805a0800239920ce8807803f5e800c004c36801529bbb4402080802e5b000b7c80200800175026404806a0801a87021ae0802008043f9000e6080b808004a90177308128082de3b0000a0801c0802069007e4880140800c83006b00806a1d067c000e2606f00028,
  0x80005308000ef035869000e0205ac001c0ceb2c00420807393005610807e0e0cc4000e080024b472dd8805a08001b1016d5c80100803263000cb480081b0ee400700800107080025701440d002c080206303067c808e08093d700744080500801aa71c4c60800c74e6580034074e20003c01ebe8015808007ed001eb880220801da5000b648032080360500a210800a01a79c001e080016f0b5b00801a8c6e2400480802267000f8c82dc208ebc003408002e300fe64801e080006d04b420800608002a108003fd00837d00180801e2f000e9480304d1a44000c39f5dc00126848e8003c14ecb001fa092974031808cb7c008e18e490009c08002dd00ce58801e0818d3d00009c803e08bcebd0000a0800c0453c800840d5c4000e408005fb01d6988060083f9d900014882441f1c7000060813e6d001e6c80504fa7ec0004501c9c002c0805383000a1c801c080019101728c801e,
  0x39d5b40012080010d0cf000807a082e95700017c801e081df45000af0800c080062b002cf88012966bbc0046080048b70cd58806c0806745000510802408024b50228188026080391d00494c80660b6ab0001c798c480006080a2bb003dd4801a02c068001e08019db246c4480d80844df70000dc8096157fc004cc08244330006a8821809b5a8001838612800060832a970004dc80120801c8d0063c8801258869400160807d3f000948801e03b91c0012080058f004f3880623b93840084a3a4bc000a070c38010e08119e7000384801e08214ed0000f080a407256800461c293c000e01bac0004c4e07f8007408004a30107c080225a246c0012080129700b3b8803e08004932b8b14802e02e68001d0042260001c67780807e0041088001403be4000422591b400120952880042083528b00007c80040802e0100e82c8012,
  0x63060002a08002391ee97c8012080061770bb88800e0b598401a823223c029608009fd0025d0835208415c90004ec801801db5c00502edc44000a0802ae3014ce880080c7e68004c01fda0000c08005170103388020089098000c0800277013990806a948dec01f409f5c4f00001480d6099210d000018802c0d6f700048080165501f720800476e678006c083cbd5000540802a0d2e1c001a08000e501f5b8804e051844005208030fd0028c880c602dfe4003615c300003008002410088e08008080017b08002ab011b91004c0831a2f000408806808000e30a2368803408001cf0b4b40805a080bd61001a04802c080266f0e54b4800a08000e90800125084f61019a0800b5701a83c807808000e5066dfc85c402eaa4001c10aea4014005a7ac006a099e6ad0000188060d69f98003c03d1d0003e1e890c000a0802635001aa0807e0aa2b4300000c809602db28002a,
  0x45c3c00fc080017b17d5ac8428080189b02b1a4800a0808509000378806601f98c00180abe75700000c80320813e9700378880121662ec001c08004550fe31c805008090af00123480126b4e68004804233800c60800a815655d4805e08039950035d080120801f4b00981c8120080ac09006b64802c730e5c004208000df0404b08004080fa9d0028088042019f2c005c655f7c00fa080b8c1000d98804a08001a300e744845048dd9c03fc080059f00c05c800406ef04000608393e30004c880200800c917026c8800c08013f3059cc0800608001bb3b5b44804c26b8cc0006af63b0002a080039714007c80600804fff000f0c80200842241000104807008cdcc0062080018574d178805208001df0269c4807808003cb00507c80c6080010f06db78803c080485502b980801808478cf000150803c0818283000138801a08001674f5b8c801208000c7062780800a080016f00b55c8018080a5a30022bc800c0800611002c348042,
  0x6af7404ca050cb00054081b2a70000f8804c851370006e056dac002410a7dc0012080025701d61880340800f590424208006676c2c0002081b905000130804c45fa0800208da97800760800d69002604801a080601101a69880060811dc0034266e14003808086750015d4802e8a80e8003c0253e000740803f8b058958808a2d5ccc001e0b0818005e126d7400260801e070096a0811252c79400b00800d555ce75c81180808405000924803c08002770c240c8138,
]

theorem S0 : RSFrame.seg 52999866000000 52999866997462 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404114110000044544145500545154014155144445114455055404515544515114545145114555445515505155145145155555555555554555555555555145555555555555555545545555555555555555545555555555545555555555555555555555555155555555555555555555555555555555555555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999865991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52999866000000 52999867000000 52999866997462 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404114110000044544145500545154014155144445114455055404515544515114545145114555445515505155145145155555555555554555555555555145555555555555555545545555555555555555545555555555545555555555555555555555555155555555555555555555555555555555555555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999866 * 1000000 ≤ n → n < 52999867 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999866000000 52999865991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999866 <= b) (hhi : b < 52999867) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999866 52999867 RSData.cov b hb hlo hhi
