-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999826
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:32.739229+00:00
-- url     : https://prove2.me/submissions/f221c8fb-af5d-4502-b17a-56fef5dfa29d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999826. Every even n in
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
  0x1789c0004c0fb988010e08007f706b064804408001cf372d8480160800ab5007c98805608006172c3f6c8046080008b021a2080200805789000da08006063904000a66f3c0003c0364f8002a0993cc00da08000e323f0c0801608001330218f4800208204670004d0879ec2f44c006008020270cd144800a08015c52e3c80801a080e9ef00286c80060801c4f004240804627207c004e080052f0032b8803e070e0400165ce2f0000601fbb4000c0801ec108b254802608000d30800185027e010018041ab00016080229d01616480ce08001370b0978801208003f108008dd004b9500420860f47000260800ab31774001ac3b518002802e33800360ad5a400120899e2f000108806008000950b6538800e91cf4c008a5030980012080b7ef001d8c803450625c0054080020b00708c80269ad368004208002334007e4802e0800f43443c28800e01c06400a22267a815c8,
  0x80002513d2c8803c3030c000ec0802965036b48800c20cdd0001c087b9ef0000a88050bb1678000a04301400660f0bb8000e0801db30012f4800601f9f0000c105e980030080035f05115880ca0dc14c001a0801a1719763080180800a6700a600803c074d68002a041dec01a4aa653405be0484d001620443e4003410548c001251d620001e2719bc001808006fd005184801404b4cc007008025cf01bf54800608000e90587a0800208346c30003c4819808047e1047be480342187e4006203cdc00082080e1c100120c8002080ee630050a8802a053c7400820509a0007e0803341000b0480320800823553e80801c16af2800360e2ddc023c0800eb100a43c81c8032b5402ac1a7e0c00be03ae00000e75064c001008039410161f48006080160f011f5880440801fd30233b0804603fe7c0032,
  0x9817c046e081c3610006c8802a0800065080007186d74d001c080bd0d00024c806007d01c0006080025f009330800e08248ff00007c8042080151f076430801e0800f0b000eec807004a52c008004865c003a0b3ca0008408009c70062e8800c7752000012080017f04a22c803c379d1c005c080095500590c80e408032d1006b4481605f199c0038060484000aac5660000e01a1ec0034258cb40038080652f0143fc8004080068508fbd48006544458002008002ab13ae1880580800c5f292818800c181fb0001e037d7c000c041724007e26c640005443c968004453cab0006c08144ad0004d881900244c800c60801c0900a02c804209554c100001880300806c2b0003d88062080c4cf00035c81066d156800e408017f5001ef0822a0808e790004cc81de0b2800004828f650007e0801a7d0174e4804a080002f08004090985610054021f580040,
  0x43cf8003e087c3ed000034801008007c902ac9c803c0801c2d10b68480123ea3300020080026928efb0806608908b900001c81020809a250074e080407632600006083d94900003c80c20800a99001550801e08029f30173ec81a408006118bc72480be03dc50005a9bb5fc0054c2889c002a0221a0008605a28c0004b5ba5c001859073c002008003471f168c80364dbcd000ac01e9d800da0803a63010e4482440c9abc03c2080043f0800851004679001e026764001e084846f0000a080520808c890026f48008400484005874e73400385bb5240042069d4800523a1c640012080096b001a40801e0805827004e84801ea21638001e54c93c005c41512400665e9fd8005e080074b09bcc4805608008e100856080960848f410000bc80f61112c8000a0807115003a5c806619cea8000808013d5016378802a10a52402a0,
  0x801feb0031708012080060d6f1e2c821409847ed00000c816a08008f9030530809c08000b51dc108803001b658006a03993c001801b75c002a985f800048042a5000f0080059f00c69080440802f2900bb58801808022ed0970a8806408003f59cd410806808058d5003740827008006d3044f60804cb4334800fc26e8f00026087de4001e0805045000a188084080005926d7c08102080210d00453481069f5d30003c088e7e9000078800c0800265006120800601a6340038110e3400be398ad800ce759b6c01740800c2f01f3e4811e509aa8032c08016c310d4708094080013d088d58800e0a493c004c0267fc00420800125080013708055100080800f290010a081b428000038eaf2881f4647ef00010229cb0000605c5440018105eac00120802dc505277080140801aab195fb8802a1996340006020c38001804ccb800540804f090283908004,
  0x806c6701518c85f6080db2500025080b408009e3085cb8802408009072cdc80804c071868001e66a56c002c02e4cc002e0540d80026ac058c003401e294000e08005ad3a8c288006296c24001c0589a4001e08071fb001968802c2efa5000460804e050089ac803e0829c9f000068806408001070217808038d20f50011a2e19ec012a051978004e08010bb00270c803e080589700e33080121c486c020e1a235000361bdd4c00d236e46003840916681000048802008044a503b998801c080e593002d608024096a243000018808c08004ff054bc0803a08008bf0037bc805a02e2a8005c080303b001a608036023ddc002a3f5020000c62157800420808c3b0006c4806408012230075cc811c2e438c006c0800a9300d91c80302764dc009a138e2800240806fb5000e708054080316d016ae8805a0794f40026086edfd000028800c,
  0x801bd105750c80d6085ad000140805c77000328802e08004e18ab16c802c09ba4c0016080095f0cfbb88012080170f017274800c08044db016df48056083fd57000460801808005b3010ab0801c3628c800927909e400360864bf700003880fc08086b7001ff08046080017b01b21c80147c5db400421fa8d8004e080b9dd0004848046080018d016d10811008c9faf000050805e74445c01d008abdcd00001c8034080058f2b30a4801408001a50100f480520802531119b2080b4bbc9f8023001d75803220800d85003ccc803208f6c91000010801029d8d00036104b5c001e41f53800329ca4d40022080762d004d40800c0802519000f78808c0800c6100c170801e0807c8b009e5c809404fcd4000e226b70020e0801087004494808c5af52c002e0cf900002c08010f1003a58805401a000002408017f5202058805e0800a9f008dfc803c0801fa501c284807a0fddb0003a,
  0xa0ed8004e0825a2900059480d20473e80002099e82300001480640355d4001ebc8d10004e0800617007dac802a0801faf078960801e080326b008304803c08023f904c3ec80300802b6f001524800608293630002408062080329f01071480060817add0000b080400801c4b09e01080bc020198010e080098f005b54809a25381802b20800bc306504c804e080946900337881280800dd55cdbc880224b1d94001a3d44e0000c08002933ef1988034c50fa0008a0802c1700b1e4841a08015650049988032081263b001054800a0800a9926cfa0803e074bb4001608004630233b8801408013eb1cf33080123dc81c00d83881740042080bdcd003668807c0800089080013d3265810006669bf4002c0873dc0036080116304ef5080280800053080027703b8e100145066480034080036d080041b016f51011608025930170ec817e2700780014080067900d28080060800dc71143ec801e0cd7a800fc080042500f7c08042,
  0xab3bc00528c91eb0028e08a4c4002a31e700001c0800fa70408488006434c7c0030093aaad00000c802a024d9800060802011070314806e080075700e060803a02820c003e89f03000041ff0380062070d7400a0022314005008009a988a08c80a207fb4000784220f0007e08015410017fc805a280000549f8a0801e080023b06df9c80160b11c8008408047c3000c90801e08006d375af748042080005923e470802a080a2d70011f483c2b6c8b802b20800067791104819e692fc8004615780c00a2080017f15a068801e056a54000c06ba0c001408007370131a480520800ed52ca7f8804e01f80c00620800f4f01d038805e2f472c006808004193e4cec80540800305160c3c8016478a58003808001cdc08848800c0802ce90146c0829a1957040162080040700ae988028827928001208018c100873c80140801aad0018c4800a,
  0x81f59b000300807412da0800960800d8100149c80122f5c28032a0800fd329e1ec81d201cd70007204c764002a063e58003808005e704e5488004082b475000060805608197c900233c803a0813751002a0080180cf1500020aeaff0001c0800c95012168803808002d700afa8802e2d9a14001408050a10002ec80043b92ec00560e215000040809a910049688054080ae8b00030080741303e80048033e7800840800dfd04688083ee08077cf0088ec809608004c7084ca881281f7ee8006013d378018a080058fa96b3c80f80474f40084083e02f000074807880d7c4004c080402100f03c802608006bb1c191880ba1e185c001816bb0c00160801499028c08800c01b7e0002a21e55c00541995e4004208013ff04afa0803008001b7013bc0805c080011b00d62880180802c930afe688022045ce40012080029502ed108066080006116fe8480f2,
  0x80018508002e302180d0012086828d000028801c08148a9001d708042080002b36654c800e084450f000070805423b948002a6146d40022080017508001d304f11102580808f69011220803e080030500b914805e01ce1800d201e48c0132080302304146081e80800acf4e739082d6090747900001c80120800fa3001100808e47b8240032064d80002808ac39d00009080060447b4004408049b5001c6c803c08007790a1bdc80f40800b930abd14801a0986c800465f124c005c085877100010480642d594c00680805c7d00188c803008015c1004c4c80a6080b9a7000180801e080ac9d000684802a08000710211b0800e08266f90002b4805a0800b470057e080cc080025108003970192390174081b62300082081a251cccc00320805fe7022748801610be7c00780805a0d01b594810e081f1090003c080e0673100000a080021d016ac481200cfce40264021edc001492535400240804be50199c4803408143290000e48006,
  0x8095e9001b10802a08a2ffb00004c8018088cbab00011c807c0bb7f400020e0c50001c09afabf000018804401dbf0007009003005dc0feb9802585bedf8003c028470003808007e1010ca0801802da90000a080bd1d00032480840800371135bc480140c9ab69000004804e765370000608054f70019e480720800641261f208030080c09b0058c0805401e9080006080308501dd44805e4495500014080103f001fd88054081685b000d008016080010f03b5ec805a0a64a0000e080655f00050c8028094337b000024802608005db08006fb003c99004208001f701013c801608032cf039eb8801408002ab2273b0852015f3f0026c08385801600800cfb1b28388006080075100288c80c0080624b0002f480bc0800823997c94801c08ef85500006c8006080008317259080087d9c200052080e6ef000114800e080013d840ce0800c037e8800120801db7003404800c080725500b6bc8084080033d080045d00743d003c,
  0x80a3e70023a08002743d7c003cb53e74036c023e0c00f6300460008a031c34001e086d3cf000110805228bf3c004e086e7910000308024080187d003cd8802405fac0001e02f99400502df52c00d6081e3b90000a88018082270b001488802a3369e4005a9c5100001a0800a13035e6c813808020330c8e0480780599bc005808022b700eb1480624b2ed8002e08020b90a78a48030d2e274000802d6a403285d55ec00188a557400d4082feb50002848060081230d000104801c21c624000625d400004401f5580034120c9002cc08000950800347085a4900762491d4006e09c94a100001080280800f070bd72080ec066718001e0800593a5af24803c0802bfd000e2c80760816c490000d88032190dbc00780acc04001c080021d080029500d3a5006c0800c2f02ad4480ae8a1ae800120402cc004e08009c7024ca8802c,
  0x800c1100132c801e2c434800385131b8000a1ad42c003618460800200801307013268804805ee38000c0f7960003a09d953f00000c800c0803feb00afa480967eeb980026080c97d000b6c800608069df002050801608078e5011e2c802008002dd08007db008a95000a0ca6b000120800aab00a5b480980250fc021a9cb328044408000b508000df26334100600800107080020b017d01037e01be94001e076a28004426ee400018080013900e63080120800ce5022804800608002770194e080700800065d854008020080cc910004c0801008009ad4f54e0804a10bd040012037c58000c0800d69002810804202b8d400340800239046f1480140802777000c44805e08000e30a290080323d4fd4001c0eb8cc00c0080071f00b9c480f8080be7f00631c817408008dd018be4821a08003c70103c88008080003d0615f8804615534c005001fa2c00721020580010080078d002508803c,
  0x9279f7000044801e0572800084078488003a0874bc003208004690086e0800a0812547000d14804867f764002c0801393059b94802215d0e0001a0802e0700efcc80120850f17000038803a08006fd01485c802c08012af0435f4809a5d535801f408000f155dea082aa16d76c0384080050b00e40c810208006bb5e8b40805408104ed0003788050080044900b9a8800a080431f008d84802a08380b9000750801a0580ac00e404790c00421001f0002408000b30931e8800a0812aaf0001a48014071a34002a0800b1100479880300801a1702640880040255900018080028d080033b019f21001ace2204005408048a10032448016080ba7f0026e8800e0801afb00b2f48024092289f00001480b4080125f00ed4485b2080058f0029f8829a0841b910003dc804c083bfb1000474801e080001d080003b0f3a21001808001b7018d50803c0819883000c78804a080b893007cb4805208009a9001e0080b40800e75038ce8800c07f6800006,
  0x801cf3048d2c802c082735b0008e4806c0842fb90000dc805a02b2c801fe0800a97009704800a0801ad7029bf880080800059080006b1fd909001e103864007c080047f07200c806608001150311b882580e3958043408074e10159a080a0080033520fee08096080030503c6cc802a0220e0001a080080506bac4802a08003010e6d98806c1130c0004206b90c0006080aca90028f0803a09975c00540805a1f006564803e080a87d0004a8804c0801ec5000780803654e70c005401c44c009c08106450011dc8030081fb31000354801a08073df000220801e081b2050012648072080042707c4808066081afcf0013ac80b2af10d0002628155400720802c410017e082c4082caad00005885e60813f6d00036c8030080150b228e04800e15a930001008000f1133ad080180800b1b30f9008060080101f0738c0803c162df8004e0816ecd0016ec8020080e9a1002e7c802808007cd00d944802add2788008a0800e210031ec80bc,
  0x739e000482c13f0045c107868006809d188f000008807e059bdc004e0814a35000d9080e20a410c004208015410e9a488012b8ded402000826d790001cc8048080026500cfa4803a080078b07e54080d40ddbb800b2080076101b06c8014081c2c70016e48028088e97900003c801208003b90083888038072ff80022b95bb400020800b2d0064a08072080465d011d04803a046db800bc038b30008e0801bc5000864821c080052f05f69481b6080359b06d47080080800a490019c0801e0800d4f6d6954800c08002e368511480ae1413d000463633e402f42aa404017a080f9410027a88216080775900255c801408089db000ed4800a080110500f6c08014082c0a7000448801229505400040803929004884801a0800dfd0752d880220f6c9c0036027d98000e08150e9000a24801e17e870002a06d7e4001826e5d4001e083f7670001d08066095b0bd0000148094,
  0x80122b11dcb88160080085900bdd880541cbae0000814d85001ba0d1724015e052a2003240e2e88004c080b98900024080063b3cc4008a0817bbd0022e080726702e4006e080c7a5000920801c09e77800500802b4b01a88880941088a00032a69e64002a0800191313918800c272470002a20ce64004c0813e650000b4800e09db680060a5ea88007c083c8410003f0806008018370a7fd0811a08000b5080013706afd50474080050300e184804e0c8c5803ba0805fbd00a134803c081302b001224806809cddc002a1216780036828b14004e08009ef7f2140807e6cc5bc0022080010f0800199023101006c08000f11303f88008300748001e6a3654002e0802615023b8080184985700050025d90000c0808747000898803c187d60005a0800b3f01b45480180800a313df36480120ae65f1000008803c0e3320002a0803cb5000a1c8076,
  0x8001a3017afc81d00815fa700037c81de1a67a800f80800727028898811a47cc2c004e4aa3f8002a37d38c00ee080094d364548802a01c80c002405d6fc0036080085300b1c080800801085000dc0801c0800d1302581880d4080098f015d60804e15c454000c08d6bc000408504c5000114806208028df016ca080700807c6900ae008018080a5d9000c9080d2a25a3c000e86297005381747e0007a08026350e621c80300822b13000ddc80280215f4003619b4b0000c0801bf7000f1880141e41900018042920011809903000180807d59015840806028740000ba0804e8b00dcd4815e0e0f5000ee3e5af4008002911c000449313400420800713042f18803208b6737000064801208016690770e08034080657d0133f8800e080130700624480780773840046080094903a5608018046770004a0802ea3050b0c8136605b500074,
  0x800f0d001d3080164edbcc003607fc0800325da5a40004bbfdc400260803637000640812601b694013608002c510b4f8800602a33c007808020510afd3480cc0815265000abc807e0805d41017b38800c2993a0000208049df0169ac801852e0bc0040089e48b000024802408023d507ea4480182c654400120806c29002670801803dda000e48b1da800ec080002f14b3c0805e7699440008080013308001cf17c17d002208020ef02f370803c0abac8007803d78800560800095080052f02eb1d013608006d3b592308188712a6000c6090a4df000014805208039fb0084908290080198100143080100804e530114f0806c080051109e238803e01fed40090880da4000c0801159003cdc80a0080314b023eec80260802ab905b4a88046080059faa53ec81102b88ec0040080057701545c80140800e21027aac801208008dd2e7120808808083cb006b708024d54ea80044081881b0004408256,
  0x8077ad008acc8036080031d0eb680814a256be4046a08bc78014209d04400084f08ec002a2aca10001e0ed22400460800eb105b9c8802c0825d3f0000708022081aa370007a4801454463c0024c6fb6c0076080417b01a490825a1a9b94008a0a2857d000008802a0879c010000a4800a080051b6f9e4080120d99ec001e0211e0001a632024009a08000a7080017f085399011a0d64c40108083c9a700009c802a3c3660003c08165010009d8801408000c117a5c0803602a5fc000608006b9127ac8801e0ad69c00760802acd0391e080866f1e14036699aa08000a08002331b3b34804219c410001a0801381000e2c8010083ab250000b4801804f7dc0056080044914ff0080be08001c92584ec80540818af3000234800e024bc0002e01e84c000e25a4f8013c080006708002570270f1002c073228005a125e4c01dace299003c0,
  0x80059f1c44cc800e08001af08001fd03c869005e080013908005db012235005456751c001e1860d8001208012713bfd6c804402f72c002e080008b0a2e10801e33537c0014365b9c0154080e963005cc4815e08021730008c8819608597d300003c803208018d10c1d18801282c0cc005208011e701545080145c960803dc08008cbd2e67080062b78440056057c380054b6c5f0008227d5fc005a06688800240801b050aee708012080038b77d9fc801408004d505afbc800608000b31234d8801c0845400048b228100054a5d968004a08005c90175dc800612dc88000a4e2fac00360803b23002868803e080635f00f13482100806b401d80803173000684801e0800137030360805008626ed0001c0801805b1f00034be8a98003c12d9500018080115f00138080120536940024080366b0051e480020831e9500073080764d69ac00020fe060009a,
  0x805cc90156a880960801ebb00ce7c8002080033b01a048807001b708010a0800dd35201fc80b4080011b02ca4c800c08003f10050fc801c0800b1b007ddc8066080e2fd002a0080de0a6bcc007e024a6800781a8e48000c0800e870a29c080a80800bcb0c8cd0808409ead8007e063ad40096080014b011ac08006080b79500216c8006042e28005a16e1bc008402df84000c0999fc00aa08029c300f08081a4037e58005438035001629eaf9400340800b514b4644800860d26400643a038c0012080015d1ca868800e2372a40010080026b241f4480266b0de000522f709c00a2080006508002b3049699002a07adfc05e429a2cc0012358018003c0611c000045dbd18000e0800b11007b4480360800c73049a50810247b51c00160807f6100d680800808b76c1000050804e09992f700001c800408069df005a8480600802bcd00108c800c,
  0x3d19801cc5ff430040e3d0af400ae0800b1500f018801808001d301bca880360800d87160b6c80021190980024080af99001f90804801c4000030082434f0000a08018080954b010b50808808126ef003a2081b60800a13007efc80ba10c3800014131a080030355ad8008a03db1c005a0800fb502233080820c4eb4009e080076d0037908208081610b00102080aa081b9190000ec8048080007f3f64ac805e0802b8d02f7c0814a35ee0c0062a4c90800647280a0001208009f5cdd12480205baa8c000a043a8800020800047080011b04fcdd008a0800a7f00211080be1637ac00f6080302903b41881dc092cb001c20820bf100064c8040080003d79c824c02a0800355053778800e08fa1400420804e950127788046080bedb00099c806603942000f208111df00438481260382f0000a077fdc007e08000f1029820802c0800bb70137c8804043f2480030,
  0xeaff4001c0801d35011e2c80320951c80106080038f0e886c804209de780036080138b000f54803c081ba07001164800c90a6ec00384d20c4002a080103d24be8880760863e4100021c80300805cc30007ec801e080098f001ec0804a84b33c00d00808803013fec80f2083ffef00008882f40532c00034061698007a0a76a402320f798000c60800a570caa34801208124b5003cf080480351c000ba036edc009601b5a000ba096612300000c8090db7494003e080003b0800043079c7100181a9c2000184cc19000404934d0001409e0a800060809221000cac80480352dc01ae0438f00230851c90004832732000480819289000e90805408fad51000058800608083530003ec8022093588000222c3c400280805615001eb480da32bab0001685320c0020081cb4300013c804e0803e41000b68805202a2ac006e,
  0x826783000084803ccf681c0006077e20007243257c00920839f610000c880a80827c17000f38805e0213fc000c080242901b8ac806c1184340056194c30000c6a3df800cc3a81c00150080052f006fe0819e08195130012bc80463acd58002c079d800022aa81f401d408000c1080016702c4fd001e02bae800360800a810317948056080006508001c12b7141001c08075b9003288805008005b303c05880160654b400cc6c549c00440438940082081fef70000a881a4057870033208037f300323c805e13df1000120955ebb00000c80080802eeb0031c480300b97175000004802e080016700d140804a04e0f400701541f4001e9c207000a80c8c400002d10e8400728de0d800ba0235b4003010300c013c0800035043254803203ddc8014a080226308b00c810808448690000ec814a0801a7d062f3081920804dd7001784800c,
  0x353ec003c2831b400240886e4b00005c80247f40bc0040080008b080026b05c58d00540a1c94009208009551af480803c08025cd1087d88040080013900cf1880060800373006abc805c0800c5f099bec800a01aa9000e00e261001b6080eb6300697c82e208007db033f4080340800c25001938803c080664d0002a0802a08001af09fe64804a08178a300009880360800287025054822e5b40500004049b78002408125030001e0800c08157c10008b88042080062f00665480429be5c000cc01f998002c4dd95000240802fe7057d888006185cd4014a08012fd004e0880240801039004a60803a0617ac00241fa6ac001e080048101075880123dbda400480807a2300035480180c9dbc000c080025700cbac801e080227f00069081d00802737000df080d0080121d009c30825e0813db300071481402a9aac0108314b9401425b5a200006080d513000384800805f5040010,
  0x803cdd0150a480040807b3500231c807e0803a870120c0800e01ecf400280800b1b1a001c80080f086c002e08007550eb278817c364eb00016bc9f1c005c04bc34002a08000430579f8813008029ab04db38801803580800b6382184016c080b76d000dec8014080020901fa0c80ca08000ad016d28807a5dae8c00d0085134f00003c804e0b6c28008608005e701d3cc803c01a38403365c58f80054220160000c8e5968003c080629b000d70800a080a9130003fc803c081f5d90000b48026080cfb300357880221a8dac00b0080112d0017ec806a0801147032b808014dca2280012085c0db0000ec80100a047c00b408016c30045b482dc08487ed00012c825208005e708006230027910132080028194983c8138080002911e104804876e414013e08000951ec870801a025dec002a5b5e78000411aae000260812ac1000be481200817e3300044c8072080e903000290804e,
  0x9246801ea0988ec027809979a7000014800c080574d002cbc800608057ef001c3080280714c000487fdcd000c20810567000ca4820e08665450000f0800c3303a800ba0801d390cf7a480724214a000f615a8e4002a453120002c080006b060a78801e019f84007602cfa00032080064701e70c801e0869f170000408046050f940008080fdeb000e9c8016081167d002a48805c398e4000463b2ca4040a08004450034a080dc25ff6800500432e800a208001df39079c812a233a30019206ed0c00849dc4c4011615f6f800460801fe109a86c8012080029302dbe880060809da5000c9c8026080a4c50001708060036b900018080b263000620805a080993100097c801c082c8430000b4808c08001010d753c800a080e657005a78805008003551377e8801ed2c8b400c02d388c04360800a671aa180808013f580002410cc4800ba,
  0x804f910008c8806c0802e9d0082f08016d3db440008080595700616c801c0819ba30022bc801e08005b3019260800e1c75c40012d73a2000c6b257cc008e08005931698d880c2086b47d00002c81cc92ebe4009c06d16400120ef700004a0809535011564806c0a1311f0000148004082a28100023480ba48109800f82484f8002a6ee09c005a080004708005ad07ec2100040801b3b0201a8801a08030b90027ec80180815b570000ac8022080007f0800089083df1004a08011a7310cc483700f7554000c082171b00144c803c03e7b4000e020ff000ca71d7d400320800d21010978803607a00c00240804a3900f26c817208111790030c080c2056d3400f0080130d04cd5c815a2bd298005008000710dbf888022059cc4001801c29c0014068d140022032058010a0800e7d00174480160803d03006e28800c118ef0002609c6bc008a08061b50002f0803c,
  0x9b028803240800acf31a03081c20837c6d00004480a60800577007e60802c080042d024088806a05aaa4000608197770000d880180bdbe8003c0800b6f001ec0805c01b0080082080003d080007f38697d001e08001b101060880a207f01400660a9698005482cf50002408005fb0094c880300800d55005aa8803008011690046c8801e0807f1501269c80140805e570007e4801808002a50270dc805e080189d00a03880c06b7df801bc08032d1004a40801808015bb05e230803e080011b071584801808013eb00c41c801e610598004008017410339d880c802318802ca51d59403b8080002f248a84c05408004bd0f65c48020a2a97c0022080033708006f1005e6900749d0580008e080d15d00507c8020080194901d48c80c4867edc0008050eac006608000c5080010701aa4100b408663cb000028806c080568d0017808046080049d08472c801e08001610dd5c8804808013af0385688012080333500072c80060800dc902f3e88008,
  0xe710003720802987006dc4803408006f100795c80080543bc001c08125b900045c803e080001f0b0450802a5117a4001e1f1aa0000a080028102fcdc80420f87d8006808002830325488016081727f00009c80180a3c4400b008000e5199154803c101ee4009408003f51e6b4c800804ec64004008004b1039f9c8072080092374ab888038164758001e07ae9402b60800cbb015d50816e08008ad01baa480f047a8dc00cc080007f1292f480a20801bbf0025f8817c061a80001c080058f0b839880b0080044344ad28802219fefc01742000007080004928a6f50018085256d0001bc80b00814ec700175c8036080026b08002f5007dc10078080335b008a50801e21058c0006108a88001e08019990010cc803013402c0004cd9e3c00240811b0d000abc80140802d9d03a63480181cdca400a05faeac00320805701010e20806608d0d5f00002c807203ec50019e081a231000554807e,
  0x8019510022088060073698000e08046b10003f480340823da10004ec80aa08000670800097a9a60100de080585d006f7480820a41c00042080b1e500c29483b0080013701f13c83b808009f500d554804e3c1a7000bc0817e4f0006b880129c14d400100807b2b01569c80b008064f9025a44800a0ec9a0007808016072f76f08008080fa21000d608016077b14002c080023b080036d00e78d00d6303330001e04dacc0050080de4d0004e4800a08015c1000c0080022ddcdc00ee082ae110002a0800e080380b00197c80068b1df8002e7238c40014080020b00edd48004082e3df00051c806607a76000e609392c001608028d500cdf880e40a9ce0004a04a404010c31a8a4005a391c8000d808006830077d0845c0377e8001a08fc199000014808a08000ad01925080480801b2510e140803613039c000463d89c0006839c4000326c94ac00420800a1f069f28806c,
  0x8649810000d88008080f5990055d8804e02489c001c0800fa30219248002080d981002260804838861000420800773a373b4801008087a1007d4c80260d5d6000ba247b5c000c082f11f00008c802a080035902ae0080100800c6d010b60804a08058f100034c801608230990002a080501251800096070d5c00f6080e2d30007a8803c084d5bb000050802808013f300c8a0800c08026f5001308802a02e1f400260eb8380016085b08d00006c800e08116fb0003a0804003ee20009208d5440052080224f0333d880186774a80302080014b08001c1128a4504a401afbc0048071fb400640803e87009d2c806c080044f048f3c802a95c7a800060800989a1e35c803c080017b0189fc80620251f0000a0803f0b00a0ec801a189bc800060834640030117454000408001bb07aba4808a080007105d840801e08d57c008001b21400b8080011902190c804e9b2e180030,
  0x8a62e8003c08002771fae20802408007554d18b8800e04640c0004022c74000c08afc2700003c800e080022300c28080240803143029ba88034096a9a50000308042180d8c00180801ea100de8480b0080017b288134805208019b10cffa8802a0801ad70130bc803e2e1f68000a201bf401da080139300468087be08000bf08001e7029eb50052080099b470e20805008461d7000040800a08004e100adf480024255e8003a0a8aec0038080080500f7ac8016080001d08000ef22d3290044219cd000100294300014346d4800820811ef3000a5c80260804555010618800608290c001ed06c3000702e38300044080cae5000278806a080279d00320480140805bfd000b5c804008009a900d0bc807a2b991800284588c80014035a20001c080079f2b729883029ff0ac00a01353fc06060801ad5004b78801e08004ff03b8bc8048085dcc100006c80260801f4b03b9c0805e023934001e,
  0x81241b0030f080240b37d80086058a24006089809c00b223b66801340800727bbd410803c080017500c2d8805e4e006c007862fd9c003225d288002e08001f701584c80a8072fe4043808003d70071f48024083158900024c801a080082704ca908030080048103083080543d6628004e205634004e080098500e5308006061ad4007208024af006ac0802a027d1c0022082dad3000af8800801d6f8000a0801b470a704c804e01b37800020d2a24002a080102b1c76b0804c08000a7072b2880020800f47093dac80842d61f400940f9654026c2a7d8c0010127134016208005950085c8801e080f0430008f48006669b4000545989c800080d6678001203ac24000c081704001c0803a4b02750480d803de2400f80800af307dfec80a80dbed404e00bbdfc005407fec400305631140022,
  0x2bb60001808384d30003f080122026ec000808004cd003aac803c044264012a08008db31bab08096251f6400245804dc00500bfa4c00ba055d98004008002572ced2880261f3fcc00de080051b01a960802e080009d080015101a9650492080094305406080261865ec004c084131d000174801e080199304cc80806eb7e3d4011e080032b79fc98800c080230b000c90812809dc00000a021b1c001a32f008004008017c90010c8801a080142f00eb9c80249a289c003c6697fc002a09e64c9000010802a08007c3709a4480283915b400b40a1ac3f00000c80a80810f1b0026dc8008080221b000ab48022558b40006203034c00ca064548018e037e3402dc084a6450001dc823a08016d911a56080d808420d7000050800a080129700279c801e080085120dd20800282597c013608010910271b0802a081ac6900080480240804513045a74800c0802bf30963548006,
  0x1ba1700026080016f0943fc80cc08011f504747c803c0888c3f0000c48106772758001824598800cc08000611fa76080aa080353b00a9ac80943dad9c02a234d0200190081d49100018080b00801237001ea083480802135015310806c01ee48000403cc90002008423190002f0800a0823bf100098480ba05abb8000c090617100003080023a3a14001c6f4d4c004208092bf005d30807adcb5a4000a0800fa3001248800c3481b000420800191080023b00b76d00180b8a3400322d82a800887caf58001a080b13100310480ae08000e953a1e8807e0803acd00068c82ee097dd27000020810008054d1008ca0816808001670ac71081ee0580c400ea0287e00004047ef8001e526e3c005a04ddd8003c0800f0b011cd0800608011a10e169c805c30041c001ed1eb10006c0a2da8002408963dd0000b0808881a74000ea0c1bb40006,
  0x77150005408006cd00788881140801709001b808252500ac4013608515b100009080dac550840340031c740054089e267000024800615355800ae08008a5007e6c8002080042d1b2218800a0803bb9021f0c800e0800883114448803008044a1000958805808bd58003cbbfad00044659878003c08001f302b090802a1d4b24016625113000720800751005f34802a080006d0800577038239005604b3ac0028025fbc004a0801445001c78804008151cd0003188086081ea97000304806c081e71f000604801e01ec08003c085da27000190825857ea4004a408071db009a288010082027f0002b8802408722d70000f0800e0809815000874802e0802b270611e880200801b65091cd8805208027350114248024021e9400025eaf08003adb0ccc00b403ea6c006204983800040f72c0003e083b891000394804606f22800ba17486400301df28c002a,
  0x15728c009a08004451e1a88829408003130177608014080145900ad3880d803fbd800460800373004efc80020b2d08001009f7c7b000018809008000ad4845d880080811e7300057880180845299000278805e7f84bc003602df90011601e7e4001e08028f70255f881ea412134036608062fb00e628803e08254f5000614803c0bfd94000a0897000008080623b0012708078500000297e42ec01c08074e7001ae88038c8e228022c04dd0001621c5fb40026063d1000880801ab902e0208068073d500006080326b003e9c80406855fc006612418800380840f990000c88012030bb400b4031804000a0802861001848801e0f6abc009802a7c400b412d414001208011ab072c50802808015172f18a0802c115a680058031e480020080a9870035088012080034707545480480800df3007b64800c080425b0122d4805e08000354bc3908020,
  0x3ace7c000c08008590177dc80d0cc0e1c014a08003df035580801a0800e095955d48018c0ab04001e167e60006608038c900d8a48028070bfc00445b88d40010021dec000e080128f01a300801008004c1018ae0805601f25c003003cfd4010808041f90013dc821a08000e31b9090820a08009a305e35c803c08003131216748014080064d78a714800c0ff1fc0046080026900c2e882ea080004908003fb041105012608246a90011d880a6080019100b07c815c03f834001ac1a06000060801025012d7c802208002e70e74b08024080405d0012488014080078b0029e0801208005dbab3e448042055be8000a0df194001a080007f167ab08016d82d6c0066080460100af98800e08a3abf00004c803c080ceb70003748016080013d036c18803e0273140028087dbc000c55a13c03500c6aeb7000004810009099c00ba3172800008080add50047b080ac080094900a6c880ce,
  0x805917002c48804c38000038b7620c0480deb7000620808e150044cc800c5e9e1c0004d246a400360800445097ec080600808d01000300805640da940066b8a7c800d215545c00460858f210001c880f0217a8802a80806d0f000818816008001bb175b48812608060bf0031bc80d40801e0b02d08c801e08139150005c8801608029690b41ec80421eb028009c0802653047eb0800808005d1ac1ec0802401e9c80006081205f000a7c814a0803325002db8801203c7fc0006049da80066080153712a5ac800401abec013e05bff801886b06380096080075700325c803a080006d08000bf23a769005a0807e7300222c80300800b034cebf480081283bc0028080018d080024b01d76d003c099fb5500000c874ac8f08800e40a7d60002a0889a40012027af800140842ee3000040801208001cf16bfac800405ad2c00540800a7b0058a48006027d20002c055658001e,
  0x2be38400201e047c000695b780002808184150000f0805c080052f05dc5880060808a490077b480040814ce7001a94803802d9dc00104dfe5c005608000d308c708809622630c00840800eb10aa11c80a2080ed5b000850813008000ef00fcf081740800d817224788008644de8001e09a2e1d00001c8006080026b009950802e08001070800125189b4d00500802ea50490fc805e0800e5d4de548804a080183b002264800a080386502bef08066080030104f3bc80260bbad800c4080c1490038d0841608031610366648262081395d0010e0800802a77000100800b230855f080360807c1b00078c801e092f88003c080b875003ff08036a8d17c00080822a2f00026c800c0800fd9055b8c802408d681d00002c8018092ef1d00001c802a08001374bd0d0801008043a50078f0800808003f10160c0803c0800593921e7880641aa300006e083a8d700016c80480800bb7007b5c837e0816a33002e28801805f5a8001602dfb40002,
  0x8008db4f99e8802a09ed7c0004080280d00096c800827a8a4000608855000f607645c00061e8228000c080122b02506080060833ba1000544800a0800c259db240800207f4a4005208002e36fcc48802a080a65d0003e480aa01e65000063b46ec00120815ddf0001c080340800773469d58803208002b300c544809625262804440830bf50001c082bc081ac0f00088880267b4c240076128010003808000e50195e0803a0801c4507db448084080398300153c80ba0824b69000690813e79bbc400140800059032af4802a026cc800647a76f0002c080ac5b0008788042080026b05ce7c804611c808000c081a7af000150804208021c704a4e4805601b4c000766f0dd400320657b0000c08001a31c76788006047dc40016080120d03cba08012076a34006602a870001abb800401a89a04c40426058fe000320800b11c3b90c8058,
  0x5151c003008003f5737544800c180234003e05345000420800ce300431c80b4080253d0158748076080110b011f888020058fe8002a08065fb00220c802481dfb4008e026700005c087a8cf000068807808015d7002138801c023fa0051e08538df0002448064cb2974001808016db0042fc809203419800040800065080018503ef4100060804ea1002814803cd7e4340002051e980042080014b00d67c80821fb150006e08008ef0232dc80e20803ec900051081a0024c70001244b8ac0006081dd5b000da0801e3d5ac40058080cbc300033c802a08036af00996080362297c4000208015bb009d30800c076cb8001c080003b080007fb6c6a1000cc6bc5805340ae660001808f72c50000308038070180005e08013af17763c8162080010d00de00805c080009d045bf8801e1655b400882b2834003208000b30572d88082c66eac00eac53340002c,
  0xdef9c00060241b00054080830b000858805c0802e93057350802a0250ac02c40a51cc004e045008002e080052f02559c80ec02e3c404ea0818cdf0016508018025a40000208161c00100800751017e448012024fa800ec08011fb046f6080d66b64fc00141440f400040801f750009fc805c0808ad10084d4800a0801c81004d288024080060d007cb080267185640004080031d007524802a08209cf0000a8801205ea9400260800ae74849288034080811d0047d080b60815e470001248288080128f03c574800608004ff00cfb8837208013ff0053fc825208004630602e08010906000001201c6d4002c0b657c000a080040f11781080241c25b800180800a13001bd880080800013179af8800a307f1400780801faf02583c8078080036d00b5a4801e08149c50009d8802a0800d3f00194480a80814d710001a4813808161e7000144808c0302cc0030083972b0001cc8034,
  0x8006b9819390800e08004690053b480820884e15000030807808005152ddec080140805597000308805428d650001879b640003a0a0adc002cce0974001c080d8e9000bc481500805cbf0253d48186080736101c230852238111400780800c7709ceac802044032400064e52f0007802a260000a031074006e0805b790014f08072626554005a0819f4f000338804008005cb0ebf08806008002bd00b0e88008019fa800280803c4f007cf8803008c60fb000078804a9d59c4004e080020b51a94880340800e0900180080920a42cc007235b1f8005a0802ce3008c6c800a0806bdb00d8f080501767b0015001a27000c008153b9000290837604f0bc036c0a1f22f00000c8086021e20001ec721b4000448506400200800aa9004ff480040821cc1000b94801a081eabb0001a0805808221bd000ab08066068a0c002608009d90385a880ee0238d40030,
  0x815a55000aec801ea2d3500092080a3d500114480948bbf9c0194080715f0014a4802e08000670cee20800c0800a1f009fd8800e0800ae701029480547516cc0142080028d00b04081da0801cb70211bc80ce080103d053930800409f9009000018805408001b701314082720ab19c0058046a7c00f00803d4302604c802403de84001a7723f0004205bb4400220801c4b001788807e0825fd900012c8050080833f006284801814005c00a60849de70000f0804e08000f10222b4800e17bdc80034080008b048ed0800e0c7ffc0054080024bbcd7dc8030082982d000d0c805e080098500dfb0801a088412100008c81267a4cd0005e01c11c03ce08058970005f8811408019cf031d9084320802b9700077c8030034e2c00180c5292f0000048010be3764001222cc38000676ee4c007408276c001801cf9c006a0a2e4000180800151764370801e0e7e4c0042,
  0x800e71028fe480600802ec300448c80c40800b8d001af480d2082d65b0000f083b62cec3c01180803307010b6c81ca083ac4f000160800608006c50030dc803a080c5950082e08026346f0c001808074e7001ffc800a08238690005d0808a0772d4002408004c70095dc8006426bb80006076854003c60d0ec0002080006503586081140807e6b001e9880100de2e800680801f4b0022a880280ed798001aad986c0024701f5c001c0ab24cd00000c802004d594001ebf5ce80004c92dc0006c09a805d000018806202a38c00d008002f908007eb004c7500c008039a103f3cc82d002e5cc017605585802a60380ec002a022f280022080395b01740c80481e5f64000208000352f47008034040f98005008009ad0189b8803015ccb8008a08011a1031f2480760805e8b001f38803208000d30321c4804c08005030d281c801e08021730047a08044265f780016,
  0x800b4700719c805807314c0218083a7b70000c481a86a034400020803059036968803608091f900029c804c080013d00bc9481040a99cc00dcdb68c4011433929402be1097700020080103f02a7d0800a08004930189b48032063b9800a80857d800e80800acf04d7a88030080169f02b15880240800d136f5f708002437ca40036080222b09488080220802275005afc8074a44ea4001212ae50006408006a1004c388062c1e6d40090615de4000a080008305c5b081680806193002be083628c57e40096080085d2366308174089a1fb000038800cae21b0001e081916b00182c80a80800b2900262c80100823cfb0005ac803c08001a303a3ec803608005cb996ae0806c080006107ba98808c0cc65000ac05e488005a0800d2100939c80c80560b40052043bf00072a3e45c0036080bb1f000660803208021fb000cf4802a083dae1000058800a03042c002c,
  0xde48c0072047ad8000246f7e4002208005db00bd3080500800827017590802221e3c4001a055ef8001208a221b00001c806c03e8b4004851a154017219b3a8008c080009503c61080fc08f558000608002efc9e71c8012080b3110006c8800408002ab080033b01c9e1401a0511ac00de89aad0002208133f70008f480240803dcf00954c806c056c7c00060800683004c80804a0801b730019f4806008fc451000044807e39edb000be0802135005c1c809e0811e2b0002188028048b8804ec080019108001fd012f310066a0d124003208031910028a080126c757c002a0801591000cf880900800d8d51f4e88082a34dfc0030080c0f1002a24802608001250800377014169004608005d10031748206226e40008221ed9c001a085631d00003880120821b9b00019c801e316d1800d80312380036080650b02465c80160811939000360804208002ab6853bc800e08002f90595c0805a,
  0x80555103197485420800013080015b0fadc102080800515016170802a08a7249000084806e08000df080010102e1010016080015b1a75c4800e6854680054166e1000480831a4d000380806c0802a25031a9880101315f8003c062f10005c1471e8006408003592193f080080800cbb00c980807c04c788000201b3ac00ba127cd0004024f1b00014080059f0223e880048275e000540800b1b002fe8812808000c10a2ba8800a080044f1224e48084080008b42c44480540800f5917384480360802429015318803c028a40005005a220001e081036d0014bc8048080089f4da45481cc051cfc027e08031b105cec080360810073002a6480060860b1d00005880464e83dc000e0813a990005e0800c6a4548007603c18c00141eff940012080051b156490802a080448f003a1c801e081c98d0011c0808408209a5000ad8804e405bfc010c08001bb055e9c826c1c1ac400163f1e000192,
  0x8007ed8f73548020845f9c00100223bc000e019f1800300801f99003e38800a08ce1400e407d3ac000e080056500fac080400837e6100024080180877e4b00015080503e6a50001008006d9235770805408001750136f8801a08020b10056fc80f610fa08005408008dd0022a081b008050530048808216876d64005a7c53e00058080009d0800281017b51005002339000160267fc00c2080094d010fa0832e1a1894005608009e3292838802a080085167591c803c05ebdc00461ec6c0000e06f244004e08010f34ec238803a01ece4005a08005994e60608012037fec0078080019103237c80a41b483400160800ed105ca78801ea00b0c00120804513002e0880962c142c005c0cccdb1000004806a0806c55003840819205ddd400b6082c6cf000070806c08149f3000278803c18c1a0003a08018711df4fc80125f73480014044960002e,
  0x80070904eaf480deb548e8001c080065b101e80809c0807fed000468801808000ad498e8880de080010f02f5bc80260be8d000f401e1c8008a0a869c001e1ea0c8002096f53800ba093a4af00003480060803341009428801e32a5a40036021530002808047dd0004e08020dc8b60003a0346bc002c01b04c0016044a180008076d0800160e277c00bc35f5cc01ce08010210018f8823e9160d4011008001370965148208080285d005d84803608016070a8780815cc5287800b0080085d34bab880284db668005c08023dd1280e080044c68d80012080334701d6c480500929d1300001c801e6bb1c8004808029f30007888028080154301ad788152084468700004c80a615ab1800ce080940100239c8040080004f080005328386d000e080bd170015b0800c270a48004c1d42a000da04d1ec00ca080230b06b5088456080006bd5a584800c,
  0x852ff70000448016080058f5b3e90806c0ad088005a08098bf0042e480620801a2d2323a0800a08000bf08a804c4460deb00001c04de38008c2fbaf0001e141634000a08001f7032220806e09a4bc0012067a20000c2d1c88000c28e230009a085e1fb00006c802c082bd7500056c802e083bea3000048807a03410c003608009490024088030080005322022882fe1d1e1c000208001c101eb188034081e44b000360806c0800c891e133880c8080014b04481880700d7f8800f2080c119000214804c080a17d00e31c80cc08001af0abe0480420803ea102db4082004fdec000100800dd300dce0800c074a180050086ee4b0001188030035a08006a14a324000e08040870184b8804808066b9002a5880121792b400dc080031d171384807204b5e8000208043f9002cfc801804ca740052080d7a7000690857c08004e100625880080631e800123aecc400a8,
  0x29fb003460800a7b5e97dc800c08972190000fc8002c293f8001803d7f8004c0862b6100006080380805e850007d0801810a380001c08046cf0100988042082662300009c80840610bc02000800191659764808408078fb000bd4802808024af01058480a407c94c0180068534000c088094b00001c801c080008b080033509b6dd00020e56a800640225000018031230000644b05c007e0800527004c68808408003df0057c0805a08722570000248038083f62b00004483b2080012526bcf88254109870001c23a73800365feecc00240310bc002c09a854100001c808e1078500036086ee37000054801a0820555000950802808002950068408014bb42b8005408515990003b080369a97ec005808796c70000b480c6080419301b168803c086410b000030813a12f68c000c08003d100403480220801f67001080809808000a3030d908028080073718f60080a439f5d8004e,
  0x806d390156bc8016029b98006e158d1400e8a6f07401d60804ecd00068080ae0d982c02b6080009d03b478825408000bf097bb080520807ef7000c6c800e04d570004c08000890800463027c1900361010ac002608033fd005c0080e80801bd901629080180b1600007808006414b68d08032420614008e6305100050080114500217080181b31c0001e888dac001008000fb22455c800e080327b097258806408695f30001808030080312d0970208008602b10010608000430ce1fc8386146f08001c080031d011dc0806c080020901501880fc080610f00453082b8081b77b00018080fc0802b6d0084a8802a080006b05253c80ec19bbcc003c0550f4007e08569bf000038800608004fd0425a4805808024410e6ff4802a1a97a80008213f9800060802fdd00e714800a08013ff005298804e037c2c0056080092b2817a080180804d2f001930802a080010705d42480a6dc90b00200,
  0x8004eb3277148008080340f00182c802e08003b300d650801e08013932e5e7c8074080bdeb00a9e4802e17f7f000304d57d0013a1bfa54015c0804adb00116c81f80717ec002e0800923384e8880142d4c90000c08d5d07000088802408016d9000ad0802e4cc284006e5106880072087026d0000448010080115900ed54803808c84770000148070088404f00008480620802ecd034300817416c22800c60801d710090ec800a0800859020238805c54ae40004c03b7a8001e0812bad000cfc80600998c40018080009554420c80780805dad001fd4804208014a105b27880ae080137b00cc0c816a08004093fb948805e081cfc002c7c055c002e188dd800720fc48c002c03e23c000a0808c470089e8802403bc10000e036824002e294a3800060807d770003b48026a36580000a3f69e4003801e86c005408037610036f480165b4c280092,
  0x801279000f00805a084ed2b00003c805002bcb40028085b7950000b4804808001df01434c80081800017080003b1c8555005e1a5200004202b14c0008080d48900798480a04bf9cc00ba0805399000a688498080166d1a4d98832c04e67000820cd82400620bb828003a0800b5703ca5c80020800649067cf0805a05396c007054eab40048080022d033c54801e08001670521d080060803d85007224800c0a62540008103cf4000ca4979401020803901006a4080360800a1f003314802208028c10005d0803842cce0001c08008150058f8802008002510069b8806c08008bd3727d0800a07b6e401d603a5b000660800161017f2480060801271072e488022080020b0c900c80300826437000204802a1455c0008c08026f5003ff8817209db3c044a08061ff0111f0816803cf6000080802f5700979080124e05cc00060817e37000260801e0233bc0022080010d080018d035b210042,
  0x6cddf8004808003df07c868803008506b9000088806408e878f000060801205e95c00121ab6c80006276894008a080df330004f8803e08032a70061c480120806713000268802808490a300013880604b0d68002a08000ef45d4f4801492f84c00180802f41041bfc80e208001a323e03880a8083570700073880504abb2802e808001c1080046300e7e9053222209c000c233cc40008083a08b00004c801608ef5250000608030080023300c600806e1ec37c000a080b80700039080200804273002950800405ee18000c0802c1701f590800e03e93c001e0202a8002e162d4400206256840012140398007c08002b308004cf008ee1001e5cb9d4001e01fae800ce02c09c001621bca000e408019a304b43880bc0ba2e0028e08007370071e4800a08009350030f0811008008050020b080cc0803463001178807e080081539f674803c080a63d00043480420801da70823c080a0,
  0x11110800300800c5f530778808c080130d005e6083b81f3c5000020801145009fa4807c0800427463e9c80360807f1500cb88802408004a90532808020080008b08005930215c1003663899c01a80930cc001a01fa30001c082737f0005e880301a0388000c6d4220000c080020b080033700cd99002603074c000c1bcf94000608002f5047ba8803408000e504f1108242080473500274c829e01aa9000143491a800400800c314773a8809c02d0f0002c02796800360885639000034800405252400fc082027b00027c800e2772b00024080474b002488806429cd600024028c0800e0195a58002e08008ad00396c805417e34401f8080007102aec4801a0801a3f06f290809a0800f29075354800e08051b90049a0801624ba2400120802fb30046b08008081eeff00014080409093c0001e01bdec0126a7e27804e2642344006a01e3600044,
  0xbe9c38000e038c2c003a59c47800320b2bc4009a08000c508000df070b31003208002ef08003970056bd036008016151d87bc83580800b990ecfac8006080a8e500429080540800bcb0c34f8801a9a98a4001c201d5c0002080399b037618808e081212500222c80840803c2900432c80380800d854793d480300628b4004808006c522d8dc80300e3bf400a0080e1d1000b348054080555b019ee48014024f34001208001670173e0805241f6ac0008026e6c0030080cc91000c4c808208ad6750000188036a4f01c009e0ba0e0014a0528dc028c0c1974012008003f1062f348030081e589000d448074080f5cf005a4c80540800335057cbc80240800abd57cd9c801e24b780006c05454800100803af3000ee88428080a7fb000aa88016080491f03e4b4800e9035500006080b1e50003048040224fdc002c08006d300502c808408044db0004dc805e03b388000e08006070e821c800a,
  0x5b2f0002c0807d630075b88078080018508002bd00a4090114090460042608000ef54923c801e08b2e5900002880520801f510055a4800c4d193c000808006a100b084804c0837fbd0001bc800e3e8a4800280800c91021498806233b3b400162ce30800de080112d00ea3c80260801d8900e53080d09712b000260480ac0052080085d013ec080260801cb5001b74802e082bd800080f07e80016082044003608001d3049b908024ccc0d8001e3852cc009008012df004b9c80a408802c90000c4808229a480004e080155f00c3b4844641f7b800880513d8002a080041b00dd34802a08001f73b08e08128062c5000580c46e0011a0cdd34009608000170ea9c0801408043a90003e88052080246b0006fc80300801af3044f34812c10089c002c0800b570014848030197e0c0042ab7a80000c08016f7123d8880543a25c0007c080340f0031988078,
  0x8b150f00001880bc4a5dc000a008006cd0e1900800c08094b500bda8801a080139f002954803025feac002a046a00002222b68400800801069019a74806ad0ef48001a0801b73021c1c808a28b160001202e87400ac085864b0000848024080152901cd4c80180811333004dc4805a0639d80008041b1800520807e7d0062dc804454eb9c001e080013300de8081d427cad806c402be30001e0802afb0b27dc802a4866c0002602ce34000c080db3100241c80160800b6f087b70802c66c32800880475c800127e6d5c003c18824400200800755d6baac805808001af080037700a2cd00021e27c80022080cce50001ec802c080b111003e3c802a080326f0085a880220c6b7c001a1e823003f62b8b7400402c2014004208216890002a08066470784001e085a7ff0002588018021f1800603f26b800487ac4180024,
  0x80063d01b9d8804208099ad00195c80180805ffb005f348014080c7a50003ec801808004d500587c800ad1bb7800204c3ca80010080011500f258804808e77db0000188084c551a000180801a351d44b0807e039ec4014607802801061b04ec01400504bc019808000b31f960484f0080c3a70022d4800e080134f0f7750800a246e6400740252bc001c32d5dc00060826c27000330800c080006d080021d1e1ba9000c08007cf0081008056043504002a5c6c00003c3562180084084fc190000808064081e2050000d880060803f670118a48006080089b0e322080125ee2c4008a08031390007f8803c0800607036150806c080856d001698800c08004251b5d0080202f6140010c27c3d80026080179b1caa7480540812c6b000164804e08001990b1238801c0308a0000e0d9b1c00a60976c4100001882ae7dafc400e208011e704f2188186080030103b484815c1ff854016e,
  0x800dc9006edc80080803623002f8c800a080017f78f588803ea3096c0004024f8400627c5eb000100301500056080b3930015bc8046640b48001408352750000b0803a08073e50066b480484280f4001e087d8b500003080ae046be4013a39ad60004808021d70020908136080a6cd0007148284080015101665481ae08003553e034081e071b68000320e27b4000c080025103037c8054080ac8b00371c80400800b8d00438c80600e39c4002c08066b50029fc8052258d2000303dc440002a125afc004808009d900ba9c801408021e5000b3c80ee0800aa909b118800c08189f5000240801a0802b7b0029e48018080178d002a74811a100aa800a60800409383a24804a0802b13007348810c52b9f0004e08019b1084684808048e08c01c24762d0048c080549100761880100393480060923e08001e0801471011784801804e12c001a0805a2f01c3a88040,
  0x2503f8002a080016f195f5480a4080478900f50c80d2080002b169378809c01b6e0007e05ccec00d204bc8003180e3fb000ac063348009e0b0c14006c2660ec0028080c2110001a48186081dd61001ba8801217eb54000287dde0008422220800ca080228710e2ac8054080009704a88c802008084770001cc800401e6840012080078b0030908006061b540060020b740078dd12640024a05a8c00080cd46c004608000f106bb508014080013d01e9e8802826ee4800020804111000b5480226ab75000861feebc00b4081bb59000e0c80ea1674f801aa0803d1f04375c80a208007bb072b50805808007790264c08042082aea700005481a007cc04001c081633300069c854203d9c0004c08001af3a76b8802c4460f0006ca3f538003a08002ddab32f4801e106968002a080531d00618c806608009591fb2b88006,
  0x342054002408a10410000b4815c0804e3d000684821c3dd30400b008002d706757c8220d1d4440132080ed07000150801a3e317c005a0802113079838800a0801c4b0008348068082ab510001fc801c08000b3080068303264d005a08012791d89c8800208958c900001c80180801c73010d0c80781ceb3c00c030947c0028080008302385c80b60a6178004c0800419011a60800eb066cc002401ada400541532b4009c08ace2b00001c805a086d31f000128802e4db55402a2081370b00276883a208003e56d084c801e08020ab055a18802208040f7000d8c800c5284d4001e0806ff1003510802408029ab05d7c8804a082b6fd00038c800a080116301e9c08014c8e918009a01f1f400560ff838009c080565f02d280807008014a1150a2081a641ce94001048c3e4003008005cb0029dc805426763c00480842f7d000054803c98b65c004e08081b30023b880060806367006d148072,
  0x1a82c016e22dd78003e0802f0900937c80120480f80034080018508002570814b1003e2ab47c005a08009c7002c80811e037b54002a080010d012990801e081222f0000cc813e0802dc5003e58811008a00b50000588084080226713a930816235d4cc00900801b23000a3480061ad0a000360800a6101832c8010b65dc4000c080235102ad14804e0800c9105e7a0801801ad30009c0d9db8003887fae800040803a13019e0081a001dbc0022e76079c026a1130f0012408007cd00574880428d3624007e08011470144188024080003d080031d20d781002c5810f8003004dfd8001029fcb8002008000ef8292b8800a08002f900e40c8072619bf000cc08a045700001880900806647001ae880f00e2038007a0801e1707f834809001c3e400720804d590129e080240edc080016080077901b33c800e3065500042080193100116c803c080d687001e8c8004,
  0x80dd3500023480260806c310058e8802a080487900d9f4812a080025f019410803208014d50041b4807001e60c001208007db9235388018080079d00b538804e0dcfbc00ce08000df0800269031ee10004083c52f0002288024050fd000d408000950f4858803061a04800342b43a00020082a8d10001a080dc084af590000d8809802e94801aa0f724c005e0814a1d00010880781830d80050080001d08009070903e901660803ad50175bc805a080b1730004f8800608041b70051e483bc4b766c006c07b04c002411cd0400160802f450009d880500800bc30716d88040080b37d002cb8801408003470511c0804608003fb003f24824c1b1f2c0042081589f000978805c080eac5006d60800c0800d01001c28805804c068012608001f70095ac8146bbd3c00036080071f002d7c804e08008c3122eb880100aec48004808cd48001e08062e9002cc4804409a0e400280805c6f00078c800203e3f0032e,
  0x2019d800060901aa700003c808c119464000c0800095017fcc802a08039a7002a3880300800e09195068802408003552cc99080060800b990adb64803008018a71ee39c80480cfdfc0006085a7070002a88030082f04500095880060800aab053bfc803008050e300914c804208074e10004588040035c5800bc57e68000400800fd3007e0080381b0fd00208080001f123180806c02aa9801be07ee840018080294701ba0c803654ed50001ec44254002e081f2e5000198804208032f3000f0c80380defbc01240b0274002a081826f000378804408009057179e0805208016e5030aa4807408114eb00053c801808005bf06b00c825c46fb9c000e0804bcb001f70801c0801cf9001f68801e83f8ec000e080a6ab000ec0809c0800277053c78c1c60800c7701bec480d2080c893000c48818c080005308000e30ab54100500800b5711d46080e408825110000688070080015b080040901aa19001e8e9e3c00083bc96c0004,
  0x80240500420c80383fa4b4006a0800251007ad080084526c00040949ec000300c5ee0001208738e90001d480a40801369002a14800a0808f710008a0801e080022dbcd7748024a6929c02de0691a0003008019cf0b4140800a080440b0004748062090dd80006080b72900014c80ae1a690000460804a810004bc80320824d070000d0805208755e10000b4817007b61c02a008001b101fd248034098bafd00000c80740b758c001ecb11c000700800101045420805008134050026c08004ba74b80008098e78001c0816b1f002c1080da0800923145bac800608002a503c2b080400801ae300d290803217b2dc008408007c920dc44804e0804b5900041880040800337005e20819808527d10002d082ee08001f3041e7484bca50c0c000808021dd0ff8fc805e093ed000140800151039028801e11483c00dc01e00c003c09ab2400060800f674ca8b0803c080014b4a74c88018,
  0x681620004c0801f97009b588062080017f0aea1c837801b8b401f802ce04004c0808e01000b04804809b063100000c800c080698900d1f480c608019931e69d88056081dcb70001dc802a0a7d2800f49d5e7000900800a810cc6308054039a9800c008740f50000d881824534040108080263501c2d4812c0ee3b4001812c254002e74859000424cae14001208030370012a880ce08003fb1c318c8006080002908000fb1e80210012080091d01e43c80c40db2c4006c230fac0264080e8e1005f3480e4081aec9000354803201aa58017e09c084300000c80380feeac002211734800a80803419009318816408172490003a08036100003d8db9fc803006b2c400180860d2100022c810e080023b28e928800408002410d6e00800e0dc354004808007b5024c4c80223ca5300038a2c8e00132cdf604027408000470848048122080049d1d77908046048d440078,
  0x80060d75d6e080442a1dc800348164b000080831d810000e080ca0803d21004a4c8044081174f000cec8042032a40007c080052f032b3880380849880060080071394adb88012020a7c003608017f5002a888084082984f000080813e081dd9b00016c80a8089c2c900008c82020800f7f001830806809d46000240808acd009328805e0cc44400320800095080021d08d7d900340260700030080097105dff08024230d7800240802965033ea080f00800e2700f3c08026086128b00005c80be08055270003d880ea80e86c02e2080017b0299a0802c65b2c8004208248f5000fdc807208023d500112080420800503053b2480cc8427ec03881481ac000e0d2038001201ce9400766c2bf80020252a880034073ce00032bb12e400644b65ac002a080095f021060801a0800277007c9c80160df440009e080394100d00c80046ad9c400082cdd940006,
  0x3392404d408001df0c72b480600801fb5011dcc8006836c10000c20d048005c01c580001c049c6800144e71600048081692d00251080066a02d4002a086bd0002a0800e2700622480120821049000c9880600800aed01b158802e080903100084c802c058abc000c08000c50800139024f7d005e0802a6b0040508114080dbf700133880c60a69bc003e3c6040000c08004a30d5d58801e035384008a0804c0702069880702704f8003206de74026e149c5802c403abf000140800e5d022798800c08ceb5100007080120801877031ea4800ac6d0c8001a04f8c4000661b1a800248266d0003c08211af0001b8803c0800047080058f03fd41000a0805135000564808a08007f7002d48800c08039fb00a500835409754801c8080ba790002e88038080629b001448809c14f5a000180806a87000470801208059b101f1ec801c9f4854003e8b01f8001c,
  0x2a47dc00c20812f310026508024080aba700833880ba0351dc0010020e2c00bc08d28c007808003710067dc807008006414090d48116083824b00008080f450f9b8013e0c975c000e080010f3952008010c81ae00044980248001eb513a4002a0e04980052250e84005610ce2800840f4150005e08d875b000084801e080014b1e98b8806c0801e4d08d960802010412000dc080622101924883d4080062301d500822608024c50185dc8122d31db0001c080094fd0a628806208005a723d91c800a08042cb0005a08104af3b8801080801ab107b7b880cc08005998783b0804c1274e8000e080399b0047ec8004080dc610013148008042d24005e080227f0294488008089b18001c080061700b5e08036080b56900216c80560800853042fb880fa0800a6108da2c803c2a420c00440552c4009a08000c708000e304fb61005a0803af3001cbc80aa080079f0ff32881ea,
  0x8024190010508078082351300018080320780f400120865f2d0000f8800a2e2f540030081df5f00012c8014080183b02380c804606bfd000e008002e72c2d30801cca1478011a080055d5b07c4851c08014e304085480320e0ff8001208058c700044c807208093f700110081780800aab006810801e031c2c00c003bba400120802159127410806e0810ca9002b84804e02c0480022404de4009808017b9044cfc801823f054000c0aa44c008208022630037c8800c0ec76000200805e1b000da0804e1edf4c00120801021010ae0803c164f1800340801b41005400839008000bf2e39e0804a0800fa71e43f4808208030fb0021a8803801d54800061212f4001e080166d0e29f080300832cef0001f080040835a530000a8808c080033b072a70800a0801ce1007b24802434836c007ec66b88002602a16c006008302bf00078480661940600238a46430010e,
  0x8016eb0633c4800a0cca9800420cf54c0042080006706b2b080ae08005cb005a24800608002770108d88020447368001c08001f300f2d0801e0801cc901d2a4825a0800b5d00718083340813b2b00013881c4060470003009efab1000010800c08162a90006f8804c08025b1007080802619e424007c04467c000c08002690165cc801a0800b6f015310800a04356c001265b2180060a308a800b40800653064170803053457000328f8e74003001e4c40040a71e4c00420824c17000078806e0807187008764805e04cdd0010808000b508bd4080b0031ca000245f6ab8002208001df00d82480ceae0b7801686cda1800e4080011b00e32083e40ae2b81000008816e08002a107009480463cc030003c105a6800a408003554b7690800a0800d8d0fd8b48012094a209000018800608029ab0008948054080058100816c8008080056500330480188cbe4c000a,
  0x6a8e4004e081551b00171080240c8958002a1932b4000c0e712c0042080224b0f0d08800e846d84006c8bd7ec002ac3d870005808001a300d3e080080faa90005e11e4ac01a08a3ca40114081706300077c806c22aa8c04bc080219505baec804c6ec1fc011ca9e6140058080660702213480126dabc8006208007c9421a84802a6951e0007808086630091f08064057a080026090d34007c08b98c001a02de5000282350e0003c08010af011598800c08002ab13dc10808c08493cf0000c88084085d0850001108094080238f043c38802a080333502528480b402a744007a08cee805a008004cfa40378803008002810063288010080051503d5a8800204789c000a38f7c00002080244d004d9c8046223890002006ff50016c080a0330003d8812e0800089647abc8094080124100105c800601ab98000e,
  0x81eac9000820803037e800007c08002bd0691f8803c71475000483a8600000608001330aec548002080307d09b570801c0810e89001068800e1ceb440046081bddf00093080ec07c26801f60800397080058f00561d04622c7a08019e04062c0006080001708005511bc3c100bc083d2530004a88006081bf2300187c800a1b57a8000e080235103c25480421bb6a80018080f7ff003518801608b41c000608008cbba95a0804a08040210070ac80820812f3500244880181e00d800d40808329001f90801679bb9400560635a8002a080006d0800259033b6d000a080015b14b5908018080644f000cc0802604e7ac00d0a1f0f4008c08370e50003d48030047bcc007806df840160027204002008008c300a11481d4213be4043c0817a1d000114817c01b914004c3d2cb40032032fc8001608000710572dc8056080793f000f808004080018d06a8a8804408002510104f08022,
  0x194bdc02b00800db70013448140672f74006a089a03900001880440800a6193809080480d0ba0003a08002f90664ec805a0c5718000c0826c81000060812808011a52ab1b0801c0828a800e00f5eb8003008409810000c8803408043cf044d30800209edac00100800185080033d01046500260247a0003402839800484b7428007408004ff6a4bc0810005cac00014040aa8070e08002bd021c1480360801ad503a0f0801c1cc638001e0800a758e101c804e0801105012480804e097b24002c08064f90004cc806a067788000e09e2f4000a705858000c060ab0001810000130e3640800608040a30164dc803c2737bc00500829e9f00011c802208000ef0253f8803c7ac8e0003cbea8c800200baa18005e8f148c00180696840036080ae130003f080061e5fc4003c08001a301dab480480358a4005428167c001a,
  0x80002f137544801a6aae78001217836c0010032dcc000603f228002a084d27f0003b4800608000e908003d1053299002408022bd0de42080380805b2b000410815408006a3005898804450d38000e804fdd000900c135002060800d030044ec80160568f8000802c5480024030d00003606272c00a80806cf5010784800c080c7f900019c80ba082ff6b00056881da0811d310004ac836c08021e500218c80220801b65090f48803008009eb006f1880329015dc00160864837000048803c04d880003c02623800962f445c00500800b0300455c802808010394de85480200801a7d027734801c01a064004808038e1062f94800e08355b7000518802e0802605000a5c804a0753880016187a7c000cafbef4001a080f2690009a0800404924800423551ac00187e9534006c080016f3b6514805408009400ba0801fd301ca7082a201aefc0060,
  0xc1d0d800120824feb000b2c80180828d630000d480cc08056ff002174805e080163300f450805006deb0009408001a30e7108804a17c15c0036080a585000298804c11d090001e0acadc03fc08be55900008482d80de0c4008a08005bf0040d880280802e930009d8809e0826dbf0004f48010080e140164081f13b00058c80940803ee100152480500846f25000074800c0805ad3000a6480700805e490002f480662da8a800549769b0005008003370083b0801066fe70002401ff68002008700370000388012080015100ab0480185647f4003a080052704c800815e08011e7003064800c08008a50035b48006690e60012a0802bf908fc34816201dfb8065408009e353a7e08014023eb800160816fc0008080fd0f0001e4804c080772d004d04803e0801f85007918801e08003cb03ecec80780806b87010d24803c098bdaf00001480660cf338000c08004071fc7e080060801bd7000adc8004,
  0x72b4800280803ea10007c8800e1e7b1c00b4087b49f0000c480e2080b4770007b08684110a480032059e6c0024084f66f0000bc8006080035b040090805401ea48000c080d29d0014f0800a08015b502907c804aa563680004080014b014d60800e08019fd0198bc8030080448f026da4803c04a1dc00306dd21c00ba080f6eb00027880060833511000104801e03d6300082080041b5771dc80182a4f1400120ee33800a20560940008080be2100623c805a08014cb001870803a0a6a04004801ef54006e0800f7f0027d08012080455500c6d482f2080020900bfe881320807ca30164048624080002908000a706909d00060802d1f007b90802c08003d105a188806a06df2c0018080068300651c800204b2500040080013d08005f300def10024399f780018080048b009dc8802c152560004207f4e40006ae58f00012080465d00117480100cc57c002c049694001e,
  0x26c2f8002007f68800340b4a80000e52319c000610f858001008005d12ee348803208ba51500001480124daf50009a72b66401e00823cab0001ec80140eed6c001c080009d018a7480e6064870006404f998001806f2b8002c0800af1232fc0800c08017bf0016a882260806b2d0005dc80c0080d45900644483c6040f50008c0a1258003408021dd023730802011b5500024084ed800040b4cc0001a3511f4002404c294002824d7dc00723399f0001a09a03c0036b1f430003655c0c4003025a4f400120c5c8000180804b6d002b9080160502a4006e01f23800220252fc0002080bc6f005f00804e080204d00d2c4809a0801a050279f08026080007102e2ac801808016d300cc64804e080061f051b7880060801655001804800cd6d2c4001e080cd630008988096080876b01304c8072,
  0x806e77000444800ca7a92400322176d0007e080cf7d0062d480280c9d7400a4089624700001c806c32ff9c001008000d30402fc80542891f4002ac4d478005a08008f5d3c2cc80c608211a90000d88060080087100952881142cafc00038dca7d0002a08006230775cc80480257e40082038fe80068080007f01e24880100800bb70083e8806201f5ec00580801c7302b85484fa544450015a0801e8f03c65480e00888403000134804c0844bc30000b48020952bdc00940bb9a4000201f718000c08008cb42a60080720a64e400880801357051a5c809e030b500024080064931dc48818624befc002801a54400180801dc500150c80060f5010000c2430d80018080187f037e1880262fc774043807d48c03cc11cadc000a0800053080011565cf410042432204002a080703300bc8880c008e4a03000018803008002e310c0c88030,
  0x7816e400760800dd300127881aa08dd2c0150081a2a3000384801e6ed138002a52b2ac001a05b49000340800f9500c738821c0abdb0002008006fd001fd0800c080244d01a39880ba033cd4000404d7b40006094a70008a0802ccf00059483d40800607626aa480721fea100042021d24003691a8400046ce901c00200800059080043f028b8d02980a09cb900000c801a0800dbd0018708036bbe22c006655cd7800220a893d900000c803645f8e8000e049eec000608000ad03310080180d49f0002e07241400b408002e7061adc80060a5900004e0800fa11632cc800c0802ce100081c81c20800af106a458805a8956bc008608002650191d8802a08005e716b28c80224860f00024a8a3680212080efe100051484aa02d6500028080038b0051608044080f653001138801c4c78e0000c1d464800d83660d80036,
  0x80005304644c802c08004250619c4802e08017ff216d08800c01e0c00098042bf0001e37c99c007c0807b8b0036cc8048080046944288480e4093de0300000c82820800035080049d0a0501006c08149e10005e8857c083c437000510803e08060d90064e480120801ce1001d508030080028300df708018102a000088022fb0001e08016550caecc8018080246700671480146640840072400dc8002a0800f0d00feec800c080092f1c1a34800a08001a301108880aa080fc430001dc8106080004f08000a30a9c09003808088d30003e8801208002870095bc80b87e56dc000c12138c000e087a6990000e0803c4439980108383be8028808014e7005398813808096cb0108b882320e06f401b20802c170862308004122d18007402e2a0000ab3538c002cabd744007806ccd4001008000e30800125037b8500180800dab666d5c802408002cf0185ac801808000e501d244802a03b0580018080010110e7988002,
  0xff3ac00040bf21400060841fbd0002d0801208009f5005fc4809cc5712c00ae0811a9100166880180800b8903ef88802608017e1000eec824c0c2b4c02e80a813c01fe36a148010c08000830384008036081dc51000e3480060800751009768801896fa68001408006c50055908028080a22f005b20804208004250035ac80320800b650cb728804e080035f00496480280869e4100002480c20295e800060c785c004008019790032ac803e08023ad03748080182a691000640801bc500af3880ae0801fe1001fbc803208001b701c26880ac0fb55000421de8cc00a4cd06b401360800aed1465f886441326b0000a0800b030a7c34803208128390001a88004083b9bf0001508006080069d00eafc80c0080044f0033cc802021b30c002e027138002c08085d30001f08048233fe0001e080021dc1987c80720800371008f0080c015ab8000ae0394dc000a08001610346508042,
  0x801aab015924807e0800463004a5880624c2adc008ad9cf60000a080538100738c806869bcbc002e08021350358e08186ab642c002a0809467000e408032080057701055c8006080016115ff70800c08042d30011a8800a080e2c100021c80e06bd59c009c080051795b7bc804608060f500276080661a4bac009208012af004090809608a81930000748042c0d100000a08011813bca3c805a874ab80042afa154002008009c702b6f48078032fa4047a0964e310000108268080062b223d4080261fc544000608004e12ad26880220599dc00561d9308000a080095516c3a48032085ad5100010080820800191037ecc806e2613a0001619853400180800971004b9c80420801e890666c0802a0803d1b02901c801a15cb680034b5491000fc03a2a80030081ad59000528808a08004c1003054803e87c8c8002a04d02c001e81c8c8006a08018430049ec8020,
  0x25eb8800b0b673f8005801f128005c04c310001e081f3fd00170c80ea0806caf0120e0802406c2c800162f1e0400b002656c003c3d9a44011808012b32791a4802c0b36cc012c043ed402bc089cdc002a858078000e056bcc0004080028d68526c80ba080bd410017d0805005867001540837b6700004880241e4980027608013873fadac81d60800a9f001a9880240800a2100532080520800359013014806206c77800368f6a7c006401d6040012052aa00080056fe0001e080006519759480520801df9000900800c08004d50ffd68804e0bab4c001e0804ab10012f08048080d217008880806c9992580014080079d023080805207b504037e08152a50029a08014080202d022d488036083259d000094801207019800a0080028d014d48800208045f50246dc80460800c89098f2880300803be3000bb8813a02860c01a8,
  0xc7384001c080492b000ec4801e08019cf06b05880020dd38c0070081e00b00018c802408003b3096c6c800e0802b8d00f5b080b404118802d02d34e8019e01a2dc00044dd4bc00d2177de0003c080bbc9001a2880320882c1300005c80100801b05007a6480421066e000a80800ceb00c6f0801e0476c4004e0806305013038806e0800a3906499c801c045b1c00c21a9ae000349b90b800e478b37001fa55766c004c0814def001f14802c0800f6721d90c8060042e0c000602abc00034080258d004de8800208007c3003004800602997800ca01f6d40048025eb4001204758001b803e090048022eef0003a080ae6700144c801a080159b2a504880060808447011d4c800a25dc88001e080229100fb34800e08005d10e00f0804c0e51e8002403ac5000300800199009630802a08006cd025ddc804821d404002a,
  0x8018fd0a6f7c80b2080094f244b48800e5f0c7400ac0800185b5f10480060800af302c8f8803024ff48002008001cd10a8d880040800e6b58c290806206cb5c00ba02d2c801a805680802ba687964000408008274febf480440800b999d95c482ce080a98700025880841ce180010e081297f0000fc8006080098f2b48988032080213500a9dc80360800c0b1f14e880128f45e40078080238f0070e4803c080065b0b5bbc8030082604500014c802a084642d0000c8802808001070605b8802611059c022c0823b25000ffc80ea08001b10eb080805c0801669049e58807214ab8400040811c9b0001448090080183b020874802424f5ac00380801a51004c94807e0801d7105e268801c0d82100002080669b007ae4803c0525bc000a0b874000bc2c29e8000c08038530287308096080e34d000154802a084cecb0000b082461c7f6c00d61ec2e8002c08b719300002080d808003c700c9708072,
  0x2659800140800e8f466a90803008043a903c7f080401ada5000200800c5f75c1d08094080283d002cb882b82711e8001408172a9000a70805e0800bb7441ad48116065c9803b402a8200006123dac001240ae90007602e194004808179f50000fc807e080045d009f78803e08000970ada5c805e05b14001340863a850001588064080187d003a50801401c07800340804db10040808060080033b005dc0803e0802c81020d2c80661b44f80022088f41100009c806e256978000c0800101080030100e9c1009420f448003c0800bc31b4920802c0804dc9003f68800c080005305ff3080a0082662100075080d80804e53000b4081fe0800dd50103ec801e0802d4d00afc8812223d6c400b208000bf1192e083ae01c50c006c019fa400320801583000b0880a2080010f01214c8076080c8950017888038080330700080880360c373c004206b8e8001e0801a4d20518c8058080002f08001250f2c354008,
  0x97a230001e080a88f00063480d212f850007e0802203001d44812a0842a0003808001a3014d10842a064074004408084f700821c80120800853018fb0800c08045f7020108826a08071e1012fac802a10000292144f0800a08009851da21c802a08016bd00175880420800d2b3306e4803611de28027211fb34000a08005cf00ae608026080107b004cc4801e080183506eeb880280535680002080333500d804804614a6180012194ba40042021e1000aa080010f086cec807c080009508001c907827d000c03db6c00020800653160e9880b405fe400052088c49d000084851207e0c8000a8c2a4c0012913d40003c0986e8006273537400060801b310014d88060506ba8004601c67401e04673dc003008039af00105c80780805eaf002604802cc5f23c00060805c77008be8803c080a1c30074c0802e3509c40044052dcc0060084b8bd0000bc8052,
  0x81dcad0006c080aa62f7ec019c0886f5700003c81da13800000260946cc000a08006490047a080ce7a6f3c002426a2fc007e86e34001ba0b9d2401b6081190b0001e08062c1c2d400460800f0d0093f0808608004631728dc800c2aaf7c00ee287b500008080110b17a980805aa9decc001801c21c000a0800a9326d768812612d7dc006e080170f24f8e080460874a40048072a74021e47bbb8003c01e4900012086b66f00010480300802501002efc801608092a100b220800e0803ec3005d1c8222080006195d08082bc0b9a7801383dea9800f086e4b800060801a3f012f3c8042375918001809de3fd00001880140800a3d00335080c408000b3080018d0f7909000e080a5fb003664800c08005fb0e897c80540800b11003154805a0800a2105636880461520c400123b0568009208045ef00ee3c802a52229000c60819e230002b4805a,
  0x27451c00d208f0fad00001085aa0369540008080b449002044800a080098501d35880120bd444001a0881c0002e640794012e176e1800580802ce1065838802c0800805a18a8080b40589b800a60a97040002080083f02318880460800fd30027b480502d605c00425e0a78004c08003711d8c80803066d260003008066d10003c080620a8adc0088062bd40012080175d017dd8804e3c12fc00f808000c708004270216f504a208006471cf758802c24142000100808243000a808080083728b000080801c094368004808017410051a8801e5096f400440801b6504435480a808006d3650fec804808000d305684c801860a04c002408114b9003e44801e08000f126b6a080126f434c00102d82ec0056213c700036083333500046c82fe08003f5190ed8806e0800259042e8c8016081258d00030080083f34f00036080098507f4d48006053408001c,
  0x804c0f00165080480800e2103c960806eda8f540594021d4c000c08129d300247c803a046cb0000c080038f690ca8800c08002e70064208026080d0a30012ac811214d21000a40800d5500fad88022069c5400080801b5900224c802208016eb003ab0807e08001cd01613480860a0bc80010081c289001ab88044947f6000e808001910c00308032080051551dc5480900809f8900babc80360800d21011fe0805e08009eb0380ac804808055e702cc1c803c080005908000970e2855003c17f58c004208010f300e6a0804e083843100054c803c08002f901ad84802c080687100bd94816e08017a501e7d884f2080045d0800565003a65007e08009a9020b48801608088930005348056080078b0024a08004080051509b448801205184c010808000c504358480067b18a800aa89d8fc00b2058da000200a1ea0005a080a3af00b75c8030be6124000a080097703ac68801e0884bad00014480661927b0003c0800089340f088002,
  0x8bad6800b2a7c2a40098080078b8a0f6482e02aa88400f2123b80008403d238009c080134922b74080780802c3500775080660813c1500026c80181fa384001205a7f0002ec26214002a99e58000180806917000b1080080868bd9000040805a08012310b89948058081fe79000e4c80c0080195102fba480f6123b10003e080fa3f000b2c800402d5f4007e197850005a08023b100d5fc80482b7cf4006c08000ad0800139039abd034a2f1dc000a0080017b46ad008236080189d00af6c80a00812e0b001a1c8050244afc00240800df30023ec806a04936800020801e0b000c04802e1329a800320307940022080dc7b0056d0805c10fc180018080010d08001d3027de90066080048b01aa04800c2888d400c408024f5007014808608000c7080025705015101740801d87003b48800401d040000c0805e31000708801e02a06c002aa5616800bc0fd8e00058,
  0x9a5c8003a1d4ffc011a08009d9001cb085d81ab64000220a137c0006080690b0012f0801a473b1c002e08001cd02616080540423780026042154005801af04002c095b540030330ac4008a476210019274ef1c01ba086b0690000a88014026c90001c080279d02d3788006083bb430003b4800e0821f710000d08024349b28007ea2fb44004c0800a130222cc80aa08000430800059101da100520806ac1014c7c805c61ed0400e40806ca10013e4811a08019ab0daa3882860800ab5c8c724800e02efa00012080f485002d5c80100806caf003e64800608000890ba93080a8057600005c0a5304f00000880b26127d4000242d720000a0376ec009024a6ec00240935ed50000248074ad053400a80f9b8400be0946183000030802a0800115080011b05337d01d6080356f001090801c08000973e5cc8805408064c70119d080320c74a31000004805a,
  0x107fdc0018087fad10000e4803215d8b0000603c16c0064080310908eadc80680802ba30009dc8046c28ce000f0080122b024840801a0ef144003c0800c0b005f448054080094f003bd4808e08008e10023d082880801c3d01a64080d817bad0002cb71bb80084050f3000220800071080015113f32d00200802ccf003584801c08169cf00017480d23c3d5000600638100038d80860001e0800095019eec801608000e5015cd8802604cc0c006608002f91dcba080464a247c02180711d400b45a36d4015408001af0298bc80ba0800a49008fa0803008177890004808038d9d530004804da80001eb2a0840048083d70f00007480106ef55c003c0801d4b000e3481f80205ec007a58742800420801ab90016e4800c4d30e4001c0801a110125ac8108990954004e0801d21002d18801408e383d000010801ca7a738001e08001a3ba345c8002,
  0x821a91000ee8800e084cb110000bc80065c8240004814b810001c80b518000e03baac00300630c4001c0805f7b00c5648096c76ba8003c0801619029ee080ec01b478070e080532301151c80a2080137b001b3880580800aab005f28802a080003b08000e50725f5002a0833287000930804a0800b8d00140c800a08000ad03292880480800a678f2578801203395400140856c210000ec80480800abd18ee9480963209b0006408003550071e8800e0806fb500023c80be08003d10055b080b408039fb000648800e39cc1c008e4c1a30004a080952d00294480240806f830003ac80220801c13002eb080ba0c45cc022408013ed008d94822c080025904abd48072080ef1b0048d880ec080850d001a20803006f7000024080f7510001e88006081726300020c801008000c70e9bec800c0223ec0060081bd510009b4804a0811a730003e0800c0801f0f004dd883b207623c01160b60de7000008800408004ff007a108006,
  0x800a21236520802408667c1000258801e08008e9001b6c801e0e33a00090080057707c800802cab440800a608006fb0a520482541698ec0324066604008a038a38000c080163900bb40801c081c4bf0015a88048084d8d300004880aa08002f993b5b4802863e7fc007203f0900014a31b58002257276c0024080202d002c0480a20b2278001408075eb00bb30801614919c001401e28c001203c3980028080035f0073c8802c08ba5000b802f34000181a6d9000b6080083f147f748448080bd710005648144080030505a5f4802608044a5017bc080580896c310000f0804e1821cc007806726c00064e061800a826a678006234010c00300cad5c004c0d5b3400c808059ed00a004805e8210a0003e0800e591bfe2c803c08005b309437c80840213d4004c0800f5901bb04807e0800065107df0801e080055d057dd48036,
  0x800053049c60801808002ef01cd508018082880001292be2c03240839840088080028108002a10133bd001e08024cb00b47880120804f2d021f9c800e225d2800c4081c53b0012008050140a20003636ff94003a080004f037c80807219998c003c0535ec008603f968002e02e17c000e080016701372080289c8610007e0813cc900081c80180802afb032b5c803827f41c01fc02e2b4023c25a9840042080975b00104080820800ac1066a44802622807000160801fe100210c800c0924cc000c080087100212480420aa5500030082b97f000210800e080a32b0025cc836c01a7940126081bfb50006d0806c70e7e8016c082692f0000c080125b51740002080a37b0004a8800401b870002a08004090800419003da5000e080009d01f120800a14ae340056af5320013e7479a401fe08069a30023f8800c08000e917ad90804608003fb454f5c8072,
  0x8001c90119188264080125f03f970830a08057b5005d0c805408001bb01e81c800808004a902f3a480280f94bc00200804e910066ec80181310e400640829e790000e4800673611000242b4418016a46447c010c080033b50fb2c802c080065305c3cc80220800ffd0539a080060830bf50006fc800e024908008204307400180f9b34001a07df30002e08000290800047076e2500740800a930019dc800c0887727000124804218157005a4080b9f9004a2883bc025930000a08001af08002b30417b5002a08005d5584c88803018da880006089c76900009c8072d4f4a8004a081a19b0000ac80280802db5000b4c80086644b400222f3e800032081478300196c8012334f48003008c32ef00002880520803b030006b4802a08433330001208038080006106d8d0802a088e44000c1c766c00100800095093c9c801870c22400560800dd337cbe880e8100d58009c080058108f1c08470,
  0x4b4e54007e080759100093080024e2a64001208495cd000058800a0809b93001f8c816a0800f5b2798e080ee07c8b4020a0801843003750808c080020b00db38835214940c01261104d800360806c9b00bf64802409f7140026041198003408014a1088200800e0800bfb14491c80060800dcd645fb8804e0633d4002a084f4a50001e8801c5036d0000601b204003e0800f253a20c880be01a61c002622a960007e05c164001201dd4003fc08858670000588354080067f3686e0814808006f12a231080380800295008e60800a0550ec0018080683b00026480606911f4005408056750051248062079270002a08085eb0032fc80100807a150091ec800208008ef009808805a08000c509bf3c804608001e7940cc8800c0804705010560806003ace00204080044f10f3c88014a49ef0002e080b21f000d5c8084826fbc000808020a10020bc805885f74c025a,
  0x7a0ec00e80b193c0006bf3a6000140808d790002a8802217d7440042080001d09aa10805a080e2cd00495c801401bb5c03c00849f4003013b2fc002a06b9e001d45961f80192080058f2bcc948090084f4c000a0800ad936c960806002dd200066631bb400080801b2301069480221eef40001809e010002c1c96b800340800bfb00183080420801f6700a9ec800c10a0ac0014049cac003c02c9740028080139f00624c8030080011511a24c8086395b58010002947800481c14d8006c080035b00a410817008023630023b0837c0216d8006608000f1010134803812412c005e0214e000300814a6d000b40800c03d7580050128b88002a02b5c400060800425004ee8800c15c970006408006d30027a88020080085300800881680800b9b01046880a008003ad085e18808008032ad000ab88046,
  0x8086f5000c7885ea193c94004608afee9000018804408da40000a08006d30f23dc804a084266d000038800a0800e210a998c805408193b5000b64802a0232f80008080acf900ce7880160800e710963fc80625c8d18006602105c0036790c90006c0800d6905c798801c083040004a08057130159f48018080080f00472480340801a3500594c800c02aa8c008408018ad04b2c48050040dfc006008001df023f3c808a024580004811aad0008e0809da9000cfc8182080644300697081560b70d4011201f8000446095bfc000408062ff00197480425bbe2800380a9771500000880280800abd2b033880500803fbf03e608800aaf4eec003208027ef003e908046664e9c00425b2c000068192c500036080074f00223c800caa27ec001602c2800030080013d00cc60801e080063d05328c806c08015bb2d942c80cc0802441009ef480b608005c900af8880c6,
  0x80065b00ba6c8024080a6b50001a48036039ae0003003bac000420a338c0036088379b0000908002080076d01547c801817a13c002a08112b700089880720801d3f001f34801008202c7000ec4808c080039702685481083593ec004c08049e100047480321b18e002ec298f68005a6b57f40086080057720ec18824a083bdb3000534800e080091d008558801c08018d71acca0804a51e7a400ee08049b5000330825a0803c290033ac80dc080959f006f9c8104339214004208008a50526e8801208005ad00e7648004080116900cf0c801a4213a8004608009fd03b28c8048080024108004690084e5008401c3bc01160800617195e38800c08434a70001f080346d3068001e0800b93001c8c801a080615b0168c880c6080029501dbe48022081101d000138802401ce0000aa0800c9d0066dc80700327e4000c0801bef010d6480120803605000ff08264080001d59a46880960996cd50000248092790e580028,
  0x8002a10aae848096080035b00432880ea0d93fc02ce03a72803560d26ac00220800bdd08e4e880500801763004988800c52ae4000300800a630ecba080a0042960001a2dc62c002405e4fc003a5b8f30005408007eb097368804208004250468cc80d20800e59033de0803c0846105000048806e08060110145c4801012a80c00500271c4004608009050816c080240869e7b00007880320800907001c34804e0a0bfb70000088064080000d5b317080140839d8027c08162d10003d080f60804021008c14804004c8e400420f582000140be6b8000c080026501c7e08076080564d003264803007e2c4002a0804879024cc0806e17c71c00a2396a6004f2081cba90000bc811e73ce0000382d7990007c32e33800300940fd100001880306a9668001208015c1000f84802c08014e3001094801650fc10003008016a9029d3082902cf9f0002e,
  0x3692a0001808006fb0e229080b40803cf7001128801e081152d004494800e629c30001e080098f011edc80360800cf7016f488006572c5c002e09012000060800fd101271480725085900132d159d4020a3ec4d8000c0800095026460803008a180006208004cf96e72c80460818b570000f0805c080ff2f003628802808ef9802ae631c54006a08015051908a88026200000b1830748024024d34001e088258006614bd24007803cdfc005a080fb93005168802a06401c004e2f92e8003a083bf8700020480ba131ca0010e080014b080025f01c53d0056080326f002fa8808e03a974003c080021d1d3e748032080f8d1002b6080241572b8007c338ca00026116bc4001e08000a30275d88016081fd3b0003e480a82748cc00a4080008908000c5166fdd00303790e4004c080486b0467f4801e01f1a00006080439300045c805403bc940014,
  0x92532f00002480a459722400b4081331f00022c80340254f4006c0755c4000e0801c2701d05081360801475128064806c08000830349a4800c0a97dc000608007cf00a6c8805017d9f8004608870400aa0a406d1000008801608008a5008a8486ea080025707e978804e080f9e9003b9480320a729bd000008800c080006b0214d08070080018508c9d08098080305b0009a0800608007bb0060f48016121db80012080043f1b71dc80684ed69c007608000b5293f2880120801afb1c7334800e126848000a08b1f290000248032080079d08fd7080400802f2700417081940fa178001c511e90002c05baa800180800dab154088813201a14c02040800df37b2e248034080a355000b948006080069d00727880600804273001968801403c62003de36d174004008004a3018c2480060800377004278800e94ee5c0060080395b0018a480dc08221630005f480ec080052900ce5480280a1f04001e,
  0x32cb4002a137d38000404ad6000bc0800a39002b78830c08034190012b08198107de0002a044fec001c089184003c08372d100021c800c0801ca50b4f8480620821d55000140802808136b1000690800c0802b4b008ce880140803e0f005cb0800a0b559c0080279d0400460ac350001208e6ec0014023044008208001a300e340803c090fb910000188006c9b9c4000e08000c502c86080ac659028004e0ded5c009212d7f80186033d6401021073a801660fae9c006cabb37c007208005d502d390805a916c2c015e087f80000c248048043e08017bf00ac6c801e0540b000040c3978004a0807771001894805e0800ffd00f49880200821b7500141880220831b8b000894802a1c9f80003602a66c00320800b23002810805408082930092a8800a08045310340748006b78fe80024080161b04aa608072,
  0xb486c40018080033d0dec84805008031c3077f14803001df6c025009198c010a080040705c8788004080011b08002cf013981000e0800985001bd4800457bc0400200db19400580807a4b0009e4805c2a14240186080f8b700029880900803f370017d8803c0800a750085f0802808003df01d940802a043cec000c166554000608002c5180978803c08000b3080028101e3f100784334a00006080035b048a5c8026080108700477880c008004eb2b5bf8837008036370011b881be08149e1001d7480640822e130001a4817a08071f5000930810a0804a1d02e654802e956280005008001396b8be080220833ac900006c804208119e9000ac880781e6e280014081dd5f000500800a031f74002c02792c00580809395001c2c802679aab8001c08001cd080033d0085e1006e08007370e7ecc80640811041003f54801808002a51e17048032382a08007e080c9b500043c800608047fb0321a0803c08007270335d8828e0800e9b0eb54c8168,
  0x5d2dc0246462db002f0316d9000600851b0012008340b50000d080821f392c01040800581027854800a080c92f000330807a93234400040801e71000b4c8036092c1b500001880484757e800188d57780012387774000803a35400a0183d1400080569e4002a0800b030bd5b0801e0800dd50063c48082080c101000a508050175cf000e80800a97095fa0803e0805723001cb4805808003df00cfcc825a24058003c0080002fce5600804279115c001c13ae8c00180842f2f00011480120800dc9023910801808015c100264080380811abb000190800a0800737481494807208001670bdca8801421d2b000540800e8f03ad9880160801337339834804e080042715f9c081fa080092b03be04807608065c5000ea0800c0801d350af9c880540800755025ce0803e080288100a2948064082445d00099c810e08000490bf7c0815e2a1e940174080188502b1a4803402e3bc0024,
  0xc6cac00100801ad500afd4800e05f738000609ba1c00220804c6101ca8880320cdd36d000004803023d03400820800f17324510805003fc50005403203800a8080713301a6988006080039709ee7c8066080005905f780805e080730300069c800e08015bb001d4880360801afb00827c801202f288001e8c2e2c001208009494e62388046080321d002c1c802c40b55c003a080002b2387a0811008026c30010c0827603151403b826d7bc001a6a67b0009a0887f430000248042353b0800142d4d3000940800a9300da88801a080699701298c8040504834002a08000fb080015d012661001859379000446a8d78011a0c289c00b24cfe900062082880d00079480360800e6b24cbe0802208001c9080047f016c45001a2eb0b8000a08005bf02dc54804e08096a70021d88032082e88f00014c812008071ef0116848016080018505d7988012162024002a0800fd30927f0808a,
  0x8018a704a44c800a0800a31033150803c0800bcb0e9f888036501444009073da9c00300b4bf4005008068ef0004c4800a08003730403f8800c0802047136bc0805a0aae14001a044158005216506c001e048a08000c1e46200050184240005202e4f400a408002f500529c82aa021c00039234019c02e008003df00e0c4806e0602c00004026298001a08000170a067c801e080094301ecf8807c080017b022b3080181361a000060807ef700d0148056519d48002a7cf58c000a080742d00f1808030183120000e080763f0014fc80467fdf5800081bb878004602693401be08039b3056f608010080009508001f31077c1008c0918a3f0000388036080159b004a2c80ca1660980318080023339d7b884740800e2f2d30f080323721b40006080289f0838a08016080048b0380f4800808022b7003f44804c08196390001d4803033858c0014,
  0x2c87800f0024b38001e083df7f0000bc807e080067f023b40800c43bb080042080106912cd54801ebf9c48000c0808587000730802a0801297001d3c804c66a58400380ecd2c00060800cf101a88880667a6a04002e02f640001e1000043ce3e8c805a08008e90023d0800e5c7a84004eb40a78000c0801633001700800a08000250a005c808a080004908f958804e68bd1c003e02d8c000e4086de8000c080bd8f00a1e080120805bc900074c802a08001670ea3f880be092053b00003c800c0721ec005a08093110037e081ac294b6804fe0716a400b4be01fc00223778e0002404e8e8001a34cfdc0088080380500378c8012080569b000630806608001c105ed94809e0ecb880040080dfc7000a68802408000b30b47e0800e1598b4000a08005db0034b0803c080048b21c9a8800c080006b04f9e0800602e914005008004d500e1148018,
  0xdcd20007206fd7c005a080e14300012880040800a7f003b40800208175910020e480221632480026028ae4001c081b7af0004ec8012087491d00009080b6080156700ace4803a0209d0004a08009adbcaadc800a0804109029c88801427112002a00abf2000127a324c06a20309f800540573d0002e0800a3d0aad0c802a8bc9e00038c48250000a02ca84002a0801e4d016e188008444c0800a60824d63000e7c80065641e0005008005cb0094c0805a08e5b0100001480460815a5b000f00800808003fb0dfc1080040800301086b08803008003b90317b8805a08008f90673a4807208001913ef610801808003fd004440800608012b5008d9c800e080121f006c38804008000670800851028279001a0f203c00460801cf300f948801408004d5017a1080ae4dd764015a08001190a94a081aa1cb2c4061e080296f021750801e080008908001d301ee4d00a2c17c10002a0802a8b001cbc8032,
  0x8641e70000a4846c08005b300c1d4820008019ed00db1c802e08008c30812d0800e177cec009c34ac54000c0800175074644802808033eb004d1c813a781c0000a604356c002cb35bac002408018b3005e9c800a081199b001e00808c080c013001f18803c08007730ad39080760800c0b04cfbc805402c3f4002a08bdc650000488030080078b06e508808a080121f01721481d60849ab3000208801608008e1248cac806211a2d8002a08009fd00247480e4080503f01ee9c84320a0f7070000088078080e45300014880041c6500000208398110000dc8016080004905f8508006052434001a05c4d0000a01ee1c003c08006fb0212f48072472fe0009c08004092bb9a880e408002cf0bc46080ce07342c001e08031c7000688801027aa580038080438d0237f8835208018eb00fe4c802a08000c556904081e201c10c009405f8bc026408017cb1b7c74801e03a3b0000e080205f0ff274802a,
  0x13615c004608018df0239a0802604081c003c31e674001e02666000b4552788001801fc58000633d02400360e26f00012342f7c00484962ec0054505b340028c13074000e080244d02aed8804e08001fd0075bc801e01aef0000c08271f30003388012ca40540004080253d000a4480140a819400780801df91906ac806a0802c9f03cb40803c100000d272388806e08004430413d480345721cc00c60802e190009d880aa08050c900ff8c805406478402ca09f4a1d00000882ac047d500028b3d9c0012008000c749200080200802ce3021040802e08000c501c86c801e284bf800b008433630002c8803a0810453005a24803014571c00c608003733c3fa8807e08093d7005b14800e08032cb0133f0802407b0f800421d5f9c00340800277080033d01ddb50020306f04002e08001193c7f80807208024cd0008c4804a08001670800301020cf900d2,
  0x14817000301dd3f0001e08008c300b70c802a550b00001a0810dcb00019480461371c0000208426a700010480120801fb5009b48800a14b7f40092081402f0004a08088080059308f25080b6080060d98475480600603a400602774a4009439378c02362782f003e4080063d91bf0880a685479c00cc0806a3d00393c801a08011590028f0800a83f9dc00780800281291c24806c069edc0018080eee100126c811616c358005850a3a800200800e7d0f2288805e080a88f00078c801e0801e9500bd90806e0802ce1001cc4805a5ff9c000040802acd018ac88032517a9c001809ca0c900001c8030080116f0072c480b21ec420009c266658008c0806c2b001210803a02282400080462bc002808005db24345c814408001bb97107c80360801aab01ec4885e8084288011a0802da10010bc801e09142800500c27c800160b01840008,
  0x8001c12ba064803c02a1ec00560e7ba8000c029690002a08013430339d4800a080546d0005e880125660dc00420800061026100808c0803c29001a7880040989a001040801849000e188076080193301b9cc810408007b501133c81ce081e36d0007d880be48f1a4006208011d11f01a880840838c4b00040080644732080152081250500080c8036737078000408e4a0000c0800137080035901f7e9004823974800500816579000188834e099ae400060800305007c70801e0815a9100055c803a5e8d80002008018c1009ac0800a18486c00360804f750005408018163590003008045e3001d108018107a00001e21600c001a08001eb080027700f7d1001e081e26b00008c80282ff634049a08009e3217b1082f408004250bc0788022080023901c89c807e0800053080006b02e2d90006066954001408008bd019d84809a08007bb3d68c0801803e6d000200651d00016323c1c005a,
  0x127e8001b415ee380068314438008802f8c8004e081e66100159c8078073ddc008c857b94000608003fb4ae558800a080849500071480260804b0b000c888300080025f008228824c1376b0000c08b30d7000028801c080013d2b86c0801a08062d7008edc805eab9090002a0553d4002005c054000a0274680012080281b07d42480260a5098004c0800dfd26bf20803639714c019a14740000ac080d7b30070f8828a8ca62c0232023df0000c080a0570061688030a96bd8002002dae8003061a3f80052080368f0067a48024086b22b00021c8018080025908005950069fd001a08006a385e9b8802a6ce0d40024086a2c10000f480fa2e111802e84c09f8015008a7b630000d8807401f66000240800655005528800c08008db18898080281d3a9000146b4718002408003ad01cc40803c08032cf0011688204082b8ad00034080fa,
  0x1e49400ac08e5e400c802d1f4001c0800b6f0015b480600808a5b000ef480140805f5700d204801208010bb001ab08048052540007c08008efa218a880666643ec00780800035083b44811608c70af000020823a0804c2d02d14c81b008091db00058c80ae0bc8f000b208005171299e480121cd0b8002a08236c30011dc8012325f500054973cc80060081675d0004388002080224b0015c4802e08087170009a880360323c40038080421f0005d483ae5ab090003008003fdb0963080068bb8ec00220803145002880801e46208400de0805f7b00340880f00ce92800d408000b501420080640800641219888803208035bf000584800a0ebd4000bc0802cb7011cd881c6663624010a178888000a080006502987480500804ccd000334803008049df0003a480420802479015a30801c09d4c31000018801e080009718a4dc8066084bbe3000330803008001c11c4190813808002f51260008140,
  0x800047080006704c159000e086435d0001348004080321701c5b48042080064d18db00810a0441ec001e097bd0001802ab800030081b8330001a0801c08006b943e6a880b4080000d239880808a2a621c01b28d7cd800486400e801360801837005cac80c63b4a800200080008308000c501f48102d408becb5000018803e349234000a3cdcc8000c0479700008080005908004430582a10016086aa99000024801e023268003008057ef010ab8805c08000ef034720801c08000530d44188050080085f0eee5880304e2ea8002a08004190049848192949db001aa080810d005c2c80e8080c34700029480aa08009251acf48802208004451297d480240841eeb0001a4806e08024050016d0802246662c008a1edcf800c60801efd0013ec808608005d503176080120227840042080040701da58800608075d9000b148010dd4834000e08004eb0036d080ee5ab64c01b0080017b26121c811408000bf063f9c81e8,
  0x54e61c0006080af5700ada0808c08001b701fe88800a08566d10000fc801a02870001360ae75c01280802395008b24800c0800ac10bf0ec805819a064001eb57ac000180800ab5042f30804e08010c10268ec8024080427300da1c80cc081468700336c804438cf840076080069d14e6e0823c081c0e100011881cc08000950dda90807202991c003003954c00209bb06400420802c59067b88802a080b4bf0006dc805a08007730266008060127fc0001e0803a4b004534802e08001850117a8c008080003d0800517062b1900ba080c59f000754802208000a7024120803008005b3018d80800c41a828003c5cf79000e408072b3000e8883de0805c7d000834804a0b4d0e30000088022080ac39009f3c80860808a0b000338804c0801609005850801404aae8002420078000420800a3d003b7480520b22a8002a2f15dc00860800175020a6882ee054ee4010808660a70000bc801008018f5000ef480a2,
  0x801f9d01ab98809c080009708001a304a161012208001f309ad3c81783227ac044a73810800020322dc00882759ac0062092f06d0000408078080042500d5b080180808ddf0004a080420804c0f02aa7c80168b5e70002c0c4f48007e08001d34a914c800458fc44004e07e378002023cc18005a08025b1001d5c8012080040f003920801c82def801442b716001be0801c45000b54805e6ab8880164080138b08f2a08016bd23f40038086494008229bb00005c080109300d868802808066cd007e188062080018514185c80360801af301dd88800a080385f00321c803e10322800540800409004c30809c01df18009c0801fbb005e60831eda21b4000a164d30009c080025176c78880080285680046082a7990000cc800c08017f3248b44807e033a680048080023b0463688032a3430c01d40238840016085c18f000060804e080065b011bd4800c,
  0x6d22ac00180803383008ed483d208044bd003360803222999c000c024c440072099380000608339950000ec80360800469022fe8800c0807a5f000af080761b084c01b2549d60004ed34adc000a080232707e090801e0802eb1037cbc805a08000d37fe900801e0efa9c009e0a48edb00000880780800551008e48804c98700000240800ddb36d3c881086febf80032040d8c0528083796d0006ac800a2c1ae0000608092c300774c800208002d70691308028080238f10ff8080560805b1f01c93c800c36f1b4001606f4b000300800107080014b0e8cb1007808006a335bec080daaaf75c009689afa000460317c40020080e9e700710c80be08010f10033188048082344d0000a8812cd179900030425310001410fb0800540804dfb002f00802408018d7003ea8805808005cb007a2880de08001f7027aec80206300a4005209fe28004a81e3b4005e,
  0x1a60800220800e2702877c804201c4d00002b59e2c011811dc3c0044089fb6f00008c801c9c1e9c0054080046300aee48030c6aaac00a2080564d0218d0818c080215b0767b8802c08000c1020ce0803c08072250007188102114964000a08038cf052cb0802c0801db704d1f8801e04a0fc00120219c80060080d01500678880480800e8701c4a88004080033b860580806c0831edd00091880da24226403a2117a1000160c0cb4016e080030117b9088018080044f2635c880a242a014006c5117f4003808137d500092c8018095abc00700800b0300e3f4800e0803623056fc080720801faf000e8c802a080102100a91880963aa25400649e11a40266b7a9280010080ac630002e88080092fc8005208005ab003e4c806e0f5f38003a0806c3100162c806005e6d4006808003710147f48012434900001c228a38007816cea80192,
  0x800a9f91560c8026054178000a030e1c0084028e3c0114080461302967c8054080396b001014803e165050000a080003d080016f09a5b5001a080588d0007a8801e080158f00394480120e7f38002a080036d486994808209afb000809d66f0002e08408a100045c854c59f8bc002a02c028000208b054002808000c108003290a0c2d00c62ea118006e8517bc003043c09c003c579a04002a0806b230121c080120800e7100143c802a406d1800066afc6c00969c4670009a0f77dc00aa7a5c28015ac28bcc000201b8f0005857d620000e0800cb300ba348006081dce10009e8803c01ee800016038c34001817ecd40012080009d372c008008080041902ef90801e1f63b400d2080015d00f37080de58ebec02a60fe6c8005408011c500386083d008000e90a9ec0800c290e080006056f1c0002,
  0x2033800785b730800b409e681d0000108088080001f080006b3a23c100480269100050080501b009c1080240ab728000408056e70009c080020853fc001e08000ad0800655022581002e080008b04644c8036049e180024080ae670002d080540800283087d68801e080169301fb0c80f608000b502e0e080da044ca400040a2a09b00000c805c08004cd0347bc8216080747b018800822c0803841000c1880080801e17004258814850a9d8008608005fb14f77c801801c24c000c450a9c01260769d8002e026a0c010809ae5400f00808a4f01277480320808ac1007f48802e4025040002080059325f858800a1c99ec005a08001df031e30801e085a1df00009c80620ef1500120080194904ccf0808801b0c0060008000ad03e94080200802b6d00170080128f2b04003c0800e1700107c808a1016f00036080095f0044cc801c0835e8b0001a4802004df24003a1811b8002a,
  0x80226300207c806e08004b10137c8805a08c8b400401614cc005a46a0d000020810df500283c801c0803b39003a2c800c6789b4000e08b6695000040804c08024d90047b8803008017f3001c0880560408f4001c080006b0415d480960823a890000a88132080122900501c800220c51005e60fc954004a031ff000288aee20001e0801ef702b1f48074080055101f66c804e080130d0de160802e0801a3500c69c804427a06400480d47d4001802dc7c0006080017503bbd08018080465d00218080fcb63fc8004808022f7008978801008009d90ecf588032080300d013c348036083693700045880168579ac00e408000b501905c800808009ad0023b48018181b44000a08129e30000c0800618f7a4000c08007cd00993c800c0800c2500960c80320805e130014e0806c74a7b800c630e4f402d40800d3f022a34815209b0e7d000010823a080745d00973c800c142c04001e,
  0x8003d100f72080560800eb904de94800422a73c00420802593000678812e02e93c012015644c012c19df2c002201ad9000120e7f5400507a281c0016080003d080010103b7c100200812ce5000100804e086314300004482ec02718c004e1f9dd000486361e0000e034d0c0004080188f0009b480420801c8d0044288030080025f03f3d8800c080238300bac080300800e6b0337e08048d147b000300a9ad0000808351af0000a0809a030054008a589a88043a141e0c011408ca1400180c2089900000480044a60340066c750d80008a8b7f8002808007371a0a4880140408b00022080756b007aac8048080a4630005ac801e08012c1132a20807e06b5bc006e080006d041168800427bb80003c080e90b0011888030313668003008007ed0028c880260279640004080003b080010f078f5500620586100034afb168002a,
  0x1fdabc003008008292ff7ec8040080083f002934806c08009d907866c8012080010f08002d700f1e1000c022098000c080006b7401f0800e047fd4001e12c1d8009a205c8c006208009599f5f60815c08099f1005278808e0465b400c608001fd30c30080721dfe1401e6028170000208155d7000eec8046081a3710012c0807201d37c0026446d50003c0840c37000158803c08002ab029f6083ae696b1401000801ca302e89c80302d9edc0018a557b40062080268f0a44708018d88140001c08445c90001388122bca0c400c60800a6700287880fc08149e9003640808e0803d43000bc481043418e4001e0800b11005f208010081b9e3001a40803e07e51400781156c4000c029c6c001008000c707abd4802a081bb1d001ed880c003a21800120376ec00380800b6f00151c80640a09f4b00000c8018052fa4008cd9d65c042c08000651e5d5c8016,
  0x3f2ca4000c080051126d374800c080eb6f0003f4805248e25000180801e01003e4080200800463011f80804e080373f00172480403130a400b408198cb000114806249185800a80800ad978e9a880040800d13014d60803e08001b108001c903d5ed00a808041bd00101c82560801bd10759188176080009d0c779c81620801a030049a882a4081bd5d0012f0801802b4400036021fb4006c04a5ec002c028394002408005290371548016080029508ab70807a080284900083c802e030660005402d138000e34450c00461069500002080147101dc2c80e40dec640046080b49d0006d8806008000fb010d288050b0d3e8004670755c006e4f267000ae080dca90004ac804008136bd0002c4803e19efe8014e1478c4003c080002b1ad4448020080c18b00341c80762b6f6800381960e8016e0b741c01ea080059300967883d208244330000cc800e0844ccf000068801e,
  0x2967800180a140800420276ec002e08002831146a880082b10080018080026907d2e8805a31e254004808019c705007480365dc238000608021b50456bc80b401e034001e080112d1859788024080009d092e00814808001b708001f300cc31000e06dd3c004e0803121023ac8803c743740003408001cf0518e88044080ef2f000190801816db60002408005bf1ccac88048085fae3000068802a21e054014e02071800061d001c0044c31a2400d00870d170000b48188082abff0005fc802408009d900a87c804002f6c4004e08d4500098080010d168880806c0bc18800180a5e61f0000088042080c4bb0083548046d87db8008c0383b0001e0812e39001e14804608009ad03379883020802b13000a64805208dabbd0000608048047f1002e808003a99325808036080030103b004807408005778a68b480403e3afc0002080004722a6188004ccbb20006e,
  0x80236b006e00801e08002a51544ec803c080d85500026c801602eda00056080013d0108dc8042080048b04d0b0809c0829b3d00093880ca01e0e401c40803275027f1483944e0a5c00140805f5d0065cc808e08023c503ba308012022fec00960800d550113a0803c0805399001e78808009485801ce080a1e30086ec8028089c50300003c803008c48400ea0318d800300801ce1007f08801209678c000e0804c55000c38804207c744002a349e500016093d3b300000c809822556c0006080157d2b5c2880a2080074520347c809408058d5009c54804e0801445000c60801808000c70556b0804e084b34014c0810a7100505480d008054d1001dc483eac96ac8001a08043bd0067dc80066797180064250380003202b1bc006a19426800ea025944009608010731fe4c8801e0800509005ae480a8089583100005480380800649497cd4806405cb4400d2080002f0743a08074,
  0x80269f0675f0803c08004190108788012085c06300003c8050367c0c003c081466b0002e4809608350f90002308058276300006808185e900067082b0080005308000c70a27b100a2098d55900000c807e4a253001aa48c77401ee080315d001820802a0801583001b448070080d93300275480620800f5300bab8800c231b90002e6a4bec00560802947001bb880ae080017501d5cc800608009255fb52081121f67f400b408007e1009dec80a2080035b019230800208003a100a28c802807de140006080152908f850818002769000200808ac70004308114ba07e8005208b7055000054803802a0c400040c108c00080801b05070ae480460f66300008100023b050180808405ba1800e40db6700304080028d0413e8801e056acc00ae08004fd06c2d0805aa2933c00cc107754015e082a8db0000588028391338004208000e54bdfa480060839b2900070880020804c7f00104c8012,
  0x8001c90ab924803c6571d400260514f00028080052f617c40801403d6a8004608017b9082c44812c0805683000e4c80780804423000654800e01f77800400800683009c4880140815b89000680802e080254304aa0c808a08112cf000210808c084d13700009880e8080ed790029888096023d240416084f5d7000050825c0818f110000a8806e1dfb84001c1596fc0014080213502383c800c398b2400100e07cc0080173d1c003c088d6bf000034805a0581f8000c13cea0005808085b7011910801e0801a2d006744802a08018850009608044080067f42cb68800a080a80500db848014080662900068c805a74469800280f9e28002a0800581011db4804808009255b0a9480020891a5d000070823408038c5005d0882aa0800db72f8bcc800c08039bf0004bc801208003290f48a8802008077f900303880242aadb0008208001611b08ac800253aef800180803565000bc8807e08cb1a70000148016,
  0x2a468002c130cf000361a6b04000a08002ef246ff0802008009e338c4d0802a088d157000034804c080431f02331c80a41163b4001c30ba240026073088001e08003c70d706c80420800119080020b01b38900125ddcdc037206689000f40810585000318848021e05800260800ae703d564802e080004f2641e0801a0800f4d01ec9480167ca280002a0b8f14000e080055d006730805e0800abd0a6854807a080037334426080220800c73002bec8056d510f0003008016090031f080160a57d400d810935c000208072e30005b0803c08280e70003c8801019ab3800680801cb7009b48804c1f05300054028218005601ebe401181bef94007408002a1080055101207d07f208000a70ac5208004080002b080007107de99001a0a40fc000c1000013a205bc806666e5c000160802fdb007cbc801208183a10026d080080a0be000180802b330017b080220801f490807e480cc,
  0x8035330018c4800a03400800266a16ec002408146f50003ec8030025154004c08029bf0038dc80c0070e54001402b444003cc8143c004e08007ed0ba3a08042080334700086c81f802cf5c004c0996a7b00000c8114080038b02c13c80440801a5100147480e2080201d0011a08182080002506683c80643a866c0078080051700945c800e142a380004080006b07eb40805a0805227017244829601f9a0002208027a70cd944804a0408c800460805fc50008f4803817b544003c02143c0022089da9b00009080560e6c9c005a0804813019270803c78231800040801cb50430508072080c7750094bc8062044a9801da09c124006c442acc00e8109e8402b8540984004437fb74000408008dd154ac4807ac9e9c80010080121f18c01882340802333036090824001f1d0002a080f0770031d480140347a40046b902680030,
  0x803ee700d8a48036055148006008001d3009358802808004a3882a988014084fd000280800061044e808020080004f1613c080ca0800959001f5c803c037d7c004208013c30ce31080140803daf007828803a08003f100db6c817608006c500a7c880a80800665025cd88052066c0c001a08007cf05c900803408028d907348880e4080043f00bfd0803c0805243002e98805a15a2e401e00802a89000894812e589e68010608aa2b1000054801208000a308000d319af290014029090008e0c087c00200f55ac010805f14c00100800c0b0fe43c80260801f97005e78803a08000f116a10c802c1eaabc00dc080315d000ffc801a080023b01d1a0800a812694004e0801087001b9080562aa40c00180800b8901227482b603a2d8024c0800281023cd0800c3ef35800c00aa80800504f769800e40720d0001c080001f2d8a4881f40aef1001200800065080029506067100f408000a308003f102c5c90026,
  0x3710c000608014e30037488214080055d03b3d080080808db50097a080100800251008880807e01da24002a080abfb00015080d8080026b027480802a9faefc006e0844fdd000050801c08ecd2b0000188018080122b14e9088012080001f08001d308f91d001475dbf40120080011b124ccc80407a22e4004808006b901dacc802c73e16c001008009358f59ec80266b1dd8005a01d06c007e06672800280558a8007e08010a504fb2480140800191999794800a08036e9010e9080d20804d8100081c80900867b910001ec8090080003b2069f480020801ad5000d188054080b4f7004e40802a080103d00718480120801cc9000a588006080070927003480ae03c5e0069a518a54000c02cd6c00320800371bf3830803008008271031b080240800cb5005a3882700802063000a488004080463d006960806208029e9002e04801808bd74300001c8028036084000608266b3000e108048080010d02fac0800619227c0020,
  0x1788cc00c695569800e40800aed01f860802018866005aaa04d9c019a08151cd000e9880c408005570c4bf0801408025ab0f8ed8803c0800bb9538c1080220963b4003805fd2c001608003fd1b8190800e08007cf56d314801208022a308fdd0800a080c62300024c803c02c45400d808020110281ac8038072a0c004603f1680086d919a4001e08001cd01859080dc1639c8000c080004f08000d312c3c1002c080f8ff003ba8805e7e91bc00020800083661fe880289a08a800bc08033d300202080180833a75000070824c080473500408880182cdef8003a1a7fe401460801ab900324881d20800d2b011604807422004c008e081286b0000c0808c07128800822c214c023c56a214000408050d5000504800601a0e80056080e6950004c48058154ee4002004bdac0066082d17f000470801603738c00243713c400a2023748028a,
  0x8000f102eab880182e89d800260800b470028f4800a01aaa8000c085b64f0000308030080093527ce7080080802345020bc0803411d5b800b07ca9a80004080069d076fb080440809815005c088040080015d014b08801208006fb00bdfc803e0804b0d002348803602f75c00ae08000252d4a00801e041e64004e992cf80052082e3270006248050080652f0007c4805a080510b034f10804e0312f40034080368b00d92c80020817a37001288810e080051101c1bc8012080429d000778806a3b7804033898dbe40390037c64005896c09c00022b4db000280800fef5d7f8080260800115c9b3d48030d41d54001c08011f500167480b44076dc002a01a9a000de02cd54001208002a5146400805c098d680034066720007810e7b0000e11396c00060ad4dab000008806c0802287001930803c0234e8004c08006414a68e0804208002b30062dc80b4,
  0x84deb7000070802ec39a440102080033739bf1082dc081a8a30000a8805410dcd000360800dfd05fcc4802a996f9000240a0cf8003c0db330004e03711c00500923f8f00001c8006095eb80006080038f1b11ec804803775c001e0813f03000350802a084b6710003f48042080001108002411c5db90036065b4c009a0800b470c1668834421143000c4028848005001e668002a06840403ca0800841004e60807408011630b0ac8801608010b117019c8054080035500462c803223c540002e08004cd01110c806c08038d50007d4802a07dd48002008004eb004898803a0816d170003fc8026100009d0c43488084080113929f0908022267bc4000827360400240809fc1001ebc80100800097165dec803608006790071888002080595d0012ac80e8814dc400660805cd70005e8805608a931b0000dc84a41de2ac026e080009d0235c880500804adb00101880ee08003df005c6480a2,
  0x8000e501ac208076082ed9f00009c8002080052f009010803a196dac003e0801a031748008052088f7d9000024801405f8dc0012080007f23c71080fc0800083067438810c080059f002d00802a0800f4303936c804808001c10800347014455000e080003d06fa00806407f9c8001a7128dc009c08071ad0087dc800a6c7b18001e5f85fc0036080309100edf08056080006b080006d04c9dd001808174c5002584801e080e3690007d880fa08003371b573c8420080096b12618c80e008006f1007334806070795c008a08001b7178370802808001df0eac60804aba244c00760805e450094208062c0400c0162683f48016e02d6dc008202ec08001808053fb0017b88026045cf4000c61aeac00640800a8b0f6e94801e4693e00038081d177000310806008168d10000d080580800097213d808024080d09f0016c88066080042501818c81ec14c8440024bc79b4003e0800925001bd0823a11ec8400c6,
  0x998c8003a03bc0400f80800065cb73148040a8957c006c49bc54000e08004cd049f10803c36aa0800b2098b9b300000c814601d5e800360800821066874803003848c0366a99cf00258080a4d5001ae08244080299b09e2c8802c0800493053bc08040964a40002a27da1c0048054e1c0030081d4b900030c800cc344f40006070398003e095d7750000148048080033b2be34c80240866d2700005c804c1f5294004208002e700c828800c0800c83016950801e02eb24002a02afc0002c9e0888004008008050028688006024174000e081d857000940802e080166d01260c805a3ba870002a08039af01fb6c80f008000e3080017b0143350084109e0c009208e6afd000010800c2445c80078080b2d3000d4881da0846f3d00005c823a0938ddf000020836642a7b4002827b70c0036080155f0013f8803c080044f00fea080061455fc001a,
  0x373e6000600800151068a6080180802fb300f450801401abd8002e080078b73bd7480080802753003e9c802e04788000a82c5a700048080c5fb0008a080ea4a517c027808000fb06160c82c803941402d808003a901bd3c803a080871f002178803c50fdf0002c0a653b1000008800a2895fc001a08006850440f0800c080a0390098f8800408013d53b8950801208bd3d1000084801a0807705000a58805e05ec44001a033b78000c08032b3017570810608008bf0029348006089fc0d000018802c1905e00010080476f014100800e08499af00010c805208005ab531e408132027f24000e3038c0067c7d9dd8000e62dbd4002a080169f09cba8805a0801a350038a48028090b11300003c80025120b0007035e4d0009e08a27870000ec80160805f63003ca88008098068008e08000491e30e480420800f6b0035e8800c09354000440c1318000c034a60003c,
  0x2f15002a0089046f000050802208007cf0064d4800608000bf08000e550370100326ad5240016080043f003ab08002ccdb74000a080801d0029e8801804a92800ae080032b005cf480609a8ccc00ce080f0e30002b0804e7f6acc000a0801795003e40805a0801723036b4c801a08000a708002dd01ef09000691677400a6082fa7d000780808a4d9c94003c08005cf2f363480060800f67003ac8801e08005ad06a164811608001e7018680803008054df0003208046030f0c00fe02a5180120080006d080015d17d8a905820801145217364806c085ba2d0000dc80280385a4002a08073bd01d4a880440806c77019a50803608063410007fc803a70f1d0004e04dea4000e0fa1a80024035a70005201b81c009e06cbb000a8087529f00004080460802b27006474802a08018a70131a080140800e0934b18880360802ea300179c80787cb31c000a2abc58000614e7f40090080121d03b304801e,
  0x8001e700d3c8800c157380001402a748003024d7c806e2abf264006c2ee2640006c1a19000328750bc002a08000ef08000f16339b9004e080add100040c800c858a540078d0b3440028c5d8ac001e081fe3b000078802a08005db070b2480080803b39003a848058080027701527c8002080146b0126b0800c08c5b5d000058800a08020ef11a0b4807e4b89b8001ac74e34009a0800259020ac0817408248d5000168808608002c50fbfe4800a030a3802ae265534002ad74938011408808c30000208168b0ac1001061800005c0ea5481200800c5f2cfc1c804a08068e101777082325341ec000e080214109cc50800635563c00100808425000474800e0804417000e188004af2f6000240570d8004235d6e4002c0802303020c4480040801acf0051fc804a1aeee0001231d60c005208000590800083068fb900aa08018550224bc80100803079001074846a,
  0x802ecd004cf8800c08000a311f0d0802c080c5a1000c28800a0cc684002c08021af05485c811e0e8f5000062c66f400080f0164046e25e3c800dc082ad57000180802602b4bc0454080009707167c80240298bc00300496d400305e7e8c00081f8b2c001e0801c2b010b38802e080e53f00366c80380802ea5002134803a3c2fe80014080443f006d30800a08003b909fc6c800c0802a9700a2e4805c087279300010c800c0802c2f0ac244800a08002957008c08018c35f10020a09917400620800ed5010e98802e0800b8d00179482e2113aa8001a0a0544007808058b5000e2c811407a0fc0018080cbdd001fc480220803c17001128802a06e9ac010a08039a707369080cc11685802260804bad00c6b4802408000ef0be53c8018084c4f300015c8014080150501d99c8006080028d08005f3009e21000a08001fd0914c4801401cfac006c08003a1527c8480163799200084,
  0x801df9002ae48116080065b7ba9608130080009d080028d02bf8101e606632400140391b4006a0802e2d000cd880420800407bd2bbc80e63553b8023e370d1c01ee488950000c08024f50f5578802a234ea4000a6651300020080134900a2508012cd3fe40016029700001a0cd99c000aa23f780078080650b012a988030081036d000e58813a0295c4009c59d7b402e608001a5026f70802a0800685011fc4807a080574700062880420800fb501147c800a080009d080033d085891008a08002cf021dbc80380fca9c0022,
]

theorem S0 : RSFrame.seg 52999826000000 52999826997514 0x410400000110500114000114100000414410014410104104000000110004010004104104504004044144555000445444010115104105104051451500104444011104101055014151411414501554514504501414544005150510404514544545504514044450105405554104115140104051554554114411111454500114404501510555554514414544115515515555554545155515455554514554505551544514555514555514555555505555454514555505505154155515515555514554554555555155555515115515555555555545555504555555515515545555541515514515555555515545514154555555555554115555555554554555555515555554555545554515555555555514551555555555514555555555555554555114555555505514554545555515555555545555515514554554154555555555554515515555555554555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999825991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52999826000000 52999827000000 52999826997514 0x410400000110500114000114100000414410014410104104000000110004010004104104504004044144555000445444010115104105104051451500104444011104101055014151411414501554514504501414544005150510404514544545504514044450105405554104115140104051554554114411111454500114404501510555554514414544115515515555554545155515455554514554505551544514555514555514555555505555454514555505505154155515515555514554554555555155555515115515555555555545555504555555515515545555541515514515555555515545514154555555555554115555555554554555555515555554555545554515555555555514551555555555514555555555555554555114555555505514554545555515555555545555515514554554154555555555554515515555555554555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999826 * 1000000 ≤ n → n < 52999827 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999826000000 52999825991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999826 <= b) (hhi : b < 52999827) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999826 52999827 RSData.cov b hb hlo hhi
