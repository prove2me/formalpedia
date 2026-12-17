-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065361
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:09.361368+00:00
-- url     : https://prove2.me/submissions/ee7afb97-0b2c-4730-8805-7c6f694e3021

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065361. Every even n in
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
  0x8008e102c290800a08003d70374c480620d1bb800540801af300455080420b1af400a60803eff00084080266a8cec00d208ae2c90000708010028dd00086080298f000e3c807008c6109000024807e19e67800020803401081c14804c080048b35673c803208006bb07a638800c0800a570160d080f408001cd02cdd88054080039701596082e4080151f0018b8801e03bf44006608070390127f0800a0800455059de4801edbab000072654f0c02485c55c4028677aa8001f2080052700447c80480804b070276fc8006080002b0800293096001401407032800040802a9d0016b080320801b6b001c3c802e08000bf019d70800c4bce58005c08b54770000408054080010708005b30204590016080972b0060cc801e08002a5009e708002152e4c001e33dbd000581aacc0004808001c9093570806e08af01300002c8030069064000a082c6dd0001e0804a03815c0024063fc400cc08539d100019c95ba,
  0x4c3108004608265af00068480ce08eb79b000050800a249fb400080800a93365a7c800a08005cf1fd2c8800e2c0aac003a28921800187bab78004a0871fc0040086968f0002048084d1bb0c000e08003fd01b680803608069010003748114080064104e40c87665f11e000481388d000240d3ab800020803749003e74800a082e19f00051080240432a8001ed0e12c0068080031d1606b4802404d744007e023c98000a0800c1106b4e480440274cc002e08000df08004cf0145e10072081c2c700009c801a14b2b80018080121f0034b8804808196800a6080033b00506480d40292e4000c08029c300ffd4801c0757d40116080098900d228801608001f70116c480084c7aac004608000e903345080020802da90373f480ac4dc00401f208007571002f082420800943019064804020f7fc007203643801a41d3be001640805d3d0015988024,
  0xc521000fa0800d0300da34800e08022e103d94080e21deee4025808005cb0484a4804a60eb78009a0acfd4001e08007f7010d5880f6080013706f4bc81080800239743db4817c03d87c02260802419022638803e02a79c001e1ff27000720e8e4c000a0800a930044288008080148d001cd8805a05b564002a0881b3500004080043c0378002008038710004d880400d6698004a080056500e7d483420800529003fa080c0312b6000049397f80024024e10000e07bcd400462d22f8001e0801e130a668c806608010e7126f60804a01e0ec003637892000460808eaf000534812c080569b01a09480420800fb51e6fa880384644e80034080063d092b20805654c01c00ae081fc49000098804627aa34005608fd9eb000020845008041ab0226c08408080082900ff10801c0efa780030048be8004a169984000408053fb031dac8092,
  0x3a1b4008406a6fc029a094c7ef00002884ec0833e4d0000a080040813b6b001938809602a99c001208125800120803b110346d4801808023a7000d8c8044080003d2398cc803c04e424008a08363f50000a0808e23b35c00380800c0701c87480060a6e5e3000008800408001fd56d48080200b4140001c08000b30218e8800626829c003c01c47c00180800a63005a2480660800059080008309fc1900980801e4d06f5d88016085b06f00009c811c0801aab0da9fc80725004d0010202acc4030a060078005c148340000a08001b102bb24802a06cdc80048080006508001192dc6d9020634a26c019208c5cef000038801c0802a65049aa080a8080017500d890803008146690006f0800c15e2f80014090efe3000050801808008bd29d040804c080b6630061088098080064d003208804808000e304c688805a0224b4004c07f9a400680870b0d0000d48012219bf800520873283000144801a,
  0x801ab90020d0808008001672343b080b80802f4100120080bc08436730000c8811206a0d4001e03b7d8003201feac003a1956f000320801c13002474801008001f712921c80380fc644008a080d69d0047c88094094020001441ead800581ae4b8004a0c9808f000004805a08000ad018400804e058b4c00340800c5f004a7c804867218c015008000c12c865c81e0065cac00183bed34002c080d2e9000b3c800a08019ab0042f0801a072d0c00061d19b00046080685d0003fc8068b0632c03960802e6f030e1880a60a4d0c00ce080006d0419c080a60803dab001af4803208006b9005c30800c033d7800880800e27006c78800c0cf99000624eb20c002e0800025129870803c08030fd0017b8806c080028108002ab043c21002a08005150ae4148014a53bbc0114080336b006c5c8066067f9000280c5a600032029c6c0166083b6ed0000f0803e,
  0x800eb703a62c808408b89df00003c800e02636000a0080003b08002651c78e1001aa8fb9c025c1f41b400e6029cf801a230cb4c043408000650800281093755003408005c903690c805093efcc00f401b444003008088ed00027c800c08001df29888480360801bc500ab488020086238900002880181daf98002208b6825000024803c08001670211d4801e080030114c4c08006aba7640038bcd34c00700800c83014bec8006080016f027888804a080199917773480580800cb500e04c8122080002f0631f0803c08a91390000288054081dba30001308022080130d10ba2c800e0809d3d00107080060fac54000a08008bf0029d0805408b2c1f000018801408017e1019ea0800a08007b54e6864807a030c080024080008b15ed7080965f70bc01420801f9100666080600800c91001aa0800c10000892f01488032d2878c004808038d5027d0480c00809f7d0065bc830a1c4b80001407601801c204f64c00b2,
  0x758ac050a63f1e0003ca9b37801be0af4bc0018545234000c56c5cc006c350edc0030080c7c1001aa48076714b4000388e405000060800ed50f9a2480721c792000600801237002c60804608004c102a33c8014024a54000a962d78000c07a4c00020d2c400008808007f74155f0803c9a83780014080618b00041080162be744004809e8df100000c80622d7310003a05c4cc0050080055703005c87aa04fa9800fa17f06400301afbbc00120d44300050a87f900028466b000050100000708001afab6161000aae40a4000e07e3d0000a081748900036c800c080276d0014f48158027b2c0022080028d08883080240841b9100004880240800d0302cb80800e08002f504741c80360407080034074bb0002c04287800340d7af0000205806c0028cdc7dc009c,
  0x6ea4f00046035f04006808522230000a480166fa60800361bcc9c002c08002b3024cdc80104ba254007409b1a950000148016080020961fef080243deaf8001a1a13bc004c0af974001e12e760002a080085954de0c801e057870009808017b900736080d808003d103c190819c082ea8065008007270028b8804608031d5008dfc800c08012bf002c4c8044037d14004c080c06d0001d480180a6fec002c591fc4005805cbd4006c0804e9b02c43c8048145b54007a0800ddb010d80801208038d70012d480160a13700002080106900c6f480360800463012940804c08138eb00067880380801ddb003908800c7f6ee00028080017f0471f08050100ab0002e1de194002c0807685000e14806a0800445004098818c080d09f000150800e557ac40018052b4400460d8eb800240800115022770800208b0cf3000014806c080011904ac9c8130,
  0xaaaae803d8080265900fa48800c7d2ee0000a0d27440008080bd710001fc808808016451444a4805a08003fd0dc1888018021be800980879e53000118805801bd080048080005908000c504738900361ca4cc012808018a7000e248070080004f080022d26897500b40800d1f061f5c8300080017505dbc4802c0804d51001294802208007550028f8809608033470007ec803808cb99b00002c8006080002b22e2508022047454000e085a9000060858aab00004c809a0934fe7000030805607b8ec00720804e91000ee0809c03a47802f4080037300b5408052080079d004bcc8060080377f000b9480d808016bd000b3480300805363002304800802bf84005eb64600004a8bbea4001e08210590002908004029bc800b01902e8002a8a7a3c005e89386800ce081bd3f00161c80ea22e3f800460a24a3d00000c8038080229f001f7c80044c2324000e8a084800100393d8008c,
  0x8016d9004bbc800c364f34001208efee70000208006080014b00e0b4806c0b2d0c01140af484001003f72c00565877080004100c800012081ecaf0000fc8038080107b00b1f4800665fce000b401ce980030080156b00425881c008008bf01a4788012080022d04a42480960805071003ee880540b3ee001c4041cd800c408000590e12d0835c080120d09cb08808a5f8874000a083d3670003f0806007c2f00032086772f000034801c04e894001278a050003008003373d34d08086019aa4001208000c508000fb0b66210022193f2c006e08f68001140800757bdba288076092e38900000c80a2080040900e8f88002af996c00f027d4fc00f608022030007188216085c94000a0808003001a28801208006d92c8bfc803c0883b5700012c800e080018501b320807c08009f70dda48802008002ab01d5d8805a4590d4003a080013700fc0080ea0ff9cc0002,
  0x802513045f6080e008b1e0005808007c9010170800611fcdc00060800a210246788008080ba8001e18370c001c080127300506481fe081de13000438835632d884006c08006790033448096032e4800100802f7d000f188006081d01100080480085ad99c008a1011e8000407f590001a183c4c01ce0800a57c11300818611e19c00a07ff1f400622c399000640802f4d001248803c080016f00fc30800808015670279a08046080cd97002bec80140825b770003a4807008006cd015edc800805c4140010080044500cec48036085b80500003080fc277428015c17dfc000189b2c5001342274c8002ad606ac002e0800c73001368801a08011a11e8b1c8006080059300624880520800095080040902daa500c6b642e804a40800cf70228c080ce0800e75038bb480120800517025100802408082f900083880400469980006af75a4006608005cb002b208062,
  0x9fc7d4000e8b9bc80046056484001e08015051a92208014080c371000f08800a080220313abbc805402b01400840e685c000c080065b007c2c80020f4ec80006028b2c001e0752b0000a0800035080010705de1d00140803b0301c6c480cca9b10c0024608b3c003a442a400168150a50003219dc7401741c3f7c02582977b4004822de640042288c2000ca0813ab7000bf4816a0800b8d0083f88174086329b0000b080ba9aca2c00e808006a300393c803c08006850c26f480060801f97007068802a09699c000c04305c0084080037101ad5480240d9ecc0030057aec0002287198012a09e1cc004a0800859529ac08046080170f000aa4800c080287500caa480680807a1b0025b4807e08003c7031c1083520808bfd00b10c8006080a3a5001860806e0800959002c74802a1666d0008e16248c002c08038210164e4808e,
  0x149130000e08009fd033404801e0803b71000968802a08003ad05210c803608001f30137f8801e336a4c01623e36980036080026b00e3cc86fc080c8ed00035c800cc467a40082080021d0111a8801e08118b50002048042623118001a08013192df994801c0f87cc0056080055d023240802e059a6c00380800e0900beb4800a4711200030369000006832c6f000e80802d4d0a45e0801a0800c0b0096dc8028ca856400840803a51068a548062090c61900005080460882ed90000b4806608022f700490880420ccffc001a78e500002203948c000e08004bd0187608064087b4270000d8808c01e94000823dbbdc0008136154001e0800d0f009010802808001190e11e080d2556d4c001809f354006c07dc4c000c08003e5011e7480186bfcac00a2db7338035608594d30002ec822e08005d502ba608430025c8000720e304c000c,
  0x86063b000028804e080179519dc9c802208007c3532f38800660b85c007e2d5b80012c0f55380036349e84000e080821f0045208060845860004007a460012008002cf4c7160835a1230e4001a08021dd00150880720801c8d00160c8096080917b001768800a02570400846f7494005c082672b00005c80120801b3701649080ae08058b50002a480d2061d9000060800a7526906c80700805035005f04800808037d50006f4802808048070043bc8018080008b01f5b4805428be1c010e01e03000c20cb607d000004801e08006a10439d0864808000bf0233208028664ef0003c08009eb00214880180803e870040f880720801a93006d2c80023c3340001e08008bf0058ac805208002c5011fa0801e09d3d40008173c5c0090080023900db94805e080c4a5005c88801e080c39500324c80fc0800251072f9c801e080279b060a68802a08065a500638480623366700016080078d004a94802a,
  0x8067510009b4808408a072d00003c805c113bac0016088b9db0000608038065d10003008002a11f82f08028080067f064800800c0807589000348805a09ff2400121f7cd00054025128001e5f178c01b6619a40004a41608c009a41b18807320800067080023920b41d000c080e8eb0003b480140804613001744801e0803bb70054288058080c66500214880120800949004b24800e03a418000606a844010e0800a93033700805a08026690afe44801e454c1000228be4d400a20a4ef80044031c0000580800c25330f9080ae0801a23020a54800e08420d9000278801e08034c901292c80480973993000014800c01b1e4001202cab0001e08009a3565edc8036080a9a300393880b80816b7d001f08803e0cdce40144080064725daf4813605f4a803aa50ffec003c0800d87002c6c802436788c000c08008690056cc801602cbb0001a023bc4002a,
  0xc982ad000004801227c0e80006080b2c3000d9480180801003262fcc80160d4d90009206816400520801a2d008fb8823c08036d10006108054087f55f0000b880040a6aa00024092715100001880b60a058e300001482b277279802f80801a0304cd88800c1a3a000012080103d00918c809e050ce0002e03ad640068080025f0068a481142013dc0004080090521eb8c80060802f05044ec8802c08001a30111e0803612b2b4006408093010010bc8102080061f006a6881946c1b80001e0819f9d00041c804008001d307104c80d40801181050adc804e080047f42178080460803a4b003b3480200807b350002bc8442080f6df0000f080320efccc0058080d5910002ac802c6cee3c006408000df0fd4ac803c08001f708002bd05d45d00a25784c000da080060d0185d480de363e30004608002e7080033b0250a5000808001c103661c8046080120d30ee988098791a98024c1907e000122f209c0058,
  0x43e60c00120800133032fb8802603a4e4000408004a90102e4803c0ab2aab00000c807e07ad00001808027c10b781080140827a9900053881c00869b80006080061f02220c800616dd3001220610cc011e0803dc90028508194080450500b25880960ae79400760e1330003037875000140800b1106fec881cc080058f15dfb081ee087f9b10000448024080e1e500071c802a0801d3f04b0b880604bcc080010080035bd1b1e8811c080328d009320810635af84006808107a50001c48006080144d003868801c23748000020873fd500008c8012080035902b3d880400802795001de8802a08009c7031554802c0801349002eb48028c80274001e2a51600054080211300cac8823a08007cd0c612c829a0800089033e70806e0800293028d3c80340802f4106ae3c802c080023b0146b4800451c33c001ea58a300006b8fee400aa0750100046c82c4401c22415000032,
  0x3703e4013603814802ca080b4170002648026abe8e80070088ed1500010880620800a8b6a8394800c0800ef90aa7d48012080009508000b30246f900d00686e800c208006cd97d41c80460804f630265c8800201f01c006408000e902933480b403360c00a808010a3007e9c804408cc0590000148054080078d3c0e6c806401f4f40032080085306a508808a1b4f1c003408176cb0000fc807e03b1000018087f8970000308068bc6c00000c080a47500d9a8803608015cd083a448022023928024604da6c02300800bdd00305c81f8097a5c00125b6fb800a60805a77000594804208df55f000048805004e7b8008a13711400640a10b7100000c8032026288002a08002d704dfa4815a08000ef05b680803c0800c0b1e9ee8800e047404007241f54800a20800a9908866c8018091084000a08003cb0076808074b94e480096c984ac00160384c0002a,
  0x805efd0002f4806025d06401f80815b890001748134bdfcbc00ee1b0cd801c23022bc001408bbbd300001480fa029ce8001e0800b931674fc83543be1dc00b4080051504fe3c80320801d23031478802a50735c00040372fc00382163c400180823cd70004fc80ea08003a904a18880123858c4004e080207d00c9c8802408042730012e080360fb80c00460800de5003af8803808168f100030880120804937005d1480300813c7500256c81660fded8026c0800b23002a50806402e188004a09de4c0012080017b27f290803c08b6d470000288016917244001e162f3000980800c8300ec80806008008e9702740804841b2100024080135d002b588016080191507013481c2053b38002008108df001588801c080004f0800097bbddc100a2176dcc016ac841a800763373d4008c0802195000c8c821a05efb000140872a8003408661850000608056,
  0x6d42c00420800db70204f8802408009ef00e72080040800035080007197dce9000225844c0012147770002487326800360a681c00280801f7b006b64802a0810d110007f883c805b4d800a0166518001e081480f002c94800e080046300ac7080a05df330003e931f3c004c0800a61253bcc808c080003dbf42e480bec1d1a8003e080033700517483fa0fe6280026974b34002a08131e3003db880281250e80020080005308000a71b1b290034080000d08000df9e5c81003608010730582548014019bdc000a0800283015b28801a8ce5dc027a0802a1d000b1080980800175028780802a97a68c000a07c2a80012080011b1c89b4802c081bc910004e4802e08019a91be040817008008bf008320803c0800d1300902880220b7b94005c50713c00069fb1e000341002780042086ffad0000e480060800b2d012bb880326e3464001c0804f8100a22480020801db304be488046,
  0x800d0103711480ee080003d080007f8f205100261de06400244564840024080bdb300044c805e88f8180036774684000208001bb2b2c5880287e0d38001e08023a705d9e4809808d6ac00780800af3206f44802a0801393000f08802208006a3219eac801e080534b001308805418000075e32c0808ab19054000c13c9d400120802ba300a410800e080c2890007fc804ca7475c000e25ace0003c09ba57d000008800408a4e000380804945004670802204ff8c00780bc67c003ea5f28000300803eef0013a080ba08008e90199fc801e042290001e08004690036d480120a0652d0000108034073638001808028d9017628800c0822d51000d2080120802aeb004e3c812608000c76a98f081040802e3f01dc78830408000c108001f7063ea1014476cd8803d8066798000c0806c9b01c410806008000430ef5b0802608000e5045994801604e4f800200811b810000e8807808009fd0021c8801e,
  0x801f4b0939c08008089f90000608030d1000d4c8052080044382d700808a0803c97000c0c800c08003f504d6348018029e2c005408ac55b00006c806008004fd0079448072080011b034998800e08009eb01f86480060a02100022085b8c500015c80244b9f84003208076db0005c080780809c0100031080480260c0008e0351cc0002080080f00de2080f408915b500010882a2080020b174164824408021b500183c801a0801e95044a38800c182fe00052081e2e30000fc803e2c4080000a02778c010808036f7010a1c80e608034970031d080241891b800f00455c800e208055b101b3b4808a083eddd000510801a080006b08001190251cd0012da2ad8003a08008f91cb90c80360801d5301ca88801e0800bdd127b84803022b63c002a0815b77000fa880ae0800e2700192c802c6f8a8c00300807aa10001f4801204f9d00018081d8b500010080640801997025098806e374dc401a20800f0d17d6a88566,
  0x375d700004080144d0154f8807e080bbcf0054248018050c34004408035dd0004fc802e507c48000c0801db700a320802cd46528007c08bec2d00003080aa0801f9100086c831008102f500024c80024158c8003c08006fd0b65a0801c0800da3001578807401970000044b3c480026080a309001a2c80c6a46c6002140802ddf05d8b883b662e88c000a080254f006108803208003b300724c801802ed44000408022e1009744803c0801619022d6480060813ed3000ee8803c0801df50c11a0807ea4013c006608002090800755008e9900bc08010a51299e08018080061f09b290806c080060d0492e8801008010f311476880b41ac550000208012bf038414801808cb0c003608009e3003d10802208014330c07d4801e0804de1001c5080200487f000240803e2f000a28805e08009ad0017f4808c05deec003c07c85c004c039f6c007a03229001200801a21001c7082ac145da8049c,
  0x80181327d444816e080074f009670805e080033501886480600a647c002408009ef06693c8006080002568ed40802c147b1800600212c802981babd8002408004c7004bf0804a0d939c001e023860001008013eb00fb40807a05a254003c0800ddb039ed4800c06e314002e08001eb019aa0802a0f7614002408003f1014094815036e1fc010a080ddab000af0830408005b306895881380800e4b02fc28806e1b5114006c0804d65001c5480304bd034008208009c700f780803e080019108009d9008dd5003a08000b5524e5080a408001cd20b588807608106450000e480b00817b0f00274481620800101112898811802b6c80006061f2c001410168c00be080033501f488801e0a7b4400844e6a740018087d20900005480420ae7e00014430aa801b608042b500101c80ac08005bf00cbac83860800d8d02c1b8800a08001070d05cc800608013df0286f880140800c950014e08048,
  0xb2d0e8005c0805a2f002cf0843c7d1378015601b33c02be08008230248708138087d5430000c08008067df00012021cdc00520807b5f0041b8800c2480d0003035b8f00026081097f00026c8048080078d01126c8034080201b0012e480140801e8f0bb7cc803c080075703d47480ba080014b02bd688096080eaf5000104802a0800f4f002ee8802e03fc5402720479680018080946900b938801808104b30000f88012027ed4000a0800b99066e4081d608032170600f4804665c95801700888f2d00008880d80802335002948804e0e185400780826053000094804608043ed00fae08050417ec0000a080215b0264fc807e080102102367080d40800aed571d68823208a5dc00c891988c000c07459400540801609071e9c802e080028304f42880360801d7513a37c80243eadbc00c608005936c88f8803008002d7022d58808408050450038d0806e16cd8c036c08027730d9f848018,
  0x827c0d0001e480fa080a22900075081ca0802acd00670c812a080013305b87882780804135000398802803d24800540461a000129630b400300801a7b00198c810808001250d385480420804e9b0044e8800204ef94006c08213e30001f48058055cec002c084c5850000a4801e08007370042288082022dac0066080002550f508812c0800e87086a00800820ba90017e0947dbb00000c802c0802905001eac8016080002f3ad4f0c00c07f39802780832a1100042880060800199026d7c8036054b900036080033d02ba8c81da02d9500372080445100aeac80041b465c0002080058f00ece0801c038028002a5eb12c001208067bd0005d0806803ba2000940844887000078802a5b844400660800c3120c2388068080283f026ab88066080092b70079c80be080002908006110591010002080107b00ae2c800c0805da3000e0c803a080538303099080200ee0d0000a03344400300800d3f090954805a,
  0x80002b37400080064fd6bc002808bc5c00020800c310024e080280815d690000f080660a72d40032080006507a1e080e408002a500e588810608001e71b1adc801a0304880006080019908007eb008b1d0078080ae13006cf4839603efb001ea08003e5006654802479029c000c089133300003c80020801021005828802a0800d0141e5ac80a60801795001248804e0800815012b348014031544004c0800ae5092e2c804208002a1018678813808033ad004b4881920482ac00140c8f421000004800601dc90001ca95558003208006fb0d911480244cfdb400ea03902800d80810b250004a8803c0951db100001080a6080185500a35c820602976802526c7b1c000a080004f08000710316810098031210006466c558001808010e70345d8803c1399e0005c07424800e4769720011403c71800461e59040006080394d0018608012083f9e500008480240831540008,
  0xa5cfc00660807baf0035e8808601f774003c2129b40042080034700f73080482a5d400094afe858003c080000d20a8a0800c0803dcf0116288008080632f001e2880780e59e8005a080b6ed00053c800c778c0404d808006c530972c81640856f9300010c80a02c459400200800a611d8f1c8022080028d027f008024080115f0ef538800208072250057348024101c84001608003292d5640812e0943c400a208000a70800761016d6100407fe5a0002c08056f3000ad8805202e7dc00180800287080047f007fd500423791d0006e12b8340018080166d00a00480de12fc2800220c0ccc005408bfbbd00006c801e037080008c3ddc780028940b7801aa08008ef0079d482760882e2f000108839801d46800ba0824641000244800408021af0008dc806008011470039e4802a0330a80008343c58001c0802cad013590800c080090746a3e8804408019db09f4908018,
  0x80031300b34c800e4f9c60002e023c9400680b88a7b0000048012028f700066083a8bb00047c802e087798f000078800c083354100009083a43cf5a80096080076d004e9480060800e09663370800c0801223006758803aa6935c000202ae000012082ad210006f48064080135d0030848030080018d94101c8002080044f1a167080220e62ec00bc74795c013808002bd02f79482a402f2740110485aac004806ab04000408014bd044e74803e13a0d80004080004f02f400804a3b915c000a0804409000c78804208109330022d4807808000df0800137073ac504c8080065529f754802a0780000014027998000c321640000c289be8003a0801b3704556480920803f7d0030d08046080058f008f94810405b834002e01b3600032042a1c0036651130009605593c005e080013305afd880ba080028303189c80ce0830780046080405d0450e48054,
  0x997491000010801c081321f000228807a57ea1c005809945c00c608016af00dcc88002080013710888c80760809d3d000618802c080011908001670cfc2100880800a81001d1080120b4dbc004210d7780090080067f7f1ad8802c0828973000130802a06a18400780800c3101aabc80a8135034004e13100002026f0fb4000e71a6a0000a0244440006080002b080003b09a2c10362085c5270002bc80e40302cc00527a87d0000c04e0d8006c051ae000e6043ef400ea08185b70016008036064d74004026778c00061e3a68002c08012290083f08070072930001402cb48005401b100013008121eb001260800c02c1d8007498576001ea0802d6502b4948050526fac001c080b9b700033c801e0355c8005a080201d0621e4814a08006fb0242d084500800fd30233d08006122cac0038026d74003008016190a1d8c801c,
  0x17b73400f008c7ced00008480ec07d2b4001e09f4b490000108028027000002033acc000fc08131ed0040a880b40800067080040f04aae1026a080016f015a0481f808002830800493005b9d003008068ef0007b4803a1b2268003075b208005a08019a30e34fc802a11ce20002c0800c913401c8800a03fd44000e080438b0065788072b2f77400d801ed3c0316080010f0c4c6880240e5b30003208006fd26851c802e0e0f10012202f134003608003f1080074f006ce100100684c0003c0802fb3027d08803c08002e7015db080540d2be800b408024fb0006c08062202864003408178ed001d3480120800425003a50801a398c240034080026b8f60c4806608024dd0007c880ba99f54c02e40805c2f0233b48006064e40000a07f79400140829123000b8c8028080015d08002230311f500f808063430006bc801609b688045e30bb1c001e080023900e0e0804206b3ec0006,
  0x1a34a80024080038b03bf1080024d59240010123a5c0050082c0270000a480600807aa500acac80460806fa301188081f20dfa040152260f980288080c6b30032d88154a0a34000480801945033810824e0240a4008403fbbc001e118990003ad6a8bc00488e6194003c0802a6d01224c8050080b6a50003dc80160800f53053e68805409d3e0002c080836f0009288028080075100acc8807a10d8f40006186988010201b76c006a080501d003ea080360800125029f1c807a281e00007c080b6b100997884dc0815c95001cf0800a08f9f4002a055c08002c0e6f90008a080290301c5dc8024abdf1c003c080247f09499c8046595710002a0800329037c44801208001612f84e8807248db6c0026081cd6f00138880643bfc400002087d52100005c801008000d30800251020f7d00a4081942f0009f480580800d3f00d94480780800133582e4c8138,
  0x8002f50105b880125874040034091bd5700003c80960800529025710806e0a03b5b000014817410b6f4002e0800107011c70814408000c701bdf880bc08018f50027b0831e080e7610023a48004059994001a0c9088000c048da000900870e410001c080a60801e8903384c803001aa2400060800b6570c098803c08000fb08001371abf510038080015d02c060800403232802120229e4004e08061ff000fb88042087c7c0040081dee500135c8026080015b08002410c5789000a137e1400540802737002c348054080052f2c81c480061070b800120c15b4007e0c3048007811fbf800ba05ac9c00a8c5f0ac006e0352880066080002536dd7480540a406c0078080023317a88480d203f6e0005e7c5ad4001a04b5900294192cb8004c082c5310005708024094548003c081c30f0000f0801408006fd0031d8807c084ad91000150801808005bf0034e08024,
  0x1cebf8001e0801cb502abec80060801367011650803629567c000a0da73000660804d0f00074480500800a81725bdc8004ce74a4001a08000830800095111ae9404008005153e1e2880d80838cdd00043880e06d7f7800b837c308046a04e24400525acd50000808063d9000440804603cf540024080010701e00c80e60800e6b33c26082bc080281f000828801208099f100026480246da7b400020801993001388800401e0900026080d0c100128c800a0490500038080116900b9e0806002ede00072036bd4001828565c0024027f34002408a9b4700001c83527fe288015e062b34002e30174000680800125247a508028088458d00006080560800ce5005ec480304b36bc000415557400800801a110080d480162041e00080034c60000a08005d5100824802a08001b708002ef011899003e19b29c024c0808ed30097e4803455f554001a,
  0x21fb6c000a08005a7003db0801a0802bbd0007cc802408009050023cc80d60800a392f3ce8804804396800200803263000dd8807e30d73c02a40ac32c02c00800b9b1c3564801676cb180002289f3c001c08022b705bbe480620e2ad8000a074cf400a2045ab0007823e74002e8080031d1d7a50800e5f1c6400344df1fc002008070190055ac800c093d9c0024cd97a4001e0803c3503e7b0803003b59000180808a77011e0080340802afb018e8880320822e5b0008248094087efa70000fc803808078d90136f480060800f43058010807c0800d0f00442881be08010392bfb3481f27a1298004e0801139001504800a028cf8006606c90c00322f47b80024091eed9000010811808004e11118a0811008003ad0fc940807c08006bb16f51883da081e6610012ac8036089a8cd000038804c0800089044d9080080803d03000700801808008e116cff0803a22d5440062,
  0x800fa719343480cc10254c003c02301c000c08001073f2964801a02be80001208009c7007f34801e093c7cb00002081780801c8103a7d08230021470001208050fb001eec804805e5dc0042207ad801980a6227d000008818653b8a400180c2cf0500000480d20801a350958b880d25343bc008a9ec0f00058080016f0152a08036134c0400780809ff50011c480121bdaa0002a0801343000d14803c08000c7019dc480021b1e10000411f2f80038333d48009a1063ec007808000b303db54801e0800f0b0466388042045ce4004e079c0800e408008cb21db3082c6c367ac00a00801069024edc8014080d15700015482d4080045d17f79c801a08152e10001408072080163d0011d482201f64dc009808006550140b480040803571000594801e08109db004c08801e10031400080804c570002ec802e5b9e0000a221b8440032028258002a,
  0x16419c004202326800c8080032b015148802a058a5c004008220c004e436488003008018430038b8805c081bb510000808030080025f0155e0803a080004f24fb648002bee7b800f00805597001d388382069084015608352e500007880ae0800e57098934801a02c6c8000408000ad029e80803213256c000608e43730000508028080035b0bc34080aa08060d901ce448078136744007c08001fd50ad44801a08007c31c81d080666b51cc00602ffc6c002a080024b6196d08198080008305684080220800e7101833c802021156400820fd848002c9b27e000342800005a08be880a2b1bc7c001a048980029e1e04d401ee080017f06df78822c080009704be70819e07b36c0008163a140022080033d080059900648100420800c73245cac80140f8b4c001e346b38002a11d5a4001c080206300396c8062081f59b000188807208003d702b75c80c4,
  0x80074506144c803808064750009f4802e0814f3b000198801808027b3002568802a0808fab00e40c8030064a4c01a0068a040060080130d0179e4802808001c905f1cc802a47a3c002360844c290000f483e4a0938401200801147140b1c802a0a54780028080c27d0002b880600801e01001e788018080238f06f378802408009ad161250800c046128002a0800e17132ccc800806238c001c080125f0026ac806e0807a0001c096fd80050080019908005cb0182f9000401da0000569969440052083e76b0000f0804461664800e20801c2b00408c8044080312101fc24812408008cb039a5c816804e4d401b80c08ac9000004839c08417cd0000ac80040800b3f012774804208000e3be461081040e2be8006a1349c40038455dbc002808012cd02ab34806208001df08002f5017db1002a04e21400700bbbcc001a9e63480066023384000a08002d7050988800e08de1f100001c8058,
  0x800599136fc480120363580012030ba40036684d28008e0802acd0019d480242e791c000e308d68003c1da110006c0801d5301d8e885880239680082080045505d3b482ae08047c3000c88800612050c00340249240066080075701594880260826dc100028c802a09edbf5000008802208002810b6034800c08026c90a3ee4808056089400160800955022ce080260800d0111f2048024132b24008208a13030000a88060054df8007808002230800515010249001802fce800184cf278008408002871349d08068086a5a70001608018184e10003408006ad04d328807a08000c108001cd032abd015477c724009620790002300c9fa004680660d00046b1cf9c00440802a6d002734806a0cb8c800560b0554003065ec3c002434c504005a0800ffd00382080b444b7080046081695b002154801e18cb700024029a18002a,
  0x8468e900006080080800b03715730800697f5c4023a080666100097080466eb5840006080594500109881080825e430001c8803208002a508005c9005cfd0018201274002a08065b90013408006080c989000154803608044fb000c988018080099b00383880040801b4f0500d08024807138002c080017f08001b70925f100ba71c72c001008000b311c5bc800801f4d4002a32079800220801b83011a54804a0872e0001e453d540172256b0001ce08000c50800175013885039e0800f1702c58880400800d8d001c3882400814f5d0029b8801804de98003808001851f02e8801e080193305eb64800c0d54fc002e0800d130017b88020037168000a08000bf0627b4802a0800281b28c9080440800da30035988054158c000018080149901e4308054c93c5801009e9988002074d1280030080f94f002908801808f5d800304c7cc80046044a0c0032ab7b38005a080f1b7000154800c,
  0xd44444002007488400a0080146b04692c8038080285b0120ac80be080015b08001df07f5a9000c0808af1000b70800808456430000a0800c080e9e7006aa880340812f350002a080141ef26800120805aa30104d48034082d94d00042c80380804b77001e8c804e0800a9700e620803c080085101248880ca0800137568d1c800e71730800c40802cef0725108026081e60d00043c80d6080139d009138825e654f5401a008054df00140c82e00895d290000b4824e080013d044de080040800c890012d88012080067f0147cc800208000f104e130800a025f740006080e1f70024908032080246b012a3480160800d3f13878080261ae83400040800f5b001e548104573ac400220802d1f00dce0800c08380b10000788044710b400090080a8a90043a0800c0d244800280834c270000d8809e080a8c1003a9c80665f2ed0035216e45c006008016ed1a5a7c801e129210009606264c002035e91c00b20236400270,
  0x22aec007809bf9670000148094081d393001bcc80920801a4d032cd88012c55b640016081e7010000d8805a047d5400121e3e40001408017b3011ab880a808001a5016be8800c08001eb02ad10806a1ac5140168080006b66942c800608007510606008680948b00004008112390040808030494760000c08000a70231788026080b0cf0001f4801608012cd02f130802608011ab00a30c8018b22f04000608025bd0079b8800a1893cc00622461f00054080150b0024f8806c021a70001c080006105cf88800208037f301ccb480480800223052f7c80340345240006080ecb90004b08032554c5400660311c0009c084fe2900027880be2d3d74000608009f772af8080240235c80020081c049001bc880a8080c1e7000c088054080008b193d00809c080f76900020880b292a0fc003e0806ae1012c28814e65e9140108080038b01004481b0080038f08003e5012d2d02880d770c00cc,
  0x802777001620800637b1a4000208001b7089cb0802a42b9b4008a0571e800700800de700ef58833c08004ff72777083ce08009e300e2b4800a0824db70000608036233694000c0802f11009aec800e08008213fba80806008003e50107c0801237c03c00280800fb5043cbc8090080062f2da164804208002c502d8888006b1173400080509fc001603432000180830049000270802a6346740078090cb2f00003c817608000ef03af0080ba09bc827000014801208004cf0b01b8801e04f97c000c080005908002ef05de45016c080028d00aaf4802c08af14028e056788003a48cbdc03564a1aa8000a71148c000e0833a6700051880040800851044d308012210da4002614510000ae485a1400520803085010b00801e08197cf0008f480300230f4001e080a41d00a6088012267dd4006cb92fd40048080123700981c809608060ad0002d0805409aa4310000188092,
  0x1941a40072080f463000a188052080291101301480fe08b1980168080a97f00b03880c402b0e00018080207d0006f08032080155f009004802e36a7100008080161300ce20806a080041b00bf9480020805077006e788064080016f0800223019501001880a51000060801acf03a854800e08018e500371880400f019800862a4cf400280a596c0042081fa110000a88018080082301561880f00904c8000c08951df000060803c0800737009b888042080715f0121ec81ec0804fcf01289481a60802309000e0084600270c0001a02312c00280800ce51fcc8c801e174a80005a080aba700021c80861840400024080137b0049e880180804549001778803c0800e17004d50801225b07401140803f3b00175480dc158214000e080f1150017b0802a080866301355c8004b184840054083e717000114805a08007cf00a1588008080006b1725c880042339a000860414640024d230ec0076,
  0x867f85000064800c08405e30002fc8136486120006613aebc00429136b0006e0805b97000514800c08011fb01342c802a05bf58000a0801e010fb10c80440800bb902b834803008006d302bafc809601dba0003647d71c00180800dd3009a848040089034038a08000b3078cf0818c0800fd9001848800e08018c7000914800601d9b0010808006df901720803493c588008a080bab5001c14807469ca4c01780404ac01b808009430d89dc800a0a6608002a28410c004408033eb03eb84801c080065b0a7b14802a0810a4b002760806e08007137a13a4801e0805047009c6880182e0738001212583c000c1e5074004e0803a2b0079008006612494000c08010fd00f53c8018080275500205480041153d4002a080048b1d5dd0801e2bd07c002c08000b5067c6c801c0801ad5000e1c80de9a5b5801b20800fb300205c81aa0befd002c46da6480006,
  0xbe3c2000240248b8003eb561fc0012080154100fe4880040800e9502abd08030080e1bf000a5080660880869000024800208000a708000d30692010040080055d00378081560800b9314193c871c03e6d4001e08008a50b91e0802805a690000c09c1d41000018800608031450129cc802a039be8001247b8240042096338d0000308008080195b07d62080100c3540002008007ed036880807c080401b01e7988054080033500d9e0801e0800923033eac80320803a1500074080780801e070323908078080ab710004a0805a089b8450000d4837c618564001408cf1e7000064803c02204c00303c21bc000c08000291578a4801c0801aab00342c80680871bb100016480dc21d0bc008a08005db10ee88812c595290002623c0ec028c1163f400a809d3ec004208006ad0f3618801808022f7096858800e83e39c004e08018b30052d0801625e0fc0014392e4c0042d20248002a,
  0x8004c12dd254802aafe8d0003c08009710063d88032080010d59dd64802828d3f4004ea7a4f800840801319167e2080a2174ad4003008012fd124c7482fa0806e450002b8801a37cde4006408478eb00048c800e03293000340800829c2ad9880680858cfd0000b880280802c6902b8d880a48dc620000a0c27e400300821b5d00029480083ac8ec00220ecb98005c087a97d000020800602119c000a664e00000c05c598002408002bd005ee0803ebce4a40012080040703790080724798640060025514002e02bb0000263af06402be080b1bf000c8880fa080009d05f96480fe0fcfc803880802417005cb880080801835100dd8800c081e5890002f08166080023b08009250071ad00120800761083160802008056ad000320804008021a1000a2080780803565000b10801a08556df00017c80189c210400420808c81002af8801e080252701ee9c800c08023f9000ae4800a,
  0x236c88006032b5a8007424d7e0004009efa000180a053000b6080263f024cac8040098d20d0000248032306020004c1281a800087d6eb800100b6a48009c0821c470005a0800c08611c30000a8804208001cf00ca8c802a08001c1976ad0802008000f108001a3036ef1027608007b500691c806c080917b005ce480222d25c800180802e57021798803c0800e9b4b1800800c41ff280072075654000e080010d024968802e062f1c00605c5fbc00300805f9500159c803e0432b000460cee14012036e10c03720800ed500c6c0818e081fe1d0010b4805228cf80000c08010030336188002133aa4007e02dde800c0089abc5000098802a081cf9f00012482d03777bc004e56562800460807663000234809639ca20001a2192fc001008000830ab80480326fbc680018052df8006408007b505b0b08002080165500b7348454,
  0x8a94590000bc808a080003d08000c504c13100a22da444002809ce34700000c801a13a93800520802a1d01e21c803009219c000206932000de434c2c001c08007b52d675c809608001cd01f2c080fc0800053b27e0880421e7bb400540b9e4400420815bb1000198803c080041b080045d004aa1001408016450427a880a208010e7003f3483f4055b3c004228e9d800ba081b5290002f48092ac3af000582ce500019e080022308006df006835001a3086500018066b60000c0800ec30c1b58803a081f8190003e4802a080008b08001750d5781001a0fe68c001208003e501cb98801e080075107bd248018080042504241c808408019b1070d24810c26574c00fc080321d0146dc80c8c6c854016e08024cd000938810c1094a0006e0806d0f0064e4806a081cd2300009080064752fc00a2389a6000604e522000a40806c190032f882fac540dc00f60453f8003c080059f0134c0801c,
  0x86028100006c80660805111002670804403bc98001e08098dd0022fc80480863bc00300806fd700098c80040378e400123dd1f0008c51f83800344ca73000264f13d4007008001610a04dc803008005f30158c4802a0d05f000b40801e2b00217880ec0800eb90b6a708078080010f080028101160102040801079004d7883e4bd1550019e0805e27002204804c0800dfd458ea4803c28a244003c23ad5c000c4a925c0044b3905c00587579a4000cb38c74000e09ee345000008802268bfd4002409b9be700000c80920800ef9001a18800a080020907f0bc80300a595a100000c8018083fc400269f63e80160080020b1a4dc880c608009ad6ddbd48012080026b492a98801468cc30002802e320002c083b215000598800617cbc403e40800b89004e14810007e8c400686257a401d20800dbd03bc4080140687b8001c0800377004e60800e,
  0x827f4d000e40800e30ca94002e080010101c2d8800c088c50d0000f0801e08015c500b96480b408001330ca38c80020800943139c8880420c6c0400900800445780d64803c0800805187dbc803a0800d2d03d8d8803097d68800840801a2f00ba90803208007d3001f0480ae080a897007f90815a03a584000cc0552c0008080013d01ba94801608000df02d91880426ded44001e0807ced0129d88084080017f08ef808050080332b0150e0811a08183b300029c80dc093b4c01e20804bbb0002f0834608029ab05253c805c0d165c0058080030502eb2480020804289003ab88064678c3000060807825000654801810196400061b8028001e27f54c006208005ad01e098802a08000e301b724803c08161690008fc806403251400261c32680108100002b075278808e0806f3d0010d4801a8e16d801fc10a49000b00800373004d90860abbc524003e080006708004a3042a010084039e38005e,
  0x868fa700003c802a02a6d8000808aae1b000028800c23b0a000164fc95c003c080157f00bd54802c0800c0b3141d4800c02e2d4009001eefc004208016c3068a88802a1d3dbc01f00802e9300060c834e0804ce7000b8880560895e400820800d3d018df8808408000e90fa0e08012080072703744c80144517bc000c08005178a860c80060802bfd0816d08006d40a1400129c3f8000304acae0007c0801e710a0608800808001a300d838801e0809d400240697fc007e0804261009728800647ae3c002809629400a2080e363005bf880c8080c5d70003888024087df4d00002080960291ec01900267e4003e08023530357c8804608117a9000a8c8008080243d03b624802a2c95480030080b9cb000ba8802e0808ff9001f1480ea0804a6b000af880b00803fad003de8801c1b5640000602046c005075dd3c00a208298df0009b0821608243d700013c82f2,
  0x807dad000c24800e080006107a7c8804c0801da7002cd0803046ffb0002a08001a30191ac802c01a3e400880804b7703ec9480e6080162500d888801022ec78002adbb88c00781203fc00080804e19004d6c803c03d75c00480a583c0076080490d00078081220b96cc03060805539009fd0846805e76000123f1c04002808000e503b9348018080028710d76c803802df64002208012710016388060080003d078ca88018330c18001209618c0062ce74300054080015165d4a8802207d22c00500802065000d6c80169054480012080242900b574801e0800d8d001b48800208028bd06962c80b80802f8305d63c800e08004fd052a488016080009d5d474c833605fa900038065a80012c14574802d4080197903888081aa0803173000f84800c080607300909c803c0801fb5000ce48032080001d3d6aa88096080378d00076c80121a05280004080016f00c9608102,
  0x2dfb40078080068509e6c4804a0800043290b1080100d37700030080133704f1d080060800293080069d00624d0114080fc6d0001a4806693a9b0002602e1bc0072080059902a020815c0800355006f5883d60870c990000e48024080103d3fd7ac800e0802d89000e18800465e0b0005a0812ddf0000cc800e081212b000e80801c08002519c14b880b67fc49c0024080080f035bcc817e08013f30b5248801e063114003e08047710039e0801e080107913439c801202d28000b2034e3c001a1afbd8000442c5a001940d686800d203fc5c0012080017540b5508016082bc4500008481460819e0d0000b88082080b633000144800601f638007208001c908002590123b50006081b6d30003a8808c080015d080037701a961002408004094d8618803608005fb28396484c008001a50615e480c67dd720009208901bb000074801c025e3c005a0426900032080337f00ac8480285c44a400085ce75c0004,
  0x2788800260803215025db480ee0879ec5000030857808001750ef4a081d2080179b1eab84803c08af2ef00008480b41665e4001a075878000a32b6bc00022575900034359268002409d9e000140800463080074f004179002ad4426c002e08181670000a880fc08007c9011a30805a08302b300012c804e0808d85000540803813d2900006080016f080018d020ddd000c0800f950010e4809608005650800593003b81001008001253ddee080780805cf902c6d080680800469003860800a08018f5003504807808140e900321c800c0800449047eec80aa320ef0004204900c008a0bae18008e1f4c1c0062a4225801dad08184019852696c042c08011690810bc8052081402f001338800208016750279dc806a080004308001611bba01000c0803e5700bdd88098181be8001c042180001809444bd000030801418a14800108a4968000c039f90003010e690000c0206880012,
  0x800cfb05a5e480460800fbb007db8800c0801511319bc080aa57de8c00109e1b64000c26e2cc00240800fd10192b4802a026ef8003001c9c8005008028bb0011988048080001d44c1b880300800b03006b3880540803c1f03a180803c0818d6d001f28809414da200014082662d0003e88058081003f003d08803c081008d0007b08018080281b047b20803c080b04b000288800801cd1800fa09264db00003c80e48d3b1c01ee129a40001601d37c001aa760200030080297500448080360801567001a5c8084080c92f00090484784f857c018231cf58001c317760003c080b2c70001f88038847eb80010080cbd7004338804e3dca0400260531b0006c080374f000598802447ffb000460a1855d00000c802408004d501449c8048080036dd5fa748030080094da4bb54802c3901240006080035f3dad888124080025708002a1009ea1001467dc380006143d14009a,
  0x202d58000808042910031188090036dd8008a080007f03b59c804011d75c00260804297001078803a151c74001e0cbd18000c01efc0005c0800b5d001f78802e080108500738c805408002b32584448042080160908070080b4080c205000ac8804a55735400120800233016d2080b46b8798002e28731c044c79d03c048a080003d08000b504ffb10044205bb8000408039eb006f608002602b6c001c7d41a4007a080b07b00a250801008011d70a389080020802011041b848016710d60002c087e119000038800a0800e8703b5d480200805da90033f4809a08005574de3808006025b0c00c209d913b000010800a0224f4006c08028c1026ea480140805ea5000e44801c07dab4008035737400c4026a3c01f408264230000c484600802fdd00728482e2087150000252627c006004dcec003c0540c400340800aed2f4fe480060800097080015b0bdc01000e,
  0x61728003c0816f930001b0801e070e2400720802e0300ebb0813e080097101f20c804aa86b200036126df4005a20fb40002284ae3c023a84cf18011a0800841006d4483600800427009d5c804208004430054308008080001713e800800c08104450022e880120de0040016226098005608b984006608006cd00a2e081960802af100069c80b40800565665f04803c1a30ac00020800e87164630801c03f0d8006e08027c5000fc48024c4ff0c00780fae3400040801bf70707948002080092b0a4858808a08001cd038474804c08008ad002424801e05adb00062045b740016080098f0059a0808618b9d400c408019511ff7dc807e080006d063e7081024772f406260805d41002200804e080026b080027701bd3d0022099420001e0800209012684806e0801fe1000e68801807f928004806da38003408027b30a20608098027350002e0800c251ad894801e,
  0x197e1800a808c977300008880162af1d4003e08045f700a57080580813c210001e082b408046cf003b08803c0848b5100040080700802a1d035220812c08139150002288024197580002001f6c000161d79fc00060801039035688801808009ef0113e880500a556802048130d00012118d2c005e08000fb014c10803c0800c9d0012a880d2027bf401282099fc002e0802875000588800e0a2b6c00a208003970244288096080a05b0026d48022049308008a081ab9d0001d4800c0800b2d10c59c803c0805fb3001224801a080701f00da208070080003b080014b108001025a12690400109c9474000c0801a03001d7c8042230310000c08006d30052f880129ad394001a0801bd114c020805e0801d7b00269480aa05c87000e2080007f2d204c80e0080ac2700450480de679c1002c4359b7800422255e4000403c9cc000e393760002e1013f4001e,
  0x3d0b000060800f17006684803c3beefc00180800049080005915e97d005c1c0bf400a00979f6900000c80600801d2100281480a8338c4c007a0800065080045d071de10040183060001802649000020806a2b003cdc80221f693800680801cc900180880b80bcbc8010e08001670666248048bb48440050080269f0020b48004081a57f0002c4802a0b1e4000a408024fb006698801e0a7b94015c08007270552ec800608033670044388016080028d605acc8036d6b12000060d884c00c02cb20c0212ba205000580994800152743bf401240806d2500f294815e08000e50800313061379004808011d7029d6880880800823073c988036080100f0205148008080a021000ab48004456534003c080130d00579c803c0a1244007808081af00180c81aa08000250800035997c8100ae082187d0000cc800e703c48001808186130001a880780431680006080115f054014800c8c13ec001e,
  0xbe5a110000048054088203100002c801e0bdf0800242aeba00024062ff8000608bde4004e12d07000480800b990028a080be081aa8f0003fc85fc081e2c90001e480580801615041e74808a080011508001eb0981790014627f80000a089885100002480ce08003fb0b11308078b53160003008007516ab88080480800c0b227510805a2309a4001208000df08003470422f90046d1e4c4006c1b975c002008042d303a6648006085fd130001a8800c0804bdf0009b080548c657800720815221001dfc80cc16f694000a0800f6b39c7f88014055a90003a1744a4002a08697bb0000d8801e1bbea4003c080a0d900138c80120375f001b81081a000ac2841d8013404e3e0020a08016db274294805a0800a750250d8801c080072700a6e0803008007558bfd40802408002b3013458808c0c236000769b9a84001a77dc4002ca02c80401aa08053f30003688004,
  0x387684006c0800cf7003cb4800208004d5013a30806008008db4ed030800c0e26a800763f4bb4004208003cb064098806e0408ec00901cef14004224c568001e0800eb1006e248046080009d024c00801e033294007205ca60003608175490000cc8008023bcc002a0b02f0000a080076d2885648030220bb4004a01eff8007c2a7230012808081430005c081de1a7edc06ea0816da70010b080080802ff902fc608028039b700080080c0d90012108006c7de2400180eb15c007e08041cb0080388094101d300002080f881001e048024082575d00049c800a08001cf016ad0801401cf48002a0803bff002adc803c08048b9000844806a168408000e0802773088364801c080044f31cf2c802c0800d210f51d4804c08092a10010a4801e4e739800320804f09000dac802212e8e00006082e5b50006cc800201eb50002808024d9000840801a,
  0x80894d0133508006267084002a08017f5001770805a3e727c007a0803b590003f8805a08298030000a4807e12fad80010080017b023868806c080010d021d20802402a078007220b2e40002045b30005808000d3028e0084087779300528080d5fb000120802608033350005cc802a01ab00005a168554005a92c468002e917904000808017a5000f9480a00800a8101959c8002c52678002a0802a1d0075c4800602d0f8001808001cd0094d880240800fd9264f70804808000b308000bf018381001c0800043080015d5290c90054080d50b000420806e08002ef0098cc800a080e8330032d08008082951b0000a0801608003fd0eca0c80560800de577a988805208000ef52614c803e0800d79146f9880280806d5d0004c88026871dec0070080091d002a24823608006fd0028c080526c4224065c08013df17ce1c80241b28dc00100802e7f005b2c80025593b80016031d34001402e474001c,
  0x1ca7ac002e07f0e0000608152d7002e2c82160890739000048807e0803217000654855408002ab0800745009aad000608008e10156f8801e0801391001414805a0800b1b0260488018080050bbb5bc8813208000b52c8f6c80640a8ad400900831e290006b480363e8ce0003209f6a4005e7b0a8000082fa350003408920ab0000d8804e0801db311b584800294a0f8003c01c910001ea255c400b4100003b0faa6c802e080022d00a170802c0801ec1000fe8806408045c700711080840679c801b2081b4190002ec843e0802d07000ae881da03236c010802f534007e08892fd000038802e0800107080010f111bf50014047354001208009050956808046135da4004804da54004208004cd288a20800258c36c00600819f5b0000ac80100805f63009d2c806c08020b102640c8048201e4c001e08020fb009f78802c1d3e000028080018514f430800c0802d1d00052880660801c8d01b534801e,
  0x5eeac001c0800359213bf480ba09ce6ef000018800802b0b8010c08006536aa40083920801da701259c806c0cf0dc00fa08131990008d0800808011e7029e0080040800a81001c68802607e93401f608000531b7bc080e6080f48b0003dc800a1702e0003208009fd01460c8060189bec0048086287900021480b40802be70c20bc80e80804937000684806c8b4cc4009c01acc400180800c8309975c806003abe400201a10940058080010f63f30c80ea182cd000740806caf0066e882e0080091d0033d8826c080d06f000130807208002cf1cb064805e050a900026080048b017e6c801e1c829801b0034718005a553c04002a080010d08002810bfba1000a0809a7f00098480560b04a0003a38547c002a083273100007880f8836c68005e03987c003c08011f5497e5c800208001eb07f690803ac5a2640002037688001c08001f3016140814a4661ac0038,
  0xda167000481988c000400801e71000fc08006176ff40032086995f0000708004066c1801bc100003d0b367080f20b29b400540800ae72ffd4480dc0803bb7000f6c801a0b589800061f960400c0081d401000bec80580b81dc00e6080023900c670814408011270026d8829208006ad00d4c480da063b50004e09b32400a601990800060800d0102ecd4801412454400663d20b8000a08387c700027c8012b03d30009605b7ac004a08000d302989080ba16ddac00f40b8dac000809063400ca2e8210001808008f9b26b6080ea0972cc00b00801cb7026cfc80340800cb5039a44802a264450006e05a68c02ee07e72800820802f1100bc7c80120800e2f006bd0800e4885e4011202847000c02f3370023a08040bd000384800808002b301feac8006080065b12d6c080be48aa64001a08010030589d0801e,
  0x2117a80046080044f022f8c801a081348d000178803608001eb080045500a9e5002805d7ec008c09ba98700001c803a0800761595bf080da0801139000f1c8228080d103000244801c080092b02094c800e08009fd046148801c0801633002ee0807a080240505b1d48684082cf1100008c800c576434003001d45c0040782a54004e026130001208b5dbd0000b4807201fea8001a03c9ec00044b15e400120801855030a388038d43b78007c080a301000240800c08000650ef29880501b47f800cc0418d0016c0987e89000018800601e8f4000e0800a63001cd0808204d7540038080063d005144802204735800920803fad01577c81780efb44000802992c006401ad0c003c0521c400420800f4700831080b6080358101c3cc845a08036e9012f30803c0806ca1000918803608001b70a8bf4800c02e73400300d419c006e08180170005f880060863893000044804e,
  0x844900126028a44001e08000b3080071f0151b9004608079b7002f34801222f6f8001e05cf7c00980a0d8c002857fb7c002c6619240042ad3480002808483df00021080060815eef0005dc80120800449ca8c0080240847aa70000a880263907f4000a03e178006008102ad0001388096035184000c0886440030428994003808461cb000094800a080153d0042f080c608c2de3000024826a08007456a0590823a080186708e6d4800c02130c00624327400048061190004848c8e0003c080078b0c1ce881d21cf494026a0800a9f004a7080140a748800182ff4080010ce8908002c0896b8f000020801008006ad0186c0800e0803b0300bc9c8024080384703fe8c801e3847a00060080058f002920801c06c918005661532c00540254e4008a080017b031c40801208000b508002e30351350022080017f02fe9880081f37680048,
  0x802a1d06f2c480200810715000424802a0804b310004b8804e0fc22400360800a57081c208058080045502ed70801a08002f5004b74801608006fb020df0800e2df4dc00240826ab900008c806608005c97827a0804e080002518ceb4802a08002593caa90801608007ed0043748026040e580034022d1000320210c40078080481300d2c4803c5caff404fc0800a61046b5484c208007bb002868803e0894cdf000064801c0800167093bdc800637e01800240800053080014b02b981000e1a67f4004c083e60f0000b480020424e80052a40e44001a01e9b0002a080db91001cdc803c08b6ca700002c800a58611000120800bb705ae4c800e0810f750000d080062aaf6c000c080094900694c8006080f65b000160800a0bb5b4000e080a83b008f90801e0639ec004808115ff000cf480100804bf1000b04800c05d7d4005059681c053a080a5dd006928823a5c5ae4001e0804f49006248812c,
  0x800b2d002390811a22dd8c01860803cf1008c50825218bd2c02ca08011ef00f3288022080284906414c802636e048009a08189f50002048030080143300e034802a08042e3000e4080720800209257ab480062e3d1000600237300008127900003c57d44800a2020134002208000710927008012080378d003ef4800608013df0219908218c8f7e00196150c0c006e080be270007a88048082c56300035880160a807e300000c8006143070007a2ae6fc0010080052f0c4bb4801820cea4004e080c3e3001950802602944c00d2055c00004608057470015fc804a01b5e0010203703c0256235890019e5c68d400200803865067054806c080045d0bc4f4800a0800b230077e8805a0d1454009e080013920d6688034051930031e080051501197c803c04bce400620807f8d000338800a08001cd025bb480200803ebd0381bc8018783784007c,
  0x3f961c008e02104801b867a9f8025627cd2c0036080014b08002330725a10050073c0000160861e65000264803808071f50005b4800a080160f0d33b0801e759b94000c08002510086dc80260800827381350806c02fbb80028080134f1d00e880148aad2000101cac4000900802273002160804a080990d003634803402d36c0012039900002a080812f005acc8014081a2a300160c84c808259f1000484801003f114043e0800a13001d88800c081e1370000c080f60e73e4005a022da0004808024bb00be50800e08002f56ef1bc801e080236b001958802808000a708000e901ab3900300805ed90219d880320817d110000c480420835e6f0004a0806408000670427088002080dcf90062fc80820586b0002a029b74003e080127300688080040806607001998803ead1484005405c194000a01ca40002402a288002008001df080029300788900fc01f64000b408040a9019a188054,
  0xc2b800084080109d0012a880420800b6f003ad4806c0802513008bbc80f208340330001b8806c095765d000020802a0800dab001b9480187bc1c4005a08cc98007e5c858c00cc0846f4300023c80103b35bc002a6ff120001e08008f900e25c802008001150131d4803c080107b01f15c806475c684006008002a5006c84801eba268800fc08037df00e8b080140801c19136388855c080205f0009f08054085557100010880140817627000440802a0800b57002774800408072c7000ad4805a08004ff03ff30812025aaf001f40800407075da8801208124130002bc803a080006108000c5b396d10002083ed070001cc80160803bc301044080620c128c001621b430008c0800cfb03fcb880240828c6d00007080b8225900001a0800ae59a5994800c08043bd04b76c801629d79800661513a4005a0853059000048800e15cd6c009a081c30d000eb8804e76f9bc012e08018eb004f408096a4362c03a8,
  0x83f263000488801c0800649005df0800e020b7c003c0802e39066dc4800c08350e10002fc8006080438d00539880a203182c0136808668007413b80007d20800ceb0080ac803208043b5045718801c0806791008f40800208005bfc4246c800408002cf00abe4802608068ed00fd88801e3194ec001e0800b29014630806a1d82cc001a080151101a498804208e8aa500001480288c3f3400320802479003c50800434efd80074080004f0367408016080faab0000fc800c03fe64004a02c01800546154c0003c080252702a2788034084510100042080180802ce3004530805a080157d093ce48014080b91b00057480460800a930b980880185979a800120800653002a6c81b849a084000a374970000c155988009219612c0282853090040e50861c00640800c5b005634801a1acd38005e0dea1400480809a910001a4800c053e2c00022e63100058,
  0x6b25d800020800133080035906d6e500660b1f98015a152b7402843583f40004080161b00204c8066080299b001d8880e456ed40006040a700003c082bb8b0003d880320801a2f02f17c807c087258700002480361017c0005c145fd800640606c0001a01ee74004808315f70005fc802a036ff800ba08447c000a0800445061da080260808e25007da4801608005778aff4880a47950a0003642b944005a2de6c000be080014b00ba3c804819260c006e037d4804149e32d00196081db3d00092480e60802e790009888244033db000120803c0d0008dc806608047dd0003c0806808008150025108058110040000608083a70073ec807e080016100f1388012094aaf700000c801e08008cb055878803e08068ff00466c80060805e2d000b90803c08004930763188004080023b025c5080060947dc005c080177b00226c8064081740700162c80500480ac004e,
  0x2c6e3800140800359237c10808203564c00200801ae301ccc4800a080143b087d68803c0802e2d00b940804e0801fe116757480d208030590447008018023310001e06b43c00380c3ba4001e2990780046081127f0021fc804e080017b00bdc080860641d40052080134527ae908014080033b08005fb004dd9002e080055115e94c801e080254b04a010803633b8d40036030b580002080085100701c803c02f74c010211990804f288cc1c01e00819867000c8c8204098fd37000014804049446c000617a840002c0801a1700bb48800a0800e0908fcf4800801c784001c108ccc0020080217302e4cc80108a0984000c0b2ee4005402355c002608000b302a5e0801c08017c9013c68809008010e74cc60880120f6e0400242d9534003c02672401a42e65fc002cbb330400880802ed300897c800c0626c400081f1e0c0052,
  0x9ca84004208017b303b33080180804fa500a7c080040800043080009d0974e9012c7fa52000840803d7b059718801e08007550d1b14800c4e65dc002a0e96d000440804d6b000b38800a0800be900513c80260805f6501754880040d434000680803e6300295080f6070acc049c1435bc003c0800d8701c52483d208af49b000030802408018e500643880322b074400660800de5004df8800a0800c61001f2c803e0816c450001788012080045dd5cf648012080215914a7a080180800869002b1080b224e2bc002008002b3010604804604068000560874aa100002c80101faafc00ae3703f8000c080010f0800133041641004406b8d800c0022b28007608006ad0063fc806e0801e8f0148f0804808004270357a081da01afbc02e81de1a402d617e090001008012b5015f90808453a0a80002039344002803cad400061c3248004e12387c001e08001b101a430800c,
  0x704d000b40800d3d0011888014080332f0634a080cc08015b501f898840e0802bbd034bd4815608004c1016e8081740800a3d003ad8802e2040cc001e080015b4e7500804e080881f01265480200800119057404803a080cb530001b0801808000c512a080802a08021e901119c8036080854b0063c080020801d09000adc80040800bb900705c80f608197bf0016f880180834f55000048810a08004b100fd84809608042d30099e8800a080036d080079d004a4d001e080009509cd38800ccee590000c08007d30f81a8804a081e1850002a480240802db300235c81fe08005a70d0000804604a97c0024080032906a0a4807801b42c006e08014e300ad20805a889c6c04bc0801b5900098c80a8080017b012a348016082e47700010880242686b00006195534004e08013c3011178802402e980000c080229f019668800e08004250568dc804008047bf00093c80180800923001d7c800c076b840012019b600042081fc030000fc802c02e51c0048,
  0x2459100024080139f000bb880440977e000640801e17013ea8802408000e5225090800e0883b3900001c8070080562f005d84803e080684d020758819002a498028a10ac14005a26f170001c1b6048001228f77c012e080194900363880642944b00012084eb2300011480360800de50bd2a080805d2320000c08011830ed2a88010027708007219ce8400140855e3b000164806c0807a4b005654811805e0ec0258084885900003c80502b89dc003608001f705112880ba30dcfc003608006b9009958818601fa44032410498401c60804b0b002c288026080224b000ab4804e080136d00a5d0800a0803cdd000f9c8018d94ebc00303a3dc40054098ab400060baf180002080336b041404802408000ad08000e35c2a0d0022b5ea38002608047050009c48220080181309753c80bc0fdf4c001608006a1360e58800e02825c000a1af058003c,
  0x800a6f00e39480481428e400da080023b047810815c080444b00d88880360f880c0016064f80000635a3cc00780803040044041aac001608005178e3d70804a0800f25015674802e021de0000c0c2958002a083dd590002dc8036a7b9c8002a162114003008030df00f69c8428080577d00392c812a0b1d500008080f5f90002e08006a13674003a082fa050006608008080133700d1b0801801a9e0001c09128d1000018800c0800a7502cdf0800607d2bc009616a8c800c2021844010e10d668003a08016db0029348030089716900003c8048084ff270000548048beaf1c006e06926800301f7b480024080078b0124408022080210d000d44801408e32bb00004480760401280018081fda5001308809ea07624002806243c003808639c0088087ee75000024818c0810f3f000654802ccba4ac03fc01fc6c000a,
  0x80025100850080220376bc0030148c14000c0814801002c348006cfa368000e080fd190003dc807057708c00180802969013044800c0800e5d001734803c08000d30ce9dc80442ff4c4017806c1d4004208001150133808020499640003a05ca6c004401befc0046080013d0181f8802a0806c590039e4802c0800c7300149c801003d3740176026b000226080ef71005844804a099cb9700002080e80802353002c1080e436b448011a080028101a43c8258041c94004a6f7f90001c08137fb0006d88006081bc7700180c80202c950c007c080332b00174c800e08000831112d880103254b8004a205604007c02586c005a082b1a5000468803804acf80018025b58000c02f4a0003604645c0024b622140180080033d004724821608000a3017f8083d2020a1c003c080438b011bfc801c1d2aac000608001070154e08006,
  0x8005156e3214828a08001378bdeb8843c080424300138080300822c210001208020080006d080084102a9a1000408004cf4f888880060800fa703d1f4804a080022326eee8800a0804465031d7c8020544c3c0004063a8c004406650c012408036b900c5dc823008164fb00028480309f5b24004e083d82b000230801208021e502723c8036078b60002e080b0cb000324809821931400520804f49003ab0805008006f1049f30803a08039410077c480680800dfd0012f4802e0be9b003de03de3c012e637028011e05009400364dc4f0000c08008ef0319f8803c059d60001a0800f6700986c8052080074f098e3880245496c00032bd227c00606d924c006002c434000c028774000608016af002c48804c0f11a0005a0804429002f6480a402f804000c0808f5300795480480406f404e02b107402dacc7f680026084386500037c80065992300018,
  0x81861f0000d4800a080121d010050803808010a3049de0801c73d028000208036f702df8c80ac0800827068b44806c494f1c009e08017c900ffe88010080d45f001d28800611c31c0002080e357000ce8802a023efc001c2958fc008c08000c50123ec806408001b1016f148002242c3800180816c39000188800408006a300306080306d59c000087997900052496efc001e080337f063150800c06c94800600854e7d0000a8809005ab580044083992300005080160800e7d00365480420841407000120802a0259a4006c04956c04aa08000b508001671c55a10012080015b090bdc804e0800623005b20803e0888ec00e8080689f0003548134c1e29c00460801da70457e0817a024b4c010a032878008a081bbb700013c804e0803ba5049c78800401b660000e88b9340090138854003a0801ca501a4f08068080033701d66080101f11c0000ea8f58c004c,
  0x1efe4000808079a301745c803a0800d3d008340802008c057d000080802a06472400220800089034ab880f20800d690e3cec8054080580f00055c82c202497802700800b11091a588146439054007635748000a2086d24d0000b480361700d00026080368f003064805808006d3372a4481b0080017502aa2c808a611160001208128390004bc800e2970e00016082c71f00009c80140800fb50ae2d480900ac31c00ae08000c5080017f12fd31002a0807b0100756480240bc14c00660b3bfd100000880302ee4d80036080259f0298e4832a06f08802920800ec305223c8024080452b0006fc80d20c3408000c0812f010010e0800c080543500265880083bd9b800120800d551f235c801e08086cf00044880960810e490004648024085a9c500003480220806571007860800e3786bc00a008000e302c10c800cb200ec00c603b5e0017a08002e708f8a4801e08000c1513e708230090b1f300005085d6,
  0x80078d0205a48002080083f180860801e02c584006401c3bc00360800dc902ead0801e080026903765c802a0677a004aa0a834ff00000c8450086b63b00002480066b082000300801aad000900805c75624800240800823003200803a24681c005c28a44c002a0800cc7171e80802a0800ac11497c4809c080ada50003ac800a0800827031ce0801408002570248d88072080033d5a979480060801a210207388028030a98000e8816b4000a1a6a4800600800313005b68802608000a702554c8004080836f0013bc80264d1d18001208008ad00efb4805a078b3000a210000615773e480540cbfb401a4293e6c06dc082acad00021c80660febf8002a2b413c00120f5520001a06b3a40016081fdb900078080c0081e84b00030080060804cf3005694801e3b69e800143663d0000605d09400040800617002934808c0803a5b0004cc800a0800e5d0231308006,
  0x80044511232c8012066f3000181000029b62860800e080127d07337c802208018df103f80800c08001a5080061f016ae90018085a2110001088054158f7000081dfd80000c32daa8004608001af276e0480265f3ed00028080063d041dc0803ec317a4002a08075910006b080c62b939c0024afd7d400160469b0003008c1f000061bd0ec005a3c1f500038080127100e420801e13abb4002a0af8b003a0042810000208d408d00005c849801f36c00160802807055410805ac1df7c0044a379a4002a080094f00abe0801e2eba94001e65f8d800220cfd740054180cfc000e0801b6b001ba0803a0806b27007b0c800c08004690095ac803e452fa800060800f95008f84801c02a99c0042023610004e0825da70000fc80020a517000400809cbb001410804208003cb08003d701412500360891d350000c080aa0de3940004,
  0x80040f0142c482ce5421d800380809581000778801608004c7008cdc80b63c6710010e4f7384000a5d6a20002a080009d08007d30212c5007e08039ef04d0d0800c08007f700a6388008201278003a0e23a4000608015f70081a8801e0e1a5c000e08049e500539080060862663000034803c3615f405c2ac420800061d2044000e138e20000a01dc64000208020e3035138804e133f0c001008005bf005b8c800e082166d000070801008013c32599b0802c0802c39032408801e90c6ac0028250a340002167b28004008004cf3903a880360837f8d00009c820c08006070a6fe4806402b26c001208001854c2e5880542ffd90001e0e4b6400441aeef4001c080346301728c800e1731980024655810000a081196b0025bc80440840d0b00009480f08955d406400800dbd01a6c48032042a7000ae08001d306f7e4807e9fe6480022,
  0x62c64001e080161500acf880140806305006b80805a9b576c005e08005cf0c60308068080645d0004c0804009fb40028a0bf89d100000480065d596001c60809c6700020480dacd9e20002810d97000360262a4001408011c33f2dbc802807fc44001898a02400425b76e80014d97b300010180150004801dbe0026c927f88008401b2c000420277040022092b38001e08002831c6aac805004579c001eac1aa001bc5997b8029808086b30050888006080006108000b5074fdd003e08002b3c9b8f0807208018f500241c800a08010f3027d6880080800aed4048a880840800be90018e08028080739f00651080360818841001a34801e0813fdb0001f880ce08018b3076a44809a080493d0020e882eebb088400500800df30c5014805225a328003c95e5c0006e14d03400280c867c002a08038210042c0801a02374c018c,
  0x800af100fdac801608009850023b8800611aeac0014080048100bf5c80400800f3100b58c8012022fb0000c0839c53000498801a0f8ef40024080048b023f9c81960841d050000f0829c08046030015e88028080157f1c7a48804218c354004e08017e9032808800c082a0b500039080080800e5d00c560801c061c38002086c6c800342c67c0001208178a300194480f809fe45700001482fa6caf1800e46de07000d008029650136b0810a2244ec000a36e2f800121c4a9c00440807489000c1c815c08003050c12d4802a0802ecd01f090805eca42bc0180080370300045c80d40952cc001608018e503cf60803e08003cb0044a4806004aefc00281de58400266914d8000a0800e750d90a4800c08076b50030fc807849686c027e08018430009d081ea04452c00365306d0002a093beed00002480f8080067912d40c80b209e68800b6080326f0181f4801c,
  0x1e0684002c080da5f002ac48064080075122353c800e9a6048002e080096b08aabc802008018eb01f25c803008039fb00301c800a08014590013c882de08063f5013bf4804c0c3b1c0002080009708000b304150100120cd3f4004808cde25000064807608002f52bdbe08014080045581b1e8800c27646001726d92b4002a0349c8018c08026dd005f1080200800e4b0ef650800c080b4490033588012080076d004934802a367000002a08152f30020a4805808032c900057c80921ab748010e2b3bac01d20cdf6800500ce668001c2a12c0002a082895d0001bc80360d008000de08013452015ac80141363340022080008b54997883740801c271cfb70806a0824e7100017480c80802dc7051904802e433d70005008017bf002cb080120de1b4000408007eb0029c48026513b780004081030008c0abc6801682e3018022e06aa8c017267093800da,
  0x558b400140cb17c0042084a1e900005080d00802a8900b9d080500803e77007070803c741ed800600800259080033b012f390178019a2801d0734a0804d40800923003200801208000c708000e5071a45001e456620000c24cbd8004071f35800f63441e4004408001617eaebc802a08001d3039940801e01b4040016745ea8003c0808ed300072080a2080004f0787a480603f2154001e0230a00002081cf5d00010c8066400eb0001c080c2930013f88024080b69f002010803808079ab00bce0800a0bd0540060260f34004422952c013008029470b95d480240800bf54953b48354b1d80c00fe0800ae7173038801c080083330858081a408009d900bef8827c2247c0001a6b89dc000608046c90028008016035f1c001a080c731001be08010082dbe1000180801a0807a2d00d304800c07636c006cb4c36401c20814b79003458800408005c900dd108096,
  0x806cfd007128802a09c6b400129b1a5000441fc13800180800773002a38801e0804369000a04802408003cb0b23cc80580800cc700a1c48048a837d4006e080060d16c498801207e59c000cb4358400040831f2b0001148086080036d015ea880480ce248003408005b3007b308056147e9c006008042cb000c4c803c08027ef00989c81440800e3b0397e4806a0800595004cb080068d3984002c9cfa84003608000c7080011515da81004c0816f6f000198818e08000e516e13c8142cebfc804e603c95400141208ec002e080374f02d8588006080771d0079a4803c08606d300003c805c080214f000e44804631215000aa1caf24002e47fe80001a0816705000bb4801202e0a800240803091012e2080b8080009d080017b084a51016808001fd080027700dfe100202e7ce0001208097870006bc800a08014d500c438801226c67c000808004ff04046c80040813c25000c3c80420800295010a288006,
  0x5d753c0098080e72f0039ac802402e94c0034080138715bae4800e080017f1ce568804e022e64002a080a03f001eb880780ab728001008046330014288014bee5b0002a080062f003e2c802a0801f9d006aa88030080016f0d6d7880e80807187000228803c144ea0006c08001b10113588044080ce47000140802219c0d400180800c9d00327c80b62aba2000044e2b98003808bd28f000028800c3f54700076938e7403320800cf7003580839a4ec294003c0c63540048bae91c001e0817551000fa880243fd440000e080141b0017cc805a080158f003b308060080028d00e63080600c2c500004023b3800480800871b48598800e080856300198480420800e214010788040088396b0000d880cc080084100732081920363e4000e12ba2000640800ae5bb969880440800259ba16f080300ac0d0002a0de85c000c081bfe500046480ee067ab805a0,
  0x8090070041fc81cc0f161402581d90dc03325e92b0001c080052f02fe688096048954001820a3fc0032381478004e0800283018154802e08005030376208042054d74019a77f708002808000598028a880247b8a90002a0824ba70000e4801e097500005a0563640026100000730d400c00c1b03e80010080e131001ae8804a943e34002a080240502bbe08036036194002a1fbda0003608000ef64f84481987dad0401ba71c61002f6cbfa4c0136080014b0248b88020030038001e080154919a5fc800408013491e402c801e080031d117cd8806608003a11300ec8020937f9400460c20a0000808015d704fb50803408117ad003eb880080800bb90200a880180802a1d000f88801812a838005a08000f108002dd00ea4500400829ac1000204803c999ccc010e0800b5796bd30827c32e75801a425d43000205a3110038e,
  0x81e99b000d7480c8082b51300014c802a08009850048f8801e0be38400840806d25004b7c801c080394d000ce480323dfbf800a20800a971ba7bc80280bcab4008c03817400280507cc013402038c005e06ffa8005a08007732a35f480320806fe300d8b080460801459002c3480420802b69002d008048046590002acd2d5c003062400c00780962f403440800b930032a480c442108c015c11ada4012e0800a5708181880600d077800160805afd001a3480301fb06c001e0848a000d209efac00202e9d8c00640da07c0012080021d05ae108078080007f91a46080320349040144080018500a9f480220810c33000210801a11c17c00d60803c9704845080b6089338f00008c807c01b39c001402da9c003031c474001e072758000c0cfeb0006a080491900201c801e36c90000b6025c34000c,
  0x943a5900001c81845418e400140800be10018ac801e405838003473c59000265c56dc0094090d58500003c80b60800a39400d5083c00805dd30110f08058080146f005280802013b4400024088bead000038802808c458f000018800c080102b0287d0804e0803335004cd48036622b78001e080189b0034ec811a08014e7018cd88030080c3ef000138800c01b060007e08008db1187948048ab429c00620800b6f01f31080c60ad144004208046e5000340819e01aaec00c00800611011cec802805f85c001408130690005b4807c080283104083c800e08000bf01445880e802a19800540812d8700018080240800c31001c98805402b95000781fa52001aa1ca19c003e113ef0000a83220c0042080060704933880360838dcb000054801a2261f8006a08000a717bb8480e40353dc02d208189b30001588036084bd130000748028208824024e08037f1008f0080fa,
  0x4ee4c003c1014b4004e0579780002080006718bb9c80b402188c001e0525500012080387100187c8028080380b007ac4801208036bb0012488086080049301738c803a08023c902eae8800808018a7022df88190084a60b00007880ea0803f6505e8548080b1c1e4008a028780005e06b9dc013404fdec02640801afb00083c80ae7e96f802400801b59000ce8804c02526000140800dff006b088048080019100b638813802acf80028083dc3700028880600800265048648805a4062e4002a0800d13007c20804208037a300171c802a0800c5f00d63880369d19f4009c0649ec002a08018710059d080a80800347192e4081e0081ad23001e0080140530980048043948004c084dda30001b0805c08004c702b228805e02346c0012080010d0290e880307e4de800b4033270001808013430b00a0807408004bd07e06880b416b7f000047682b80032,
  0x2b964c00706e985c00240800089080009730a495001408008a55b14a4800a6be2480048023ef8001e08000e3010b0c803004473c00020c4588006a080238f00144c800e0b4c98000c080006508000e91d3751007c0801ec7007e48800e082b27100005c80f036f3a4011806777c000632e5c001e00800529cffd8082b808017770223b0824c0800b5d3b8b7880420807fc3001a34802a08000ef7c9b60800e0800eb100179c804208000c705a50080960804d650050b4803c01bf44001e080074b3d14e0801e08009c70061948082080f8470001e0800808921b9000110802208000474ae26c80aa08233d5000088801c0800049080023b03de0100080a0ce9700001080cc08083ff005d68800c087989500004080f008178df0000e0802e08021c7013254800e2c47580054080035b00d4c08052085c9cf00003c802a080016f08002a500e2c90416080d265000964800c08040b10173a4803c0806b59000c9480ee0800aab2cf55081a0080a3490055308006082a5bd000884807c,
  0x89caa500005481a00846fb100004481e612c5c80190080110b0209b880020b7f1e9000004800a080051703d2f080120814c2d000ce48050720e840022029ad800500801a69000d5880285e3398001e08002ef0550bc803008148130003cc805008137cf0003ec813e49f1600076d75af401fa08d3f3d000080814e080116f3115ec821e0800cf703cc58807c0803a130029d0801a0800e7d00869c802a110398006a08066b5002ff480240ff15c004e085c70500003081f208026b3000ec4802a08035b7007ea880381ff348003402a4e000080800be906497080180814e0d0000e08070520d40003c09178e1000018803207d9440078080e80f004bc4805e097050f00001880020801e7101b044804806d054009406d68c01080877fc5000084810408001af00ad9c81683a430c0078024cec02ca080045d36497082280801faf008d4080b401b2380028080375d0007088012080033d014034802c,
  0x802c4102a0a88012199f44002408093d700171c80301b8cdc000608006df0154b0807e08005bf01155c8072294e70004808000c73337e0800ec71d04002244790000b00804919000b60807208270c00101d04e4059608002770800557011b9100600801c3d0007d0824c08456fd000158801608001990209f4804802856c0150080002b07e8dc8020080015b5a68ec800a08000430ac78880145a26c00016080099b0017f480306b9b4400ae201168003602ac6c000e0802d4302255080100804cfd000570805c080064d88f2988028080a6ab0066a88018080113949fc08c018066f180020080006166b278802a08008dda96ef4805208003471ec090800817b30000120e3fe4005e0802fb3004b60804a07490c0006080124100b480807c080098f0059e88002118c6c004e0238d8004008e74b700001880080804bf1000488810c04e6c0005608045050090a4810cbfdd740114,
  0x16cbd8006008392630000d880180805789001c08801a99498400b26bb0e00020032c60003008051a100088081f2080149f15b2248180080038f00be24805e63e9a00078080079d12a5f08078080032b00a800814015a880005208096d3002ae48030c2c3ac0282af4718000e7a13d4001204f46800460801c2d00327c8048080189d038a0c801a0e3968001c052830000c0801dc500b6588026083745d0000bc80f0080258d0cb524805e080069d003a5080f808013870053c0801c0801ef7001b1880069d4c64004e0801c99097e608012080045d013ac480a41e87ec0150080031300d44484da0804c7302bd608246080374502c1ac8012021470000c0b6d07f00000880120800aed0405a4800c13cef400a8671e6c00660801c4f01a500800a1f1b4400120b61d8008a06f23400a208000a7bd6db08030080014b061530803ca5d548001418b9b00064,
  0x801b47004838807e0802405000cc480280800fa1009e4c803e1913b0016c08004bd00655881d60827fa90000bc801008b0a6100003c800c05a33c017c09090bb00003480ac0838afb00036c818e02d7d80024080729b0022a08004080082943edf880c6080b08d00459c800808021c111959c80160801b250017708048080518f001380809e08dac8f00001480ae720f0802740800241007e00807e0800de50637bc800e03c8d8002e05c25c001e0800083080009d01fad1007a08018d10088f480180a2aac002e0800e5904ad308020080a105008710812c032ea800280a6a280048040e780044080041902a4108046080f87b00057c813e0e3aa80018ad2f68045608004a3004d04800e080085100295080060800503010d6c80d0078b4c00d40cb10400240330040018a0e55401083fc79c000a1c536000ae87af2c004408823400b41aa07c003a080096b024960803c,
  0x8002cf00c9e0807001f500001e080f36700312c805a4336b001c408023a700126881e6080012508001b100f33501fe080017507ef40801808004eb00bad08018081c00100182080240e1fe8002808001f3070bd8800e080f0ad00019c80420802ec1004978801008001c10f57a8803037ea08003c0800cbb39e1f08006020acc00360806ceb0055f88048111048000c65de10007e0801ecb028ca480920800b930318b080a0080045500b5b0808008023530d771080ac0801f7b00934883ba151efc03c008001f30094a480ba0800e950047108024080149902c268804808002f50ba40880120801b7f0bb0bc800e080123700c7188006080349d060f2c80660800949003100801e0ad3240012094a2000a0080111518876080aa080228703e2c4800c056804002a032620001e297e2c001208041b70004408024193dd80090d78538007802222800462f5d7c0014cada940066089aceb00006880a8,
  0x81ce730000fc80381130b400700800fa70fb28c802a08000e30874508018081a85d0006c0803c11ea8800200426f8000a0800a856c84b4808a07b4e0001402cc4800961395dc000cadda0400f405045401140f7d64009e59040800c408000b504c26081c80199b0000c1a0688001e2ea55c005608029ed000770800c026f480030b3df6801c80802969000958809c248bf0007238a4540258089673300001c808a11e5e800ba0bce2eb00000480b808000e9013b0c806c039ef4002050200c001008000490c3e0480743371d4001008005d5aec7d4804e0801f3904e588803637ccd400060801b4103b31080240800053d443a880c60f4a1c0042080029537d20880180852a8015ebce16c00b467a824002e08014bd0b6e388054080004f08acc0806637dcc400300218dc00840921840056,
  0x3167c00240801d7101140480181c321400120805d0b00030880340800fad001e6080720846bb900042c81d6080c37100013081f601cd7c0018096259f00000c80380c2524000c2d6274000c01bebc0438081216d0028c481840ba06c017c12338c000c080326b0015c480280809f9500054c800608318eb0002d0800811c5a000040813d2f0004f8800208001c9080046301ffad001008145e700012c8030080da9f000624807802f1e400b6082fde90000c880de1a027c00e2080236303dae8804207bc84001a0810409003d40802208024f70059dc8036080012500fed08014aed76800640806e290069608002d0ff84005217aa08037a16a074035a0309d001d4081b3950002788004080047f00e3a0805a0800da30013bc80380800599038cb4801e080120d002840805208139f10000b4801408029bf0202c480340812a510014ac8006080155f0b6100801808011a1350c1080b4d9b018002a,
  0x80094f6dcad0801a0864740048080a03900076c80580800107080012501080d003208002e3021e488018080011b1c8178805a08001f7019354809c02ac4400061d509000120802033004ff480c008010a5001c0480301c26ec000a0801b4f13ad18803202638c001c0f9a7400260800257080026b0189110048080006508000c105faa1009694c4ec001208005950044508042174acc00420800a9901628880182a8518000a0813bd100027c800e5543c80024080021d019160812638e694002a08011ab05ed80803408000df08001671a149900300800a8116a148833208001f30bf9d4807c08383590001d4846a08001d30087f8800603a244004c080535d0009548012080a897000540800c0202f8001a029eb40040032dcc00143b786c000a01a058008a987b7c009608005b300a9f8803008012cd00160880360801337036cfc80080826bb700095c801e080024b2886e080ac2219280006394a04002c,
  0x3051000428080020b069770805a0c9664000a02491801d6024fac00f030deac000c5baf84003c08008f50696ac800a0393a800300d0a28007808211370009a8802a2062d4000e080b76d0005d88046c27f0c004802abac005404c3d4001418128c008808001fd0bd2f4809808164ad0006648064551b2c0002080015105590080900800b11001be0802208016ed0bd654800208008271be7b8809c08002930ab0e0805209a71c003e08016250028c0800a09704402a212105800ca080166d0215ac80780802ce900272480360825aa70001988044080045d0051d080b213761c00900740dc02120b058801540800aed8e69208108080c3110001508036080098f072e04810a75d4f000600438d000061e2e04002a08002d702771080120802f830006a480940808dcb000a2c80660800709b0e84882a69f0d14004a02a3b80064,
  0x80050300c3908084cdbc78003815b2d8028822ed2800a2a98b0c01ce080143b11c738804e0803857001d748004571374006e08007c3006f58803c081b4f70001d0804c0800943a73e3880d408176930001f0807601d4fc004e0800f07003a08803602214c000608026b300b970807e080287505753480260fb4e800243d4a200040080187d006120811a262d4c004e08038410008d080080800d8700550081d808009c70279f0831e0843d1d0001a480680576bc000615cbd8000c0c632000780831cb10007f0807808139d5000440804c0802f0905b0c88002080222100d6248082100001d0a37a0801408001611a9fc8805408090af000fd0813008004690271b08092072a040036080048b1ad62080189604700048292ee000c60cc322b00000480824a7e10000c0dcba800066794040048080035b009a5c802a09cee800241d5ec0000e2476840112,
  0x8099170001f080280854a7f0002a0806008000d308000fb018f61003602d72c009c0800101bd987c80200809a1b000224804208003f501b44880040804ec1002cd080202d35b00178080006d07e90080620b90a63000004864608001c1106410801e838aac00502e464400300802653000a24807608000e3077448804e7aa5ac001a0aeb180088148818003e87fb6c0010c8bb3c00ea0801639270e88802a0801fd300242480620800593017fe0802808118510018f0801a0801349014b3c802a0286b8007208feac002e0745680044124180002a0801ff300853480ded9697000b4080017f01f4f8820808004eb720408802008001bb01f948805a080041900e06c805e059e3800a4cd7f0000de080080f0023548088080644f00738c81c2031fb00072045174000e08833000061b9f1c003604bd78007c080049300774080c00405c00194b4d3e80004,
  0x5c565c000208077e9000e3080520bfdcc00440802a13026eac80100818040032080a7150014e0805e099e10100000c80c008facc03387a73dc021651c5680274080027700aaa0800c0800071080015d4d54e9005c086ed00012135d0c0012080588d001928805807612801a0117bd8003c1645a00006080015d1878c4800a08000e97eb580805a455cf4001e08001cdbaccf08012081458b0001d4805408005770568a48038080806500101c8040064134008c0801a870237ec81000442ec014a182cb80084048120003203f1c4012c02955404f0080191b0009e4808a3b19f000620800b11005654800a080068573d4a8800202dea4001e660808008a28873c0082080116304f7408068152650002408016f70217288034db3840000863c130000a08000f101278c803e0800a570a4ae0803a054ccc004a0800b7b0c476880b4,
  0x3a9ec00026ae5080040a4b4b8001808023590821288026082a677000064807807ee8c00700800e214914b4806201b8c800841c2bf0002a06b7140114068d9402b60214980008080a9850004e8836601b7dc00840803923002f0c80900c63037000004802e0804603018108800e08f4b3b00002c80040800dff04f20c802a0853b0002c288ab800c4080122904c710810208089c300114c8024311c04001e0801f91000c78801e1bc954000241de080018be4708007c080003b4768e0805608392090002148082150f30010208038e102e77c81ac034a6c04900614ac000e080458f010358801c06bee0005c0907d80024a76e6001422d0384002c0801e6d072c4c80280800599069c54800e0803871013e8880a60803b3904578c800eade450018a1905840020032e94001008008e100ce04800803a7bc00ac,
  0x171dbc019a08002950363f8821a3a5bac00060fc22800500827b330000988010080017fc64c38800e0803b71007214801e08014e700367080120832a610000ac807614cee000309b25c00078ab3030000c14a07800080801d7100111880180e8b58002a08014b70409b480c608065110003588100080215b0457f8803e08005f3022c7c82460800101080017f0228b101d408003f10050c880ac0879c3d00003080deb8eb94004208018e50f5cd0801408017f30ab7e8800a0809ba70047f48020080676f00726480460cfb88003c08031b100783080300800119526e3080440801d7d008c18802a022bdc000a08778000da080fb4d001714802804d70c011005215c01560800427077e30821a0800b295f157c81d00867ff900022c80d20ddff800c408018d116d37080260c9f440046115a28005a080233512f864806e08a8380010b188c800d2080062fc8c96480962d96a800c6,
  0x5f193c00260801efd000a18801808004250048b880a207f39400720481d0005e065844000c222f2400060800fa100b8b0804a0818c5b000d248004080016f56b73480320801b231732f0803403ef58003c0815ad50002d080020802209001594808808022870441cc80aa089d32700006880be080040f080093500438d0284c4fe2c029e0648a8005c1d42b0020e0cbc64000e0800fa30042288060c01f4800220252b4003c3977640206084054f000590806a054b7c000c0800277008dcc803c08001b743b624802c18389c0006080021d00e1288004081e8870007e080182165d000020e7d4c00123b60a8001891a818010c08000df1dbc80801408001193306f8801c61b12000361b245400300800013080003d277465004e08005cf0031f8855405b2b000760c26dc004e0801e2f07783880200239d8000c0be7900006023d8c0034,
  0x818d8b001518811a08009430a18bc801a08000b5043d30800408159110002b88024080023b0ff480802c0802821003b18803a08010691618a48036026328001a07bb240036080531d0379b88006080025101d63c80b20b7ca800140804d0f002330805a080030100b4c48060620cbc00d808007c9005bf4841408675050000ac82d010001371188448024080e0d5001f548058080027706b3c4806608007b50050a0800c1cd4a8001a0818d31000a9c801008149e100042c80fe021398002208049630028bc800608004a90efb68800c0808c990006908020080a63d0070908028a33500001e3fa08c002a08003710b9b5080263db40c01000805c09013c8c8002039da0007c0801db3095ec8806c21baf002d6080100f07c4f484dc20c194003c0803067002f5c8012027fb00028119400002008006b90059c0805208043cf00e34c803001e39c0002027158008ad2c11c004208003d102cc608016,
  0x8cf1a400d244f570004008000c7080010f0bfb5100500806e15001d90804c0db2b8000816377800168c2b0c000c080370701af4c8074083a2fb0000f4801608187f700069080366abf5400ec08038a705a42480040b60c4039808004bd00416c80ae0f70d8002e157254003208003d10b6b28803c05fa4000b41b6e78001ea1558c01a222930801c8080015d00e95880c008002b300a8488018080eab9002ce88062239dc4003404e29400080317b4002a082bd7b000058803629c38c0046538c50001e080611b011c1c80c8089f31f00007c80100800a570eccc4802c0802303001da4802808b35c003603423001a62724f4002408002f504b794803408068ef001ca48056082deff000b488018080015120e53881d2080051700789c82000800b5d001414800408009ad107d2480c245c9f8006610c264004049ba44031208005f3af408880f0,
  0x8000bf9a05b0803c083240d0008488016021054006010010400060800bcf023100801ac18a5400280802683004074805c080277f044a4c802e7914d8001e02b8240036082c9710009c0800608002cf072d8c8048080631d00891c80300390b400182171ac00300819f430008ac815808064ab00328480880390e400a406b6cc00280808c4700633c81045d584c007c105a440146081b811000710814808000df13b840823c08006c506a4d88010080051700b568801296762c00320f7460004608002dd00ab0c802c0f9e44008223ffe80096080262701a154802a081427500031880440801d990016108082080116900207c80260805633000aa0801c0801139065628810407582000643071880258080cb7100028881560801675045a7480144fd7ec000c0294f4001e1a6780003c081019f000ef8804c080029300a3b080540800047061c688056393f7c0084,
  0x8059d100399c807801d55c0080080075528ae24878c04e0bc003401cac400780804b2501329c80140800065026fcc80060812ca3000190803603cc74001003cfb4001e16dc5800a208017e90017dc800c086381b000144804a08053b90015388010080022d087ee8802408060cd000e1080aa03794c003a16cff8002008028070005c8800c4ab850001c08098150027d880800815e4700017880160826a13000384800208037df00416880120800c832078bc800ace8a100036080006d062784804e08008dd0024d88174041220001e0801e4d000d8c801e080748d00ae1881aa080033b98538c813a01be60047a08001330433b4807227dad8002808063670033d8806cc136200026081de790007e481180802f6f001e3c8096035d18002c080c1bd0001608006080074f01a0548064083b3f9000564800e0632b000540801f4b0076a880840801d8918d1c080f40c6ca80056080435700035c801e,
  0x70026c000e085f699000068802e080ae61009234803c08078790001ec8020080191500498480180800119027e2c805a0c074000100806191000d20800e021a3c00040800cf70023f4802c3b652400d20804681001000804e03028c00460c92e8005408009770635708014390ae8003c2a5d70001e04819c000607edd800460739ec0026c55d90000c3038d8004e0800665051fec803c080592100eda4813808127df0003d4805273be1006426021fc014059c174002e08001df2618d0800e080e4cd00272c80067a88e800460801039034a94803c0814c8d0006548044720034009a08004ff08fec88002080082304963c801037ab2c00620800f6b0f8500800c08000c501af18801808010f1001a388036515e7c015608007cd54aba0800a0801733002ea480146c8e64000a080035b063ab08014080007f1791e8800a08019fd004c2c800c0871a3d000054803c,
  0x27718001c080001f08000611e65d1000eb625bc002e21c948000602a1ec00320808747006898806a16f6d4000208017cb010610801c0800b5d1dd378806c08056b1006a80800604a8ec0018084ce2500027c8078058b5400c8080188f031d0c861808012b500160c807208261a70000d0803a01d2a40104022e5c000407325400260804b43002ae0802e080041901187480061561f80054063f90007e123bac0006082905d000168801208000df02d1d48018087cfc0002a34c30000a08001cd59f37c8050180000bc9698c800408020fb00d8e480060712f8006c0800a93005df0800c08094e1002bf88030094b780060a1b3f8001e0801ff3009684801a03e488009609fae401005708dc001408053db003124801608a646500001880600800a31299a1880486e8458000e379fe4029e08000c50ea000856aa334640012bbaec8005a,
  0x362d4c003a08ca6b7000018806608000bf0a3df480320800679004fd88004080013705b20080068f5c8c004e0b0d78005602596c00240800827007f6c8066328a1800280804955027ca881ac5c413000a209a56401862819200024080d0bd000f6880720800c8900284c8084802b9402c408012c10014548016080144d00109880240800551012750800e23dcd40058080c24b00036c805a080078b090db080021c936c00f40210cc006e08036cd0069e881cc08000f102f010800e37e064000a0800335085c20803c08000e901cd5880420800f290026048066080011908003470209b9003c08000470800083068a61001e080011b14256c803608345b90000d8800e0804d0500103c806401a24401640350ec01aa0804cf100089883964ca654009c081bda30001dc803603cea8013808002b3021fe880f0080009d641d3880767f4a24007e0800a9700891080060816d77000924801e0800a131ef0788050,
  0x80018509c33c802008036e300aacc80720eccf0007ca61ad8001e4059e40024b182ec002a0801ebb001e00806c1112b800860823e9900079c80160811e6f000390803808002dd1d5880805a0800a6f001c0c801c0ba44401260800c95008058807808004e100cb58802a0800529126bf480808412ec00e80800a3103470481760afe9800f40800af3025fe081b0bc5800001a0800617002ecc801e0801dd710c1b080d01344f000060800fef005b5c8056081d3cf001c488018080365901e69880040801c2d015f00803210b6a400220caf3800240801609016b9080148f09d800fa0802f4b00ac7480140801f4906afb480ae08082b50043f0823227366c038a08001390b308880020800f0d00ae7c801c080e1bb000ce48012171738001a09573df00002c804c08001cd941f4c8014098eeff0000148094058adc003c6af26c001484e12c004208255f500009880dc09db6001fa,
  0x597cc00900800049080008b85b8f50036d01778003606600c0008094a84001605d6c0003c4af9b8009c080297501e750801a081a21900093480360825763000310804631a0ac00360800fb533f228800c0d8de0000808010b100ead0803001f130003a08333910000e4881c080097101e4bc81200800f5b0097bc809c9d9a1c003e0821451000190804005193000240803ee10027d88066d91ed400201c819c003a0804357050a488008080044f018a88800a48fc9c0014080286700ad84802a06ecc8002408fcd8b00002080360800989002644802a0906b9b0000208006080202d000b2c800a081219f0021c080263930bc00b4101294002863a6d4000c214bfc00e6080101f04f9e8800c0800ce30f7f4083e408bc3cb000058804608ef2c04da08018df0181c88002083b2850000c48030083f9c70001cc800a080050b003840802c080410b0004a880220800d1f0973a48018,
  0x8021b5005804808808001c16e594480620809e5f007d908028730a40002a1544ac05ea7cf7f8002a20c25400720800ac101dd20804601ca9400120800e87027d50802a08000c508000d30128350012c6d548007a0ce474007601f1b8003c08023290118208140081b1cd000b6080fa25caf40008024ff4000c61ff9c000c8c5d5400640235bc0014122b34007e0431c000460800065080013707d1cd003c080063d003cb480140800287026a34800408030d10a197c807e06987001b208006ad025934855e2db0f001ce08041bd039a6c8058a061c4000c0841a610001a480140235b4005255c140002a7fafc40038080083f2ebddc802862b77c001e08004bd003750802c080e3ff000ae8802e13d88c003c39f42c003e46cec8002408000c5012d008064080038b0a9a2880360800fb300429c8038074f8400100805803001ee48024,
  0x801aab0940c08052424134001e08004a3004e60846a082135b0000f483fc08089ef000524800c020f0c001008036cd03080480125ed2c8006e080e2f3006fbc805e080431f03756080080511d0001c0806fe90176e8800608000e3169cec80120919f80060024618006655017c00080f11240006080397d05a88080f60678f4003a2b0920003608008a5036f5480200800b290b515c8046a990c800420839db7000564819e0408d80162080149f007a7c805057700c04ba080094f001f508038080151100c5e080300800e27380480807613f86c00121f0dd000c20812bed002a2c80ca084236b000048800e2ed6bc000c056f54003c0803f3d01e6a480160803463001f80801408c6f800a2126b0c005808000ef01f3a480248b1a0c0020080074b91a71c812402340c017c081768900011c805201ecd8000e0800dc900a0048010ab0d2c002c,
  0x8002330066bc80760803b53024d98801e0801091029484800e08023c90038008028080008b0241b080600b055000baa5d3d4003808000e30486d4800a080311900ab18802a0801f7b006e4c80240803ae1006f6c8014080049300405480040802a2501949480962685000062082462300006480a81a506400d813905400040e124c00060800277058218802408016eb069960805008017a50017c0800a33d16400720801885017028801a02015c01240800f31004b0c80620347d8016c0801c27017c10863e38b5d4001c05e524000e0806785002aa08076080194900ab24800847b33c0048080004f0346948042bc3350001606f57c003609d87d1000018802c25a660001e0805d41000614806a02403000180801e8f0ca560808c080035558f5b880100801021004428802408067bd003660803608013f92dbf34815c15779400440800f29002044801c08000c5080047f0141e5002c080dd870001fc8012,
  0x800e3b0a5d388020080686b00a9b8801c08026dd04f44080da19558c00a20803c0d0023088264028b80020408003a100bd38803c080004f08000a70e4201001c68122800060805e2d002de4808cceb90c001008094e70016bc801208003b34d14e0829a01e5c401580837a400340816a090001a4802c099e9c00040800be10035dc800cd943c40026a19290008402fb4802bc0801ddb06513081b2083227300072481788d3f9c00fe080021d080025702d88100ae2639540006023db8000608c03c0034244224000c0313a4000608004c1006180802008006110032c080c401cab8005431ebd000c00801df900a650806808070c7001640800c085e03900011880ee9a9cbc0038081fcdb00013480040801faf00081c801408005ad005c748088bcb8b402041685dc05ae0a69580036080768b01508c801808056d5000c4c80060800409b912f08036080598902f7648030,
  0x80b07b00018c800e04d870000c08000259f2d8880361817fc001c080006708000d302b7f5000c5a9234005438f36400ae08029bf00469880240807f33011d3080860800061085964802a0800e9b085ab080cc0800cc701c0a8805e08002930289bc803e080136700f92080120814a2900199c802a40746800400ab5280020080f035003a48801602960400200879fff00004c807c2781240038090a3d700001c8064081c40f000144800e0801021000dd0809601bf2c001601beb80068080a8290059a881180b04d800080806e89012f3886b801d6580002086978700002c805a1a8ea0006a0800a99005ba480e6b9dd40007808030d10747708018080076d026ea0800a080034718c8048006135d80002c08061ff002458805401b980007839f6b0000c9718280046031d1c00080bcbac003c151a9c0046161898001408005510143f080660891bc50000648016,
  0x1acf4019808436cd00008481d60808f1d000560803a0800d010591b480360816c99000180806e080444b00f05c8012023a80001e0807d75000454800a080087100615080020814ac100047c80ba095d6a300002880ea0801f91000f34800a08017950a4490801e081ba3900015c80120809deb00033080600d3e300054146da8001a128b3c00660802a8305be2880940800469003ba0849408001df25fdc881ba080005308002a11dd90d0128080a27900368c8010045f8400ea0800059080009d1371010002081a5cd00015480163837f0000204bcec0004080035b011b8c80240805123029c4c802c08092410006948022082b3d50001208006080152b33d4dc800e03ce9800d237cdec0138080006d082c3c801c0800eb10313d48002282d88001e08047b102ebec80a807520c001c4ae32c0036191328049a086aa5f0001ac8010113cdc04265c7948001813108800b43f3600004401c9880016,
  0x20e74001e0800f0b05d5a0806608033cb00141c80060800115094098804e08011ab007dc4800c51488400da08006fd0044e080240807c810008388042080026913225c813606bf5800e4031da0005a08218990003cc81320800acf0ee6088054080917b00102080201f0d60000a0800035080014b0be80d009e0a123000360800b1500cfdc803a83bcb0002608017230aff94805e08010910030d88042096e691000024801e0803edb01be28802c0843eaf000170803c09e1369000008803406e1f00006d10a9c058e0bbf3801020bb29c000c04edbc00140849fcd0003dc8048080cf55000704800a02a2a000380801a7d0322d0801208377b900023c801e5b1c500006dae39c0028beb12c002c01ad4400282d4f5c020a033e28017c321e000036080008308001cd0229c500a805f734000a01a49000200800059080007109b57100300524b002882780800022,
  0x3f410001e08042890107cc804c0814ddd0000b4802a081302b0002b880063953f4000208007e10020a880845417b000760803fd300074485180800e350146d481c6027f18006e5a23e400400800ce5002b7480ba08a57550000a88002080236b0253dc802a080009708000c1566781000aa539fc005a08172e7000408800c0800223009a20804408001c100ad08801c080002f0b54a0815e082094b000604808a05e85000220e4684003e08084e3008db0801008018c7016710800e08007d30026548012080867500e1b0802813d220003023c1c0003208e4a400280800f6701a4b481740802a1d07b954807a11383000ba0800281011fbc807c9fd1dc009608039dd014e0880140800053080013717c1d100be080037747bf748060080032902d744804808018ad005ed4801a081370007804ac000004021fd8003c0802593015a8080aa08002d700eb0480240800a6700ce44856414dc3400109edc9c0030,
  0x695f4000c9beac4000e08359c30000708064034ae8000e081095b001a74808830012c00060552300084080546b001ea88008080010d01c8b880e82d63780056080563901834c82f8081b3dd00090c8156080267b007da08134080bc8f0003f880e8080092b010068828e080c5ef001ddc813209a5d8001e080048169fb0480120800557a0c998803e24e03c003001b02c000a0800065080015b184879000e08213830005d4800c08111670018bc80f4080527300e12480200f8264003c2fa9a40012021860002a08a098100008c803413dfc400320832e7500010080a20fd9dc00c6088c11700007080f005783000a80800527900b00834208001070291ec804008503ab0000e4802c037cc4001644bff80006040524004a08002870818688058080045d3ac5d8801235e224001802e14c000610000119baca880cc0800347210870800e157c24002e08017bf06e0588014,
  0x8ff779000024802a30c1800074080e383002828808a19d1dc00529650a0018804dff00064041aa8001236cf54005c08608b90000bc81720800137080025f05c4d901820809527000d648226760c9801e01f7b080014019f1000240891ad5000058800608003717262e480ac585abc00481aca3c0008330f34000c1cf88c006c0815061000934801208073570025d08016080156500960c8042080016f14c100803c0807d8d001878800208060f5004ccc803405e35c00120809a57000f788020083555d00035880461c6cbc00380fe0bc02fa0d2b6804bc08013ed009670821c538bb8004e08019a90032b4801c0561840002080033d41a8c0803a16d1840032080010108001370d430900461b731400060806f530009f0801a08016a903c424800a08016cf03e6e880261946cc001618000058c811080840800a8574cfb8802432b740001808096e500d8f08006,
  0x81cce7001b00802427f94800306ff58800200806341002be880784e9f0800720800685003f7c810c08b51ab00005482fa0624180362af3f0c001e08057a90075f88124088d7d30000308030089140f0000f0800862df8000840806a3d0009888004080577700111080263c1b64001001ac4c00840220740002080e2d90019e88028084df59000318800808a598008408002d70a34f080649cc1c80008413ea800520801ddb0649448024080138b00c2ac802001d70400180232dc002e3c1e000224080078b001d78806608dcdc3000014801e080421f008390800c08011d117a3988046983c340078222b0405c447e404012e86f94800180406a800360801183001f6c800aa192c80006ac0f8c0062a901a80088d5c8b800187a12e8004e0801f85138e7c800e08cf60b000040803c23036800120536b40028,
  0x17139c005453a6cc0090080aa950001d482281b8a0c01620ae1f800ba042fe400300c2bec00500806c350004e48024080267b0026e4807e0800f0b34bdd0802808004079594c080320800ffd00b314801e1c4c2000060800bb70141f480040a65e4002c08cf440022865d10005c0f4328000608070390008d4806c04f3c4006007654c0072080130d01a8d080221794fc018259ab680004086075500012080440c10e80018d0d548004008086c30001c8838626a99402da08000ad08005090323e9000c03cdb000ba080061f09606c800c04a22c00960a3818000e085a067000074803008015490076f4804e0801169001900807609ec7c01740800053080044f059e5d00c608442e500006080a218ea84000e0800f25017a4080060807e430153ec803628b7280012074d8c00120800251354f80800caf3258001e0d32940016,
  0xd36bc0030080078d04bdec807e0806bbd005c2880060800fbb0220ec806c08025bd00a58480480803b4505f0dc805a085c500036084ddc50002ac806c080097171ad1480142b228c003c0d0eec0034080279d006b648024080315d0160bc803c699114003008000df023fc4803803914c001c08002c51ec6cc802a3f66d800d80808c17000258809808002f50110c8806c081002d000cd080547207d80166028c8c0014080316d0971a480ee0801b7f04bca881c208026ad092f7c80480801231009354806608001af009fa880140802eb7002ef0801e0ab614001206e450002a0d943c005802922c01820802d4d00e1f881e6081dfa500064480c608015d703fdf080460438540006451b7800020800fd90542a4800408000d32d9a14803008003770139bc8032082e2050001e8804e0800e171ab7ec804e2b0150010e08072d900cc5c807eb6a63803a676cc2c000c9778a40018,
  0x80dd69000140802802e59000360800761017f4c808a0821c4f000c908002083339d0004fc80100803b9f05ea4c808c2e8e0c000c31f4cc003008f9d87000014801c1885ec00240805c0b00045c804e08008ef071760805a0803b5f006f24801203022803aa080132d002d748178145cec001a080cb990057d080540800737007c488012080808d00da448042045680003608099fb0027bc8078080e1ad00232483fc08f34400582b6524008401c644006006b8d4000e06b038001c080612d0079e080120801a0502aad4803c08000ef04dbbc807a26aa7000222516ac0096080c3bf007e60807843ee10002c13c6b800060807303000584801e08075a7012650804c08001373ed618800e03dd5c00b80801b41080c4c806e0803437009bb0812c0804db300134882584e97a801ce0803e7705bc0c82ac08054f7000e8c80900800277006e5480060808a35000238800408000b302f6a08066,
  0x65f00800a208025130019f48060a26994002a1d6dd0007e080010f08001cf0da195402e0800fa703c3a88044043a5000240804d1b00896880640801c33096c6080ec080089b222bc8845020036800dc867570000c08315f7000708807808274c900061880120802add0076bc804208005fb01674080320c60819000004804c080ba4100236481e2493000005a0a979c005801c9bc0012083ab35000048801a4965d400120a3f6000288624d001fa4a8f9c000403978c000808a32c0040bc9d2400084d0f0c0078080e675005aac8010080187101851c801a0800a7f004e5080640863be900004880e0080f583001e08800a0806a9100072c81d608001330307b880ca08009a3c914f480860801c7300a5b8805e08001df0c69b48020080017b1c096c80229cadb8003c08025ab028d108060080008984ea908044081af8f000088820403380000cc4ff70802aa08047c303dd4c80aa,
  0x5a5c940528088248900003c806e08007b52ca380800423f2c8000808021950889b8808a04f9fc003008003a90306dc802808000bf018cb48006080099b031d28802605e6fc00340c4d340008ae85f4000c02c08400b21089780002d5a4fc000a450e4000066a20fc001405a17c005a081ccd90000c8801603891c00200882ea900001c803608270e9000080816c9c4e7800b00320a8002a08002e3637d748058080eb3f0027e4801e08067510009a880381eac880054080813b0072d081a82b3560013e0802d65000dd484680803ba70051fc805c08c581500008c80041e8acc00440ad8dc0016a5bca0001274453400c00800ae78783c4801e113700001e11abdc004a022fd0005e08003b3043884811a0802afb031bc08024085770d00007880fe77807c00240800115405e84800a2f4ea0002c1ecab80030,
  0x801a3f01bb60802408102370002488022027864007ea2a3f8012808006fd0c91e880460a5ef400261150f000e40802911007fa88028080e8a50018d880da0898fbf0000ac816008334070004ec800201c42000480801ec5012a10801c08ce98002a07fcd4007e7e3498001e0802b3d0014dc80121d4eb80020080205f004fd88004100000d080004385c56100600800cbb030de0846208002cfa12d1c81ce080a0b7001b00806c200000320000078a79790044139ca0003a080b07d001c8c8002080279b00d6d8801809c67f5000008803c0801bd9076280806a0800c31090eac802c0802c2300c79481182e1874002c2c9cd4000c08001a50a7ef4803c03a8f400540d153c00be6e46d80090080011503f73880020800abd43c8bc80a20801bd10689b0802a04a00c000a4268e8000e0800cf700730c8024080010d07771c801c0b270400660802b6d0215a08080086edfd000020821008000e9029cc0800a,
  0x802485001890800e1726c4001e0800cf1001fe8803a08002bd0156e4800ea328c80376080ea890010a4801e3b31c00008080055d423d10800603efec0094a3c584000c01cdc4006e0800c1104ec9880785b089800b208004cd035cac806208005571c83b0809608069f7000b2c806c10c58c00289f2b2c001e302d60003e08004a300fc9481120c90c000c2080149f000d1c835813e30c00b404ea2c00302efefc0014080092fbd424c825e0802da10a196081145acfc8001c94ab80004201a57400380822e310010fc8010080005308000c50dbf25003e080d09f006a10802e0801a93035cc48018080085d406d4c80c8080222103b40480580343140014080036d014e4c80120faf180024044e90007e127d84035e1e79380186080004f080033d05976d0006080009d029dc0802a08050fb00056480260802225117e6080160800fd1117e34804a7fc5a00120,
  0x2b88d800280801e6d0008e8809e3802f4004c0c3594008608017ff04298882c208000e91f4304803c17c3f400500805d050014848018080227f008224804205a688004c08000b54f10a08104558a48016208010510026cc80a607c7b8008005f0d800040804541000d8080424a8344001eb76cc0000c08027e30e49a8802006df48042008001b72115b8806411cfa0003862d97001d41858e8006019176800060f8b1c002e0801d41000d20801205d99c00d208007cd002c28807a0801b9100094c801c028d4c00140d2ee400525fbc200048083c949000090808482c428005a02ed340080049d8c00a60800f590ed8b8808610288c004608028810026d0802041a5300046083e4400182fe14c006e03251802e6111f0c026085c82c00180800265006b7480820803f4102d2b88024,
  0x300f340016047c58001a0801b4f0c175c8018080850900a8bc8042033ee0003c054a18001803a8c80010080220f000948802c0800c5b00344080280800e1710b1b08008080074f513e20805a083248f00053c801603108000209d43c0004e1ae48c004e0800d2b0027388450083271f0000588040099ac80072080fb2d00014480240808ce90001d481764a8870021c02b478011808003b30daf28809e080004f080060d034e050022080063d0578e8807408008ef71a700800a08aa5c00960765c0001e08013910023dc8002723980003408043bd00eb68800e15c04c0010080210d00d56c803208007b500af48809408f6d0001a1bb324000a08072e30026b880424a3b8c000608073810084a88258753d98004809b56801f4080c0d7005f30808408124130047c8800a08078ad0036cc8012209b50000c0800c3106fa98807418fbf0007c216a6800b0,
  0xda69e8021e082af9700014c813c094bf9900000c8066080a03f001068800e08ac65d00001c80220800c0b45b628811c0bdc800160080285d02d0c0839608001c1080025101722d002a08001372d36c0801a86ad94000a080522700034880020c1a5400a88a3a540016158598001409ce300060596fb0004608006cd0162b4802a08001992aae9080500b68f000a209703c0064080340f00c2348020080038f00446c800a03333001040807a150002688036026b1c00540ebf7c004c0806781000324801a381178006c080009508001751f85510046372c840078080371b008754860c080064118f2f480140c2ccc007019e69c007a211ee0003a072f3c00300452f40138080bee70002f4818c0800167014ae480062039280006080be0900288c80120803761003708803c0858fab0001b0808c080019100a238800ad236b400501355a4002a0800623003890801e,
  0x814f530003c4800a305358000e080082375d7d4800a1d5e7800246a63800252751d940132994cf80002d9781c00301afa6400180800c0b02c0b4804806d79c002408092830029a482d40866f1d00008480960800a9700a2d8801a10007eb002a1c80043fd7f4003208097390034d8801e760c34001e3838a0002e69cd8c011cce51a401660800161024fc081fa0810015002e9c800c1619440034080005308005f3038215000c0f6894001e0800b15001998807208008515e3e6c800c080700f00a26c800e1c9ae001140efd08000a0800bcb1157c4807825e84c0048080d709006ffc812e34a58802f802f898000e081807d0005cc800c08001c102deec80760d16b8007a08004e10033f48090986ecc008808020110eaeac802008019a91b9bd4800a08096a9000fc0801211a42c004e33fd80002c25bfb800c008bc6c50000688088,
  0x9422400f201ac4800300803db500c4e88028163a580002ae766c00120fbc9000183e8de0002e0969e6700000c8090080098500a044802001d86400100804859018f9c8036080060d015738806e080089f0e87cc8010080010f080028d0a73dd00801166d40042080760f0014f882da0800a8b01d2ec80420808015001fe0803e0803be30010ac80a8a6c7b40028080009d08000c723a385002a6649b000020800c2f25384c801c0800b3f033aec80480802a250888b480420800017080006b3b37610036374ff400ae0537d80024080762d000210824e2d25c4014e20d5b8005a385c440032080075135e6408036080801d00031c80300808e8d000974802a0805d650002e08082080535d001dac8008080ce8f000c948048089bb40082115098037232ad8c0008080a4ff000bec8006080038b1308e8802a1167dc008a08f36730000108036484de4007079779c00600800f4d00dd7c80bc,
  0x26c088003808001af0217b880220d7cc4002008006fb01e134803a0eb680001408014e300158881ba0b5a1c0182080037700abe0805808000f124aa7081f419f62800180850b490000b880280872c890000a8801a0813e65000df4805406ed0400127c49a80048156638001608000a7031f44801e0800b990257d0802c09ab3800040444f000120814ccf0000b4802a0800eb9001ff880f00882c7500013882903cb4e8048487b790000e0800b11bcc6fc80360804df90282688064080c4b7004320804e080ac5b006324805c0800ac100295c80a805d76400520982c80024081449d000510800eb8b5ec002808000c1080017508f25d001208001a5009d808054080289700535880c80b5692700000880360d1b94002a6d0858001c18fa5000480800d2d003fc08050080325902e36084600804ed1000d208126080913300357c8018054ce4001829b494009808001b70d4ee4825c,
  0x4661380010080002f10b4c8801803655801d6915f5c00a82c36d400cc08006fd00221c81fc0801f0d13c4f48024028e5400860803cc70523e880ca082899f0002dc80e40446f40074084d32100004c802208001e705bec08042080007f022b6c803208001fd2456c8812608000e90237c480e208125a1002cb88162080010d14655c802008044bf0010248012ac38a0002e0801ad50091d4801a0837e2f000790803a08028670010d48008080044f0d942c80042dc09c00440800ffb1ba43c81380803ba700050c8010080511100326482c6a0532000e4080a9eb007bb8805a0803ec502c864803611e0d8001008039950119e88060184f0800e0080120d00857880e808012d101669881f20a3f6a500000c827c52cc44000e0805297009a908024080002916ef98801c0807879009f90809808087b3000a60802408075a10003e8801e0806d250003348066080016711f650806c080035b00b518801c486180009216805c003a,
  0x64ae7401b808032cf002c24803a076c9800180b48b8015c2f03a000a40ed2c801b60802e93018544803c0801a51000f4c82ec080238f004fec80aa315e98004086f0e8003008165e5000a08803e0393ac00b40a8d84001c782ba400480692ac000603e4900008080afa3000160812c5bb188006608011fb008da4802208046b10009a88012080116f00cb4c80aa0bda00004e553da4000408570ef0001ec8024082fbd300030c805a30ba60002026c1a0012a11f904008408433fd00014480740259e40298080258d000c0c82d2080028303524880f008006d301ec988012082dbe10001fc801608007450035288006737bd4002668f780000408197b10001088030080007108005d1031129009013924800561d99e4004e0213b001c808009d900cf2080dc1f708800900806631001c68800692edc4003c0800af101194c8026,
  0x4ff44000c6057e1c0042080329f03ae9080b63f7b2c003c080169f01b04480280800c770c0fe4800c0801a8900447c8074084462100010c81540a6bb400380801d9f00130c805a1dd0b000240837df50000c880c60217940006080201d03c790801c07147800420800bfb0580a480540eebb400b4c83db4002a0802e07000750815c08024d9000648820031a4680018082fd8000a2bc0440056058f2800225408c4006e01e448008801f458033c12ac200236081af7b00079c80040802e3701ef9c804e01ca70001808003c700afe0800e08022910f0c148006d4b8280004136170000208010510ee4bc803069550c004808001d308006f100c635001803484c003626b8e000060801d3f0299a4805a028660002e080259f0736a480020802a9d00c8c0804867aa10000a0801db30463448116050db0003c080634300b4688166,
  0x80137b1d092c80d20807cf7001190807608000290613bc800624b02800744d85700058042a20004205a17400aa08046390076b8803c08060530146508006082663f000d5480225448c0005a0430ec007808011591399ec804808045f5003084804e82e570025a08001a500dc648408373de4002a05c7b80010084386b000078801249664400cc0800815beb3e48006083e1cd0001b0801a0800329039b3c809a08004cf32b3f88006081207700345c80a401c4fc007008063e900c51c806c0816b8300048c802a6033a8002a08005a7003a44801e67acb8005a05361c001a081ef6b000250800606f93401c802b69c005a2e162000be08043f1000f3c80020800b9913c120803408002a50481c88024410af000121a01fc000c99b84400ae0800c2f005da8805608056ad003c64800a080230901e168801803622800bc0806c0500349081ba0287ac01fe,
  0x8228650001b88030080a06100cfc8806a024b4c00a82553cc0302080022336eda080100825c6d000a80801e080038b0421a480380810b130001ac84e00804f1900e2b4809408b269d00003c80360816ae3000180800608086ef00021c80320800f43130e7080720804be9001abc802e08022e5007170801e0598bc004e080008308000fb0286f900200800cc70a5b688052080002b0672cc80c608004250f06188026080f0a30034cc80040380ac00c80816d530000ec806c080030109732480360800107044320809a08001af0b747480eca2904c00a0084b697000264801a08018e50021208004080128f0179e880bad8bdb40096080fde500598882c60a6b44019811720c0064093fb4000e8649b80060099b480010081189d00079880360804997005fc48096080005908000f11ea621012603e28c01ca083ccf7000140809a7b606c006834a834000c080253d00143c800a0800a2101149080201511f00088080001f7ebf408056,
  0x250d90004c0803fbf00568880f0080143b041b98802c2f40a0012008008ad0038e0808a087b0c001017c274001208a0180042080159b02b35c802a08000472a3870803608009eb56481c804a0804fa503473080420803aa904a7d48046084840f000060801a297b7400460800053070260802c080026500887885f40ade6002524a4164004608004550daa308012064c44000c09d6ec000c0ad0dc0036080df73000150801e0923a2d000024802a08000a30b1c60800c080198100af388066081568b0003b480240804fa9000b04803c08000bf080016f031b3d003c01ca34000c09276a50000248008080010f5d05d48066317530004e01ec9400662e6b28001e080e8bd000254808208000c701e13880384fba88002a080491901d3e4801c0800b150028ec80601f3adc0042040998006c0814dcb0005108018272520000c1e1458007242e07c002a08017b30017708014,
  0x461a80058080c893000528802a0213fc0020aaf9e40054c21d3c001608013270020d080120f1bb40018036f0c00060425100020040330001c0800e3b0285d880720800b8d00eeec8204020f04002008000b50a139c85e801d20c001208135070003e8800a08070bb0004ec804408015c10b297c80c408018ad0095dc8030081b469001e548008067da4001e08001e701c3b8801208009c7111a4c804208000fb6e2cc08004070cf8003e09ee31b000014807808000950641a4801e08067c10032f080229442d4003c08d2089000084803c080af7f00a5e4803208003f103c9b8800608017a516baac800c13a974001c1d53440018080151f315d14805a0801acf048d08801408fcbb70000108040080d565004e3081b2080020b00854c80280800af1016e24800608eea6300003080cc08001a50218e8807a0801499002cbc817808000a308000a7a7405501ac08078530005848034c828b400fe0c9c3801d4,
  0x800c89295e60802a804024001e080ac27000150801402f158001c080029303c0908084108dc8009008cecbd00001880f00800f5b0646c8814c08007cd23f2d0801846f2200262080766f00152482e8080bff30059dc803299e2e8005a80656c00189ba1ac00120800b9b012f20800c0800bcb16cbe8801004cb78002010c4a8000a080010d027984801408008c3161df4814208000e9039018804e0807fed009aec807a049a3800b402bd50001c080010f282198811608008dd00a844807c080050902994c804e01ee88013a082d84500022c80760800a9f00346884b008003d17d03b880327426fc000608001d3a08ad880100334f800540801d8910c68080060a71b4001a08699af0001408036356b6c00120810c79000830800c0806157023ee8808a138ee400c408039eb002244809c0800b47032a0c801a02aa300018080158f0179e08036083679d00059c81e608039290005a88030,
  0x22fb0044c083ca330002f880120bf05b9000004800c08200b30002bc80362a9550001208025130013fc802a08002b32aff388040120b28000622209c00fe65c47000b808002f901ab20809e0804b07001b4480180bd1023000004802208a8661000030802c0802807022078808e08033470162e480cc093d56300002483a40610e400400a25ac0032080628300542880300a4eb8000ccfb44000e26c474c006e08030bf002c608046026cdc001e08014a1078168806e08162d90001cc802a028718003c1d2c900028,
]

theorem S0 : RSFrame.seg 52065361000000 52065361999084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014004104114505115045144145145155545155155145145545145545555515155155555555545555555545555555555555544145145455155555554555145144555145155155555555555555555515555145155555555555155555155555555155555555555555555554555555555555555155155555555555555555555555555555555555554555155155555555555555555555555555555555555555545555515555555555555555555555545155555555555555555555555545555555555555555555555555555155555555555545555555555555155555555555155555555555555554555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065360991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52065361000000 52065362000000 52065361999084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014004104114505115045144145145155545155155145145545145545555515155155555555545555555545555555555555544145145455155555554555145144555145155155555555555555555515555145155555555555155555155555555155555555555555555554555555555555555155155555555555555555555555555555555555554555155155555555555555555555555555555555555555545555515555555555555555555555545155555555555555555555555545555555555555555555555555555155555555555545555555555555155555555555155555555555555554555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065361 * 1000000 ≤ n → n < 52065362 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065361000000 52065360991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065361 <= b) (hhi : b < 52065362) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065361 52065362 RSData.cov b hb hlo hhi
