-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999614
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:44.634981+00:00
-- url     : https://prove2.me/submissions/a8732d29-528a-46c3-a4b7-c8fa766dea55

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999614. Every even n in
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
  0x8001bb0120e8820a01b7340006080095969a8888048080443b024ce8804620b674002608001917db840802802b7d000aa080085f6ac4b480602a40ac02d60800a1f6b7fb08004081bcef000f18807e0800095080044906e065000e08533c90000708004033c180050ad10f800600800a850f8828802e2a16ec000c08005e701b0cc801e76a35800420ce8a40036364128003c080fb8f0003f08042098552500000c809c383e14004a0857a57000040836608279e500009481144059f4000408030ef0207cc80060e281800f6082f8d300012c81040802813002abc808a174130000a08065930056348020358acc005808002695f4b1c800c080130d00b16c802a0cbdc00012081270d003e1c8008088d3b300002c80ac08003ad00af8c808095a6d4000c0327bc000a20c9e800a895cc8800381167f80004080b2d30039c080ea026ea4006262a2781618,
  0x348c0400343956ac00260837ceb000058801802e9d801920801c33000ae481c8085c48f0001cc801c0640bc0024083db130004a48014b14eec00220800139013758800c08002d714dde081f405d0e800400800773004c3880060800599a862f48002085a09700005880ac547290001a080050317014c8076080041b0d407080a208001d3098e2c8338050c240004080dbc700057c803808a8c8f00007c810c100002b214f5c801a038138009a2a2694003c080037104659c810a0802fd1005a3880ae0806bef0002ec800608fbfff00001080640804d2700e59881380900d800a4cffd9001b609e10401060800c0700376881200813523001998806c08013ff257c40800238ad0c00101e1e9c000203a0e8001608007db001e548038080127d00208480181b4c240024080025f00c6f4801e027158000a03a47c00020800d69013010801c08004cf0098e881380ac0080320,
  0x801625025af082b035b2300014080082100d508808208003fd006a7480420801b2307c800806e08004fd0146fc801e0801a170065988028096ff33000018803c0ddfa0010e3ca83c00c2028180026a080e275007abc81bc15d52c001088b24c0012285bd0001a080625f0018a480100801dc50099fc804ec86700002a0804c2d015054803608007d308bd408006080040900648c8026080044f00ccf8802a18606402760854f1900011881fea3424c00dc0800257043e54800ed6a2a8001c08235850004e0811a08001fd00bae48038082d80b00010480460802011000e10804e13fc440156080818900052880a430c0200022080f1ed00606c8032080a061000a4880420800e8f0062a48046080115f001f98803c08045d901f410800e081dd6b00021480340ccaec00f80821b5700100c8036931db0030c2d299801d8080020b1be41880420cf594001203d7a00020a8c3200012,
  0x860400038080266f0424d08072080260b0020cc8028089b84b00008482840823b3f00043480100ac82400502d85cc004208001cd0a5bf0801e3223cc005802cc34006e080098f035168802a031e1c0004080db1700035480060834b550001208014a8fb080100080468d00331880da02482c00040800d3d010fbc80020805fa1001be8802406e9b00046607b9c00840804be901fb8480bc09effc00fa052350002c080366b0188d88006080444505344481720989b801f4244640036a09d79400aa03b3d8006c18ff4000240800c0b94bed88022568a1c0012747570004a08028490d873c80100e363400180803a310003e4801a40f44800528da8fc001eb507b80020c93ec8004e07322c002808000c702334c802008020e700ae04809c04e1240016080094f0496f8800608669d30001ec800c0814be1001be4804a,
  0x80007f0f31a08076080047f021714801208066eb000bd0800c0801025187518800819c138000a99ec0400360802e3705fb0880b437ae8001a6080bd17001c1c807c054aa40138080008b08000a70b025d00620805297009158805e080305b002cdc817c080041908006c5003a4d020435297c01e4097f71100000c800c50d30c00140b3be4001808000e302c0bc800a063f00000cbfaf1800c02d6528000808017e1001ce880780800529006bf8803003b46800c40866aa900018082d81f0c300030080020b039a30803a0801a2101274480a2046fc8002a0209dc021c080018d05eaf48140027824001608000bf04578080540800d7900262880c8080b15b001258804208385c100007480240802285008944801c0800c9102283c803c08007e1091efc800e81dd9000286e8320003c0805b1900f5588042111dec001e080065b02b1588056080aaef00310c80060e303000540800ed50432588004,
  0x80022d2530cc80ee080110b0964f881a609bddc038e08179fb0007e08108039a5000ae1bfd5c01140848c6700024c803808280fd0005248036082eafb000950809c11b528000a0801fd3001974804e0958c8005a043f8c005c08000f16fc92c800608010fd03ad90803c08030cb00057880120800949001e1c801e0800cfb0165c880e80800133080013d012a990018084a9800620802113002c3c802a632060009408000297a6268802408371b9000090802008ca3ed00005080d208f819d00001484f82436f4003a0e62080026085eeb900010c8016c2f790000c08004078482988062080ec210005b483ba0800d5500db20801c0800823097f9880380804f7b011cf880040800577003e10803c7de668006e0aa41c0058080010d032eec8002226b58004c20b0b000244c64580006759a2c001407ff1c0028080015d212a3c80685d77fc00460802bfd08d9a880240268e00020,
  0x9268b400120819d05001648803c0c671000069eb2dc001008e209300003c802a0800233006e70805008018b9013630801c0800eef008688800c0722a000080804e1900041080220f3ef4008008191cb000284800608001bb013900800408041cb001cc8805c099640004208015b50536ec802a2a233800100800a49044508803608011631a46e4806e08001a301a600800c08001b12f17d88078149288018408000e308002f505d99101b8045e8006100944a0001e01e5ac00324dad400006086a5c5000154803c08005a7002f44801808010250f69a480420800fd3008db88012081ef6b00043c80345af6cc006c080033b041db48068081c83d0018dc800608003cb305798802268bcd400240800ddb02fe8c809601d8b00042a2e1b400241b73bc000e8fedf800300382b8000a17bb6c001a1f390000ac080184d0009d8800c2d5f70006008024670006308056,
  0x8074ab00856880ce0687bc002208053b9000378800608020a10018e4803e31c9a0010205b6240054080028d0fe02c806c080067901e884801c05d1a400022620a0001c0801073027e88803e0800f6700be64800c01e4f4006c08005bf01a7d4809665ccf000220813c9700018c804208000970b94d8804808425f50000a880120807655000a14820c08041f300202c8150080035b052ef483180895aeb000044806c0807dad00238c80aeda5148000401a910002a02ed4c0054080d16b00020480420fcf30003601e504007e080045d1d16188018087400f0000a8801a08005c9bff82480540800f530c275c8004080041903f6fc8042080103f06723080784cad000024080001d080007f0b7f490048131e980050080020b080021d00c0c90006081cdc000a0800833592cf8807a4b9fc4007806430c004608017c900caf8840e0801d410fc9e485ca0461b8003604b2040008080078d0bd92c8030,
  0x8040a301c0748024081aec0020100001d6244b480101efffc00a20800b23340878806226ec3c00060b72d800220995f3b00000c80a4046b9400944a34cc00a87a0f04000c08078ad00029480aa13bc08000a0800da3262794800208033ad03b90080303542600126080376100933480603f201403dc0812ec90001448296080016133ed708138bb3840007e1001fc000698e5e80010080cf610043f88002081790f0011d4800a38010000300800089080046302dd21001e53b9d40002901ea0001608012df0017f4802c0800301134e64800a6ddbc800320deacc000a0801f9d004f508032132f5c001608004b100384080363bc9c4018cde0c2403242719a4010831686c0068026984004e01c7780012080269b05c5c4800a080f6070045c080aa103fe4007208018d10009688052021a44003c0806ef300050481f2,
  0x6ff4801d095cc380024036a00007e08203a10002a4803c0820f090000a480460801ce1107400805008000590360e080be105a440006938b680002080044f00a4d4809c08af03d00005c803c08045a3037bec8004085fb3f000084806c08002090167c4800c08007cf450e048024080094f17ae048420901464045c6a91f4000c080adf90005f4803c5ecca400800801e710021ac800a080085d008d18800c6e3730000208020fb04601c803c0812d0d0002cc805a0801813003d00801803371000160801b7f077de48018080f413000ffc809e08006a10049b880b24375ec000e08002a50939588012834d3c001c080026500ea9c802c4623f400180800fd900f914802add9c8000526fd464012e0800d4f09ed8080a60800335080033b006edd01340802ce1000554814a60d4d802980801639001818835001c2280078086b3e9000028803a0800c310302ac80384c762c00220800071080017b0e2e910006,
  0x121430001c080e4b5000288800664e1d4000608005990165608026036464001206ae5000340800cb394069880268989c400121cc8b80096bbb88c006608037c90017208004080243d00d068801831d3e800182a4ed800980801b83002258804c3527d0014c6b8a68012a08ab78500003c8078080002b08003df107035011c080374901cdbc84fc080279b00fb7c8096080067f07690880200800af30983a881320802ce9090d6480a2183c100016080035900c66c8014082e60f000af480103000003d89ad4806e0280c000280f3270001e0800a81017bd4801a549b80001c2fad680008216da8006cd9612000d8029110007608046c7003504803008177d300012c8078080f21d003da4800807b7e4000403fbac007e069f60041c078028020808033c10016f8801202ada4000208000950800119118911003c0800c11011be88016186b340132,
  0x81806b0003c0810408000f10b0b58813899f178001008005a70097088038081a50f0004a8808237617c001203d710007a080010102d4f4846e390ec00064022cc80006064b24003808003350a823c8016024930001a080118d0044e480780813e9b0002cc80462433600024034188003032aaf80014080012500ead08016d55c7c0018080013d0696e4802a1fd6a00050080024b006b808112080015b0c95c480800a5ae40052080296f0006a880300801feb005fe88062068f9c0012305090007e0d8a34002e12c7f800e0080f0cb0001a8806a08089db000c6c801408337870000dc80160800c411b41708080080035b00ee70801e240be40036080041900f99881180812c010001f8809008004930c0b5880aa177d0404f802cc54005e68fe0800061677cc005002f83c003408001a308004190278ad005c08163150004cc812c4b7f4c00d2,
  0x8001df427bec800408006650941f4802611075000067ac2c40066085d6b30000c8800a08efcc900003c803c096564001e2872b0002a0800053136b3c803e6564a0002203065400187bf1bc000207256800960282c40004080432700078c8042082c5bd0001b080e60800e950184cc801015c354002c1e61dc0012387488002e080121d03fa2c804808133d300074481bc1293e40128080065b018c7c805a08002a1080060d009561001808021c1011930809a0bf754009c08042e30292bc826608007570043b8829a720ae4001e25ef58006a082459b0000b4800c080371b05c754800202d388004025b37800600803901001938803c0801eef00c72080ceae0a9c006604eec8001c0814ddd000780803206b8640012085a49d0002d8803408021d7009e70805a0a41b4001e021660000e1158ac00cc0800cc716c92480100801d7d03d17c8006,
  0x23074001c08017e110d13c80020800b5d0029c880822272ec001e080021d987708812e08225d9000284803608065a101ad208022208df4000608003130ba150801403a2880010080ff65002cb88006080005908004b105ee85001208070c7005358802c0802d710007c080be0802e1f00054c8042080e2ff0006c0800cae86e8002a52670400060c589800fe0801ac90141d48250230c34003802abfc0040080031d00cf24801230361801ec0800ce5003b408054080023b1bbdd88024080017fb8b9f0803208000e5080033d029e7d003a079698021c08032c9012b4082066e40c4000c08215990000bc806a2a616800b0080015d16358880fa68ba4c002c080002b082f8480040824c7900066c801e0800409014d1880740801357001c9080180813adb000a4080126ba454000a0df638009e67dbf40016080079fbb6f20800208001c10145948012083cc130000c880702069280542034ed40318,
  0x450780002a24333c005a085382d000108801a283e1c003008083b900020c804c2b3a64008659c9c00078046f300028080258111700080b406b6b8003c84b46000c008000a701ffe081920800db71a226c827e080621700208081ec4dcea80168021fc8002408021af028e50802a08cf2d1000014802208064f90129788072b49e94001a56dda0007e080006108007d302ff6d0012180000d30cf408006080613900088c802803fce4000601ed9800a808182210002b88024055bc00006083bff300003c808a08001150224a08048024450009616218c003270cd800066080023929e9fc80580800d8701e7448030080028737a7cc8548080101f1f219c835a0800f0d002f20800632cc54000a08006230af7408008080052f12fd10801e0237ec003c6e435c00460801087018e108060247590002a08001bb4116e4800204011800520803f7901218c8008,
  0x878fdc0020d68a1c005808074a700384c80183d344c01b808006f100ae1c83fc748c2403940800fd108838c80141f1f54001805e48c001c080022d00cc9c802ade0c30000c0c3108006c4695c0003e1d567c007608000fb0562688078080141b0048788012080061f0b2944802604f98800460800a2100e46c801a08009710b9768804608096d3000bac804e52b0f000020800647a08ca4806a08000b50b3718809e03f9ac007e080004f047980804c0807bd3001c98802c0800f6b25f25080640d46b8005602605c000a0800fa700b928806e04ed7c002a021478049887be5802e80416c800460800c5b837ce4800c2ab1b400260801091007528806c8caaf0001e2b28fc000acb214000480800ed100435080380b12c0001643443c002a0db540004e08016c3014fdc80f00803fd300891c80302008740072,
  0x1e2f940030ca943400723aa628000210c894005a082f665000940804c080c3cb000708805a0800287061ddc808608039fb002d98804008001750170b880840800a1f4d3fa0802a0804a6b00c174800208083cb0003b880280800851021618809c05f280006269a96c005e0800cf7002100805007aba00076443acc0002080136d001f10853426660801f2080023300f3ec804e1bdf78001e06adec00580806b9f002bbc8018329e8c001a3b36f8000c4e71e0000a08006172eece4801408165410028b48078081c23100017c800408004c100dd34801a0800259a903a8801808045c701dc78804eac6dd4000a0802e0d0014588026068ca400460816d33001e008018059af000240800035046c0880540800be100eee0801a0840705000104801c08023c50397a4801408013490201c4806a08026b30479e88072080ce930006e480560312280082080de0b00060c805408010030963cc803c,
  0x800fb3037630803a0801bc5001e9c82b408004ff00c14c8316080015d08003350204a9002c3f1610004808034130717a0800a0800d8d2837dc80787b54e4006e0800065080006d4991c1001c0800119080020b018649001a0e8a5c004c742674006c47ec7400980506cc00185945b40004203814000e08531250000e080340800c250977b8803c0803533001f8080260800fd30015948088080015b01311c802003f7b4003c080001708001af2d3c154052080c757000378808c2264f0019808008533d978082bc0272b8011c09e350040c08002ab02aa0880144f4b1000ac08006d902ff2880060800419269124800608006c50210608036080c401000a5c803801dc3c00100801387002634800808096310003148046081d5eb00010880180801c8b02b428801a080067905de0c80660278a8001e081b72d000eec80a8369af400de4c5d100120279c70002e080310900a7c4800e0803a5106c9e88028080079f59d8e88066,
  0x80021d01674080d402c648002e0520bc002608250f700007081149391d8009c08261b9000190801c08f8980024200610017a080427300048c81be080143b175d2081240842b83000078827e0800b23014abc801005f82c001208005b3007158806072763800560818aff00037480540930fa300002c804008067270004bc8014d193e4013e08002ef6c8c2080723cd604013e1f1c80012a2d2634005004eb9c00165b1460002a03755400360464a000240802e0701cb188018080064d00406881a408059f30161a0809208001fd033e9c809c06a66c003408016d30331748006219750000213f204012c080135d0012ac81300800425017a6c811c080425500097c814a080101f142478801026c748006c0804ded0292b0804e266f4c002608004b100bf78807ca55bb000480800125080055700c5a100080814243000a108058047d60002a2f1dd4003e,
  0x8227d500033c804208161210013e0801a29756c000a0886680014080b4670020b080040801367048e58805408005ab0269408050c8d920005808008219e8590803e0475e4001607ea380140084126f0000b8821c0801b5904f2b0825e0803b3905ca1c806c0b22d4000408000df6ad5448024083829f00009c8048040ac4007208017090484f8800e25a284002e08085b7013440801e080235112fe4c800e080055d05a7d88040080aee50001f8800603114c003e08008a5025b20803007220001aa08065710083b481980830b9f0000ac81200808fb900286480400838e030000548054080501d0008dc80140806ee3003c4c800a2903b800243778b000ea07896c01ee08019db002ba08238082bfd50000f080ea08002a1217b9c8036080026b1020f0802a029b44004426684c0004044f7c000c094753300000c80e0c68434001e0800d1f1040688006080d4b10042c48058080f2ef00126c801e,
  0x800df30a93cc81360846d8023c08243d7000070803c08208cf000c28804c080008b08002a10b5a41401208013d5014e5c82660268f004480800f53057840802008061c7005c808016080011b034ee48066081c8610013c88056080ae13001694801608012b30d2150801a06db34000c0806f0d002abc800a0f4290002008022a3037d9080300809d9700037080400bb230011c08a2dd300003881c2081456f002084800c0801b65000c9480b2081ba87000a9880060e2794006e022c100042080719500f26c804006377400063f8400001e08000df0acd6480783ad784023a080013d03dfe083b4b4c2e8003c08006fd002b808056080314500f7648030090138f00002c802a0801763000a6080040800829009108800608145130001ec8018080fe270031a48036080195100a95080620800773bfc23c8012080085d00323880d80800de748491881c6080c8d5000174812e0802c2303331080484d336000a0080013902a5a080021491bc001c,
  0x8001c9080026500d1dd00540800cbb0642b480240800af336185481fad17860000c08004cd00585880100ec3580066080051b00300c80085611cc00480804ed1004e348004080ce7b0035948086083d0af0000f88078080028d005b488052084889900003c801e08000c50161e8805c0800191080081500b6e1002a08014bd001f9c80060800295009b00801226891c004608004b112c450805a08085e1000da4806007a15400180800fa300405c80780ea5f40014146a6400ac0adcdc015622cfb0013201a2a400c008001251aadec82ac08012b500104483c60253c800028e440400700800dc90121bc80620800f31361360801c0800737002418802a0801cf90043ec803e085b68000a080116f04d244802609e52a9000008804e08012d11619bc8012080ac27000218800a08002e75fc8a48060080068324de3c800894817c00060800223029948800c08053b902fd50801e0d663c00480830e9500031c80161ac7d80062,
  0x283480004954450003c080145900d9388068080990d007ee8809a0329ac01560800cf700316880300a117800320803d1b001fe4804e021a4800300312580040235cc8004e110db4000e0800551008810807601e2f4009808b4e4b0000bc84c808008ef04c30c830c50084c002e080385700dfb0800e080031305c9bc80840805da90032b4801e08116ad000190801601bffc00120801279014fa0800c080076d01a5f8802a080dbaf0034d4803c0801fb50bd4a4800601f3b0004a0e9c84007c0206dc0006084bbab0001c88018080001108000534677a900ae68b1c4003c6cd62c00087cd224001c51018c004208086d1010488801a1c9bd400900800a5700787c8046218778010804a4780018080028700abd880140801433217c40800c6eb34800300a53783000008858293a8a400820800061062dc08008080035903b33080ac126618002a,
  0x8017f51ecc5083760805a3b004c74809c080281f02e25480322ba4c8000408004d53b3ca0801e0800445553f2c80024449e0002201bf5400740540c40012021370001e081060700156482f405b024009ab451a800064bb1b4001e085fd3700015080f80816849000d0081000db300001a22f4240004080625100168c8066080963d0025f8801408662110000508028080017f0800641019c81003e75df54003a08000df0186f08048080015d34e000804e080032b01395c801e4c7e080044c1b320003408006fd077bc880fe080cc6100011c82f2081e41b000be88068080017f00bfc8805214ea04003603fa68000229b27400309e5fcc003c080259f0063ac80ea1141b803be0800191080026b0113dd003c086194b00003c80a82332440042637800002ca9320800fc080f20f003f70801208664a50001b480b8b0dc84001a080092b0451b88016080118d0b40b48032,
  0x80d39700013480840847cef0001e4800408007f7002b7480720f3c4800c60800035080018d40c2850096080044509696081b80803229061a30804e1c2b4400787b1bbc0006080076d1958788012098e41f00001c810c17be0c000c08003ad3836948066080264b00a3c8800e64a5e4014e08000671b84c0800c080009d12cee880301a30580026080653f004de482f207df5801160800b2d0013e4807004f88400900817fd100057c801a08599150002d8801c0800119080017b023701008c080036d0800427006f59000a0cfc540002852890007604041c0006614ef8002c045b80002a09230eb000034804e081e29f0000d080b208000fb01424480260803f910035e0807081c90002341b91680080081261900060880fa02a564007e072e880036cc6084005608007cf72e1d0805208040310043448036097c80007808005cb006c908014021328001e080134f0023fc801c1cc0d40122,
  0x802f7d06a6088014080002908000ef0c8e1100ca080035f00543c80388644dc0040b2caac0008080010f00e2048016085d53f0002108030080002b080013724a3b10104080041b003f9882620802ed30006cc813e0800f4d01d058801a080033b190e14801e0801a7b0009b8801c080121d2717408060080008910bc00800234fdb4004808541a30001fc80e208054fd001ff8803e08001c9080050300f49d008e0804a7d03d47080500c2a700016d45f8c00140800a99013aa480c6170fb0003ad1a90c01c40803517020fd4801e02fc68000a0be6bc00420829d770002408086086e76500019481020800a1364cfd0808e0800251026c7c843842f95400020806fd70034a0801e080620900029c8060080205f0d2d0c807008005270041ac8006080089b741d38800e08003cb030544801208000430d6fd880180800fad054fb8809c08002a116de108082b5d31c01b68632e001760bff6c002a05e2200036db5c14005208080030004b08002,
  0x8002836f1ec480f4069f0c003e0807321000208800a0792fc000858d2e4000a0808687000cc0801e08001b105ae648084083c00b00003c802c0800a210036a4802e08000a3069708804408017a500134081b00806989009a608066083b71f00013c80be389e6800261ae564001208026050017a8807e099ca40004080065b843f9c802a07aa300054080cad9000dc88042148d04028a2500d0019e105bb400d61abea8006e93a21401c60408c00030080058f02562080300801afb0fe580809808000a302ee50803a114dd4008c08010e70195bc806a0e3af0003c080023b0d34588042080063d00e6dc80320800e27036fb080f00acdf0003008023b1004570802a08006fd0e2dec807608b92e5000030815e3d3da4002a080539901720081260208fc02860802263069d988050080413f000b18809a01a664009e08001a5014048803c0803bd704a120806608005930249ec802e,
  0xd65b7004940b219fb0000088012080933b0035748024080006108001f70951d5002e08010e70017a0806008000df011760802a081568b00183c803e253250000a0350dc00126dff68000c42b880001a08000bf08000d30664cd001202f1b800787fc3d800160800b150218f4801408000e59f1d84802a0802e03023ad0805208005270095ac80380d0444001808286a500005c805a1325a80010080001f0800257557aa9000c08088f300a4a0804e080025100bd24806608001fd00a0688032080059905536c8028020304006c080017503215480141d35e40064080095f019794804a01c418000aad57c401c8080022300a8fc81ec63ad7c01c27b88f8045e080135719ce7c802808001cf9a716c809843479400a610d460002cbad05800061cbf2c001e03a6c0003c9359980004080028d00f6c0801e0a704f300000c804e08008f51b3078807a0857af10000ac800a080042d007f208002,
  0x80098f1602ec80289ab6540012080040f3dfa70807282d6f40020080114500b0b48018020d3400342b28ac000e08012b50046b8803c9ece00000601d07400666bcc9800a2080bb27000404805e076308008608001af008b0481ce9eb780010c0803d750052c8814a08000a308000b37b767502ee0802d4906f0d8822815d75800560810f690024f4801c08001df08006c500867d002a0800a970019508014792818000c0974c2f000010808a06511c00720800dab00353880600808e9100980880120800c3128840c801008011c5017e14800608008f901ff6880140800223550f00801c1741c8001ac953d4007c081cd6f000e1c807e080658f001ce0805008058c7028c00807266d114000c08019cf00a4ec801e0801655004f8880b40804285000aa08018404b70004008039ef005010803808000490b7a4080600372800064080006d080045d08ef090054080006709cc3080500801a5103503084786d36800018,
  0xd4c5000540802c0f0978e8800c08abf00018082605d0009808066080ef2700139c8036080055d01c0a8802eb0f8ec006e067430004e0825d030001648054027604001e08026f5003910801008011470035d080360a620f100000c8012046e60001e1f1c4c005a0800f591e4a108068080078b005de0800a04a01c0036a64160001408001d306ca5880040800119080066500cab1000c061728007207da5400f601d7d80044080238f00c100818c08049ab00090881bc084d4550001f0812a032a3c01a602b270001c088b17100007880ae08003a1006c2480260bc810000a08004a3032b5c801a01bb6800421274fc012a080049d00b3d0819208095b700035480f064920c006808493c9000044805a0813613000158806a05aa74005008001b7029adc80224a8f50000c08000b508000c50e75b9045001d4d8002607fa140024061e4400280a9fa8500000c8098,
  0x805c7500098080880847d1700027080060801f9d02d2f480380a7e040064080001d080009708639500505d54bc002208041bd009e58800e717734006602b5200012080fa5b001934812c080d28900686c801808000b35a089c801c2097fc000819c2640052080017b0190c880800691280444af8ac003f60d8d5400f0080833300028480040e8c5c0006080110b0b8fe080127a51f400065f0130000608017e900489c80060806cb30020588084031110005633e4040046080d8d7000948802008001339300f8800a080090702b23c80081d717c005a0800125341cc0801005a6600006080007f49cdac800c0812a51002574800608004430118b0806681a77c003e9dcaa800a808010790085488012030c0400ca2486a000b4080035b054b28811a9c7a1c027884a844059e1fe318000c6f1ec000080805d170055708034080089f03baa8802c,
  0x92dcc1000024843a9c338001ec08006fb002c088028087577b0000a8802a3dd5bc000608015c51b7c6880541afaf000903c0390005a080a1c500033c808c080259d045b44803c0805707008aa4800409b184003c0ada3c000608003c702b620803c08021b300343880860801ea1000ae48064080029527e1548026080561700f488800408027190036c080321fe91c005a086439100005880360800af1b5876c804c1a0484002c080215f000f748244081090d00048c85881323cc003808001e7090b8c802208000290c3c0080241efca800140800d1302ea90801e08357b300008c800c0807b1d002494802801a85c001437d0e40046080006d080086902c0e9006c08002dd2077e08008031e10003c3e081800b848f0180056080085357403c8052080b8c70047b8804a04081400120947e0022e4cfe14026e0800dc900fee8830c0809557000f308024080006d09388880540800d69003c608050,
  0xb4ce540012bc17d800662776e402a0080927d001a848010306e4c007e08055ed006570826a887b140066158a90000601de5c0026099b7800420722b4006008017e1001cfc802a08032f9002840800a386de4002008006fd080092300220500186ee28c00c00800713005b7c806c08006b900304c8276048628004608003a19d9a34800c0800239008ebc802a080051b016500808c0801b590008f880700802e93002bf880e416af4000d4080279b0106d881cc11e8000360080029308003b300e1c1007e08005173b553c80060802ab9098b98804a34382c001ecfaf28003605005c00340631140014080006b02c114804e0a4c18b0000108042040e64005e0b0430004808002b3080033d01a4010020080009d7f1e40806c794618011a081432100273480580800cb300c6fc805a082ecb50002d0800ec02d2c001008000d304151480480443c4007a080dd57000490814e,
  0x8dd68000e0800409015cec800c0b14e40082080011b4a9be080440801387001b988064080450500063080140422c800160c23dc00180899c71000084804808077e100030c801e08089b90003c080a80651f0001a080170f054854805e74d000003885387000640809bc5006e88809e0805c1d000e4480420831ce70005d88028087450d0000a8810e038e2c03f8083f7402a408001f7048abc80260800971087b3880160800a491022dc8014080033d006964805408042610025cc802876c4f4002604048000a0080637100024080086ddb7000342f4df8014a01d3ac00264d5238000ac89de4002a0806917002280806e08081c7001b04801e01b398008209fa5c00bc03e5e400120800355017288809a18150c00240aee7c0032249a18006408099ad00426080de5d698400f094488c01d454f0cc000e0a6dc00012,
  0x800851099188801203de1c00403177240008046f3c005201cef0004e94f6ec004e08953800ae080b5e70053dc82300893d250000348084080082900c934807e08004a901d3f8809408055b10039f080aa0a0114004c2767a4003608021dd002ec8852408001bb1161508010088537f0000f0800808013bb02ff208054182de800065d4024002813ec84008c08002b30206b4802a080157f022790802802346000800800d4f861160801004b300002caad038000a0800f674f637480182f83a400560a1dc80018080327b03f32880240809f6d00ddc0803408000951b56e880020803c4300059c801038a63c004806156c00360658c800bc0802c9301e740806c1fa01800be080a10f00227484a608000290573a0823408000c1080050b0153e90120080371b017948810c762d20003e080004f053b04800ad726b000444d8ca8003a18387c001e,
  0x83140f0001ec8026080001d29c368803a0802195111d4480363881b8003e0217240012c33da8002e08037df0005948036c5718000023208cc003004e85c0012080031d028d488078080059501ea7880700803c710085c88008063a8801080800a3136cef8802e08001c1027aec8084d8b3ac01864c2ac8033c0800ddb62ade080500801a4d179f80804808003a903deb0806c3a5db8003418da10005004af900030154eb0006457181800b60803275000b0c801e090bae7000040803a08002bd005244803608006a31594e0808c085d35f00008880be0801c4f0813cc814a1c345801580800607003e388010059208000e110104007eabe7b0007c08008f51246f880380801c330c9508811e080380504824c81ac18a66c0006082966f00005883e45d9f80000a08060bb00030c800c271824003802570c00ae02ae48000a0812c250008648026,
  0xfc44800d8080616f00da9881d808026ef000dc8833c06bee0004a0800d030032848046027840008c08029210932f88036196474003608007578309b0800c08d624d0000388072080345702177c8048c6d14400462bbd08003218c34c00300839faf000044801e5d5de8007e086c26f00016480060800e6b025b70805a0800a1f00ac94801608003730d33508062081473d00033480640800fe901a8ec802008023c9004174800a780ed0001a0324f40082ae0cd80018aba2a8002a0800a7f016e0c805a89be0000c6708dec0020080166f0fd654841e051be800ae0800f1705da14804e0800eb700d200805008000d3b72960803003c10000780805ca70197f0801e901b4400240831b2b00064c805449123c00180677e400420731b0000c08c2a80040080045d0eba5880a4c18370037c0809c49000258801e13c02c00081be06c007c,
  0x3aabbc0032080363b01a16880844869d00012080c0c000c0886d470000dc802a08000d305b480804e08011d7007b5c80f0080159702515c8058960594001808000b502a63c803c105d44002a0b3b6800140802c35000fd0811e08011ef03c1a480e00827e9f00007c816c080a943002e5c80020800b3f008368803418ad1000660800f4f009da480d8083604d0000b480023022f00240a60250034c0800047bd970880440804a8f00cc10802801d88000200803445009640802864deb0001208009eb006cfc8018080015b08002f9036f6d008c3adefc00603d16fc001e1dbf7800046a6c800062080074b01b68c80a603e1f002b8080065b00a800801a0cfb840004722994006008006a3b48a0c80808a8ac4002801e54c00961fe378004a081702d000b44800a26e560007808004ff0090f08002080e35f00013c80060800c2f00a96080303686800024,
  0x800d8d498194802a681ae8001c3934b00002081f9fd0012148006080010d080014b02ec010048080003b08003d11b373100dc0802b6d000e88806808490cd000058809c0802f4d0020308172080060d007d64829608025bd00dd6081d449b4e80148a70388003601c62c00060800593002d908018d2bac0001a36751400ca0801a110088688026922664005413060400ba03a03000fa0802c9f0008dc8002080025906b0f8801c08037ab01eea0806608040bd00137481380409140002087911b00016080100555000002080042d0037c480240803ffd00b80c803469756c00da080149f0152d88160083eb0300025882b2093228700003c81d4bcb3d400361a0820008c5af6c80024080eb8100130080a228d7dc003a080136d3892c8822208036530065648050b10af4001e08067c1000788802408002092305a0800c08224830004a8800a4873ec003c08322a50006b480320800e5d015808802e,
  0x43501800380bef18006a0837fa300009c8032028400007c154ff80006084cacf00023480ea080244302a888806e0e26cc00640804a57000ccc802a08000710800185033451006809b769f00002080120b9fcc000a08043690018a8803c0ea750003e080410b001834815408005d528f59c824201bf3801060755c40102080078d7cde3882f608052270002bc800c08001d300a4cc801255e65000167214ac0014080444b00500c803a0816cc1000528802682082c0090083514100041c801076c4dc00420800119151ab88026084d263000094804c527d0c00a428822c00c60cecc0005208016150417b4802608119230014f080960800d3d017fd482ca022bb0004008077410003f080140804d5900524880360554a400a608003cb71c970810e15b84400501acf54006a0801e8f01bd2080140808245000cc88004d4e9b000ae08011fb0773f4803008069010016bc808c,
  0x8004091abecc8008205894001e09d7a39000008801878c0c8001008007cd007ae8807a2ec91c001e0801f0d017908801ed9e0f4003a0816bd3001038810e09c46ff00000c80c808c812f00001c827ccc0094036c295694011a0814507000a888052080015b54708c801e04c48800440803a13008f8080520801d5d0018fc803c41e2fc008a08041ef0018f080ba08004e10a0a7c800eac7d4000280800bfb001cb0801a080025f08ebdc800c1f430c002a5de630001ca29a6800020803ae1000bec802a0254c00006086074000a08107ef0001e0803c08001eb0292988014c7588000f40804d830006d8803808005ab03ea08819008001f30bf388c048272d78018c08000c7071e20855413e4e80034080043f00513080320947ae100001c804227c838004e1c06cc0046080dcd3000240800e0fa7cc00061fa908002208103bb0001d48008080c28f000f14808e,
  0x8003f503d170804e08000c70800727013b0d001e081a98f0005b881523abd6c002208006a100b0108014081c9f9000c3880100800a7b0044e8803008500800145336e0000608002a100c4dc80102171f400081413a40054080085d00484c802e0bbb60012c01a32804e807d88800c408061c9006db081f4c7af3800fa029bbc000293d5b0001e080405d000fbc802a080706300250080181e4ff00010080024b009cf080360800c6d0141e4807a0800017080042d19c991000a7814dc000886d944002a080202d0039f8800c080124111494080160804c57032f7c80060800a990f39a8802002e1480088082b82f0003d880020800e5d01df9c8054081bb510006ac807e08007ed1a6990825c04735801c20cc2dc00ce195fc8008208000ad08000bf173005003001f1340002080015d34a8f080640c4428013808025730016688002086c1ed0001948046b8cb48008c0800eb70b2af0802e,
  0x811821001060801c049908000208079390005e4801c080017f010464801401d2f4000a08003df00be5080e601fff4005401b4c4002405b4b4010228349000be089f05300005481a40812947001c8c821e0801a6b109870803c0e0498001802228800e260f9b400320d71e0000488117800061d660400500809557006dc480640800101080011b015055010e0801a2300403880c232bbac007209f2200118080009501bc30804808010af1d4de0808c080023b08003f1012959006c3695300064238de8002c080e45500013080060804e0b004c34804c436f7400300b718c005603b120005408012af002ab880a808003ad5cf1e88220049ba802cc0886d002e808003134e8f0080180801e4f0042708018027460000a08068d70003e4801a08c86e9000038805208065b900c9548020d7b544001608019ab183498803808001bb041fc8808e0954540066,
  0x800a1f0424b881b039d778001e08d19c009c30c0dc0136080009d14e3088018080010702c6b8801208052db022014801a0804ac5002db080600800f4f4712508010080080500771080de080005908000ad0768e50020080aa35009cc4805a080480b022280800a2923bc001826aa440078083cbcf00027c80180800e5d0011c4803208176930001888046080309100063c802a080969d001848803c630c6000063d26240018025d7c0008080015b056dd480c0080035500b0fc80460800aa9406db8820c1a837001d233ff9c013e1ee85001e6080582d009624819e08005cbab7518803208002dd3cd364801e9c7c1800a6080040fa6b98480563228b0003c080438d01f9488042245aa4000a0f2b2000120a947c00c21ff0a8004808023b1000bf880d00800595080060700280900445c954000460801cc90029f4805491d3dc0006038b8000a4086ab9d0000388036080c43700079c8036,
  0x8079d50027d880e494995001b201ef7400820656e8001a0807ced00092c80f6026d38000a08cf541000024804a02c96000c001f5e0000a14832c004acdfbf8000a22b2dc02f413932c01700b553401da085672b000188804c8c74b0000e0a2c1400608f8f940016054678004e0802a250026c48038062dd4001c0f44c4000c0800e3b002a9c803608003fb32a6c08024080298700dd5880060b5be400081abc3c00d6080153d0114f0805a22a8ec02c608001250168d080161ae554001211aae0001a0800295005d9480a60800d0f00402080388bdb70004679997400320247c000b80821c8500063080ae01ccec003c0c2c64000c082b8830001a480540800eed3941ac8068080160703742c8258081c6bb000c8c8006173b70003c080020b00be1880b208037a303962480bc0335cc0282,
  0x1d8dd4002a080543b011bd885322b236c005a08005950242408038080467b00ca3080040ae28800080801693019da8803c080326b0023c0804c083ad990002288042080dc85005bd4800674cc28000c080fc79001b00801208000a302187c806c08000f10155dc8014080080f9e29b480280faca40098080056500463c801608011e71d2a10807e0a09a4006808021e9006524803c0801aad006d6c80160426c000e609850c007c08049e701a06480060251d000380802141002080805208f5b0f000024807a0808563000268800608018df00184c803c57b32c00121bd7c001000802e8501044081520802a7300368c812a1c4b9801c408094b50001c082da65504400b449251c002a081be15000bd080140800b1b0022a88006080059f08005b3002c9d00120783b8005208002ef6e256c806e081ae310000c880a009553800a408002cf080074f009a71000a020c34002408083b100e6648008080013d03158c8016,
  0x82097b000b04815c08f5c8100005481e00b38a40606080008b129120809e1eeb04002a0813561000190803408044f90007988038080ec29000e7880661b268c00160800097029a0080080804b6d03a570802808004250212a0804a080015100ed0480420800773034be880160801b2f03c5c4800808011d10b72148078080099b00a334802a09c988000a207924006e4bb3480006037de400889dee4c00120801e89004a588024080103916b2708002080550d009a9c808e0332100186094db9f00000c8048080227500213c80382d364c00b208000611a6a00830c0805a0d00316880140874a1f000040805408171bb000238806c0800ce500c44081c20d294c0082b905c8001411a67000040800095055c3880620d8104002858e6b400060800bb7074628800c08042f1019410803c088248005c08196430000e080b2080091d0220ec807a0e9eb8004c080094934737080060837b230007a480bc,
  0x80259304626c800e0800ad900aa20831c0803fe9054948815e0801a7d138bd480ea05054800280809da50060d880062e0fa4004e0206a0001e10f1f4000e080226300bf388136083bc6900024c82421376a800180806d990003b880040806863001aa0800254770c00223ed0d8001e0803b7104146c800e080082727494080040801d5d000c18809c08002dd232e0080683e69b0004608009e3a9e9cc809c080acaf00599481a408002391b048c84dc0800ec313128480128b8aa8000c087ae150000708088d3d160005008007cd169480800a033624001e080051b64c410800204b71c0036048340007e08003f1021f5c802a0800859004db080060823e27000b6c8096080cca7002b588052408c240078087d0fb00012c80204ee2f400165a7368003c08000ad151a40801208035e700516c80081847140012100001d40d5d880ac08002c50c50d0801808000a7026b20c04a0ccf5c0034,
  0x1a3c400541b8cdc003c080014bafd43c801a0800dbd0021e88028080510d000618803e080035b0ab22480461d9460008a3733a4019208000e53e79d8801a055aa400e804205401f4080013303a35480180517c4001e0a2cd0006408000c5080042d06ac3900b446eae001b80814da30002f0801008003552a5a308008080096b7f39408028080025706dc5080c808b9d1f0000208112059b5c0110080442302201c814e0804f85001500800202982400520800e59010878800632874c002a0803b2305fe38800808008e90030c8803c08041b70103f081300800a9700405081ca8b87c401981bd2dc00060801349013040801808001af417050802e080279b00203482c60801951001618809c0756700004080033500b148802640448c001008012231be37c800e08b76f7000020800ab3bf44000605dcc0007e170ba4003c12a3bc00680f6304013808083cb0060048028,
  0x800151080050300d885005008001993c1c24801e0859b5d000038803c0800d1f001c4081600800065080013918600100542a51180108080130d0218e8837208000fb3a09bc826430d494004802f58c00e029ec9c000c10000ad0cd0b48018503d3400069cd2b8006c08112690001a08004081141f000a6880560f6094004208002515c748880041cc02001101b3140012a0800043080017534eb4d00181105a4005008059b10011b4803c0800b576b5f4c80060801ab9003b7880c48d85500026661e14005a0800565035f5080340494b8007e080f13700083481d00651ec01681badbc00be08002590423c0815e0dbbcc002e0b227800144000002929488c03467bf4800120800d0104fc2c80260801b25010988803c091536d000010805408011a10013b8801008017bf013ea8803e0801f0f0fb8248120087224b0000ac816c150b4c00f008c90b9000024810a08001330412608016080009508001cd033fcd00b4,
  0x80a22f00063084884a8dc002e0080009508000e9029701009c0800cfb3249a8801231953c0014081cac3000e4480061dacd00034086df07000078800808000c7225ef8800638f06c0024619b940046a0d598000e08005d105ed14804c08009f5065e8c8030b09f7c000c0389640002081352b000688802a163f24002208324a9000390802005573000b8080033d006c60800801b13000340800a3d007ed880440802a6d0130a080d8363a1001f801ee0004f23bcbdc004808686c0028080103908703c801e08020b90a5f00807a08280070007fc801c0800137080015d00da35006e546898012c0474a0002a082cda10002fc804208001395aa8b8800408050a10009c08002bad6fc00462de91000060806695004614807202a540000e08ad98900001c808e0eadf8000c08002b315111080020807c6900046c80040bcc040084d9cd1c00b4080993d00c2c48030,
  0xb7a0a40002082e115000410804008085eb002250804e31db140164b2d4ac003608000e908003fd0121c1001601be1c003c0a04340026dcdc90003c080059502ed98802808012c1002e9880ba044ba400364922e8000c080029501c7708030080040f3573f0802a1affc400140807e05001dcc807c0807e470001ec80189ff4ec009e083ce17000190804e723004004c042b7c005a12229804280829d070001e8856a036db4003c080148d001a3c80120fc758001c7071f000140808f8d0015b8801c08006b91857308018080293f000a208014019eb8001e01e214006c086c1990001cc804837afa4004208004b100ab10802803fcc0006e0e29940016070c38006c08000350b98e08018081c0450017d0800808006c5003f20807614adbc002a08004271d89e080c608085b7009c9c80540fddc4001e63585000d20800aa90164ac81fe,
  0x809f890035d0800220c71400a803bd14001e0801c5500094080f60884a0900002c804008009fd010404803808023ad00469480245d8fb40054080c17300a54480ca0805d470005a08252aedb54015c1c8dbc009c08070ed0004a4804a0216e800521d0c4c000e080332b0302a8801e156a84005427256c00fa0811339002220803803965000421383940058080808f000984809c589164008607482800a2081c8830003c48118080e525002d6c80ce0801df5105338803608049e500145c80100800d4f00819c80260800469069ef0840201dda401aa16fe68001c0801dc50081c080180800851004f50800c0801871013f98803608000df027804803c0803d7b05e7dc801a204da0001c08034970434e880840800f25005a6081320800ed52e4e74804e0801529022020802c092a75d000038804237b1ac0040082b8970001ec80240808893001a34803833b384006408000a31458548018,
  0x8940001400800cf101b38080cc082c23d000058805a081bfd9000ca4802e080078d3712f880140a161df000010800408006850886c8801217cc94005008021850229ac81120863feb0000c0808636eb54004c41439c01260823f53000f908126080051501ef6c804e08039cd00430880020715dc00880802f6f0005c480020d9fd0005414c1f800220379a400500801aa700ae7c82fa080100f4f35d0808e08168c500024c801e0850ef700004880422efe6c01b808027350124c480c40800f07050cc4801a08007c39b9c688070027c48002a01fd3400d20778b0006e01ed9c001209c0d75000010800a08009ad00915c803008588f70000b4803e1472800064080035502da688110052ec800ba08903d900006480d60800b5102f0b8809008053410012a8832c081b515000500803a08002a5010164800c0810dcb0006cc800c0809a0f0004a48002082a4ed00024880b404c7f000c40d65d8000c,
  0x8007f753940c81f80801619010a1c801e0801a23001290809c0215b8000e03260c00060800239080038b00de11001e020d4c00541a3b04002e081700b0006f0802c0805f5d000c38800c080d235000140807008002c5080041900522101a6080135d00109c8094804a7403140f45ec014ec39738001a14288c002a2b8da00010080002b5bb6008036080701f0139ec8032080efb3001930802408003010ab4b88006080293f0487cc804082ea5c00141178a400a208007cd04925080223c072c0018080051104c524809c05bd94002c292094014e0801105021330810408024df002cf881b002f708054401d5e000480802813063450801806af2000201974e0000a0829ec001203feb8002415672000a808000ad030ff0802027a9f0001008076df000c308008080023b028a608046024d44007808031c700c02480060a65d800260800e5902e7cc80a6,
  0x2ad4a8006a08076b50002348086080134f001f488004375810004415cef80018072248009a4f91f4001e080033b30601881b88bc7f8005e025bcc003c35937c002a0c3b70004237cb0c036608002d70556e0841404b498003008019490fb148804e01dc04003608009590025b08074b579080028082751d000078800208000e5034dcc80127387f0001e08011e700d9e4801808002d70625e4805401afd4000c08007cf0152848028080065300927c808c080062f6fa75c802a08020b90086a8805a0801c330a4fe4800ab22c00002a370fec00740811cf500088480308697bc00484e8edc005a07ec20002839ec700072080016140c80c8026080091d06e86080c0118d60003c080215f0017d880284a851800440930500256080033b7aff1c823c10000a307387480240459bc0052080071f0549c0804a08001670764848118,
  0x80120d01f734802c080386500325480d6027798007408666eb0001c0806008408000b8080176320b1d083aa01aaac03b4061b5c009608075d10049e880340801d35001740801208007c908b7f480184267bc008c02143c000a08001fd0800329016d4100240801f49061b48804a0806dc100829c800408057b5002cf4802a080007f01f608800c0800d0f003b708014224698003a433d34003e08042f1016d98806404233000b609358e300001c80a60800f431a76d880300802185002298800c0800449009ba080120f62dc001808024f70c74f48008080d49500017c804e080022302a32080b408364c3000068802e2dd7c40090081ff6f0003e4859608005933e0ab0821608000ef02324c809c36388400903a3634000c0d27dc002233d590002a080024b07317c80863e5570001c66b418000211dcc40004080204d00105c80661000005658380801e092f7c0012080038b0213608014,
  0x15dee000360cb38401bc0809cfd00115c81f2080406700b248816c08001cd1f020080800eff0000483079d000229c5d5400560521800058092490700003080aa040c0c0076025350002a08039e500138c804201d38800c04d55a8001e080011500e5ec80a403ee24000a995ee0004e03e9ac01200801ead00e1b4800e13b698003a08038c9002a5480389eb9cc004815fff404320805dc10096b080400255900086083316f0000c48046032298001e0803d97001764804e0814c75001fe0801e7ad99c000e0808ebd007d18809a081254700090c84023243f0002608016d90024d480460805e4902317880440800cb30025d0801e08001df6b461c80160800f4759f65880060a0998900000c802c08e930300001c80a80801efd0047a4803a083b7d9000060801e1dd30c00020f37a0004e0c769400840824d7b000adc800a080059301a388801e,
  0x8599400700803307004e548038081028f001f4c8006955898004e47cc2c00782e948c01b60c09400216080883d00308c80d802498c001e06e84800125075ec004252088000280800251331110804e0803661000cb4801e080087126992880440808d23004d308066623a64007e0841aef00009880100831bc100058880240e11e000e6041e9c0034083409d0000fc8012081768000c14a450003c03f6780012080214100972c817c050564001c77f184023408013d524768c801e061140006c084c661000348805a0817ab900012c80985bb50c009422af4c001e0800557007620805a081b4730000b480ea0801e170ebc6882c608007ed04f594803002acd40030b59d84000408016c3005b8c80360801ba701cd88800208304af00008c80181d97ec001208003f516c00081060519fc002408004bd2cb08c803e080016f080022d015a314048,
  0xd5219c000648bf580036080089b071b5c801e0868a5f00018080060ed534008403b04c00020800c250022e880280814aef001398802a081b4b700009c805a1432b000560827c5b00026c800c08056830131bc801c080150b261b6480143a03f4000a1d6988000c080a6f70006c080020801c5500098c805806e394017405d33c00780fbd6c004e080074533dc08800c0803f4105f88080260805d19002aa480a66cb4a8002cbc92d0001c10f3380084080036d008550804e0800bc300d2b4803e0801b91023a9880520843b0b00009c82c60800f07062248801249da440010082a4eb000c9c805a7bb250002a080081547b314801e6817800020080210d0802408328081f8a90000f0800c935fb800240800d2b54a2f0802408033c100538880b0080bff3000c0881a208032990848c480720efdc0006c0fb928001e081dd250003848008080db910006dc8078084334000c,
  0x8094010027d8803008059bd01e318800c08006a1349a408020080032b009b80806a080420500243c802009e89f5000014800a0804f8700eda880726dc794002cc7c81c002807e0fc000e16c930001e08078a10067e48066901888001811a60800ac04e6600030080044f007d40800208070f9003dcc802a0802bfd001e6880d811ee8801620706f4058e08000f162e38881bc080002f0800709072761002e4a53d40078081bc5f001c148006033c4800020800eb900719c80060a92f0900000880520800445018a74803c08135b30025bc804808000e302e704802608002f9a30700801e0800be902c77c801c08000c50d9c5c8068080616f00cd9480340d890c0024c859ec001e080003d17fbb0800808018fd002740800c08007ed1098e880b8124fc800ae080045d0800773003aed05f0222d7c000610f6f0006a08017d50017ac805006cf3400281872fc000c08003fd00531c80120809c970002d080de,
  0x8001d319a058801208002a5006edc803c080281f00198c805a0808dd9005c5880320450ec0096385108003608073810095cc807e7544f000b43e82080004080862100f54080b40800b150030188038080222b001b08809403f9c001460232ac051a080315d004380801408002657019f88058080033d04ad488002ca880c003008bce510000348004080246b0043ec8084080c6910081b4801a0801b4f19550080a008003df05604080aa080316d0234c480280734c40020044e64000665ff3000900b9b30001e297efc00520800aab001bf080304bff9000c608014b7004fec8018d6bbc4001a080042d3e8780801e052e2c002808078e500021c802a08088510094e0802a0801c8d0f9384801a0801af306c7288058084c8410001f8800e08004bd00e7c48006080121f0013c0809a080c3650064ec80bc080089b027de482c8042bac00bc08000df34dd34819003ad04026433d5fc01b6,
  0x2bf28007806e378019e0278a400282b260c006c080008b08000c50fcc2500e008010210811fc800609bc08005872be08001e46da24003608002f53f189080200530b0000a0db4bc000608053db02dff080620801ab10d561c80180805387002b048078080333500c7ac806a0298c8000608039bb0005c480d24d7be8027621594c001402d9640060080615500265c8016300ca8005c8a34100064b529d80392742ab40202081e67f000540800202185c0012080006d03a2b88052080139f0144b480261e1f280030080227f001888800a082cfd100012c801e100006b15a338808a022c8c000e2b5f680088337f08009812b498002203cda4004a0802333013430817408001cf3e456883601b896800040800f4d07ea80801a077f3c001c08034c900d53c80060800af1005868801a0800f4f0019ac8064207edc008a,
  0x8001e70f4680803008009e3020ee0800c0801f8511047880088a99b80072352f04006a6d3440001403f458009602da6400c615cc20010604d364000208881e10000d0800c03467800ba029b1c0046080007f8671f880302e3968000e080df4b0001b4802e4c90e0007e17ff7c001a080032908e21081fe0270c400de0a0f75500000880100890f2f0000d885b80800139080014b0169c9002008001bb036e3880540f3a0000b8080141b0b93d0802408005d5387ac8801e080139300bf4c80ce039b30001003db30001408007f700c238801c086e5c1000030805c080416b02c7b8801608001af01bec4802a03c3180014096c69300001080040f655800420a90d4900000c8030081c0fd000e7c80b608018df15bb8880a0025d88009c0807f15013ec0812008002330a5d80800e19cf64001208035dd00334080120803c4303656c805a0801777001e088126088e1c047a,
  0x49e790000c1e81b80040080094f012af880204e8a68001208000fb13504480220800ae5012c308014050e1800120800e1d0087dc801892576c007808005114196d480a02e64ac00ba0833151000870803c08061090084a88032044a34006c080141b02cb34810808010bb002d44817e08040b700855081520218d40156035ba003f6112d0c006422e114000608007f70336608030083ac43000180803208017950037fc801c08005ad672ce4803c73709400140800083050ce4801641e0f800ec05d8c00024aae1f800ba109a8c001201c9a00022ce1edc004208016f9006c78806063232800060851f7f00003c803e08076f10003d0817e0801ab90746dc816217c9d000cc080010704252880a808000f10802c88134080a98b0001c082c805325001e8710960004008000df13d160803001b30000140801445012ea880180800829040fa88094,
  0x1cf64001e12c4f000520809743002454800e0801ec5002510800a080138102dd1480b00800e75043814813e08004eb00a760816c08002e31a638880bac53f7c000e03b4b8000a082856d0000cc803e1a3ba8001208169f100076480160800013080001d12b2090006080025107aae48012278f28008c80deb00034782c88001408005d10035c080640801b2f123d3880d409d3615000010801605270400cc3d1afc02cc08025cf005b3c81ea0800751002520800803d01001d47363d8003008052a500056880483b17a8001246ebcc00220808ca7013170801427e8d8000a080122924bfdc8048080032b00b76c8006847218005a0800115080014b23ed95008a08006f722ea508032090589500002c80468299800038085f28d00025080242e03880226080bf4d00945c81f80801bd900192c826a878388036c395820000c086606b000078800e0713140006080038b03b9208048,
  0x978d3c002ab1e51800d60223140012080413f0076c8806008005b360e0e88014080090507c90080280b5470003608256f900024c80260800aa946f4388030ad3398001804ef5800483e1a88005e08025f70127d4807e04ec600030080222b01c2c080ce0803be301bab481420811d3b00096080da08a88c0202cba108000c7fa55000380802beb0222e0805408004b146344880d00cfc780206091eec01f60801f1b170820803e02483c001015bdb400d2081a4fd001c2080e00801c8b001ba0800601bf1c009a0805b67000de0808608000a712b9448036081e7eb000d788016040974007808008dd0d5a8c803208018130c8588804e02ab3c03d20c6818007808096d1002eb8800401bab00012080d27f00045c804e08002570568b0800c03001800022aaa14003c4cd42c00100d3a7c00ea080235900acc883c0c551b8000e,
  0x800d550114b0809060acd0002e0801475006d8c807208061390003908006a169340036a6690800380b4a8c7000008800a0803b53012294805a08011a5003e40804228dafc004a08020ff001328811e6b621400f0d2567c0404080b3090012c4806408004eb00428480200800f315d3004800a08006418a3888803606186c001808000837ef864806699f48000080805e6900c790802a358cfc002a01dc08004c0800b651b4050805c08000e908004e1020b49019c080052700dbc082c425cf38000c0c76e00020080c95300586080046c3048001ab648e4000a07ed50010e081cb0d0011ac804408000950800265044a75001003b4540038082f075000af4800a09e658004a0803e650040fc80520800107069690808008007db00239080de0800ceb01697c80fc082e9ab00040c8264080128f05c494802e080079f094ae880c8081c0d50000c88340301c3800563178fc002e08000df0800233024de1004a,
  0x800337025584828826e92c004e1be62800020804d6b01b3dc809a080037108008e10042f100622694ac0030086f6310000dc8030512c54003c080011906ea44800aa285200024d45428001408041e700ffb0802e0807295004ac48002080285b004610801608000ef00f9cc802c127bac0048080067900337c80a224a2b802b00fb0b80068080321707412881e40808641007740801e0ed564004208002ab03c900802c080363700c33880820218c400b4024bac00680803191001f84806c080586d001f54800c08001b701937c803a1bb1d80098305678003c08001a5075e2080345bba98000e0630bc00900690ac006408019fd007f7480bc06d4fc00ac0804f6d004fd4804408001bb03005c8028069384026a080002b080017b65953900d4518dd002ee2e375400121e289000222935bc002008016b5008104802e02f2b0018e043fac0042,
  0x21e1fc008008003f505c62482500800445006c0c8266022fa000600807255000320801c12a068002008058c700368880161000257013d4c8012293e98003006bda80024080b3f9000b1080146654580012bc3404003408080c90001bc80500256240102080ecbf004bb8830408004931755308038390760001e097f97500001480cc2047e4001008003fb006fcc802c080e749002e0c80129ce1b0001008d1b0003c080232f011fe8802a07f65c00e401de14011002a90400b408395c300006481ae082e3a50003488066080132700255c80080857cd900026c80040804bd901d4b4802c24652c004203731800580800c7700220880022ffdec00766a7538002408001c901599081080800c41179be081ce080017500f444817c0a2e0c002e08016450130b0801e0801a11040524802008192bb000dc480580804e91000384813e05f238001a080023b00f04c81c0,
  0x800b9b0052ec802c08064390010e4804e29bc88005808129e50000d88068099208004e0804135006be48034080121f00339c8012080004331218080300766e0001e08001cdc6693c801808694310000548002080016156e8b0805e080247d010e24803c081e1c0050080205f002324801e17ff6000183762b00010080630d000570800208003710b72b48034089244003802801c005a08017c90037c080a221634402b00806a9100fb4c83b0080013767537480280800dfd00a824802408016db00360c802a082134d000e10800e0d840c00760800bb9a1e60880740817600040080032b00a020800c0eb008002c15cd30001008f7789000030804408c5cd1000038803c031250000a0800025088c44808008008a5d7a8fc801c08005cf1ce534804a09875000fabb99bc018201a638002261d4e4002608002410fd688803c025850000c0803c8501c79881900807159000eb881b6,
  0x3e0f1c00480736d400200802467000824801e0803623003cf8803a0839e750000cc800c05b29c00080c6c2c003acd9a880054080062300bfa08014080044f048848801c08000df1ab68080380f3dd000d216e614016c3919740006060e58036c0803d19055e90836c08000136b65988090128b3800080800959092ea8801e057dcc0012030728001608006a300341480302809740062080cd09002e48802409d8d8300001080360c09cdf00000480240800e7d02c2dc8024080008308001cd01c4e5003608011fb02ba18804008085510097088032b1b39c0004080017b025bb48038b256dc0024081911500126480dc0870e83000084807458681c00e4080094302180c800c41c8b4005410cf3c006a080002f2d45d882f0080009d8b6928802e0800ae7009bf48042080281b00b80880241ecc6001380823a310003f0832cc4abb800043956d00018466f200042,
  0x802d4d0168408040131ac0002a02808c00080807105009004800c081d60b0014b4806c0803847000674802e080035b103ef0807808001b700972080c6080274d0015fc802608004c100b5b8802a0800a856f3e3c8048080153d00110c8046031fc80008080161b0021f88102080189d03f5d48094080413b01cbcc800e0800067080055d039c81008a3f389c001c09f8ac016e39fca800180382380002104a14007c5a5844003808008c305e844801202cd38002a0801327017cb4807849a8cc001208006cd080074f00283100280800a8100fa2080020d6c5400cc0bcca40118080654d022e54840a01c90000d283326c00060801c8d0bba50801c08a8e8002612d964006608000e3080035f03b001003a4bfb7c00a80807cdb0002ac802c080a7650012f4800a1026f0018801dd40009c08039af0010188036080d4e300077c80461271700018026ee0001ab1e6cc00c4,
  0x8003b900f5c880461b1e6c001808000bf02fdcc80088092cc004c5bb39c041a08000c508000df08376102e808004c10546908044080084101dfd8802a273bbc001208002770c6e308058100009d386be08014080a5970005188024089d2910000b080040801d710409688092048c940042081b2a5000280801e080048100b5048030d8040c000c01fb44002a0800ed12091988034c7da90006c0690d8005c0dd78000242b03b8002803955801a4080b01b0005a080a2244cec0002080896300699880540311b0000636280400065a4718005a135d9400584b4e54001a0f4300003c081c5a30006088024162740003c080038b02c5d880280424c800f2080adc017e080098f003b28851e080022d03da748006627730005a086b43500006480160876b89000030803c080006103319880320828c6d0008bc800c1aebbc0010058c14000e,
  0x80373f0138c880a008004cd0120d8801202727c000e08269bd0000e88072080013701c3ac80420a06d0008a81894400a066191400060800cb50050d08038080b327006e80803a03eebc011a0800067052f98803602a18c0006080020b0223e080180854f370001508050080a8a90001d080400f6150023003bc300028083ca00516082107100057c80260800a81004f78802a08005953410cc802208013570075f0803608001df00cdec801208000832cb8c0802a53ac840030080158f00cbac801e080594501c4d0806808001c1080049d025001002208041b7002e5c800e080485903b26080129acd240028080189b0c2844806e1c3810009032c450000a08007510532448054080215b0998948038080078b00a4b4803a0801343323d3080740804483000d28802408009eb007e2080600801a2f000e60807008000c70e64c0801eb7162c004e08008bd0056b8802a4e7134035402fdfc0008080187f0042448012,
  0x80d57700356c809c66abc4000c1601d4001e08003a1033b0880160805ced00462c801a051cb8000a028af4000c080145936e37c806808d9bc00040805fcf000a2c80c2080031d0678a0802e08001cf017754801a26a7d0001c038b9801400801a7b0018f880d808004ff03ec1880c0080003d1af248870002215800061f60740074080f4ed0007248010106fbc003e080144d00297880100800c41002838808608002bd014cd4800c08005030064fc80240800e5d070094804008010bb07422c805a092d8bb00001880420805e6900137480a20e841000bc0807b770004d8801c080002f08001370deba100720a07e4100000c80240807b19001044800c05166c00d408005e70b6f74803c080780700fc4c80480800709bb9b0480303ea76c003418abe4013a0438d0006639484c04240800905aceaa480dadcd4c8012c0ee3700010087044700015080260801127000ee480582ea2d4003e,
  0x12b3c8001e359794015a080c28001e0800a1300c33c800c083528500075c801a08021410025f0802e08da251000054801aa955600004077a78002603949c00c4097b39d000024848808ef0400ca083701b0001e08002080b131000194809610a3f0004c05293800680598b802a6080006d080008987e63d403a0e91180114833ca0001a08039cd00ab2c801e4b7d50003408003fb0a9a288060080276b0fdf08802a0d7d0c002601eb48000408000ad303a20801408112ed0024e8808e0efba4004408306a90000f48046084ff5d00004880380807e61017038800c08002dd008c00807699765c0074080ede5003c4c802e08029a1000690803608298b7000114807e2244a8001209fb7c022ad98290004c08fe68000c0803d43004ec08062baefd40178095f64041a054a6801c26113dc001e09451800440808fb3007e70801e,
  0x28bc9400720802f810007c083660267bc000a08136130017a08048080c3e300105080120801181200d9c805a0872ceb00004880300250f8005a02d8ac00500808a7900544c80160811cf500130880200462e8006a08001df01d7cc83c89ca55c01ce08216800127f2e24005a03928000040848c3b0000a88006816894000e0823a430000b0806a2fd15c00d8074c4c02ae0800c9d006590817408194210018b8800a0838c410001448012080006d043ad080020800581015f6480160386a0000e2876a400420b8b800040035d000018020d30001e02cab4000c096330f0000248006021570004a09302c000a080440900112881c802d7f802480800aa901fd1882046b1f20004008001cf055b60801405ef1800540802cef01a3f0802808000c72a660080022ff0bc0018080159b13a75c802e02d2d0007208032f90004d48032,
  0x804eb50006448196080260b0007c8806048d2180410261c8800760800aab0adbd480aa5e13a800244d23f00024037e0800ae08008a568e7a48016080000d080046918d081001253ca6c00380802ff50a44ec80180800e9b0039dc805208bb7800c20804cf300e93c80400abe7c001e080055d011bf8803c06d0e000720801ddb0c261c80f6080110b019470804a0800c6d05d2bc801c080211306e60480e60800d4f0b9cf880480a01d610000088490080221b00a93880120802d1d00098480d4080013d12003480280805cc9001554800c216a5c001a08003df0cd7e08022085e1990000e480440800c6102092c80ac080092f079c2c8182042e08000c080023305fe60801608004b1003f24811608027370008988004080295d0009c0801204848c000204a6d8003a08001b70d58c480a82054f400c60805a2901f5d881460721fc00580836f6d00009c8026080055100e7408012080dd870006148004208d640038,
  0x4d330c0018080b63900040c80a60801381001c20803e25bfa4000c0800f5300a52c8018080c2e30045a4811a04332800580802c4100811880329300a4000c081a70d000cbc802a119f98003c08002ab0e4050801c082e927000348803c1ad9c0004e0800805b2aff480860838d9500005880a209df54003a080003d16dd6080120800067080010d10dde500121252f800380adb08d000008806a08004a3b0e4c48032080172727ba5080543cba8800400c37c8002a0809d9f0003fc82b203f390024ecfb9e4001c0802089035de480860800b7b003970800a5e668c004401f34c003608000c7080020902c2790012038f84001206f8600190049d4000ea09675c012008005b301ac7c80329121d8008e080006b080024103d6150062080108702747880640833fad0000608024051fa80014080028712c79080887b22e0001a080009708002ab02254d0012080139f005048804c0ba3900026,
  0xbe03c00f408006a1002ebc80b4a3d5740176080181d002d088048080136d07d07880460866dc00200801763168c74807e080366b01b3b080de02b5340034080025902d33c800c08060bb004bfc801e08000e308001a513b3d901026eed7c003860f934000c080510d0037648036080856f0055c0805407391800b408044a5012a90807c0800b57362688813e0c37bc013a08010a553ec78823e0beecc013a0801723070d08801c0801003143160803608005ad00bb74807803729c00da0808ee7001d3080c02dab5000ba3bf4d4003008094b5000a8481ae09af20001a080826f00187c807e08430270004108046308e140014021c8c00181ccc5400404e1854003e087771900005080a0553e30003c08000b3abe118801240a8a401620816ae300075080623b5d6c0040080cc4100177c8114080083fc6f534800c080d98100180c806208d82e1000028816627f86403e0,
  0x46fe04008a5802d0001e0800ec305ceb4800a1ead40006208e5d270000648064031bb4001e1116d803560ed07c00601195540028080139d004ca485f0080062b00427c8028358644000c08013ff09a3a4802002251c003c0803637003884800602b6100028080001f08006850f3a21002c0806b050022b8808813b7080014046910001608115450045b480085946ec00160800d87184f388006cf174c00360337500002039254000a08004b1069d68801e0821a2b0003e481f227e8c801be08001eb76f8148006b6ec100060080246b0092908054080124700aa6880040800c9d00174080182744700002bc443c0060080015126fad480a8081bc9b000bec80840800c892ca7cc809a080085906ce408120bcb68003c85144b0000c080850d002728801c321720002a0800751003e0480123017b80026080a7c900112c8006080164f0012508006,
  0x800b230c39488014080277300c4a0803a08193a5001af480200c626fd00000480940806f9d006c84800e044288000a08003c7047cc4804437556c001e08a83c5000070800c11c1b8003c080829300f940800a02bc2c001408ebb9d00002c801e025df80006428dbc001c0800b290076ec808421e10c000208007ed0a4a288012c7f114002a3b3980004e20b46c00400907d4001a08884e30000508022080055d03837c801a08008dd0860d8802a5158e4002a08020a10468508006080c1c3000334805208000c5080010f040621005608215590001248084d15dbc05260802f830007e0800c08003130134e8805c21671000060824c3d0002b4800c080107b00896c8030d87d240040080081500a2fc80060643800060080048b0039c0806e0942aef00002c805a080157d012fb0806a0800a490017ac802a0800823a154b8800c02ef5000061000083481c8c8018243abc0086a654d80042,
  0x8195e000306c8900000430c318008603e7440016080003d057e4080144a2bf800480807dd50007788012080de7d00256c804879d2940010353ab4005608708bb000068803c081ce8b000130802808001f33b7b40801a08002d714ee5c800408000670429cc804a0800f470d35b08078080078d88e1008268195090035c0348e8032810000c706e41880d809fa0d5000018800ed34054004843c21c00220801327007de8802a08000e90106bc803008010bb2a76ec802c08003d119b17c8010080510b01301480360800a6f00165080060561fc002424feac0026459f1000304b3c5000660440b400241f01740022340128001208054d1001d4c800e0807a590034d88162080862f0013cc80060802029012878806a0800065030e94808027887c003c080023b2f090c803607a69002560800ad900882c82820801f01061c20849208011830ff02480205f19f4003a,
  0x31c00009a082376500011480500800dc7001f64800c0801e8f001e8c803058cabc00241647f4004c080d35500012c802c0800463019844811e0800259010a408002072a54003a08001cf8ad428809008728801f407d44002b832839002caa3e2fc01202783d4001c030f840018a9565400384997ec001602899800ba080092b0158dc800e0800fa10b0618801008010c1140478801e08005cfcfdaf4802401ae74002408018d900e1b4801408002691a0b94808a08011d70016408156dd8de400120801c990ce8308022082a385000204801e080201b0a44f0802008016f7009550804022e810000e5f9f2c0076080037715f79881027b72fc0720080399b00135c80de080227f0103988078b366e800080806fd30079d88028031d88000c029c40001e030a8c00aa670cd0001c97792800500800463034b38802a080021d5064448012,
  0xd860400224b2ec8002a081b88300015c809e08007f7007348807e48519402f8080202905cb14821e080753d00b9f0805808052e5002dc0800e026114004c381fb4009008050770134c480060815ed1000ae0802408000c735872880180801d53037ea8802a9a347c001808381770002dc800844638c001e08011f50d3d98800c08053ff000e00807602dc8400301aa5f40008080009d2d14d4805a1d717000160806ffd0014dc804a080067f0445f0806408009d9076b48802408000c508002dd04b9610014080157f10ac9880940800dff00a4708032080110b0195ac80e244398803800b42a8002a080026b262c7c80340be11c0008080a10f00052c801c08000c10800335067f5d0116070778022c0800065b662e082220463d4005a1aa4c80084080e695003120800803f6b00040149d900062049694000c08004c701d1948004080032b0b1e64801e022d10002c5684f8000c,
  0x254b0001c01be28000c157aa0000608000b508001df1c91ad000237f5d0008a0806079028ce480be08002cf0654008014746a5800364b16fc00587aa45c000c08012cd2194ec806c170904000c7872cc005a08003f100f900802608060f500155c8066086768500015880040283e00054091098003e0807019006c44803c0800e753dbc2c80b4a3da4c00900800d0f11a73c80dc0807c3700246c80360399a807d61f69dc001840ec2c006a1aa948005c0ec6300004740328005608002330450748058094593f00000c80180800581003e4c80780800527002d9c800c0806341012474802413482c0012080b30300157880140acf0000185264f0000c089bf2f0000f88076068eec00120e0088006c03d6b00032080560f014d04801845a8a400160806d31000930805a08009fd0041048044083efc30000bc82940800d2d29c2548060,
  0x133a98007008003fb004008806808003b308005e7004b39004804dfa80048029ee8008a1b6d0400be174cd8000c07a6a0003024e280000e581e540082084cee50002a08206080080f4fe96482da0800ce3004b60806c0804513000f78802a6de0b4003e085bbd1000088801c07b3c0008c40d5b80078081813d0012c8801c114180004a0d12b4004e080049d0802d0805a08037610029bc821001bb5c00220f997800e6050cfc00100309e40020031ef40046080095552db808020080775d00bfc08022080b1f500069c802c081780300016c8034082457b000e048008080024b0097fc807008181d500041480ea09b68801f808008db001998800208439400280800a4901299c809c0219e400c8080035b00de4480a0082d7bd0000b480c8082274b000f8c83d20801d87038dc8805a089bc6f0000a480a2080007f080010d03f70100f060dba00004657eb80014,
  0xc99240012081d3b90000f0806c0804f3f0022c8814c27394002bc08069df00eda88156088128300002483d20800a1f02ef68802619ed4c001e040750007e0b83ec3000004801c0839e110001148066080bb430002108024080088310a298800e0820dc100025480100802ce900459c808a08e403d000018804a27e164003c02bb940006080824f000a408006386ac4002e08000c7513b288086065abc0030081a0ff000a04806608009ef00af6080121a1dfc00460802cad06f7b080d802154000140809947000e088084068c900016991ee4007898e10400f2080085303c9d0858cd1e4e8002623941400240a780c00402fbe5400300864a350000b481925354a000020801c3d0844c4801008028db01359c8012c198d8003203a864000c0800301033a7c80460800b23013fb0803208001b12ad7e4814463e5cc00a00c8afc019802d2f4006e,
  0x8036f70189d4808e0686b8000c0ea3c00018080064900bbb0802055a870003408675770000a880e601bdc403ee0803b7104ee408204067a28000e183f740016b50d1000084f14a000280733b00036d0bf6c000205d560008808005ab0de5d0800e080babf00019480122ba5d00042080089b8350fc807c059f34003e0803c1f028a988078046b8800120812faf0008a480d00803a7901aacc8020614cec002a0818ae1000bb080100397b000301ce2d0003c08026b30a150880ce080047f07bde480b2081c2e500076881340814aad00055085bc08007130056e8802c08001d3009f20800608038c50009948082080191502ecb08050080b4c1000470807008001cf14ebf08014c0d5c8009a4c9644000601aec8000208001b7080058f01a6fd003c53c264001c0326f4000e080109d00104880d006fd9800565aec840036097de00046,
  0x1e639000c00fb4300126086cf0d0000548498080157d255fcc802608027770030888006038b0400340281f4002c0e8e140018048244000408030bf0006e480b40205a4005608000bf0b0110800c03e3c8004e0785740004080136907413c803e0289b8006c0ab580009c081a2730001888298080149f000c1880320255140012080025f019a50803606761c000420dc9c003608000f11e2f1080481d5e60001a0809841004b8c802a080663101a188802a08615c001808014bd001714804c080b69f0004d4806ea0f7e00060080040902c4208070080161b00de00820608045f7040dbc821c08d47df000014801612d6b0006c080d433000348800205555c0016080019100b5988024084b8290003c0802a08214c900107480020801c2700b8e88030080048b003968802408003010c43c08034106a58008acf513c03300826fb3000e04801408001df0d837c8024,
  0x80074f0f7b64802a080e61d000a888004080326301a3d0805007ecd0006a082288300084c801a25d1b800520803fcd019d948024080023307d4e4801422ddbc006008029bf08e9e48028082573f000e648152680320001ecb84bc00820815601000ae080121d4e1c002c0803c4300121c822208007cd004f60835408030d10042e88058619ab8000e080151f00946c801008002f500756c80b461128c003e080683f00071880f60800053080006b2bda5d007c080063d0c9e4c800201da4000100805e21012a2080e4080044f11d4c8802010b2d800460803cdd01e12c80200810327000214802805ad2c0060c889ec0018080017f013b24803c1d135400ba083401b0002a0802c08001b7019858806a080259d0e9e2c80540362c400300267b4006e080009708001c9050871001c0e14c80054080003508000a3058051003e08012af000e6c802e02cda800bc1999a0007c027be8000208010871905ec803a,
  0x8000e912df5880340800c73008400801a902e3c0064ab35c4000e08011d700f5f880dc0800e090013508012080d1d700171c81b0a58eec00365847c000020803c6b01a144805403e21c00720803217000a90800a0804291019be4805c02c344007c080023915c3248206088d2001721a30ac00262230d000780e1dc0019203eb6c0084081857b0022dc80dc088576f00002480bc0801ad707750481480800cb3001af4802c1734ac006008050c9025e2c8034082c6ab000354807808000d32e85f4802a0d9770003608128cf0000e48006081f86100022880060800133080015d0dafad00483caa34003c0dd9f4003208d3097000020806a049ecc009808260810000dc818408004810610a482120ce9900306080055d0cc2ec801c08001af00bff4803e08261fd0000b080060b54540010080142f126d74811c10388c00e208000a70561d8810a8e11c4003464bbdc0050,
  0x800269bb48ec811051659c009408016d302bb248030288c6c0002162b500018080050b05860080a808023b1002d10800a083345b0006848042a3d418009071d678003c884b80000c0805b1f009bb88024080009501cf20814a08002ef00747c808c0807be9000604800a0f9f60003cc4a1a8004403e7e0021c08022310009088250080fdb7000168807a083604300050c80c008009853e923c8004082b4470001148038081207900124c80420812c71001f18800c02fb0000640803d2d002778800c02f6a0002c08007552040c880100619f80096169b2400bca7785c000a08002690deed0800c055308007407e3b001ae46943400187520f401700802c77000754803c0800c5b04eaf4829e798570003c4e508801920801b0500158480c8082368d001184801804cad4005e2cf68801be083164001008070870002dc80b0069974002a,
  0x8001eb01240880f00679f8001e0807d1d0013ec800e0800f0721e1b080100357f000142750d8005208083d50003cc8008080261500800c80ea080062b003b80803029b8e000ee08015bb00bd9c80a40802635004b048028b5041c004a08299650000e8800c081000100320080ac080110505eba8808cc7b8b000600750b0002406b0380028080008b206e6882340801f51171b70852808008e1027a80806e08aaf750000a48004206db4000808021950162ec800a181b180026a5c70c0004733af40074cac8c4002e0800ffb023220801a0894a4002a4480d80064078b1000140801993024d288024081be0002a01b6d400180800047062e548088080006b080051b02a15d00660969c0000208bfe8b000034800a080009d02a8b8818e5069ec009c08032b300ca9c827008055f3020a7c82e20801e6d0921d080ea0800f2500745c80b261d23800080901280046,
  0x80020b0800337025fb1001e080a2af00084c8024789ffc0078081230b0002348014cfc19c000408005c9526e0c805a08027170878b880120849fa30000b4800e08007730fec08806a0807f3d003e1c800e0802ed3000fe88046055bb4001a085f99b000208800a0801625006504805a0800ad9011d00804e268b24001e01c428000c0810a2d0008708044077d8800ac08003a907b75080bc0840d9300008882aa0800f4f030e1c836e26c1980036080712100ec3c804e032c8000ea0816ac300016c806c0810a6f000844806c080b7050070e48004098ef5d00002480240c420c004e08065ff002cd0814408013d9039df88044268400002208025bd0a269c8014081be530019cc8004080006708003f502efbd00ba09270fd00001880ec080c1ff00014080183aa030005a080adf300095c800a0800239b47de8800e19f9040052080122301dcb8802a08000439c28ec80300807589014dfc82582cd1d4028805b764018803956c00be,
  0x800c5b006774801a0815d37001528803a08d9ab300006c81520800277164f90804606b27400180832dbf0003cc80180647f4001808021af002d54801a0800517631720807c1d5bd8000808028bd0617d881f6177f24011050261c01aa10000298da478813e15ee3401fe2d3a40013021de6000260800bc30029cc806422bd5c000c43aba400260800a752b4558800a1fabbc003c08a50cb00003c80ae0ba78000c60800d4f278664802a049fe0002c164678004208003e525befc801e13de2800e41bd240011e0800d030067448024080b9ef00aa3480500800133011f8c8076080849100cbd08044318508027608026c9000c44837e08003350061c0813208057d101203481020ceb7800220de6e4001e156318002a0807af501250480061be298001406adb0008e08eb7ed000054801a0803cdd00aa80806608544ab0001cc803a04e9c00018,
  0x800815425840855208010b118769c82f4080011512811c8012080461300da508028080002f080059f057241000602bb5400240800cf100c864803608021730d9b00801808029c30007b08006284a84000608001af00aa2880300a5b28000208000530c1cb480a20801aa7007970804208114eb002d5c8028080055d007a6480c00800be14530e48066080dded002370808c0800293011f388006dc009c007c10000430667d4804e08017a52503c88030084447f000048800208000ef0132a48012080059901721080480308e001741bc2c80228085ce1900005882201cb078007208013450664bc801412b7ec00062accd000104485f0003008032b70752d08060080289700d830805461c39800b608001150190cc813c0801e2500657c807a08007db0d9e10801608d7bc0026998cf800120802b3100f24480300811a91000e5c80be195318016e76bedc025804ff5c0026080529d028d80801e025a3c00c4,
  0x316ed8000c0802159001410803004dc10002c2450d800540988d8b000010814e87a92c0062080047f0153b0805808008f5011be080147a14780072080b2d30056bc801c080015b01da24803e0cf5e000ba0812e2f00102480960801b9d0a0a8080de08004d5716eac8036081b9790010a880880805921000528801421aca0001e042b44002208001851ef7e0801a0370dc02080800251040e0c803e027260008808006f1111bd0830608010f300978c804821d01401da16368001c2024f2400500ba3f4001e083554f0005e0805410000251ba2c8800c08031c3001d20803a0808eab000f24806c08000a33d42bc801208d0f000023cdbc40034080c11500015c801208017ff027420800e0533fc00308279e40048080083f072f5c80186ede740088081c8d900104480380802c590232e480ac081ed8500009c80560800101053c20808e0800047080038f060e65002c0801b650067c481b6,
  0x800f67065a24804213fe480018080169f1377a8806034a418000201a084009602966800100f0a38018c0800e8f21e16080080805f5d001690801c080b0bf000ac8801408017cb004330801608008cb08c52c80122cbaa0001e08006a376d5a4808c11d24400221af3e8006208005cf2ce48c8456051718037810c77800540800bb70031c0804c1f3128004e39e5440050052bdc002a0b1c8800286358f8000c08000970f86d0807e080094d1890b4807208017f50d8a508012180dbc010208004fd119ef88038034fb8001c08041f90189008030080005308000adbc0ca1001211c4e40066102ed0001e0800a855f87dc801e08022850e3d7880300800233017ad8802a081b1c30003fc8008081646b001a24802a0831edf000460805e0816a8900087c80e4080002b402a44837208002590305b8804a72463c0072080010f1ff9c081d803fd5000b008057890100908064,
  0x88064015a0ea0a8001204ad3c004e0796f80084acff500012080037304e71480b40800b23b0ca0c80aa0800355007850801e0611fc003c08018f500e36c805e684000008a29c88c035c080b28b0001b4829a08002cf870d00813604224c00480802a8b04949480180801ad7029db4801a0801d870cca60804608000350e36ac802a08019db160740805c080125f0047788004070200003231387c018608018370062b080c4096a08001208006fb00f204805005ce6c004e08006fd069cf88072103b4c00e2080010f08001371d1f01000e244dec0028195bc400304858ec015208005570090b08520080099b01d130806001fe90007201d7b4001a08016a901e178800a951114009cd5ce0400140800ddb00979c819e080098522ea28800c1b93b0002234d0f4001a08000a3080023914c919000c05b8a00016080175d010e54802608001df007b088016,
  0x8003014e3ff4808e30033001aa0206f4001808002f907db14801a09fa5c9000008802e05b104001e0ac92000420800d8b144204800c08002d70050048044080222b0009c4810e5aa0a000520681540014080037101207c824608032ad000608804e05921c00dcad601c00240804ec10346ec803e0800b150230f0801c0c33780024080047f0095d0804e08002a50ec8bc814002a7b400a20800a97067e70824c08074150070e8801601d124002c219c5c0022118530004e080002508bb3c8014080c5410011e4801c20b08c00060a43b80036101484007808092c5000a748248082e7c02c4080253d001cfc81386b9a4c0028055fbc00120800125022fb0800808015110277c0800c0800edb00665880280800a9f024108804844956800120800ab51239b4807a261b30004cbb7f28006e0f3bd4000a080025f010ed880540800cb304c500801a,
  0xa1037c00060eb7a000a482dd58000c05e84000a00800b2d0a6200801858161000380801307018fe0800608597b900006480300801369026474800c0b6d1400186c580c007e08056230016d0800c0ac496100000880060800c0700296c801008003f50060e480080810c8700019c801208000530800277133199005a0eaa9c00dc08006471910f480fc0800ce3022bcc80f6080090522d92880060973dd900000c8032080092507e5d88042052c9c004e0273680024080385f0006d080368a366400725a07c0002a080dae7000124800608006a308dc20804008002cf0458a080ce08002bd047f2c8048049294007e0e0918028239d58c00180c54efb000004813608060e902149880ae082fec30000cc800603c330002401fd8800080800ed50109b8803c0802507000a6081361a0d3c001e08295f1000138800c08034af020b2080980808dd300abd0806402c8680032145b44015c,
  0x9b6358000e0803dc101b34c801e0ad170001608002f500a2b4800808324c5000134802a080310300ac608030b8d78000420804193000af480160801a030ab450804a2251c4001c0800191080023b01f8fd006e0803cf10044d880241001e000240800e09200618801e58bf04000a08035bf00709880e408000f101758081aca4efe80154216d80006e080394d00107c819e370f18034208005ab038e5480540b7014004c0801cf902aeac805a08005bf676d70809c08006550462d8802c0426a0001e0801ce1004684801001d1fc00500837ec00180ceb4c001e0833875000508800c08015bb0195a0801608006531596fc80966b14680024080023b8e6bc0802aa9a574003268ac68000a0800a39007134803c080017500b5a480080598fc004c06288c0018029724016e15c3a80114080004714532081740807c07000c4884c2080308501719c80320801349001c708052,
  0x977450005e75ca5c001e0a87f800aa08089810002a48010087256300006c8014081ffc300007c802a08000711386e8804e08daacb0000348052080013901f428803212974c00040800335005f4c80380800aa902a29c815c119ef400341b0c9c00ea0800359080044300b419021808047fb014258808208008a54883ac8398023bf4000a5852a00012080d99100518480e611fd7000360866b810000c4800608002d79eecb880540981b85000010801c980aa8006608184270003248066080063d4de380804408075890009e880a02189880048080006b02a0188012081009700081c8092080af43002560802a1c8e3c0016041ee000d46b2438003645bca4000608000950562408004080029501c5d88038544ce8001c822a50003808006b91bc0e08066080047f009b148040bfa03c03740c75fd3000004804c1c19f400ba4f8c60058e8af204005a151dd00024,
  0x644df005c43770e80044611ec0000a257a6c001208013370025f8804a1ebfd400300ac6940006c2e2680060049b58003008009a9001e88809c08cbf00042091227900001c8006080f6cb0006e08052c1ffec000c0c14c401b60802c17003af8809e080060d707b6480be0800abd21ad40803208009f5005ce4803608f830003a12c45c0008080042d60bbfc80180825f930000f48012407408003cb91ce000120806d27005e9c801c08011a7035dfc8038054e54008a44cfc00016527a3c00b0081b67900008c80580828b170002ac8068080a2d1004124802ab745e0004c193f98003258bac400ca414b7000fc0801d870079f881e808d435300003880b40531e0046871075000300cea100010088003b0001508030080051b011a9080a80358e00036080332b02d6fc80c2080013d080018503613100280800f0b00222080c8,
  0x8028d90033f8821c61d7b000b408165f7000a188024182120001e19450c0048085950d00008c801cb1b8d4003c08028f700f0fc806008010790012cc8044080c6650020ec804203f6b8003408003c70d04d0853c604b6800ac080003b2e42e08024080089b023508804a09440f500002c804c047274002453c8ec001e48646800900d7fb800c0080059500a66880360806c19014cf4806c0800cb931cb54801a039d30001e44f53c0028312ffc001e265398005a03e754002a080d405000b40802a0209ac003210b3e8000657797c01808340ec002e08038710352e0800c3006d8000c78c6300002080023b0800257009d9d00183b7e4400060800277249610806a0802a010016bc80e008018b9037b1c807e0802ce900c620808202538c000e08007cd258400801c08063f5002808802a0fa6140056080118305d638805847ddc801a4,
  0xe8928002208068bd01af64806e080099b0033088042187724002e3902e8006e080e683000a54806c02df04002e0c82c8002003e198001c0800f470022e0804a0813c7900013c801e1a3710008e06795c010a0806f11010220800c08008dd00374881f601f1f4005a40f2a8006cd7f9d0002a082bae9000bdc805491f59c0032092e8b7000010802a0328ac008209fa38002a0800713003b1c840e080018d242778800e454b44000616d8c0001e0df82c00300807217007ed4802445fd0400041eab3c004243ad3000380370a0001c0800425019368801802863800201588d8019611cfc40336088b601000060808c042c3800c40800287017880802c080438d001b38801c0801b7f000a508014081aaf70000c88072081b4d30001fc801001b9540036054198008cd77ac0009a080911300ff8480c2,
  0x800377413700802c08002ab13d8b8801e0816849000544805e080453100d350802a08033a30587dc800297806800160800089133c44801208004090634c8810208003a900b70c8036080201101aad88042055d3401c217f0700008246e80002417f2a800100545880030024828001e023e8c003c0800f3103e694819208001c108002650320a105e803cf30000608007d3089fdc825208020c3040aa08014082156f0000e8800604bdcc007008079b7000b0480200800a67b337a480480a5acc00360802ba5042cd0801e8a3e44003408000c508000d3015e65002c082cd11000bec805e080006708000711e3ac9000e084407b0002b4801e080d7bd000d0080b40805e7500594880480b3de8004e080062f07676c800c080c3b50026a480463a31e8001439de20002407e518008438f1b000c47ff068002c0801c3d1e851080120241e400343bfcdc0362095b60002ab84c140012,
  0x50cebc00786dacc40174081462900120c8194719f24006a0800067145a28800c629e8000a2082fbc700027c8152080060700837881c00804f09000348803608000e508000e90cc8f50008403f64002e08277ed0000c080140802d0700a928801809f7e800640a146000140801cb50012f880ac0800047730020801802b0b000600801f750401d08026100026904d834804208010250012e080640800685005bf880ba02609400aa0800ed500553080ae0819ad5001ba480068166c80046107ba4004408a1cd700001c812a080002b38b080800c0801c090b6e088048080563301120880380806a3d01272885dc8e1cf0006c02964800ba0820d11000094801c30513c00140803b4500f7ac801c2d1d4c00087eca4c005e0800a49969900801a0801a5101c9f48052463458001e080009708000a303f0fd409608000590800239175d410030080049318bca08036080025764d15480060800ec30015d8803208551890000c48142,
  0x8002590298108220080134302211080a80801697237f60803e01d9cc00184255dc008205e4d000a40804b0b020e58801e0800a9f164e2480760800503021840808622abe4002208000430417f0804216aebc00080802b4b00070c801c15d164000802d95c00520842b050004b0800c0800c7300e7a8801e0805f09000f0c80126d5d08000e08045e300451480589682ec00320708e80034068820001208005273617f4804804e2c4015008003370800359018bdd00de046e3000a8080010107440080fe080045d58bb2c820e08007d328075880c81ebe280148a2d36800180801a1703a12880240800eb9001110807a0800c1100e3e48058068fac003803ae7c00360803df300ddb0805a08014e302433480a60800125c90c908038080009d08e8a080a8080060d0a4030801e0803d0d00092c801e08072ef003b98804c080051b004e0081580a2159300001080d208021490e7f5c802e085d9a70000908072,
  0x13e1200024080009513d418811008004bd00855880460810ba90002dc80125f6a180026035924002e029ca0000e7be23c0004082c09b000a2c8012082282900025880b4245c70004409a73800341000005b6d00080625e9ab40022080015b1a8968801239cf9c006e0800119013ee8804e08130910003dc80e83f6aec04fe08018430010b0801808000a708bda08024080178d017808802a080279d04950c801e02afa802a0200b68018c08006d9033e70803643af7c000225b9400024080e6390007a8805a0800943008b4c802a08013d90f3b5080240804f250081b8800c08069b5001270805208001af5c58e4802608020fb003f2080160527640020080b8f7000a048018082715b00032c800c0801163003cdc801e149a10003a08046c7000f54800e080011901e7a080100800c77002280801a0800503184dbc802e08013570db51080120801efd0017648056080154900332083f602faa400a2,
  0x803091000714800808ffb4d00001c80c4081956b00078c800c080010704c0a4802a2da6b0003808004eb06cc80802a075364004808002831c9c84804208003f549935881800800eb9006aa883a808007450443c8820408092030003408010049020003c0801d7500697880ea08018df0186cc8038608e34004608000a7055848809044e728001a08071d1002bfc8012080011b00ce60800a080031307f26c80241ebab4004a076c10002a080260b01eba480120ec0a800881400b80054a227c0005a3eb914005408012fd00159c8012341ac00066083219b0002f480200809e3b00700c803a080aee900024080780d1c10000608022e50101c4803e0800a7f0368f8808e0dd37c018e66edb0031e02cdac01140829e1300005c802e08005d10f13b0802022b9d0001e97379c00461469e80002084bc6b000364807c08004094ab494809208000d303d31880181bafb8004c,
  0x8da2c023a03bbc8014c08022bd0277d085140800dd3091278805a08025bd02a45c8012103bf000140800241013f8880b20800851014ea4801e08008ad17dd088060080992900dcf8802c08008f5002fb0800c080067f23e088802a08107530001948006050a38001e02a07400ac08073570005648012080906d000540800c08001eb106008802a080193107779c800608004bd003ca88014114260001008128e1002e80801a080178d0051a48070094bdcf00000c807451973c0028094e9c003206dd90000c021688001602c3f4005c733f6c04a20e00100044080164f0023a8808415130000ac85df8801700261380046055014002a2552580012081dcab00038480aa08014a1003430802a0800241b78f84804e0801237001180800c137308001c0802c2f004a1080540754c80014228b60004246f4740066080187713b590800a08000951d1abc8084,
  0x8c4300024080156b001de8802a080128f1447a480440801cf305cf3c8004273c3c0062041140000c029a28001c0800337041550803c08044ad010ab880480801faf005f888024086903b00006080325906540022080327b003df8800808011ab226348802a0800eb700810480120807825000370805418d5e8001202b474001c080da2900396c80020800fad04cfa880b405630000125b398400160805c2900d470805a166adc0104cbfbcc02dc917504043605f250005c49c0d80010037b18005a0c7efc005c08005cf003b3c803a08042190144d8800234f8bc0052080649300fab0801a35a764000431d424000e027c9800483cf1b8012c08000c708a4d0804e765614000a0800a3d39df80803808002f9005c50802e083e0110003fc804408001b1008bfc8028080840500024c8060073b24001e080025110ce60800e02c69c0034,
  0x80004f133218803e045934007077c55c00320800151018aa880700819eeb0021a8804469694000240870f8003c0a720000b808000c5080014b01c7d100ce12c77c008e0800d2b39ded8806245e56c004c080013701329c80c87657fc01e408003ad0571ec81e6080144501ff3883840288f00006026e44005c0800dfd001354804e03e530000c936e180012665b84003c4062bc00b208007cd004f6880de085f43100003c80120801eef003948809608013d5019764800e080d117000130802408000e336ae88805e0c4c74006241a02801f8080204d00bca8803c243580000601bbd4001c0a173c006e080026500eea080b808000c708006110177310648576660003e93368c00280a473c00f80801e1302ac4c800a08006655b9410804e08014a1004c7480145c426c000a59f38800247f7910001e05523c00920800515448f908070,
  0x800f5b3f04ec800e080009707d548805e080483d002d2480240b105400840821905000294803c635de4000208001b1080035b02aec100581f4eb0000e08113270016b480600800da303c154800a7c39e001ee08059f5004ef483de0801fe7000ce8804c16a490005a0843bad0000b4804e0449a0002001b3a00094080402b01cf0881a61b7ccc013e0800ce304fbd08078080246b01d0008016080101f369b4c8032036970001608194db0011f48092080bd8b005c20807c10b018001201d04c006c86e4640018080cd3f004fd48030038f7c000208e55530000388088080013d5f9508803c3fb670012808004cf8a0040818c0b15f800ae08005290041d480106c5d5401444103c400ea0b3fd000842d10680048035148002acb049c002403b5ec001208022730008b88140032d28009a080fc430001bc80e4081c7b700102c80620800edb004b588028,
  0x80e807000318811008009f500908881c6086128b000084809e080014b01580080ac0800bcf071a18819a08032f9013e6480225225d000060800e8f002c6480083333dc008208007f7001fb0805008016d3003470801c080332b001158809e080100305912c80420af9c95000008815071aef800520814651000264803808004ff2571ac804808001af0a1be480700414e4002a0fa20000368e8a2c001e089da6b0000188096099075900000c803c054354010804163400320800b2d002b4081740823fb100009881540801d7d0239d0801e080069d172e5483e608016b507728880240803463000f20803408000833417788032080ea85001acc800a080098507c380801206072c00aa0800515105308802e0801475002844800e0a8df000a007b030003206e38c00ca2164980072052d4c014608010851cc3488130074718005a51d44c0030080005303ce6480140801ae300c8fc8010080078d0020c48024,
  0x808f5300027c80ae15baf00074d3c8f8001008010030513d8806610000970ec67c82060803d73000cd081c0080268301be10801a09c3dc009a080082703d8a8803e05c29c00b20803e41001a88800c08000c5021ed0800201fc6400d0082f19500012c802a0834c3f000048800808784730000c880280805e27013a8880140800fd9019c3080fc080125f0019d880c051d928003a16eb34016a08002390ad5908028080037186184080ce5a81c402620800053080008303066100de1e0cfc01646dcab40178081dcf30015b480268405e0002e33cb64001e080224b0106c8800e08002dd08002ef007a0d00100802753001524804a3d0f7800060800a8500dcf48060080001f080009d12a99d009a72bd1801ec080003d080012512c961002696f0f4000c01d204000a07807800262de2940036080094302e3d080a8ba202000b21b5fdc00320800abd00d47880a614ff940012080028d0196088060,
  0xd7788008216727400480800125080018d0fad1d04fa07fd90002e080acf9000bdc8024080156b1841c4800e0412900018080006776f220805a6402ec000413f50c002008051490019c481360800fa72bbf18806206cc1c00d0080083f001cd4807a5a57a0004207aa6400ac240144000c02892c001a0772280048472b8800a208118fd00205c81980804a1d00d91c800a2837a000960801945001914800c071a3c002a08000bf080052701dc89001e195ef400501842c40042217ac800700803b5f033dc8809e0800b890409ac8016551a600182083928900014c802208031f7001cf8808020000054fc448822802061802b00801aab002b9880324af54c000a97ec3000120888327000054800e08006bb0024508060197ed000640800a7f00fdf8804208101f500023480060b2db800440abf70005a0c12340172082f2a50001088006,
  0xdc04c024c8fd154004608000d3080023908b2790014080011b01fba080a0082ff4d0000608002d1672c00240800fa700328c803408005ab179f3480260806d3100abe0803a082a52f0000fc8216080066500fd808212b6c6bc000a0940a0d000018803808006b900635880060818067000a4c8060080bc0300094c8058409adc000e01e040000c5eed58004076f8a8004208207fd00134480860811e930017d880480800185038ba88040080a2bb000318828e027e7c002a031128019208002dd1db374825408e844700002c80a00800fd3180abc8146c70a0000f60800f4f02ab0c801e0810e1d000848801246ab3c004029eca4001e0802da101ce4880086215d80018080a3e700df28811808009adc0acc8803c0fcc30001e080546d00393c8062080243d0d93d0801e0dbb6c009c13d984000408026050158ac80501fc6f4002e0800a75029538806649992c00660801b3700150081f4,
  0x808a7900060c8020209be40058bcf154005008004934ad19c8016080169f013308802a03bfdc00800800dfd0067fc8012987ca001ea02be24035408198bf00155482c64306e8017e0800a4900a65c807408018c7209ecc807008005bf067a3480361db45800180974b8000207b034001e080044f046f78800419a4f0000608005994f08e48002c8176000966fd5d40012081d3dd0018108030080051700a6d0802a080016106ddbc801c0f858c006e08469670000e88040990ca80044080de97000640805855fbf00192080032b01a6948008859cac0024080328d00409480c608054f700398880120802a6d08fd2c802a0a94f000285775c000260800593002fe4804e085da8006a02895c03a80800fb3439a7c800e0804643015f3880240800a130241d0807c038718005603b024001208aa035000068802408047bf000740805e040c8c00ec,
  0xc06a1b00000481f06cb28c000e08006552917f0803428b1f800200ff5080024080119b0ecfc08010080122b3766e080802f1fe0007e080fbc01900d40ac00068df738001adbe5ac0034080187722be6480960801ecb199cb08044080089f0548088046084c1390000b480140850340022089eb0006e75f7dc00100800d79001a0480f2080296500949080b4091fd8001608003710e124c804a12baf80046080fef300048c800e08021b30008008198081146100019085d6083337d0001dc80282db67c001a1428a0010c1440a80054080055100a260802454f7c800182da308001e080018d01a154805008000b308000e306898d0052071f88003c1269f0000e08014990014ec8004089f6250000cc801a073408004608032c906d104800608001b70dd88080b0dadd6000a008004076442e08012c7f08c0050d4089c005a493508000a,
  0x8000a708002c50795b90084051b60008a0800047098a94801c08003f508008ad003b95004808004ff4d4b1c802a0800283a3c110801a0800f5301ff848018080019918843480460225c001c8b36850000e080065313317480060800cb3334e58807010000491894f8800e0805999000bbc80420801391037a788018080438011e08f5d4015e0800ddb0037a081060cfedc000c1d9f640044025924000a0800de7007320802a2a05f4000e16dcf000ca12a2b4019a08e6b5b000028827a73f2b4009008012790020c480720801fe1002af0800202e99c006008339c0102cdb1880018080aa390008f88046080068300d10480020800e3500180880040802c59001f20800caee778002c0801ae30073d0806a03c6540090028b6c00140232b4002408008270135748022080136907b9d8812c080006104ec308032080490d004ffc829201b49801ac739c9000345f9ec801be,
  0x3acd00064080f6070002b8809831a488002e26e134003608003130194d080240246a80014b42f80002a6d5a9400d8080654b01c6648022080241900af9881700800c112e574881ae07d1cc002c080517100ff448042080010761a2608130083aa0b0002408014054f08026803b62801d0997b98005a1c30940012082fe4b000070800a0800cf70029dc80120803491007968808a103974000e06b518001e080015d010b3480c40800047039da4803c08000c71d514c8042072e2800365b5a8c008c080a535003be4814e080732b001908811005d71801f80eed98003408005b304b690803e9d7b9c00240801d990046f4802808024d703570c804a08003f51639e8801008020290038e8800e0800c7700d39480b20804f070119b8801e0827c170004ec8012080058f04627880860801fe700307c81360800fd300eaf080aa12e80c028004f11c006008111d3004c14807a,
  0x76b58c003a08d960006c088c3e7000078800808d4d8003483955000481b1b000008080179f045d3080580801f1b0039c0801a04445c02ac0c070ff00000480180805341001a6c8006080023905ffa8801008000ad35f5688080080277f000f38800a080125f0cdddc801e260a18003e62f48c0004058b8400ea149fd0002004f3900022080073704fa34801e138570004808198e5001fe0827e25416403ca0804eb300225080180cb9a000742e073800060802ac509a4a4807664aac0003c3c21180014162260005a70a104007e0726700022053e8c00480805579000da480bc0566fc002427c53c001644c19000cc0800059149a48815c098fa00020080013908005930102e1002808016390b7ab0800e4500d40042080201b03233080b808000c5022bc083020312d400fc488f3c010c08000970465cc80fe,
  0x8125db000e288014080170f0f707080a240d6fc005a220cb8025c080643900060081e801c8d0001612477c00180800223007914804206057000a80805213002400801402355800520803bc301de14800e02e1d800060813d51002104801886a514005403826c001008006d302e2e480240800ffd0c8724802408004070078b480205a149c02320800c11006de082ba028bec019007d55c003e0802ce1000790801e0d6aa4003c0805689000404801e08005cf481d60804208002ef008714801c0800377006b4c80d408001150265fc80ac0803d9d000dbc802403239400d431d0bc0048081e1f1000094805a022690005808000113bfc40806c1e4788002a0bdeac004a07118000105fcee000b60734bc01ba2671800240080030505a00082c43d13b80014080139f00a510802a19d4bc000c0800d8b001274801e05f108002a,
  0x803635004034809053a71c001008090170007a4806039240c00084dd4e400280800653002a84803e0802849000de8801864fa48001c0800617045d50800605d5dc0024187164001e10000a70c43808006034b0c002a02df600020132a600010080336b0021c0802c0d29680028bc1e88004e08cd17d00006c806c080060703ee2c8012241680000c4aa7680084047820007445d4080222021844001c0802f2903450c801e080110b06f840804e08006fb01b3b480c0080da51003d7481a00830d1f0000ec802e080028304fb48801808004259298088018036018005a08010b100417c807e02c92800180800277316a88803e0832aa3000124800a0800a1f87f8b88086081c93d0000bc803c12127400f4069abc0296080ed5b0006a080f408004d501f4888020080b0fb00048880040801cb70254708012081e833000594801e15891000501055f0004c,
  0xb5092c00440f389c006408001990b2e9c80383875ec00ca0800823066eb8800208080ad0006ec8006d09ca80006080f8dd0000ec803009a0f400420805e2d00038880fa08bbfcf000024805008021f50007f4809a0800a2101aee0810408003f100401880de1dfe6c0394080c1e1004ac48378080013310b8c4800e08004810618f880100801169002538804a3076e400700802185002ed4804e6138d80014080b0bf002dd0800a08017f50077648044762a3c002a0824ae70001a0801e08019a900412c800608003130060c8801808004e10078f8806008055ed0029d88064af3560009810d8300036081001b00188c803a192a50002a080577d00081c806802861c001e7953500040080298302f5508066080307d0069e480566ab968002204f314000e01e0b8029a288c7c066c08200e7000c1480160800e211bb52080082da0d00004116ec80030189e58004a,
  0x3f290c006a5354580036080041906c27c8036080022d97b8d080c00847d950000f0808009f442f000010808408007b54e2bb88168190a78009a0b47d4005601dee80048084a203000098804c6dcfb000060804219007e3c807461cbdc00042a1bfc0078081afa700084c800815f6d4007e080616f001be8800408061e1001530807e0a6dbb300000c8122031130020a089545b0000dc833c080e575001b3480340800841005a3c801e432f60004808002652b30b0802408002230082688002080142103c76c800a08018c10d20f0800e08e42ef00003480d840f114005222bd8001e20800269b5468c803608001d3032db0811e085bbeb000264801809d41c006e80582800420491fc00280806e8900095480d8b7bc7c0342080035908a300810a0a210c0118080095901728c802a724b78002a7941e4002c143b3c0042cf1a68006a0800cf10080348054,
  0x8004fd00448c811808003a10a30a481867c9a8800260801efd00265c803609da000024bfce58001c08013df01db808054081b569000108806608194690025d483200982f4000a080ac8b0001f880560848451000154800a0327a8008036e0c8003c08065b9001a80800a0804b8501d2ec80480802c5707308c806e0802033015e0081260ee01c000a0801cf31b9f6080f0082e4b30009c0802c08001f3153ec88060080229d003b68803a232ac4003e080443b0530d880361db3c4005274dfd8003205422c006c08545ad0003448040c20a8400f0080a309000b94819821b13c017614cbf0002208004bd007b2480d8092a49f00000c801e0800ec304e6c080a80800b150b3bb081140801499011a188020080116f012868806c080708d00991080041000083b435b88030c3e088001408000610e8ee0803c4ba1680048b2dc78022208455050000f481ec08010b10036ec802a682e880066,
  0x1c47c001e0800335223a108012080043f01608c80080800a810b624c8004080cf9d0005ac8036080038b1a4048800c08008dd0b8fb0801208079d5008e8c809c18bf0400088c3384008892c5740032081458d000490804009628d7000030807804bde00008080016f0552d0800a31499400200814d730014e4801e0ae280010c0800751003228810208040a300081c8200080003d08003b905ee5d00c0577a6c00460845f1700049882f60804625036e0c814e080127d0018f0803858eb200018044090001c08008050035588012040b3c00020815e470000d080d0a8f570001e039954005008002f5080c8c81da2765e000301b7340001e35be04000c019e440082080570b008208807e0800d2b0534e480780800c890628a481b00ef4b4000608000ef0119708002091cb0d0000148004041ae40008080398b00065c81de0800fd955507880d203960c007a138d600096,
  0x417cc00320806e3b0008b0801e26098c02680808fb9000b7c82c0647e6401c0080062f0056dc8014080061f00447481fe08003290800427005301019008031b10004e0800831fe70001c281358000c5881800002310ffc0042080022300fae880100800b99043758809616d1b40038b04b54001c080045d2b142480020806b0500f5008022cc885c001414b51c002812c54c00380800515044e9480d6080ebb700256881c208adeff000024840e0800c91004ed880088040f8003c08000c769a00080122af73400340800e5d01449c806e073bb8000a08000e508001070d3c5d000e0801e71009ea8801005fa7800620800761007744802a254090001c08045050136388048080060d01a748804403d9600004021b28000c08001fd02d9c0804205571c00bc09a15c02400800a6f00f3ec80720d32a00150033740019e08e54c038a0800c950075508082,
  0x4a4e00034080002508003e51a5d8900480643c8000808062dd0003e8807033a30800b00806673014518806408024cd0127b0800c082313d000708803608068ef00033c803601a160000c0270d801b20802abb00055481fc0807dd50122ac801e08003ad009b70805011c590001048f4b00072121af4001408001df121d8c800a3b1510004213c7dc004a3f56f800160800ae76ede7c8006080035b00ce4080180354f0004a0800df3307a6c804208003b3006b18806a03627c0144485ff4016408018a7019e748232080046901701082100627f000d403074801cc13af70000c08033f104d118801a01a0cc001e0814d53001298803a0804b5900141c803c08004e102154c800c419cf4001e08002dd0084a880200831e4f000098801c08005c92898308012110fac003e0848f000360803c5b047e7c8024080405d00d9e4804e33196000600e1ee00046,
  0x7a6a0c016a08001a301dd98800a5ffafc0006521b98005a08005db005934802015101c00640800a67002bd480480622d4003e0801a69023d808004d6ab380024da7930004e0801b31036d8c800608006d3194e08815e08059b1000bbc80102689ec00120f5fb80012080025f016134803008009d9005f3480660800b9b04ff38808642d274001e080263f00481080900803c430021d081360800d4f017c1c820c0803dcf04109c8262082ef750000d8800c082d149000210800e151d0c004204bd1000060800c5b03f7648040744714002c0801ca50715548006080759d000c2080600802d650051e0800a0807b400480b17bc00da0807577002a0882440802e1f0021c080544dd108009644b854003c0808e73000324808a5fb320001a07e5bc00108d834c0044080152934ee44803008848db00006480360812a990011c880720bad9403a801b0140072,
  0xa54a7400540801e89008d3480720804e17001178803c09fa2010000108456080183b000e6c83de64eb98000a0813b95000264800c01e0b4002c0801183000d648004026cac0054080014b057a2cc00c09182400080801777055994805a01bed80042066bcc001008008bf0532d4805401c7f4000206aec80018080099b039998802808052c900c8888032080103d44c7748030028e1c002810e234000814e9840016c0e2f80024080dc9d000270801a0520cc00644c83fc00547c3b9c003e2c97500022365814015005c814000e08011d702df108096100000d368dc4802e955308000c08000f1014bb0800c03af08005a09d4c40012366420005a027e94001e084bd73000030800808016e100c9e0811a082aba50000c481aa0801813007978809a082748700014480b4021bdc01d6061570021c2fcdc800ee,
  0x64ec9c0078c9852c00326ef0680022098e3e900000c802004b674003c0801069010534802e08002d700b400803c0800fa30ac0f880122427fc0086598fb800c4080a897000210802c080055d08d848802a0734d400460c81d801a008067c100089880ccd9e94000180800fa102f0f080180800cc70015a0804609db6c00a2037d1000ae08000fb08001151552a500542167bc005c3c2b6c004e0810337000638801c080017508002230b4f01000c0330a8005c100b700210781a30007e0800f6b0a72fc809608004c100c39883b8080017b00afc8805c08007cd0943c0800a05ddd4000c0a3f4400120e9a900012c0c27c00da19f3a8001808001672657a8802e08003a1903b94803c87e73c00541e37bc001a08038990045b8808e080008902097c80501ac3cc00d6080013327c150800608001d32cf75480500808639008354805a0299f0001e,
  0x800e17001594807012323400720838fcb0001388116095cb4001e080166f022490804e080064705ab2c801c81d3d4003e08002e300adc08030653a200064a7251802940820f57000150856a08ff1c000e08005cf125c80805a08029030150bc80063620c0001c080049377e8a8804408002a1005f00805e080013304bbdc8014080036d02d1b4800417d3fc001a17b5e0003a52a5a4004408036ad00071c806649a73800d008001a500b65880f808003290056988010080026b02701880124798ec0030080010d130e848014080022316583c800c081641700040c800cb55e6c0012595b8800e40b8e20000cc93428001608017a50ff90c801e0a926000440805b4b001fe88006080120d0e5b7480c0080291100736482500333b40078082757d0000e480923c63c8016003bcb8016a7add2403d60802e9d04e07880144cc19000120d61440010,
  0x4cfbd80006080350900131480180806a070079ec801a080303b015ff8802e08008e104d79c8054081e5b70000e48092080c99700271081d82f7180022e080095f03942c814008251e900006482920b2f80004211ee6c002c0259ac002245ada0009e08147b300085c801208000ef0a2500801808026690095908024300e680054076f60001c0d8108003008062530010f880480642a800800800b57017f7880040830d00042200000729f40c80480801e1301e834803c0aef9c00080800ec302125c802a080033b00dac0806408005cf12b4488020099d4800a8080046903464881b0080168018408005a70cb700829c0800aa953fc08805e15d494027208002330181e8802a94e8b4007c08005e725ade4801408221330001fc806a080037106ebe0803c0800a6f001608804801f5d8002a08006fd008dfc804a0800dc9095ff080220b8914000208006fb486cf8800a0fabfc002c,
  0x8028810041c8802a313bec000a08014990715e0800c080045d1ad6d880360acefc010e080b1b30015008068080010d059b90802e3a3b9c037a0807ef7000da0828e08011d701123480e2a2b400012e03a37c00e4080051700d48480488c71ac001ca9224c002408000c1080047f050f4d001e08540cd0000308054080c3250001388074080ee73001f00802e0800a9f0043bc802a1906b0003c080cd670004c880140800d0f6cf1d0801c080269b024f18801e0801105005fdc8002022418001c080013301ef00808619678c001204427001740a4e28027c080163921101081f807160002160803383029e0c80040834c3700009c803e0809355000290800a0eb67400365159d00018080011939b9a080b60810a71004924805a08000710800581048981004e09c6a4004e08007f7004fd880820802f5701c0d4806e0800269027ad8800408001610127e080240800f590c7f388018080b52d005868806c080474b021d508024,
  0x8000c508006a3015ec100060dedb400480804c0f011d7c8016080004913db08805a887244005a08020270227d080801256f0001204c7d40046080050900b9a0803c02d528001e024dec0098080006508001af02a08d00120555c800b80710880024080003d080004908f8e1015eae1d0c01c2036e20002808004a3004830802608305510002d480060800407011cf880100800397023028801e080010102f724808486832c0024073a040032080490d031c78803c1eae5000ca02009400300448140234081241b00347483f80428fc000a080011959e8f080200804451044c5080961924cc001c038fc4002a06826800120838c7b0000fc8002087cd00058080c293000d80803208018df041584800408008150048fc8032343e70003a08000473de384805a0800a3905b248804e0803f370030e4802c4dcd740024033b540006080048b011840805808adc450000908044,
  0x13122c00380903ffd00001c804208015111eeda0800a08050e30013bc800ebc2450002208000ad080015d01545d004408000a708000b3100cfd00040804d410005948018879a14000e08018d900a39080a80a190000f402539800b004e6380058b5552800020b327c0028080a03900120c801e3103f8004a95167400227ed26000840802a550ab6a88014081066d000190804808a77b3000020808e03060c00720800b7b007c20803c04f4b8013ac0d7740156b68cd8024a0807d4d002f1c81860800e3500241880f00819c81001248800808051250028a8800a08086b700eea480500eaa5400608cbc3c000a15edf00042378e1c005c0801a351334848006080262906c8988172037734025e08005652bfc38812602055c0098081d3cf000dac8004081a903000a5c801e3b57e8006e081a3050001248006541820003a080015108006c500a9bd021208000ef046a188024,
  0x2a414002408000c708003cb029185002a0800ce30125e880a40802975000ca08022184f14000608091d9006210806c089482b0000a8806c37faa000020801a2f003f7c80160800f07019cb080b407f0c8001e0396e4003610cda00032080c8ef00025c81120827b110002b880840805873000b7082d00804613000330823008505f10002508298525a2000e60800e2102e6048010080e8e5000aec801a080169303674080281000013bc56b080301d8b9000380cdee000180809deb005090801e0800905029bcc801eb5d648005e081037f00168c80200807c670078bc805801ebac001408003cb00e65c803a0802b55010770805a08000bf0285b480621ae8280022080ad8100084c80088bd4a400901ee30c007e0800251080059500cc8904181f00380560080094f02b528801c311a60001e8f376c00620802fc301e0a080781067b0002a086a0e70000f4802e080d12f003300802a0801dd7000b04800c,
  0x8000670393c0800208009a302f22480b208087f7007398804808055c90017e8800e080326300a0fc80120a64899000008806c0800373006c70801e0800233412fe480220800f29005c708018268200000c080011b08001b10bc0e9000e04f07c002808004a303888c80c60803d1b0149708014114d48006002547800ae01cabc00c40800cc701301483cc05eac401ec06d5b4000c08dc3c004a08043e702d0388024080326f00fa4080e4082629f000b7880d808000650c80988054083614500016080480ae4f001901a32b00032080123706841480ae1293b0002808b275900006080240806809018258805608000a71912ac800a080163300fe88800e08023ef12476c801c080371b0017dc80147ec9dc00100b50440048093096f00003c804a080c0ef0028b88234080007f02059083a84965e0014a1cf06c008a08300e5000068801c376680004474e9b8003608004fd0b48ec80342f8b840030,
  0x47fac00262333680054106b80001204d194001c08005a74ba1f480328b7540002a03719c002a50e118001007519800680800ed50d886880060816bdf000adc807601ff50000e47fefc001e08011e7071d08803c03cf20011a081f9630005a4802848e27400320800989049c8881e60800515cd634c823e1463d0000608e0bc008608605cb000038803008e3b80088043548024eb3a51402c80418d400500807aa10019dc80280811ed90016bc804e08043eb001f50800c0854c97000078800e080b17f0002ec802408001197a21b48066080050b00bb7880642494e00020ac4ba00004023718003c080319f00cf6080200800943251de08052084ab4f00006c80ce6ee9a001000800c61002160800841f6500088080f5f90019808006a7ca54018670eac8008608005ab04b4ac82e604b4b00458080015108001c9039e210010,
  0x2792380028080357d003dc8802c08b0d00070203eb00008080058f0459e080220814a3500051c800c0803941008c34802c57fac400966cefc0003c080429d002e58806010de28005e0801d4100116480200813711000104807808186a30001f4805a35702800a0080e035006978808c08002ab01b4908208080028700d98080080804ee9004af0800a02ada4001e082c509000060801401de58041a0a935402aa034cb0000e08de48700005c804e068fc8009c088da57000080803608149e10005248066611b5800220800445005cac8024080007f08000a7858e95005405363400600585240062080025108002e703e6b1001c0800c41032e38804808469d90000488024080095f8de880808c080eec900389880c4080074b02112082580807ef1000750805408000c50213a880240801d5d01e240808cc6aa08004e21ca7c02e0080067900bcf4823408162490017c48002028ca0003008041ef007c008046,
  0xb77ddc00323a5320001002904000683918b0009a09af44012c6db2dc002c06e144005a0802911000a88801c08018c70569a0809808096d300617080426d0cfc000c0800d8148dd848028085660500003c802008003d1004ce481de08001d311131880483d73580014c4c49000c60c7d6c00841784bc001e02de00000c08008a5007b68800a96951c006235321000d09a0fb0010e0800d0f267e4c815c0800119080044300cc6d0038082239f00013480120805c6f000d7880160394ec012808120d30003d481600954d4500000c802a080a6b500271882163ab9e400680803fd30012148030080325d001b44803c0800685080076d003c65000c084fccf00004c80060800067030080800602423c00126090700030c87c100022080017b06c39c81760800c0b001dc080b80800647002790823c0341a8001c1936e000421da96c00180a0452900000c825a,
  0x8355df0000888096053414011a08094c30029d8816c080003d080009707c77100f01a56b001140800a3d001c38801e094a6400361a2da000060800e57006c3c8008d3085c0042085affd0000408006080050b00d6ac802432e754001c1e8b44003c08037c905d3fc80ce9eb8a0041467b0f801800864d8f000068801608003f169f0e4807e0287d0005aa3d2d400f808003a101261480a2aa6608000c08001f700ed70802e0b5fbc0050080025f03a18480240805c3900f3c4800409bc13300000c80a2133bc000480ea210002a080c95300879c80b40804d650018b48024080138b001644802a3005b8001408017f300a57080be0809ef900312c801201ce300002710abc000c093374000a061ce0013208017cb0df764803c054ccc0030170a3c00242800007213804834808051f5004f1483020b71b800180800c2f7cbf08801e02251c004c,
  0x407bf8000c080572300de60801e0800329c29d84800c03b9040014084d74900029c802208019fd008a60800e0212440084080148d06d6cc805e080043f02b8c0805c080134905b5688004080030508007270097810012085db4d000054808c080f5b70004b4808801a76c0054805c2c00f005705404340800b472cae148010080658f00522c81520801ae300188081d462135800dc080085f003a20807208011ef016dc48008128794001208230650000c8800c083a98b000070800c0df478005a4361e4005e0f7728006e0fab740016ba1da000440202e800402b71d8000c114840001e0899e2300006c80140803d79009dcc803a07ff98007e0b001c00980800fd1007f1c80a23f8e8802f808006dfa6f8a8801a030484005e08002f95eebe88006080005908001f30dc23d00cc0a4bb3f00000c812c062c34007e080364f0020a08002021b74001e01d060000c,
  0x8309a9000084800e306a18002e115f2c003c080015107b1bc80360806e81016d5880320b0dd400300b4014003a92ccd0007e080167500dcd4802c0800dbd00482c80e8080a8e5004b3c802618d600013c0808233000f188068080083300254885280801d7507e99880ae33ee04002808022db0593ac805008014b100bf24801e030b20006a8e794c000608045ef009900803008020690059a0802a054fb400560811f3900032080305bb5c0002a08009a911c4ac81360800013080013d4099810186080142f00317480c608002dd58ce78800c100001d1de6b0800e08231af0002ec80462f9268001a0800ac100224c80960803cf7040d088004080011b08002770717c1003c08016150bb5188026c93b5c006a1e15d8003247429c03ac080011548f3e4801a080118d1047e880e20800f250032dc801e08000ef077cb8808c08023c5000820805408193030008788234080026b1b6df080de08068030010cc8174258574003a,
  0x347da000340820ee7000a988030080035b3f6f18805c0801b9101276080ee26cb74017c136d2c006408009f709e5a480480802fe700bf6481163e667800b21b1aac02280804faf00528c81e20801af30817108004080003d08001af03f9d9003607c644009e4821a0001c084380700040880025b912c001e04e9f8003608010c939322c800a080263b04045881e6080015b00a71c802c080028d02af8c804e54e248004e9b5834000c080649f0008148012080008b01a810801608006a371c04c8014026a2c01660f2fd0007208005d502f22c8350088dbff000034800608003fd050860804cab868800ae5f2c14003c07bce40038083dbcd00032c80180800acf01650480720bff300312080eb6f0008a48042081eab50008a8803a0815c7d0025d480aa180000b159bc0806073b280002408012df34f3188040081ebc90000a88006a0a93400180805cdd00069c80181d34240024,
  0x80134f019dfc80a00db81c002004b46c004e0b5f400028080015b00dc50800275dcb4003a0801951000ac8803c08000a3036d808018095764500003080740d617800fc1af51000ac087d2e50000a8824e01fde4015a08919c700007880ae4240a402840800a9390c6f480480801633039db4803c04d4a4002a30269800dc2577f00062080678100a76c801c08001371469ac80c80fbac400821cdac0006808017ff226c10800a04047c008c3bc0fc000c0800b2d002f24803a01c7e8001e0210b4022e080279b04362083c809a41c90000108028081ea9d0000c080020391840034b1be140002080007f060c10800a01b30c003804e1240066080068300860080a8080146b0857f0819815bc8001b44b970800740804609000d708034029c58003c3bf4f00050051fb0002497d1f8004608c07cd00005480fe,
  0x5cc24005808008333b8b6c8036081bfa10000a8801a08024d7029014803c08004c108005fb003cbd007c30588c00060800a49003468800c042180002c08162d9000db88030100001d640178801c0800713008070806e08009550096dc807802aecc00220803ec5003780801426f0f80004ab297000740800161310af8803c084047d000070813018fa50002ab46aa4004e080955d004da080783b4ff000380806593000340801c12de1800f20a466c01a208002d700a560810216f0bc00540800e8701581c848e0800c3163b7f8802a08035dd0060dc80126c43a0001801bbb0007808000492d3c80807205ca4c000c360ca40040020c94018027a74c0006080089f7c26788006080066500387c80320c4298001223c0d40066080028d02654881840851a5d000150808c08e0771000038805a688c5400045bfd6401020895f8006c0765600002,
  0x152648004c6baa2000667aad8c0002549f5000283032400038025a9000040800ed5009798802007f8f800be0800d0100420c81520f39e800640800641ca55a08002081328f0001ac8040084491b00008480ba0801e2f037f98802408039e5007260801e0808483006b1c8014027754000a0800fad0e7f18801430aac0004608007db014f6480320800685003250810c080040f051ac8816a10c46c01600807957000cfc84946d6f24001208035e7004cd8808a086923900008c801c0295d400ec08164ed0002548010a5605400bc080167507a7dc801604e570004a653644002820af24000e3a9930002a08233fb0006f48028100007102538c80360d36e000360895ea3000024805a0800923aa7240800e0801a2d0356cc800c08046d300cd8480280802da90008c480720807fb50001f88042080008b4906148114082e3a900021c80204b35b4067857c7dc000c,
  0x56d3800b2081a0ff0004a480208a451c00a008d196300003c81ee0802fdd0021c880588ffaa8050c08005d1067dc0801c080321d00d8788080080022d01ce588012dcc2140036,
]

theorem S0 : RSFrame.seg 52999614000000 52999614997544 0x410400000110500114000114100000414410014410105145000010551404454414554500505555040055550410511445114550455544450510451514115455151551141515414150450554514450155551501411414044511440455055455540555511440515551445554415510541504514554155441555551415555451415555155514510455555055555515515555554415551405511454455454414550445551551555554555155500551145511155455154551455511511555555555551515554555455451050455510555555551411515454554551555554515114555555555450454451505555411555550155455454515550555514455455554545511455411555455555454411455515551555555555555551455554451555555555555551155554555555555555555555555555514555455555555515515514555555515555555555555555555555555555555555555555555555555555555555555555555555550555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999613991808 0x0 D0 7557 = true := by decide +kernel

theorem F : RSFrame.finOK 52999614000000 52999615000000 52999614997544 0x410400000110500114000114100000414410014410105145000010551404454414554500505555040055550410511445114550455544450510451514115455151551141515414150450554514450155551501411414044511440455055455540555511440515551445554415510541504514554155441555551415555451415555155514510455555055555515515555554415551405511454455454414550445551551555554555155500551145511155455154551455511511555555555551515554555455451050455510555555551411515454554551555554515114555555555450454451505555411555550155455454515550555514455455554545511455411555455555454411455515551555555555555551455554451555555555555551155554555555555555555555555555514555455555555515515514555555515555555555555555555555555555555555555555555555555555555555555555555555550555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999614 * 1000000 ≤ n → n < 52999615 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999614000000 52999613991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999614 <= b) (hhi : b < 52999615) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999614 52999615 RSData.cov b hb hlo hhi
