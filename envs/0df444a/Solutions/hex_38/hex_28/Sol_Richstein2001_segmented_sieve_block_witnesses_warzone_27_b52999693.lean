-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999693
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:43.730572+00:00
-- url     : https://prove2.me/submissions/4a548dda-48c5-406e-9c7b-b242ebdbf931

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999693. Every even n in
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
  0x68094001208004d5008ca080540dfc68003008ed0230000188030080069d08b7b880120800409cbd8f4805a057f6000600810b9b0016e08008080d45f001b7080c41bbbc80128979b5800780812f17000658803008007cf007b8880820818d09000954802601c4a8003403bfd000600800ae5247fb080181bb940000208a1fdd00002c807e0800175080038b0152c1000c0800449012bc884981fc3e801440800f1736cf7080c4126b58001e08042b500323480360805e8b019bc0803808063e9001010802208010f3012dec8042081f1410000a880360f8fdc002a6d76e80006081112b002ea4804e080103f00162080b608000c5412774801608097c30020e8804408132cd000280804e08048b900272c800c03b77c001c024a74003c085ff7b000054801e08007510059a0800ed9d50c002a0538f000ba094e94000a08003010324d8800e1e1b5c00540803259000cd480480800d690098bc960e,
  0x61458005a1664c40056480a2800ae0c460b10000048030081162900015481860806b89008ed08004080007f2e2bb88018082d8d70006a880b037d008003a0858e40116103178003a0800dd5001134810808004c10041ac81b8082027500010c848a177270005008004550301f0804008039cd007a108014279f6800288ec188001a5a0a9c003c01f1cc0028080121f0568d480240807c67003e1c80485f727c000c688ac4003008206350011c4800c18864c001e0800115056da8800e08098dd000314801608116c30002d080440cd8c801fe667ea4000a09a0cab000018801e2ff8bc000c3eeeb4005a34f71000080d1a4000480814183001c70803c0b790800160823ccf00006c800832ec5400f40ab7bc005a080011b02da2082b8080e675000690809e080059300b56c82820805beb00037081bc084b2770000f8801c0800199082680801e,
  0x506f4016210f57801ca08105c0204450aac007c0801843004a9480c80dfb7c004608004b10147d88032080b6ed003164800a084b149000450802a0800119077bbc8050081495d00037480043407ac001803cfcc00d419787c00180808cad000a9c804222c3e8000408031b102bce08068080031305b610803408000df013428803c080026501395081e60800d79013d1c805408007db0a7d9c800808169b1002a64800615782000520800955150d74807a08098bf000238801638e14c0014c1dd2c00727216100028080056501c0808038166310004c0801e8f0d8a68806e08052ab014f3c8018083f4ed000124802e8af75001d0213370020e0800eed008d54813a125c20010804225001aa0802f4b07d584800a0d08d8003c08012b5003c9080b41e382800c208054190009d480520e9ca0001862ac90003808002334c1bc08016990abc001e,
  0x1cde8002c0800e57001eb0802e06a074005a0802089003900800e080345700172c8016d219c8011a8ad5fc00fc030edc0056080268f0173e0801e0a109a7000014808a0828bbf000310800609cf14005a08024d707cf3080121e1514010051be14001408032b700764c802808000970369b480680801d7b0043f480c608000b35e7798803a08026ad0060e486860aaa3310000088046236b2c0002080001f0ca7d8803a08002ef74154c8006084c3d90001c88012080f4210004bc80a8080842500300c8008045584000a0750f0003607dc040002080064700a9c080a0080022306d5008050080010101a6e08088080028d23cc10803608002391153a4802602903800160800259356bec80800800f950528bc801c5558ac000e0c79d80064289950006808013bb0a298081fe080a7e3001dfc804008005ad240864810e08003730096488002208d8c00280802849016d348050080e29d001a6c804c,
  0x27c18400b2023820003e820f6c00340803b1b000a2c801208016751183c880262479e40054085a21d00013480760bed58001408a9aa70000d0803a080027716aae4800208791150000588046510f0c0012080004f0390a880200802e01012ba8803c1f9810010e118e9400300679e400a0144dbc00a40800ec3001274803a080019908002e70170290138ac81f804dc105ad001060814c8d00021c80360802f270007988030039a980008076a98010c080011b08003e5047d31007419f2380072080014b01970c80400800959966ef4801a8b7510003c080668b01b4d8800408005cb2f2050809608301c700024c800c0d3494001a080017f01bff8801208004eb09aec48004080074f02d60c80088f933c0028080055d01424480f808009fd001c7c802a080065300b1f8800c08004ff081fd0800a913adc008a080325900ab18815e08066b90006a4864c0800acf00a3bc801e08008ddb49a088048,
  0x8001df01c67c80d20815be100250081f0080045d71226080560803f3701ba0c802208002f506def080240800ffd00283880240800f31544f20801802cc70019a030514032409071a900003480ca08093110005a08030069600000267daa40012a9bf680042037ebc000608000e9100658803a08001a5033f3c802a100000b0800025b4e881002a13dc1c00063b6b200024080037708008f5004c39000ebb0f340112080003d1f4ec880301d959800140800fd3016210803608003cb0bf47c80cc09fb5c0016080565d001fe080442965e8005eadf2a40060080bce1001434800607281000ea080014b03e64c810e03c42000b0080305b000680807e3752bc003408035dd0005948026080014b0b01d086de0800f4f0a5eb4800a256800001e083aba70000cc800e0d8818000a046644003c01cc74001a080f863000d58802201b27c0006080640300094880361267ec0014,
  0x80043f008a64802e1e2268000e080502900031c8066282fd0003a0800fd300129c800c0800095080065302a8dd001e08001a50f601880180812d25004428803808000c50c3a2880be02ecd40032082344300057880280800e3b57127881100803b8102f368804e2544dc002801c76400781b948c00969f51f0004805cb80006c0800407086f88800e08003ad00568c804e08007b50f9b3080123cf60400e8080b5870055d4817a040038012e0fb80c00060800a9f0016a0801e07aa7c0016082726f000348804a032c84002443630401202e1e1c01ba0fb388003c080082109e430813408037450016788052080577d00b7fc800c0847af10000fc802a08033410018488050076928004c08006cd004380808c08001c920a1e880e46f076000f4025a28005c0809085012500804608024fb003e4c801a08123df0017c080280807183007530803693a464008c080008302657c80e4,
  0x1cefd00004080041b04dfe8801408004b1006be0809c5d59f800644fa2e0006c0810edd0015d883fc08008bf5adad0804a081690f0001ac80a801ee24003608002c5035a80800a14d9b4002c080038f02d54480221892100024b7637800481028b8011673b3bc00060802a6d0926c0807601fc2c005a038820017c0805e750281c880587b9be80072080028d0c6e348054080283d02262c806801e93400240800e2103178480d2256f30011a0800b1502455480deaeb24000e279f0d4019a8463380010473ef800060800a9f04932c804a08006854046c880040802e93000d8083260299fc002808002dd0081cc801408000e901ab4c80224db3f8002a0801d8902367c8032081ba51000140807603a9a4004208088d30003908042080017563045c802608038e301a98080069876c403ac02d444027604ca700008ac04200006,
  0xf3f540038026eb4028e0801835003f28809408095b9001770812c3a0db80048080049d22c9f8800c1f4970004a0811ccb0003148070083ea0500003c806215a8e8000408007eb061d7080260e0164000c08040f7013c348046232e60006e026404000c08000fb080064d01ad2d00400fb574002c03114401aea57d5800b608671c00640800dfd0022bc80a80800ce50d7e44801a17a0800054080037301d638804e0b7c140012165ea8005408014593a393080644b1188004e42f93c003e08000c70832f0802449488800340801db70d7460815808c357b00007084180800e4b0012008080025300005e194db400080c865c000a080002b068820800605ef44003e0802b7b000cf8803a08006fb018c0c809c349ca40032025f2800944b43e0000608011ab005784822a08000a70f700080dc086f7c90000a8807a080d01f0078d48042,
  0x800fa300641480e409740400680801b2313af8c80100800bcf00591c801e08008f53d9ef080d2080000d2470ec803e0806fe3000550800c182ff800a208019c7237c648012080299b004550805808000b3028c808030083ee00020080079f011620800c08001d30800223017c6900a0020028005a14610c00aa08048cd008f80805208095e9004af480862f6dd0000c1f8da8004008068e10007c8801a080a49b0010cc801808000b553ba5c801865c56400c00272cc00d2080095906658080125f1bec008801dd0c004a080033701cd4882340804285004c70822e2800005400c6482ac5efcfc000a080021d037ae88024080040f39abc080307c2960000e0207bc003a080006108000e9305251002a086240b00005481e80803fcd00d00c80b46f3bb400165168e8000808424210001b880040800fad016980801202052c002a08000fb07cae8803613c26c0272090994900003880040790b00036,
  0x8006df0287dc802404e12c005a5752e0001a080040f038e3c8016080188f0603c080025e609c009c0809bf900049c801e0812fa30000c8802227d7640014138ebc003c01aadc0024080006703684480040b8134000608013c301ed988080091ec800a248559400040811d310000cc83bc02c204001e080163905c788800c0845283000070800c0801d3f005ab8801e5729ec0208080dfb5000fe48152080033b008758813c0857efb000030805c02fdc8019c02a90000200809af30011c0800408046d300c0d8801845b688003c448c50000819fa0000ea0315d4001cdbefdc001e83dbb80074026d500048024f40001e0800db70a0dfc80340802fa5044bbc8024224c04002c09ec6c000c54f514004c044124004e04fb9000e003cf7000ca080067f393c24806e084c8000ee548c1c03f0,
  0x63d4803f405592001b608037f70010ec80260801bf70044488016711324003e884080000a0802ff9000cb4808c0801e6d07d9e480221f8270007808003b3009360802008000890b3ba080180801127121ff0801e1d2f4c006404305c00260854e0004e0870c610001cc80780bee4c0064080089f0034bc80c80804d4100439480542d972403d8d2a19c0222030220002208059d100762c80b60853c89000050806408001bb4480688018025db80018080e94b004338807a080078d2be13480d6bdb5980024081a8c30009608026080049d246ebc802a226280001e08005f3194f74803a0800985002eb0800e6e7d34006a9f6f6000de08438650000b4801e080501b000618803e080184900271c803404d16c02d85d13ac02bc05c8d4008a0800e170106f8800e0208ac000608004251c6f6080960800059033b6c80a058c62c00de0808fe10001c8816e,
  0x800d3d0160bc80300813f270007ec80240801499017274800e0800449019da8805a080139301ea0c802e5daf6801fa05599c0036080156b12db888010922728002a0e1e7c00020802029012d708144bf585800664ef584000a08043e700142883c00804ee9020aa880bc080187f03157080b4080112d0330988004080446f001380802405f8c8002a0800f0b0ac56c80320802cff011f80803c0a3e08001204078400961488f80010080202d018d6880560808c17001cfc80285a7404009e4053a000485f4b50005208328a50000e4800808001330351ec80120ae158000c01e6e0001c080631701ed0880b4930840005a09134d900002480320ca498001808007c300dad880822a15cc003808056f3000a948082080018d047880825a080a7b100060480760805567003ae08066080013901476c800e044ff8001e6e485c00c6080003d3f4bb080300481700084,
  0x204600009008004b10095a080260800a7508ef6c805a08007b50074e0804602b32c00203fbd14004e08000593515d8800c23216000162800003509034807ed175b8035408013f902979081e204ee5c002207918800182fbc6800080800c6d6a15a880be0809b2700cd148062379ce8000c01b8f000160803ca700bb8c802a08005e70196b0803c08008330346c8800e094ab8d00002c801808017f501249c81a20802b6906fa68800c080085f118d108062192db40012080417700aa088060054f0800180805873016d18809055352800fc0849f49000220860008042230038e080180201d0002287582c003608018eb011b808060080004708001375f40c10024080074535ac1880300808ef7001cf880b4080013315ca5080120804bad000ec4802a0800f3100f0d880bc080091d006f4080fa088126f00003c802a79a68800d208022bd01a0348008080007f080010707d835000c08007c900425c804e0805dfd007a30800a,
  0x800061080018d0495b500300778ec006e964378006c08000430800095097131034027a350003816e1c0000c93ea68012458d52000b6052fac009627d2580054080025f126b20803c2175080042401dc400220800e270580e0800c08004550039a88044084937f0001c0800a082e5fb0001bc80182fe2e4007808072e300510c8066035dc0002617c2040154080298f08d7ec801a0806cfd000248802408079ab001c108054cd45e8006a080052f004f2c801a080332b09466080281800005080004fdc71910026080018505497486540b3b0c000408099fb0084548030db28ec00200842ead0003bc806c0800eed01705c80520800029144b88806c08058c701d2e0809608015cd00111c808c01c174014e81ed00004e0806cf50066cc80440800335023c6c8018089598f0000a4800a08000e95df01880240815d85000a5080200800347246730800a7aadec000603b8b0002a4e18e4004e,
  0x5a6900036080263f03365480600803ba7011454800e545558002408c5a0003a08b4c4002a080207d007b4880360800e35065244802c084fb31000034800cd008a4000a0b38f80018080055716957880249d59900032080439300053c81b0090a0dd00004c83a82238d400607bd09400f4042dbc01dc073aec009c08bc35d000014804e0858b0500003880100a4aa80032117dc4004608086a5008d78805a08001853d6adc8018080202901c01480069c9a98001e080622100027c800e08009d9014830800404636800a80c3ca800c00807901000648803008000c59afd58802cadda00003c374f4800780809f77000ba880c408001d30b08b081382fc46000e4063858004a03fa0400c4134994008c0286cc00f00800af300305c829804da0c00ae080035f0c71b8807808b800f00001880060ef16c00149f3cac0028,
  0x80051b04e444824208019cf002fb08180157f1000ee01f37400261851e800900218d80006080043f067e7c8010080010f080015b090c3d005a08008e967c60880303357780002137ee4007c0805df10056dc80f03db444002a0805a7f002aa88116080a427001814802203232801b85974d800060800fe90323a48054080015b150c74802a0800241083110829a080565f002e5481560800a9f161770801e0800871087134801608005f3067d88810a0800649410f3c819c039d7400800807e550085848016080036d00ae90800c080023b080026b0075d9002401f1d000cc08011e70122b88030de04f8000c0801cf30092a080440800511006f088048526828001e08015970304b4801805a9f4016048d4c400de0808200056080157f01612482ac02f05400fa08065930005e8835c0a2890001208008ef0052e4809009c67d700001c8046208920004209b67c0018070584007e,
  0x80269b02dccc80060262680030cf6858001e64412400120800fd30053e8803c079d10009e08004490660048016080159704369883d49d41800162080071f02ebec8028080095f86de4c805008006532a8464803a080275f0012d88078021d98021208213830000d4814a0f8bd000f608178030006dc80280802417004194802408000d3080058102c9dd00aa08007b533fe48801824f488000a08145f90001148060085a1c900006c806021df2c0012080032b2d459080060dead4001402a55400be08250970000c0800808015d70076d080823628a400245a2fac0048051f54000811836400046c939c000608004a94a235080f0043230000208b4c7d00008c8304080c0d7004854808a080092b85bc90802c08392c50000b8801c6d3560003c0801a69026508802a0800d69330f9c8012081b70025a223d54001008002c5019e2480300803445002bec801419a5cc0070,
  0x209494003c08157b7000b6c800a08018c7012258801a104164003c673154004011c244000208000e5080017b0e0b290030332378005a08017b30078c48006062948014e13047c04323461e8000208001e700bb248006080038f4dea1880280800b5103f31880140814855000140802a1492340016080038b023ac0804e13f314005c4200bc007608027b3018900806e08063d9000ae48010083d67900009c81380751d4013802ee240110042b7400300804efb00072480964c18580012080a34003401bb4c003808018d9001244810e0803ca7007f6082ca6df77401e60800029154d00c0880800469009a50804e0805a2f00555c80240803afd00609c805c33020c000a0800097080011908f341001e080005902dfb48002080ac8b000200802808000470aeed080920800833846094800a08035dd00bb68803c02040000200800dd3002bc080660802bf9004ae4800c080fe090001ac8004,
  0x8019c7040e60801408011a5004fa880100800329049098803608007cf006ef4804e0803517000f9080300800a491763d080180802363080100800e02315c00060ef9c80078080023b03ab08805808003f5022f68802a080062300351c809c1faff4010e080026b0a6d108050080004308000a7355251001e0800199080024b01b4f500820800f5303a4d080800800925001df080be0800bb909d70480980ac51c013679e16802a2080013701361c803a165960004808040f9000570800e0803f79045d4c80040806ef300240c8032380218001e08008bf001dcc806c08022670034948064080d74d0008ac803e0817c5d0000b081d808000b53399c082ea3d7da400340800a310020f480060800aed01e7c8800608000590553ec804e0801fe7005f70802008005032c44f080181030a0002a080006b022934817223e3f800a208009f55a252c80ba0eac30014c080222b001d3880b867c6f800e46f38a00192080018501e00c801a08032ad0144388012,
  0x80090700b5c881320e7bc400320803631002fc0800c045b78002808001cd28525880481191d800080801cf301b32880780816997000758855ca2f2d002060847f7500017c801207d7a0001826803000160800e5d0bfe44801a9448f000280804879001e0080180b33100014cf1358004c04ba50005008089fb000230801208003ad04ccdc801e05af70004208c014b00002c81000809113003ad480200800f7f0b0adc804608352570006c08002080478300dfcc803a048a38006e1020f400ee14c490000c08045c7000768808c179c20001c707da800120805dfd000c24800c08136330003fc806608002e34fb660805c25b518074e080001799b8a480680801f0f01c2a4808e0800eed119220802c0802593009028804259801c0016084b457000048801408036af008d70803a0800c9d09ccfc801408001f308003f103014d0022080e401001470802408124790005288026080049302f41c802e,
  0x8015672dc6708054112d18000408007bb34bd20802c0823cab0003c8802865fad8004e08000710408e48002cdbc38001c08007cf5e7d60802a08016f9051a44806e0803821000f70801c0315d80086080e17f001ec48004070a04007204278000f20c570c300000480820800e8f334a8880380800115012f9880125b3cdc000a03fab0004a08058a30004e481025daf4800f036d238022e0b9aa4019e3346a0031208019fd00598c8052080008308000d34ec169000802783800641a13c0000e6c8c8c004c0e210400360272a000ba08020ef0b819480361f5840003e23906c00400807c7300588c801e08002ab064c68800c1a31f000480a09e00066093b49d00000c80e6080051101d3988010d42c68004e0800a210048cc80c0200724000c53a1d400660809161002ec880440800493003c2080d06d4e8000500800aed007c6080ac,
  0x8159cb0001608012081dd050000bc80340801e13041bd4804e0802051002ef8802020ee6800d8139c7802808a18a80002045904001c7d5014001e04f0b0008a033594005a391008005c08007550081b080403298b000800800655007e70802a9e28c4001c0800577020ab4805608064150042f8800a01ce2400320495a000e808002f580f7f08594101dd800ea1318a401aa029e800038103cf0003c080afd5000c38805a0814db30002248082080097701ae2080320802395001e1c8018080631d0078d4803c041c2c000a08000890ae0c0800e08008a50197b4803406db0c001a08001f3018f3880f40803191006a208006029acc0002080007f48cdf080307d9dd0003c2755d8001c08000ad0a9200802401be2800ec080b8a5001d6080c009b2b9300002080a620ef14008c095c7c700002c82bc08003d10087fc82ca0801b650aaf108170,
  0x80082300ffc8806408000e508001c121af2100145b9ac8003c080e339000140801c0800119080028d036af90024c660c0000608001cf30fffc809e080d66100248880182c411800160806943002dcc801408049b502933c800a01b1e0004a080055703c28480640484ec0036080006b08000a302a4f90006080108532f274800c0800139080021d00f12d001e4a521800fc142a400080acef40001e1fc2dc00580953dd900000c802a02f58000487752f0000c08114df002ad880ae128ebc00241c8954000608003f505e6c8806608011d10014f480f6087eed100015081c40800edb204068810242b30c019c0813429001fa480120800c070c559880a2c478a4003e0a86280046030b1c003e01b7c0001c0801091011d4880300d6038006e083658900010480e49fa69c000a01a730001a14c8c40076080043f0044d083620e765c02aa080006702adc8802aaf49640002,
  0xa760000344501c800a80a7658006e52e794001e03f67000180800223022700812a080ca93003264800c04ccbc006206c430009417aaf8003894e4e8004c081f6000da024e2c0048080011b0737e4800a080662900f07880320800c5f00d624807208005db06ee0080a6080adf90047f4808c08028bd00058c82a606cc1002d02b89700004080036d00f2b88006162ec400727b7308006e02af74001064e3b4002a080001f08000252c698900020514ac00120801d3f001cc0805a081a8ff0000dc809a08025190b0cb88012256a94000c0806f2f00101481140801ca502b0d48012080033503b25080180800f17002e2080c608001a51c2bf480a20804751027f9080980800821008720801e05d914000403b97c002c165b6c003a080001d08003371bc33100c846550001ec080867d0097a8867e1bb1a40010654834001e0487b00014,
  0x84dd670000588076080b81900021c826a080037313ebb880e6070b1c004c08163990007d48056080cea5000118803603f464005838a5ac000c0215dc006008156bb000bf4803208000bf0f18b0804e09c9fe700001c801e080329f0090f8809c26c7a0001c08000fb080020b03b659006c08011150089d0800e080015d027b5c802e1c0bd8000e0839d930000bc8010591a14003c21cf3c00800d6784002a02ff3002988009a001f808002bd02a090813a02845c019018f48c002a031db800260806ca100104c80884aafe400d8611c4c000e089a2d90000208016080058165537480269ab7480004c06ba000d2480984001220000077ba098806e0811b6700017c800c0837337000074803004f7cc000a08002cf0906f080140dd518008a08d18c700004c810e080102101388880a208071db00b504811808018fd002f94840e02170800b095a7e80054,
  0x84ddf8027612a5a400fa0800f53001ea8816808253390007988032d75d6c003c080263b002b1c806008d498300001480400800e6b309e9480060800137080063d00d9810008080139f0b2c90803c0834519000188800408033730043b0800808000ad0195a080404112a0004408005fb016f7880060818a3f0000ac805a0805b1f01b42880660803701000e9c808407868c00a0080038f004d0480f00807b3700da4c80e6080122b00b21880760800fe93b5e0c800837be240414082c1bb0001ac80de75a718000a38a03c005008322690002ec802e0800a3104fc6881e80801f390436d88066080bae30025e48058c4df9400060825dcf000b10801208001cf0cc5948002d4e3a8006411b4a000321bfc640028080594b01bf54803c2bc5540054ab17340020080094f07a33c800408016970205a48074111f340012081003f005d28802408013f902b63080280800f47021ba081440800653003c1880d808002ab01fc6883c8,
  0x7c5b0004604421400660801aff000a98816e08010e7006f24829a080032b2132588116080425500643480460821adb0001b0802a30fc54005062437c0004080010d08001f70ad665003e08003470150b8804e039a4c00a2080013708006d3012c29001c208560002029fae0003408004430e9088827c13f8c0007a081b18100008c800c0800133011e4c801e0947d8000c083d0c90005e0803c09f7ecd0000088018080049d2590d8801008001cd080036d010489006809c038000408342df0000c0803c080004f06f1c882946b5b60021c080d3a50002b880a80801223004d5880a80a7d4800746326e000ba7b0afc004e0804e1d000610803639c7dc006c1a1094000413e36c001e06b298006e04551400d20c89a80136080a0390027e480120800eb1001cc88044080d195000230803c080045d079b08804008370df00031880ba08004190041dc80200d6ae40120b9a9740036,
  0xb1f2c01ce122c08004e087034011a43cda80070075f78003c080003b1b4a10800c6a94e80018c8ec08000e68ff6c00120ff9880004a10340015e0809fe5000554822c1cbaec000c043eb4005a5f9fa000f80798b000a02d78f0000808027530e6f20802e080011b016bcc80a40800a7532e9e4805208012b5146928802c08014a106d2808004394098001a08026050b497c8082080008b080020b05c6410062080017533fd3481f0a61784006e07f3c0000a0801f970015e4804a844738003a08078dd012f0c804a06fd7003c0080058143d71080e408098b9000508801219335400548402e4004008013930bd2dc807e0a9c80004e026a3c00266d5538003408007c909483080840800259784f688006081b121001af48134053834001008012473056f4809c080082900fb0480020a5b480046080016708001bb015a15009e,
  0x8002f500d4b080a602918400e60800f43089bb8809633324402ee0ab410000a08119a5000c3c800e080043f168200803a030bc4005c08008ad017ce4806a080007f08002f908dc010038080a0db000310802808022090081c080360801835000a5c803c082fa55000054800c08079730002948020031fb4001e01ac7800d0165be8006c081fdd1000570800e080e94b00011c804c9182c40018d5a974001202d8e8004e437a8400560800c5b182500802eb9c1fc00f00800463132cfc81b8081f8a900033481b00805d4701ac748088087d81f0000cc82821465e001401ad56001240800b5136c61880b60972a0b00001c80040c804c001425238c000a0800e7103a6c880140811299001c40800c83dad8004ebae83c00162486a000660800a8100b28c800c08000ef0c99cc807e0800097ce1a80800204948400640800fd3057aa4802a080035f009360804208311cf0001a48224,
  0x58cb20002a0805e1300838c802e08016db02b110802a0424d4000c0801807001dac805ab91e1000504e35500286080095f16874482340803611022674828a0801f6700710882f80efe38004a080fbc300124c8046040a280086080115f0058b4801e08058ff0002b0800c0803c5b013ac8800a08004eb02e71c80300801cb7004314801a20ad70000c08023950009388076080069d44916c801e0800853013d10803e08009ef0044848004038424008a08480550000a881221e9b6c001601bca800380800da30010b880fc0972a09000020835e025074001408007d3010f3480429532d8007008001c90425288042081d2d9000084801e0803db5005cb8801408002770a23708034080010727b208808c08002e300785080ae08008f5008ce48238080004f08000c702d235001408024b500195480fa080006108000bf04a92900240806dcf000300800c08000e52e0c988050080275f001f188028089f58003008005cf0049088074080022d080055d00c0110030,
  0x506f44001e0804a1d000f10806426adc8000208001670128cc80280813c9100021c8032080101f028a508028066a8000480800e1d00129080480806c5f0007e0801a08df18700001480720801a170336b8803c01da70006a080001db1105c80320808f450003988012034a9c00244b97840006078aa0001c06f7c8005c08028030039d080180e0e00003c080011b02caf880363a2aac0036080162501585080520a7cac0074775754002829304c00720844b000ec080a6f7004fd8830608031c702656482520bcab80232080250100099c811a0828ec70003f0805a0483cc00300808a3500eb1480300800f5b00d68c80329083f80036c52ffc000a0802acd0063a88008133f58005408003d152064080220800bb705b3bc80c2057868000a0808fab00fcfc8092085aa5b0000408036080260f066664800a080019900a2c0802a042a14001e02ec500008,
  0xd03640048080002522667c80a00be974002a0801183002550801e08089d1002cdc80840801c27016344801808152ff000e1c804acc525801683891e80012080bef9000d0c8022083141d000450801208006836baccc803e27365000580800617002ac080309d062000080f79f0005e03f3b4000c08009c70063b48036db6cf0007a0d019c004e080042d004180840c080138b199008800608002b300ecf48012080e90f000798809c0800065080023307fe0140260d400c003001fc84001c0800d8b0048fc82b808000f1138ccc807408006070d5a0c8034080068507bf3c8098080326b01085c80c6080004308001f30d5a61004808141ad000350801e0d031c000a0824faf0000c0806c328cf80008086a95b000028800aad5ee4002a083efe7000090806606030c00684d891c00220800c8302b710801a25b2e400820802203000e5884aa07ad5403960800be90013388014080042743fc108012,
  0x1fe50004e035be4001e1dd89800546f5d50007007ac700152083cc1300055c82aa0800ef9019d2881d408000954c86308008157de0001609255c0084080049d0167dc800e05b2b000060819787001a9c8010081fe1d0000b48002080c9cb000160803408004b1271188800e077cec000442f024003e0800049089c788030080047f01e8a8800c965da0003608198e90001dc818c0800b2305278c832e084d311000240828e6172ec0186080a4b90005e88030353a1800860a63ac0036080050332bfc080520800d01024fcc803e0801ff3008d20805205ce140062080dc9f000188800c08006a1007f60804c080078b00b56880080787780090084d0ef000058800a34ae14001a080119b0017908034224d1800081421f800a026878800326caba400c40800d0f2356bc813a0800313004d98805a0a2a4c0144080013905bec4804c1b381c0398,
  0xb1d1a0005c02e10804720800fad0114e4818c082991b00018c805089b6640010080428903582c801445cc3400040802803014e5c800e08002b3da2a60802a0807ba9011abc8046092040006802dcb0002205831400320800529008cf88016082baf30008348030635a6c001422a0440006233428007c134d3000de01ea8c02481c8814004c2d33cc000e8f0870009003fe50002842f96000242e98d8006e081d1590002d480220812dd5002a4880240876d390000308122100a5c020e035bb00378080b5ed0034e0801a7aac5c002410f32400047e243c0026071d10001c08000e508001910b81290002080035526d17c801c08008f90d21a4804839da7c001a12fc68004808002570f05c8800c0802327000850803c01c3a80214a8e130008a211aac00ba0801a2d019a58814a02e1f40002,
  0x1ef24005a08006fb713cb8800e1918fc029a0800dfd1976f880b4081d3cf0002b0802e2381c400780a5b7c00260818ebf00080880ac080283d00078080960802e5b00d7dc8020bd1d8c003c080b041000bec80100800175020124803c08106af001b0c801808001010f78548020081c9ab00037c80dc01e90c001e0802d07000de0801e095cac00620773e00034081748900019881f403f6d0007e03affc00ee1257d801fe1178f401446e71bc000808000ad2e68dc801c080d7b1000594800e631090001204ed04000a08043f10009d88098080062b11ea98827c3b5bd0005a043a8c0034043bfc00b43366840002080024b6680f8828c0df35000180800641003ae0800637fefc000e0803e2f0006f8817e085201500003c800e0800137011ce080240803995051f688028841ea8004a09431c00c60800e5d004148809409ccc00030,
  0x8017090678d8801a10f53400b80500c400121b42c000ea080468d012f6c81dab2cb7801260830cd100005483e40801b37000dbc801a0800c9d023930801e080d67b0002ec801e9cde08000a080010d0db93c80380b72b4003c221884004008031c300393c807e08001e7008700804a08026f504ed4c8012080737f000518801c089efab0000f0805c08dbac3000038800c080059356f0c08022080587b00630c800e08936fb0000208024132868002e70340402a80b3044018408002cf007eb4803202f78000d2080581501498c802e08007cf149e80800e93d034001e081be1b000368817a080097704bf14804008002b300ae3c807e080001f08002950b1cd900500801ad500b88880220997a6d00000c80080800fd100700480583fbf4c003009cfe4027c04b90c0014080586f0053ec80240ec0a40030786b8c00242b4294002e08001c12cc3888018054a98000840d4880016,
  0x14700c000608003b300418880601326d80060080019908001a309157900086f55e8006a087894001208209cf00063080260abe3c00521b366000480800bf5261690806e35e67c00460a8ca8003c08008a53371d080600800e0912e490800e09b59a700001c80040801ca3023b74801a6028480130058ba80270080151701f9988062082d76300017c80524b22500026081e3d700008c8004080098f006534800e080444b0061408028077430012e130aec00820df890003c080051502c3588168080028708003ad0244c901100b6d99d000008811e08028bd003f248048119784002608046c9002a1080480803941013600802208011e7005a24800e1eed2000c008007e100f0a081ec080c7190032d88034080060d0055e0804a04d3bc00420b3af8000648dfb400a80801c550045f481c27d21c80088082abe90007c8803c6584a0005408affbd0000188014cf66700004,
  0x80c92f0035d080180584a000061d9484001208015290c2bb080420803ee1000b34803c1b2fac000c0801459001d4c80260800fef024730800a08008214f6a348002766628005a0862ea50001cc80701dfacc001a0805f6300187080900804f2500071082ec11a828008601ecc40028080316d00117c803608001cd063b1080202486500018080922f00148081984a8ab003b8095d6000446d39e8000a026f940006080622100121880600800a9905b3f8806c0800d2d028260800224865c00547c4c5c00280801475085c2c800c0800f4302f364802c03c1fc004c08005bf026124800814ec9c000c05425400a00802ec3069bf480cc051abc001208015973023b8801a080067900918483420800b511ed04082f419af4800fc08047bf0240e080540800685079868801c0800aab41c10080740800ac112fcf8804608274c9000d14801808002c5107a24800cc7d6640030,
  0xdd8840084035944000a0800cb50790e0800808003710145d0808408000e9036308800a0802eb7018ccc802c019e34003008000b503b80c8100081798300192c801e08097d90009c080200820e5500028080280800a3907413081d00803e1100049085740813997000ca8818e1d10f4000a080010f87556880060808f150002ac8038081bb51001aa4805a08601070000c8802a080b3e10002ec8024080d081001f3c80283bb05c000c08b0ec0032080028708003d7005d21008205f76c00120803e0902b608802c080083f00b42080c453bde8000608005653999cc8074080034703ba74800c32b21c001c2aba0c0002080321d00c230801e75e434002a0802831004c0080224bef7c006808974890000bc80d00ee674003e08003970066b083305e4e100090963df0017a0801df5001e14837e08000df1baf6081360808b13000a2c8014045d64002e0828f030000f0801e080150b003bc4802c0802a65000c5c8046,
  0x45e84003408009430193ec802608050ed0035488058080d5b900073880ec1435a0004c08198bf0017e8800c0800dc705c19080c60c4dc400360800d3d0010f8807408944bd00005080e80800011080003d185d0100149fe97800d208022e500711480664923f8011e081c5e90006cc80a228e2e80024080392900066080c0080074b7d5aa083f2127ab400460800f473aeb70809629e53c000808073c900fd3c81300800841761bd4800208010853e2db0800608064010008fc803059c444003608025730041d8802a080045d01f4d4801e671c080064080037301f3e080aa1d195c007c08007eb09b994821e01cc7800222eee34008c080003508000671de81d0054106f2400882fd0540018080049d056f34c0060804d050121c8801e08089ef008b14806008ccc7900003c84e6080013900c840808c0c0e38001e080c55f00307480100800355007fbc80c6080003d08000439c5c4100320854dd900003480ae48e0800042,
  0x801a3f031b08823289f75404b8080f1d500046c801e080030103bed8804c0800eef111510822808001a30146408036432a14001408018d904118c80240285dc003c0802fcf0032b4800a0e6b6800140802897002b70801268afbc004c080135d014c7c8008080013908002a1049dfd001c08ebfc005c0301cc000c0800853042604802408002810805fc804e200048001005365800180800aa91fff388048071ef8000c03438000420800a493f02ac80920820e61000368800608016af00409c801e05aaf00070106d10005604e6a402a0080008303efe485ac459274013e244ff0001201a30c001008151c3000fcc801208002c573ce78801e0a773c00b009007c002e0f3e700036080004908001af07548d00060802c23001b48804a8a7b74002e1994b80014080004908003590512010036080ce51002bf480840a315ad000014801c1f533c003c08001012153948020,
  0xc52b00004808000c508000e5286b910020d74410000a6724d4010802f964001e0800bc3006b70801a08014b1007dcc83c6080082338c1b08208080184303de00803008017e10265e08084658a8800500800fd3000f28807608004c75bc53c80e61420c0001008003cb04dbe0807e08633e300003c8044080634300027480360802185001930803c08277cf0001a880ac085f86900006080a40aa4f5b000008801808006a1007528801c196b30004808000e90800407027ea1012e0800fef015d6c818a01fbf000e00200500358080114727bc4080f264dda400040d3e24003208002a1007e508022082c76b0006b480925300f80028080011508c8f8800e0800e27014f7480220801fd3000fd8808a190e9c005a08000a702c790809e0805b4b00835c802e080355102c328803608000c701da8480b6078be0002a6c911c004816ba4c000a114528000e2ce5040022021618007a55e61c004e,
  0x800d3d1a186480960803d3f04d23880b60839d5d0003f4804c080030507effc803605afd8003c080071f0af3808026080282100394480220800ab52e73d0806c7bc04800247fe570007a080063d2908248094196c8c00ba080102b047340806208007090078348042080aee5000358808e04f59c01f208003fd003be8808c080682d0138a08022046d1c0080084e43100008c803c0eef8400280802ab900981c801e0b416800c00800329005b38803803c0f8005a084a8f900009480044ad14400d808ebc070000248036080e2c90003f08074641ed8002a70547c0318080024b01015480064edc7803a8d8933800460d1154003c080321d05f07c801478dd74009a0800c2502dd3881a608065a501fc0c802808272b9000294800e08008ef001b508004036f18004802f5080044080032901ebf080101cf7d000aa080cbd7000b8c80180802e6f004abc8010330b040006,
  0x800293033ad480d2145b00001a0801aad0048bc801e030bb0013808000590800097208de1002a08005fb3d657c800a18565800c8022108003c094f05d000010810c0800185028f38816e168b6403c2080add5000208817e080010f0127a4801a0804f3f017af880400802b3100103880120803c1f004fec801e08005810d423880200806c9b001078802a0800abd00d4d4801e0e1a58005e080735b00135c8006080051b4730d0801801dbe00002080220f14f6a48084083bfed00005c8150080303704e70c8084080cef5007d1480545accbc0028080008b08000ef0f2c0500ce27ad0802e20816849000d9c81da0639e0000c0eeaf8001c109290002401dce8000608006fb011e5c80cc09242400960806f11000d6880501f10480016aa4d4400080802cff01736c804c0afd9400062de268007208496c00e00b897d30000048096082d8db000658820408132050001a080580800511091e30804e,
  0x740c800340815c950000c080240978d80020d8cc88000629bbec00040802e33000a2c80440800e9b00125c80aca37754003c0800bfb00363c80b02e38f4001e07847001b408063f500031881ca0800239080058f006e25008208189f50024308098899200007c0a7778009008002e700bf88803202ddc404d827459c00420801625029b50802c1b77f8002408518750001708010919ef00050285ef00024080177b0a9ad880520802a65000eac800c08017f3000c24802c080914f00880c802a0803335012ac08046080275f001194838c035d1c0150080016f08002ef03ea35000a08038e1005448803008005cb0cf8588012080138732c4cc80300803533001074800203f7000064d633c800b40807aed0020d08050080006b074630801e37c274005208001c1067a108014080029528b8c8803401a340001236e85c000cac647c0014080014b0800281084b8d007e0d2320005e,
  0x84517f0000388064080008b0800119251281004202eddc000608002332222708084029f2800560895a3b0000a4800c08011ab05bf7c802a080404300a7f08006081c771000f74800a1d235000147d4898002a0801567008764800a08002ef007620802a0801051003d5c801adcb698004609f4140032bfab780060080080f001e988018039298000c051d6000d0080392f01b600803c0801499001ed880c20817ff9000be4804608008c300ab788030180000b1487288518097988012a090e25f00002480661a8f680026080673f01817c803015bc24001c040cd4000207b3e0000a080f72d0001a4803033b1e400380800a93018f5c804e080035b0ebde0835a0800665025f6c811208ffbed000018804e08040b10062048026470720000c01d4c8004c0808acd00ecd08018341dc000982a803000d808000e508005cb02ed6101ea080017b42aaf4802a2eecd8008a185664003e,
  0x800b8d11b82c800451846c002c4f823c000408311fb00018c80120804357005fa080140811261004ee880720800955131fe4809618ab880022cfcd5c0018080175d127494806008006498bc07480020806a37000910800a0818b4d00021c80300422f40122081104d00065881fe0803edb002b94862e0801b650010e0800c085eaff0001c8801e5be0240012978ee800200804e9b03c24880640c97e000120f8b74006e97cde0000a08165b5000b7c800eb3f450001c08032b7035da880442c2bd0002a0804e670099bc801c0801229253cbc803088f7dc0144080817d0030cc8050081a6ab00050c80be08001e739876080320330dc000a2a1d8800020800e2103740c805e08011c50031f8800607f5cc000e0801b7304c8808040080074f00210080f608051e300045c801a080017f0423e080a808001eb0c6fd0801c3f865801fe030e1c002008084470070fc85460b55700024,
  0x140d64002471adcc00300802807041254806408002ddbcf7cc800c0803eb900335480120800b93006ed0800c123d3800500807e410111e880120eb57400181a5ce4001c08003a10620ac80f208007c300b408801c08000470800665048991000e0808bf700509c804608018130057488068080229d0051088042838d84005e08005090039d8802002316800cc0800c950bbc0083f0ad4320013e02d4c4007c0800cc701f86c8006080055d04b1e0801808000a30800137098b51000e139d5c001814ef84005808009054c76c4805a0816025002940802010738001f24c3204005e0469e00012cf117c00120416b8001408a394f00005080189548c0008208010f328cc1480360524d0001e1f623c00e60800185052a488028088d485000108807e08097d300216c828a083352100008883c0080035b0070d880100800869005b68803036a3c8001a6151cc001c0801fff15f15c8008,
  0x3f1d800de080051b024f1485a602b1c000a608288c10000cc8038080f22700010480342b34c400120800683517908806c0678600020a8f3e0000a0256d4009832f7ec004c03d044000c08001390800551019e25003608018d700fc00805a0801b3721099c80120800b2d0313c8804e1bf594001e386fd00032080085301237c800a08004a304cf68800839b12800460b9ff4005655a2700004794ce8003208005ad03a60480644fb48c007808000b5045aa4802008f4951000014808a021028010608003e500cd8c80e608023530bb6c0868eb3f16c004a109990004c080062b0c61f8800c020ee0001e080187f00198c80305cfe8c002a0823d950000f0802a080683f0187bc80240c54fc002ac94500000810000297a1e90800c08002a5041e8880480802cef0a37688024080758b003800805408082150073b880060801837000964802408000c5c7779480b4,
  0x5ca300030080024b0252f080240800a630065288018080008b080016f0250990066080135d003da4805a080d9f1005d488078082694d00007881400800ddb00417882e801a498003a742e84012c190074004408002cf0800595007b35001ccfaeb400a4080116f31f76c8034086274004408029d709a78c80300866197000244808408036ad001d2c824a08004930b5c68806608396a90001a4808c0800065025c4c801c066ce4000602e6b000f61be5a4000c0800d3d002064800201db580042419dbc00040800059294e7c8006080010102517080260af54400ea08006d3010eb0826a37092400660801a050070108184bb951800ea170ae400560203c8002a0c8b3930000048024dd9dec0052080413b000d9880682132c80004080ebc100015080480a0140003602ca540018023fc4000601c758003c06dda0001208028130408cc803003915c00aa,
  0x187b4000f688c6b400be03e17801ec0800371016f80843a08107990000f4800a041e9800480a18980054080279b01d1c0801a080035f00dbbc80760801f7b001560812e08058ff00476c80100802bcd08082c80020800065080024b04f5210016080010d01088480560261380022135b9400305c5b9c025a080207d001c3080d60b463c0020b162b4000a08001f700a05080180800df301e240800e080074f006cf48006080015bb931c88064080e159000cf08024080017b06baa88096258ce4002607d6f0000a0801c2d025f1481a6320b900210080013902d6b0812c080204d06fed880a208027d100060481ec55ecdc0066080020b014ab0802eb5e474005a165e4000620819e8b0019cc803c0738f40022540b4000ec0362a8016277044400100800871001f44800c080085f010eb4803049c11c002a03dc98000c08bf28700006080440947cc10000288064,
  0x354ec000a08005c90335d0800c0805d3d015f18802a0a767c003008007e100e22c800cb99ae4005c13093c003c080403f000af481b4080b755000a8c800c68042400021c0948001c1a5b0000ce08009ad2e5f7480e208004250043e0801a8f5f840028a5a4c4001e0801b2f021a20802613891c0130053cac000c07e12c006e0cacc0001c080753b010938804808001070195d880060826e81000294803e090a3000580a17c0020c02f108041435db00000c251bd8004608007f700c4a4807a080155f0738388132023d7c006a08066d100075080440600280010080f503002ad88060024e580024080159b052f80802a080580300087c808c0346dc00120804a23002cb08052082b249000a2c802a055c3800e660a58c002e5d6c90001208007c90a641c803e021250000a4b29f40122080006708000a7096f29000c,
  0x3b2158004e0804ccd0055a48138028adc001e19dca000200a3c60004282561c0052096618004408032cf002950807806f8000024273028007e02588c002a0e27780028081bd99000c1880200800b6f042e4884ae080013d135ef4817a080121d00e8f880a40801c8b174ec080400813c43000240800201b4cc0022082a48500055880620bf5fc000c083714d00043c800a27ac08004a0800b0301d1bc8150080495500dde48030c89d8c00ac341cc400b40809a91002bec8030b84a3c005008034570031ac803c12e6ec004c080961f00d7f4805c2ac31c006405c6ac0086080621700068882ec08003ad4110c0801a7ec08c00100804db300a23c804a080433300954880360b797c00b40800a130b888c80062e305802ac0805f3500e6e081383dce70004c13bd98001408310e100005080a2082204f00070480102669940014,
  0x39f54005c1b88540078080051503a724805a1e580000b808007e1004590800c080673f00b5688036080024b00b5d4800604560000440804bad003ad880ca0802c81008f3481b601ed6801bc080067f03e10080c008118000aa5ec5640022026f280020080fe4b002648802a17d26c00dc4f32b4003808025f700101c8016543300000e267fd4005a0ec570009c080cf550003e880822584ec03189b73cc007a089cf000061f0e640004080195b026bbc801a0800b510746a8800a0f461400080802287001e1c801e2b3d0801000800a750022f883a212945c007e080201b0f9df8800e62d76400720801fb5004918800a080113900174c8002154e10003c08006651452088016b9e6ec00146eac3400060804643000778800608251e90000ec80240459d4001e080029308002cf0070a9005408345a70001c080360802d3b0155b48016,
  0x810c8d002c2880080833e150000b88010032598000c08011c50767a080540ee78800ae48dc2c002004b8d4004010056ad00039c802c171d7c00ac20529c005c16976c039a0802a6505124082fc0818b650002c8800403fe400012080061f002904802cd4413c001208144ad0001a080464353fc002680e378009408054110028208014080143b01b6f88024080028300d0d0805e1b6c0c00f6082caa90000a88134021be00070038c40001a08002ab22dabc8160b6dd44008c082cc150000c4804c080267b000714806e08005570c8bc0805a0809aff006a9c800a4672f8001a0ea91400400800d550551dc812c0800c910a191c810408083e7009bd4822808097930027c4807c0802e03003f6c806208080f5000f388060572ed800a60800a674bc2948012a7c328001a01f6cc0010080085f001d9480320808d0d00ed10801205c9440006094c4002f2,
  0x77c9400920804b77002df883ae0805cc9003fd4801c01df1c002a10eff0005a161c64000e080011905a440807e046424003a7c257000061a423403980fb74c002e0808cdd0008e8809010f3c800260802753003f64801608000599788a080260382f4005850fd84007a604310003c02e4a8011401ab70005246aba4010e453b70000c080d321001ae8800208003c70260b48054080082900473c805e05d15000321979240016080017b160140801a074374001c0331a400020808e1500ee708028591780036608137cf00227481920a8e10002608357c013e081ca7b0001d8802408a3da5000080802208000e5018714802c7d519c004208000bf0800233076ba100660803d1b010784800c33385c0060043f4c0082158568001a0836dbb0001fc804e0802c0901334880e4080f38b000460810808021d70040308154,
  0x802fdb02e8d480400804087000984800608003a901a7908006080241907eedc800e08054c5000ef8804c55c7100044080563f02a20880100803f910003a8805408008f90144c080600d1d00003608003710d725c807286fbb000620800c6d07925c80540824df30002748040db317400748c9cbc013008027d100168c80e608001c109089080de08020ef0d4b3480f008070e501c46c803a0801fd300e220800c039468002a08ac2eb00006c801a080001d235400803c54da6800063bc68400a00802267000774804e08036070007208008080017f1ebef080b20804969001d34803602a3c000300311a000021af71c00281c90740024c343ec003258466003b2080127d00d98c805a0800d2d005bf880b0080078b1673a880a80820821000a4880180800aed769228800a08000353dc37480066088c80006080035f00a47c807e02e2c000020d919c0030080029300cf1c80524bd788010e,
  0x8024670029c48062080154900606880281cfea8005a6b4edc00480800c310016d4800632356800560c1c857000004800a08015970ec8f884220805c7d00c7ac800602d2c800100800685009a0880420806241007134804408c4bc0046080051189eec0800603174c00720800e1d001470803803ad60000409358801aa37575c01c208005c99bfe8080680801c73005b108034081088b001ab8803c0c9270006c032448004244b02c00240801f390007bc803e335030002408164030001d8800a29ad1400ba1212600050080085f03cac0804c04ed68000c080006b025410803e084a45f0000bc801e02c00800a8080edd9000328803008068c5017188800a08a15a500003c80080802bfd0056bc80720e716000d008008410e8f80803c020148001402d0a0017e2417ac00f8271c1c01ae085b1b3000168812e08194a700013480b40803cbf00089c84bc,
  0x801ab912698481700467d401da0800ef92846b08304080240b0011e880a4115a60008408003291d5bc880900a6d78002e1f99ec003008001e7029dcc80c007f044002008030710030948012080107b005b18800a080adc300021c82486530d4001001a1e400180e499c000e08d445f0000388036025b2c008e080013303f54080ae0800a130052d480361185a800a2080059f00404480da2d4a0000160c972c002c0803a13010d5482020801a4d003c1880da080265902399c8262100000b1f9500801e02e5cc00180277ec000808072c700185c806a0802983009450800e071d34001e080ba170082b880344c28d000920beb7c001c263ea4000c0800f6701011c809804495c0060081e00b0017cc81da78d448001008193b5000108803c0802f7d00e9408018081066d0014d08368080125f013840806008017f300118080300801223001fa08070122dc0002a,
  0x141464036408042e30005f4807a08001b713d260803608000e90213748054683b3c0022db13380006077e2c0054080036d005afc819808000e308000e503fe1d009678598801440806b27011310801403d9a80022080042d1579748014080131907cf648004080735700356480200800ddb010bd4805a07b4a000d00800dbd00498080980801e49009eb0810c3674b8003899b098034e27edbc002473f2bc0018084b08900020c8046080017f01747880c8dc452800d808761950000288250080682d001f9880922c7b2c0048080298f0006f4802a1d50c000520807fcd000204801e080032902e9e080066a8204001866efac0012100200015e08097c3001aec8078082314700007c801c0812d5100030c801e045f6000300800fbb001380807e90bf9400740348dc00040cf474000608001b1008fe8809e4490cc0010049254003629544000de,
  0x80c81d0001e4801e09d900002e08001b706b49c803c732c8400120801c550e81888024080207d01b840800208002950609dc800a080332f0017e88002036494003408006790800959002a550060113b2c00140813019000154802a081956b001a00806a080019900912c81b88b7bf4001008058ab0002ac813e2992e0000808af5670000508054145408003c01a0f0002e95606400c21ffb10002408a54d9000028803c080007f9e0110804817edc000e80c73500588080059302472080680806f6500c610805a1d3eb40010080024b78495c800c0805d9500123c805c083a8110000f4808a08001cf008a688034051390001a0800c413ecefc803a034c080072abda04001a02a6b0001608018b90aa06480c025fe3c009e08153350023c88012073304000a080017f36075080980801eef01aea0801888d9b000ee0817317001a94801e164c2800200812347001508807e,
  0x2e5c600024080988700ccd8802c080041b11b280801c08027e30314b8800608092830008c4801a041df80018080bf890002488004087b329000030804802ab4000ae080114704b84c80500582d4071408091d9001d9c81f6080402b0266708024080082716a3e88056052304000a080019116a598804e0806df7003c54806c10c8cc00126026700032080a079003bfc8024080227f007a0c8018084ca7100041c803c0800641196f648066080988300019080460800071549624804e3e0bf8002a148854000c021ccc001208012af004e4880080800b150032f88048234e480004131c1000a4080031d080038f0215790036335204000a1b9fa80002080006d07fd2c801008046f901e3fc801e67621800200802db500303880b209278400d40800815d373ec804804a3a4006c0809a5700022481840801139012b4c822ac7d6a804841d3fd0016267c23c001a0372f8004e,
  0xd61580038080065304bfc880340acb00000ca0c4580014c992c0006408043cf0009a8808a27d05c00b61d4038047a0800071058c3c800a08000c70b5d1081fec63e640008080931900070480d60b0148003c0bbec0004e080b2490006cc80c826906c000a08024850078008044080439300c9c8805e080068304faac800c080450500045c80f808012793d6a54800c08446c006a01bcd8008c24cc5000ea2c87cc001c8d474c001a08004e13051708022080e369002dfc8006096360001a03a5c4004008019970008f480860800c89008c2080940d6e48004a0800ae53d73e48076937c380198080dfb500025884880800199016b9883960ba3dc001608008590a37a08002082a4c100089c80122a41a80064294870000863a1e0000606c34400040cd6bc0060c7f08c004208000e90421088032080024103ac3c8022,
  0x810049000200804cbfb128006cb5f230000608009a9b863ec819a0755b0000c080abdd00a5288046080d2a70004ec802a080074b0813d8803c0816d2f00042082ba21efbc0214080222b0907bc800202e940001e083210700037c80c409d56c00f20690b800be104a9c004e0800101069780802038204000583d21b0002a0f0f84003002ca24004a4d8ef8001802fdf80016275a24007a0802c350b640880163e58240018080444b000abc80741cf75c009c08001c100c274828209e116300000883720802717012314814854e154004e0801aab0ebfc8802c0806401011d1080300800d8700bdd0804c25dbf8002c08019fd0124c080580595b0000eae94c401a8019efc006e0800c4100341880180805471000ab8803a08008cb00e7cc8012033000005408001c936b538804408018c1062ed0802208009fd5067b480068b8a800054,
  0x5b795c001c080c37f001e3c803e01f610000c0800c910079d8806008901490000c8800408004430143d0803c022ae8008c080110b05020080040316080018080263b007f988062081064500067c80760816fff001c08805a080071f004fa480d4080023906fcac8054080469d00073c84b008048010094e481680576f4003a0e57100012187fa4000c08de7c001a080280d00e00080040800295080045d0132490030335928005cd3aaa001c814075000c40be128000608008c300ef4c805403b2d4002c0801565011cfc8022080044f00b4a88002076334003a08001e702e800803c080229f016ba880123a1c04000208001cf009320801008017b3045e40805a080139f29315480840801777001d4c80b4082ea8f00029480f808088ed000a848342080010f080018d01041901b0080131900f428813208000590d735c8064294b7c003c08002d700792c8012b5ff80001a0a712c0078081012d001c9c80ae,
  0x8016db0033e080041d25d8009e200eb40256036ab0000808051250003a0800a08001c90580ec803e0c305000120b89e55000004801004ba2c00085d6ebc007608000a7034ad0807208022ed005c04801a58d3d80094093e19900003080c20cac6c00f60919f2f000020823e0824cb30001748150081e71b0001bc800204cf40004e0817e390001dc80040812be3001d6480240ecb74000208001b14c24d0802a080467b0013cc80a608986470000308240cde4b00056024b44000c0801a11001f64805a051148000a20ae4c000804fa24016017f9ac00560268a80010080095509f888806c08016eb03c7b0810a0f6afc0036080138b0553f0801225cbdc000a080867d0008e880260800b471a7d848018c2d7e400ac0c46140026080446f012928800a080be7500048c842008ece4900002481e207cc40012008005f3005980804c086378d0000d88062,
  0xb9173800ce080161508bea48016aac3a000c6081ca690001ec80c0080064710200c82ac0800853358d64805a0481f8007e759c84000e08320f30000d0801808e8667000040808208007c3007d1c803e708140007c0c4f0800086fd91800100802bbd042f4881140801163149eb0800e080c43300638c80540800c07002644802a045bf8001808026b300b288804c0800905003270820c0800fa300645880e8037b18008402af60010a05f084000a0805e2700a4e8805c64ba4000540486b8001204b22c001008000ef01113c800c12b9ac001804b9cc00680803bd10044e4819e0800c2f15818080661f993c00880236040014080cfc500024481560801fd30aa210803a6cac14028409c0440022d281300032080035908003a101379d0010080b56f00017480180597fc00660800175034cb080c60803071000c0c807a080037702297080cac56c94018e,
  0x8002a148e554805201b9f000380396e00024080349d009ea8801e08004d50270f4806008005d11d0f74800a3e82a80002080631d00028c803c0813c75000e5c80e80800371071cc4802c0804207012e5c800a0803191000b108006080230b11930480680803d7500098c802a0b68a000820800851aad62480b60813caf0004d0812c029498007e080015d080034700a5f504c802dc5c024008030fd088bd4802e080004f09267080a808001eb05c2e0802a0ffcfc003013ae2c00504d1224001c0803a13010d4c80840803ed702b3ec80068b71000048b45eb00014a37bb8003c08016af1218d0801e080b03f00049c80280800abd01917c801e080138706a7e8805403a9e0003808052970176b0803a0a5174003208000bf04a8d882d47f4070019a08034550044cc804601cf50000c08016f70b1588806208e2a40012080195b03cb90807808015bb0170c08004080577d006af8803c2b4340006c,
  0x59a94006408001372518ec801a080026901b9b8803a080175d0079bc800e085382d000038805202052c00320ca40000180800bcb11d49080f0472d3000460821f73000f548096037548004a12932c013e0813d2d00057884860a8404029a0801619001028800a346fec00362ebca8001e0805b2b006bf4800c047f7c006e080094d003868810c2b09e000360525fc003c0800821c8790c800608086c30014d0802a0803cb503654c80120eb9f8001408001910ee330806408000bf0800139078d090002030e44007016c02c000c0fd1dc00263f968000642db41800020a15840018080078b0283e4807208039a7003b208016080097100fb1c802604902800a045f1980074080031300590080d60808fb9001a4c813eb6f50804fa0802d4d0af6b4802872adac007e08203e7000348815c064c2000600802bf3013260804e08030d10037ec8008,
  0x1be3f0012a04d01c00f20801f9d025ad8803a080069d00281482ac0faa7c03b002cc9c005a11b4d800246e3d70000609c554001208013070b7a00800a093da1900000c80745d2da4009ac1a7900036080386f0330fc800209422000240800371027718805e082349d0001bc803c08000e90386ac82e408221a1000f7480ae43c34000703629a0004e08350f9000084801489bfe4000a35a7f8003c03501000960800c8324cc248036080121d011bf880020351bc0030b76ae4001213afb0003c46e6c8004608013d502d6cc801e0807bfd007530848808010a301dce080841a50880078080006b5c7db88052640e84004e8f9b68006208006850955c480180257fc00181a2e3400ca1e9330003608796bb00002481460800971bf40288094080198107b9f080de0372e4008c42845c00409798b40014,
  0x80550d0011d48028081d11d00033c800894df54005434569400400809c4d00039c803c04b4bc00720800059028350805c0280b8000454987000360801a8900f354803c01a37c0066080033b080049d015d810014025ca80036080044f015d3c80280801fe700293480240804601004c5c804eb84e68006e0a0f94008408010793d2e8480603334fc006c03c824043e080003b08003ad05fe4103960803fe901937c802e0801723002c288042080010d03315c800608000e908004a3016f0900122d1854000208728000580804db3011310802a08007e1003b4c80120806e33005b9880180401e800983e4fe8001808070cf00033880100b02c8004e0858dfb000204806c08029a100f03c80660919189000018807408000831b59808004b30688000c0800a81143760800608005cb00459c808607c408002408000b33a7500805808002c517a45080140cdec8000c6db55000542dbf38006c,
  0x1614b8003a02f96400440e77fc000c0800a75001ae48064bb85ac001e0328b0005c08004270388b8802e080472302e734803e08005cf100c60808809c57005a60d52ac003801d18c000c02c08c000c080077905e0dc802e10042800680804a0f0028a88010080016114f4d8808c080025f0698c083060808413000d24801c068c94004402f044004608042f100124880480800419096738805acfa6ec004e080f0cb000d98801808170410026b8802c080006b02f680800a8620140036080078d060000808c080060d0b74e8801c0ed210004a08011270023fc80060800aed019190800c030088000c4edf60004608053ff00c75c810408006a164f9b4811408102df00058c80185d9d4c0018c10a6c004008152ef000a74807803840c000c080aa8d001344804e62ec20004e082ad490001a4801e08000e5020d788302080244d001b9480fa08000f111265083fe,
  0x8060d90004a480540a2c20100000c800634bc90002a080062b002bd4802601db7000a63d1d0c00c208001e70feea0801e34d644005401c9fc00340856c9b000054803c9c81e4002c080061fb1bf44811e044b9800d806835800fc080d211000ae080320924d400b408098dd005174801e080050b0a7498800c0cb8000006083295d00015480700445ec00260814c81001a18803c0ec3b00054080210d1125688012080c17b000704804208002ab00950080240800b99013558804608002f50588e4802408021af154c4480b6081e0f100014884ae08000ad08002dd040705000809220400060802479004300801284b644004e8258c00016c068640032be67f0001c080028701123880120804603001104806e2ef80800ca11dce402c408005a7003f54800208008f9002698805808005ab189a68802a0376a400120800065080010105b7110002090661500001480580cd83c001a,
  0x8002c502144c80100806859004dc4801e0800407003dc8801a083276b0001dc800a08059d1004e0080ea13c88400ea8e6398012e080f04f0023bc80421ff6a8000c080e17f002960806a4ef144004803af5c007a0801273026af8c10c053bb000de02dbdc012201c9f0012008000ad91cd5082140800c950020288080080032901be1880584534f8008cb62ac00028080036d009570800c0e54e8002c0863fb3000100801808003012d2ab080460800cb98e404c800e037858002e080215f02a29480061b93c0007e03611400121262a0012216373c036c082571b000764809c080206504199c812c526304005a7db040001e080bb4300355c8070080015101911c801208001af012c0080680801093006c50801c04f068001a238b04000408003d108007c9005c05007e3c0840002a08025e103249c804e1cbbd0006e0c17ec034012b5740198,
  0x8001250ae244808a080050b00316080361216e40072252e90006408000a3118e18806e1f063c002a080043f079888802a0801ac900159480240803d9d03bdd480040e66c4009c09e7c6100000c801405690c01e00696ac04f00801367012dd480b60acb1cf000008804c3367b00012088e4990000fc800208000df057c388054109ae000240b1008004e01a9bc0016158d30001e081e7e10004ec801208008ad1e74d0805c43bcc8003c080259f00064080049921d80038080824500aac88040080103918ef58801e08059b101fe9c8242459cb8004ca86ff0002a09f024000208017ff013f28800607794401005564c402a209a92803940816a950004208008507fb0000c10d578003c5d5300005a01a3540058080022d1407548062080036d1c7a2880400800ae7001488806e14f4440004087d3dd00015c805a4305c0000e,
  0x803497036198806609b7c0700000c82540941d7300001482d05f083400ea080f961000310802e05238c001808003f585bc3c800e142b2800220a48ec003008002694f3cec804e3427380042191db4000e0800dd3005f38800a080201b132ad4809229ff500010080240b01e0f080b60808e7f0007dc802412727c00340eec14005406270c003c080044f501984807e080018508001a50093a90044b95b50016c0800e8f001bd8808c087dab5000040811e1e4bfc011091675c020203f8a0001425d5d800580802f830017b8801a08005ad08006a300595d01140839f31000314811e080049d00cd5081d00ceff00024080465d046e88802242abb4000e43e75800181502d8000c01ace0000408011ef00e298804208013bb00147c800e0960f80004029fd000fc030c18007801cc68009c08014993455d0808408003979d855880960254340014,
  0x33288006008001d308001f301c6c9008c0206000108054050001e080af750042d4802e08e1be10000188042080481d000594840a0800337005d40818a0801733036bc4802005386c005e7feed0000e70bcac004203e6500016080944500cc24804e125f28003c08146f50021308090080138710ebd080ba7b4bcc007a05ce1800040800e090027c0805408001b103790880480800125078528800c080028308006f7005c110032080094300199c803a0800175080025100c289003208001390cc394801203bef000460803ea1002bec801a70b0b002b20801471040d2c81fe2072f000ba04d83c026a080d1030022a880180800167019328804c1913a000180a08f0006c5823480078080131902de88801895a1680036a3e30c004206a3c8002602e8a4000a080903b000768802a084ca290002dc810e08031ed030bb8806c03c120000203722c00ae0714400004,
  0x800dbd08071c8072091ccc3000010802404f408005a0801c4f058334814808a221b0000248120c089c4003608009d94e27d8800e0806f9d0044ec804203ff58003c08024fb00ae80800408008f90048d88020082b01f00048880a20cb1bc001c08001bb04d814805a085bb4f000258802c068950006c12204800520811a4d00078c802c06ceb400b404bca4002a0801b470015e0808e094d20300002480082d1c0c001e08000e908000ef4314090078084464b0000c8800c08005d107c4f080420806ae1001bac809c080de6d00207484868fa4280214055440003008025310007208008088946b000050802208025f700320480260800241270dc080fc08e5faf000038801c8e5450001e06f81c006e08001cf185168802a08004550e66b4803c07ad3400e208005cb02cad880f2129efc00760802c57000ac88050030c2800640800517929af0801801b78000240e66b8002c08005b30027e08184,
  0x5bb2c00034b891b8009201e76c001c0851ad50000848006080008308006fd030691001a0d3fcc0046246990001e2efaf4001e0833749000078800c08010e7003ea0807e0800b6f00276c80680800779023b3482f80f35dc01aa15c030018c080d06f005928819808080770009a8805c0800b2d01fab0805a08043930023e4804015c03c012208129d30038d880700504d8002cc19ea000240817bbd0004d880301332b8000c0800d6900e420800a0820b5d00021c808604cd80002808038cf0058b080060350ac004a0212b000060d36e40030080d9f7000fec80e818987c003208002ef004c908004080139f005a4880f6083c0dd00012c80860800185039d90802210e60c002ab24b9800f0080680300106880020801d69003bcc802a2bc6a00010246300050a45540c004e1964d0001a08022750711a4802e0813559003840804e080931f0027e48038,
  0xa73a1c002887717c006c08003a925c77c806208023ad0d1890802a080043fcd9b14801c18576c00921f55c000120801a05012adc805a07f08801f67451ac018c089706100003c80480805189001524801407061c009c080010d017fcc80460804bbb02350880900800577101ec881ac08f2f0003a12e244000e0387e00012083a87300006480180800b151a726c81c6100000b838800819e08008bd5d2fac80fc0807b190095f480e40d18a4000208010a5001100800690568c004802c4dc004208b51c300002080106e8140003205417c0018d9f1cc001008072fd000bac805608009d91b18e0805808000b308000e50646b1000e24fde40256519348008408002ef08004270127e100f20804c6100184481505729840294080a897001ff4812608011d700339880a80c55b8009c402920000a0a7f64000c1d586c000207bcd0000a0801271005a24806e,
  0x80260f00861080021c782400660800b03027680800a0803a4b0124ec80140cd347f00000482161ead78004c080e52500048082e80f7290010e0809ba100eacc81942a85cc00460806241010560814008003d11cafe0802e0547d400ae08012b500e5f88014084e80000c08000470d43a8801c080669b000bd0805a08068bd0040d48020081a5e7000b5c8010d22ae400aa0806f6100bf6880300aa3d4b000008803c080089f002510809a02e5240006087093f0000908002c98dbc0018083d10b0000c4807e0800cb9001180800a08007c90e41ec805008005f303abc4804008016e5021a74801a080be6f00089883f449f3b000ba80fbbc02580babc4027024e5ec00120afde8000c0514b0002a3eb824002c08466ed000044801e0802363000f988006080179501e8a4802e0a4e2000840c10c8003e05027c00102e9c44005008004070511e480a20528b8001e,
  0x80018508001cf049b9100601493100018080006b040980802a08007374a48048054082102900035480420800acf02ee0080140803217065f68808e42cedc00140801ddb003ae4804c080184300483c80660801a05078a50802c21b91800540802a4f0168d0859204533c020601af00006a1c590c006808003df0285bc80be03c4e0001e08010af17b56c805c0802ccb00de048040080006b02bddc80380800623080044802822e81c000e08007bb09eb908010398a300038080004708000f1243b01001e082ed3b00035c80cc1e28cc0006146720000c08003135ae27880a8080b880028080267b086cb8803c0ac17000de08003fd55a99483626f241000b8080027748ed0081500811117002ca081388d969000680801b650568a0803c0800191080062b009879003c22bc70000a08078bf00024c8026080efe9001850803008010c9003bb0800c0800e7d001d188006030b54007004734c006e081aa29001db080a0,
  0x80041b108c88803408031270171f0812201d35402ee08070e501c8508490080a331001050801a18940c0006081061f000610804e08145df0020cc800c08013c3045c8c805802219400301ab83c00200801139130a44802810be4c002a1361e800180318d8000e0801583005d1c805a080e8a500062880640804aef00ba008014082c6fb0004a880164c8a5c003608000f10276c080b4914e3800501dfa28001008175eb0008b88134080214f02d310806a0800fd11f1bbc80cc080179b00135c811405ec74001e03ca20006e08019970045bc800a0800551152cd08014083cfe90000888072080c18d000364800a0800047037ef0800208077c50164848100080283d000a14806e0803d75009fb0835a08019b1006494811408da19d00001c801c47eeb4017050bf7c00220b0e98002c051aa000820801c9900957c806608116950000f08050080064901121080a2080a88f0004dc80480289dc00d6,
  0x800e9b2ee1d4814c8d719c02943fc2e402629d1f70005c08016f90a65f8805a052ccc005208018711c27e080140800bf50257f8806c080052f0cb96080a008001fd01c560804e7ff4f4000808004fd4a8fcc800a53e020012208027e300c4ac8028087d4950000e4801825bbac00aa0800b2d20b108801608000e50220d480a808046270071c4800223ca68003072ef18001e08025730026a4807601a040003c0856d070000788008273748007e03fe0c01720800d030d0b7880ba85733402300805abb00a83482dc025bf4017e08000c1092190803c1963f8000808318470007d880120804109003034803672135800060d0fac004608044ab000960800c0e5c0800021000c400d0080042d0062948014394244001002b524000e4e2680003a4e3b1c00b47212e4003c08000b5080019101e21d000e0807277000df08088080116301860080d4,
  0x80035b1589d8808a0c8dd402e2087a3000880806c1900234080366c075c000e33174800fa1f2594001a0409f000040804223000b28800608006550383dc803808000590388848058080ac8b0030cc803e08000d301d32080585bb0f000123c93e400660801fff1284c0805a0800bf5028314802a08cde5300001880140800301044f5080be8944ec01020dd55000ec080b90300419880f40890725000090804408001993494c8806c08043a5038870806a0801877000d2c801ea43e20006c080481300064883b608000fb01348c8060080329f00a48c80360806ac10037108058080260501f2c0801e2ba55c0078092c34007a0800a75006b20802e2328fc002036ecb4005e08007570823c880861d84e4011e08019b100d500803208007370152b480420aaf78000c0a6600001c24f97800f00806c8300034880c2813214001c08005f319f6bc803c0b00dc0060,
  0x10000890feb8880d808b5537000028800467ff5000ae0801acf0d85348132080164f000bd08026081a5330012bc8034057b4c00440800527096e448118080cd3f000d44838c080006d03131c801c053cc40060080321702d234800e5679b8000c08000c725b20080702740e001e2080470501b754829473fafc00780803a130327f4801c080d265000ad4801a065828002a080095913289c8016725a78003001f9c800da8d3b5c0028080009d08006ad01cb6d006eaa8948004808000c531e2c8802201f74c00060800c7754bf28800c08023630007e08006080036d07479c80320801aa70017308426080be9f0006a4801608028970282d880082347180004080020ba388a08006a72d94004e0800c9500361880b06b13e8012a0802b6d00668480122c952000620807c490005d48034021ffc01940801e2500b3b48226080006d0a080080ea0800137015e1c800208000b502bb388046c9c804007a,
  0x800aab0032108048080013dd8804080060d221c006c09dc2c100000c800e1c7bc001cc187938009623aaec00bc2e3bdc00e4082b9cf00043482dc081efc014a099250005209d8eb500000c803c04c74c0012052cb0001e2a8c940002083aa0b0003108076bf160c003c02664c001436374c00183bc7c401c2049870002e080b71d0013748018080172300285c80564462b80004081b7d90005108018dcc8c0006e0800aa907f4e4804c080180700216c800647d9c00048080179f002b508042080b9470005ac83800800a67003524833c01d08c015c0802c2f00e59c8048733754002a081e9230000888006278ecc00160801517001020803c0800f250c7fc8808a031bb400300802db500444c80de08006176bbea88018080011b032148803008000972d3d38806210b13400342c997c0062080002508b9e880a20800517002d7c8066,
  0x80521f0087f08018080001341d9c08062080035508003590052cd04c608004fd007b3080183522c0008c02f2e800280804339000cd8802008033470044988004080025908004b1017eb10044ab3668002a0801b2500e22480b2080279b00db30809608016a9001524803e04da8800422e8c04001e25587800040810691005a608044080142f00152880580801bd108c3e8805008003df026db881cc2d6630013ad87e7c001808022ed000ecc800a08989d700001880140800b233d643080a020f9d000a20802f81089cc4805008005c931ef3482ca08254510003b881d208012711be0f480300803b1b0007d480060800c732a5bf8803c5f00d000b4080017f07b8e880600800241022d5880d408000490743008034080017516b1c88012080031303e76c801a0860a1b000040801890a2500048081604b001880803c08005170060f880420829b550002bc804814064400343db264000806db4c027c01cc840060080768500f2cc803a,
  0x802f410016f881b008003df013e7880f6080042dbf7f6c80200818b9300085c800a3578e800500b16e8003c0807039002da0802208000e908000f122ffa5001a739948001e7a8b04007608001c90544808050083712f0000e08018080161b00a99080780807957000ac0801633207c001203d4d0000278762400222ed6e8002cacd590001e08000c73508648010080116900294c806608009a9002e68801210592400865d5968001e3b2c9c00a208001850fdbc881009747a8028e0236ac001a08000350f174884ea080016701f164800e08002bd312d28800604cc4c00b4080085d226d8c802208000e51c9e0080242fc7d80020020828001e08026150035d4805e081e63d00198080080b371000120800335007364803408001990183fc801401dcec002a080003d542be880a808019970096f881c0080b7290008e880a211642401d408026590664a48008c0facc0016,
  0x8002dd0fda0c80400800c9d0057fc800e09257a10000408070080067fd1a7e080a808009a380e1d082585e6f200290027440001008012790ad8e080080800d8b00c25080160800f7f01647c806c080ff4d0002f4800e39f790003c0803775000c9880163af2fc000e08024050047f0804808003a90524e0804808001cf08004e1010ff100120811de500332c800c0805f3300c62c80100801a87070b6c808c0adce4003427575400d208002695afff0813e5622840032483650002e02fd6c0114496524015e080055d2eb170821017b7f0007e01a6a402105ce5d400d808001a3012c5c8064080293f0658a4801809897e500000c800808003fd098a94805a08023dd014a28800c0800bf51342308066080366d00c8d4807c08006fb00504c800c433f140018091734005a035af0003c023fe800243844b0000c0800bcb1ae78880060808bfd004584810460b084033a0f8670009c,
  0x8004b1c10630806a08aa4af00009c803003cf6c001e08002231a64c0805a0800089080062f03dcbd0008080b1e5000dac802209b6580032660c1c005a080ee190002e0800a0802cb30140f480182df204001e1373a0001a0757dc00460326a0000684b3040014097fa3b0000148040063d5c00b4069eac00320229600030226e80004e269f4400ee0801a510032588042099f69d00000c8006080204d141f18805403cbd0009c1de72801f40801e2f0109f082fa080b885006244823a08000ad0617c8801c0800737a4835080300809f43000390801a0bb9640018080957500989c800608009ad020140804220f6d40046023af0000e4693540028510024026c08020110e85d4808a033f08004608019b120df6c801e5b2210002408106930021d8803c080b993000bd08018080083f3e496080120803f7d0032dc80120800a97007248800c08002592c13c08032,
  0x8008dd0108b88048080010f0800287014d99002202a09c00260803ed7001d78801608027550022a480184143b4014c0802a8306bef48012501bc000280884f5900003080680801931097f60805808000c708001cd04ffb10050059c90002a08a069700004c80242037ac00640809127004f5c8222080283d001278862a8a68c400620de0d0000a08046130003fc80020800623002488800a10329c001208004c1004ec0802c0801ec7000f3880a817d4e800104453f800a20b74440020080959b00057480280800959003eac801a0801871009910801e101294005a0825aa5000080800c1a7098000c95b07000124f86d400221ec2b8001a02312c002a081a3f30002208058080f96d002df080020800aab00ca4c808a08070ff000578802a080f269000214800c022504010e080056500391081664c9dc402f017279c0486080115f0028d880c6abaaa400280800e9b0035348026,
  0x801981067140827c1a4b58003608039b300bc7c801402909c000c4d969c001214e13800061567fc00220800b033e1a08801a078ddc006008003350a5a34812a080c803000420806008020fb0066608020882ca0007602985c00fc080074f07103481520804d0f0210588282080188f0efe34819e990da8007e080483d019b7c808e08000ef09a800800c08003b90093d8801806b028000602cacc00542eb66c003808044ad003fec800a08135fd00018080382657f0003401c608005c57d090001813bd400010031aa0004e0800133080023b01c735000217140000600801ff301234080a00804639001e00869c01f00800b403d32001e20800a8b001e1c8018084d87500010c80100802c230007ec806854809c0010080246b0115748126081e10002c27ff08002e08010510419648002080238f00a3e8801222b6ac00062b8e380018,
  0x4f8630000c080024b0100c8809e0c2698f000004802a936358002e0800c2f001dc4805c03c4cc002a1961c000720803c4f0156d480a6080015b08001c90c939100600805455008430804a29fb34003a26c178003e04749400040806b5f00a85480200297ac023e7e6c7803d2080085d147aec82000801fe1000874803007990c002803783c003e08045e3004508808a1604e400b208000473951c08012721a1c00480800d010085d4802008024c5001f0c801208002ddae797880220213b4000e0813ba900099880dc08013c3165a5080a20800fa10034bc801e55a190000206f67c0156080ab9d0005208024080031d01d998801c0800f2500e9a080180803cf100f9f0809e08007cd7b686c809a0fef40018039b4c000de0800b2d14b89c8324080107301baec8054081b685001224800e0806b75002cf8801c0801fbb00b040806808007f70026b0801c9ad8f8001a2bc40c0022,
  0x80317f00dec880044b63f0007e08015cd02e07480bc6cdec400240801e0711ad5480400804031000534809c03db24014c084d61700010484ae08008ad02440880545886600042080d4890007748090080134301f5e480200802a1d00055c80063b33f000760800e87018edc80d209d0e0010e05f694001a142af0000a0800bc30079d4800608003730188d08054088d28006e98b1a4001c080008920d78c802008021d7087cdc8030040a44002455a0ec0078091174000608008bf0516b08024080041b7715c8802a0f1bac003c0803daf00083c8028080e4e900584480300252240054080189b020e4482060b42c8058009a03800500810b950013d8803a4a19fc010401baac007008003d76606fc8012080e95100364880c80800f4f192608800c080864d005c3080040804135000678800e0f5eb4007c080443f00078c803013752c003e080092f13f3788064,
  0x8013d501d200803a2d1a0400480599f4003e080006506f880800608001f7262dd4801c085239f0000e480eca78364009a0801541055bf0801a0806df700028480300813edd0010dc801297aba80058080021d0105d8800208000e304c70c8198080051730094c80160800d03062b388002080062f02b634808808007b504a88c808432d354006c4a82cc05d886871400a808040df000434805a0376c0006a0804be300bf9480783189fc00486f9e4c000c08011e7000d2c808a0800313a18ec080366c74f40012a74ab0001aacb694005208008c3003e58803e033fd4002880fd24002608002931f57c080300801607000a608004080288102671880300801871005118808c3ef26000964afe3400666b92180010082920f000978801808006d911524880021327c4001810efc4002e66dbd80074082c7df000320800a08002332fccf4804808234f50002dc8002,
  0x217594004c195894004825c61400080806d6100a31c801608001070800175018d09003c081ac5f0002d080021d46d4004e08003df143110801e0802185007b5c804808004070262ac819601f1b8001a08002bd097a2480f60800c3104049880300387b80070026d18000c08017cb002ca0803c29fb38004e0800d7902592c817c080011928df5c806c0801a03012ba4841204c8d801580813e0d001b68809071e25800220801b2514120480120801aad003de0801e080064771de648012053a00000e0801ae3000dc4802e0800b23001fc8804a080024b67220c813c08452830003b4801a141148004e0c63bef000004804c020a9c000e2c2228006a080052f01b444800e080031d00cc5880340801ba7058aa0801a080374500feec805e0800a4927fed0806e09eccc01540800107018d2c80ea17041800c80b2538059201c7c400f003d7940032084baab0002e0801206b2e4001e,
  0x2061fc01a4080ab050003e4802026095c00a6c976b0000e082830f000e54815069517c000a080023303c000802c0b1dc9f00000880100802507032a78803e02059c00888950a4005c08053ff000424803c0805e9f00dfac800a2a0eb800260800bfb0035cc802a085f7cd000028804e0819dc90000c480600800565054c1c80540800449a396248064813dd40056035ba000641ac118008c062240001814c090004670cb54002a080b26d00069080980801c3d05b58080760cc9fc0014be373c0076080007108000ad09018100500283a0001e5f399c00c0080102b01b6ac81d8080491f00051c8102061cb0003e08b1d404a83554c40050080a8c70015dc803c080134f01f9248004080683f0003b4802c080010103fa94804ca3095c0038154e2c0040080040fd0332c810e09de48003208917590000ec8006093d4800c40805209004dd08002,
  0x8087cb0042648084071bdc00060800a991d5f60803c02b3b8000c08c770004c28135800cc08006a107452082e408029d708b64880700800de502ebd8808c080032902cb6080280800c0b009e1084380856d5f00012080f608106c9000a14802a031fe0003209d96c001c08013191d103c80680802bfd001574802e1a4d980014080116934d4b0804e0803f670187648054080135d0bb2ac803c09662fb00001c8010080792b0024b480020801c2b002cb080480801a6b00158080120801d2306ac34801e08005b30321e080124adb240016080028d3b9f70802055b1900030a0d890020a122f5c00e8080110b546cfc80060ec04000ae6a22c4004e2104c8002004c23801c00800727010488820408002e7008b8080140435680024590890001e0ed9c4009c845fe4006c0812dc10002748052080683b0005a0803e0800e7d00174480101ecffc00de15ff180192,
  0x8a19a400620800c83004648806a0ccf3c000e0800647002ac8801c08021e9000a508270143d3000680218000228080139f00505080b20805dd300116481a6080370700410080fa0803091001f2c82d8080009d9c22fc800c086503f00006480160800b15303468800c08137470021008014081f9db000338801e11a86c005808001850094bc809cbc2d7c0042080045d012c90801808119e1002400800e75ca6c004801db7c00060800823005de8801e0ffd3400666a29400012080026b08003d1016cc5003a02f1180018046788034808003770821288498080460902e5a8800e080038b01454c801e033ca00048702110001e043c1c00361b7be8001808004a90633c8802a025fac005a01fed00028185760006208052b1000e1480160800c6102025080120b3ea4000608008dd2d3180800e082847b00070c8034080142f10272c800e0778a00018081bacf000130801e,
  0x923e9f000034802e05adc803fc0802665007020800c064c080012080597500062480381bfebc002e080429d03d9c88008a30588000a061c2c00382ae59400040800641002574802abeda48005008062d70021e880fc116710004202062c001608177b5001c2080300800805288a80800ec0cebc0010c8ed4c00061abcf800060dfb9c002608cabf100002080540bfed800301d1848003608005fb01e78480120800d21086a08801c04d85000146810c80192080833f016444851408006fd005ae48042080186701e858800e0803199001bd48016996cf0000e087a6b300010c8018080266900f2b480286e11ec0080482f7400c6080ab11000fb8800c1f7cf0000a63e28c00900821383000ad48006080001f0bc250804e08086e900044480140ba484000a0844c8000c1075200044035ed8009c080ea430006208082,
  0x809b9300da3c805408012fd0082cc806a080028133a23080fc08007610b0928806258487c00362d7268001608051a701371c801466e80c006008033ad00547480e4cb9bdc00880819def0008c48026021dd0018c08128150004b8804008238370000d8804e080010f01c3a4803e521ba00078080155f02d4708030520990005e090a131000054818c02f5bc02d0081d2c1000474805c0800905003b3c80280c3dbc0044080b79100166c8048081ffff0004fc80420805e8500299880045fde1000482311e0017c05f198013c916d10009e36e6fc01f00801b470b65148030080010f018d8c800855814c00220801979000ba0805607c31c0016080727700745880d4081d701001420803c08044db00602880309f8608000608001b19dc3ac802e080ab89005d60800808042cb00dc10803a946fec006e080421f02f080801e08002a50187cc805e4f5a08019e31dbec03ec,
  0x8006d366dbc0801e03105c001a08039ef0076f080160800151012354800e0801ae30021f8804e047eac01720800511043de88192030dec01f44636dc0006b108f0002808001a568f2e0802a0800f4f3efb14803c528e0400e60a949a300000881560808ac7000c7c800a08051970002e88006d30e3c006c4c4cf402b2080011b08002f5031201008c080e76100027880485d4828005a050dac000c4efb8c00160cb6a00044636808001c023be0007808035090078f080e401d7d802120800fbb16342c802e03514800ce0e70f4003c08006f70f238c80468329f800180800089038d78801e1b6ce400260a11f0f000010802e08016c3013bfc818c08007ed1d3b1480320a978cb00000880244260d0002801bc6000b4b852b8004a08004cf03df84802408012710026d4802a0802a8300ccf880300745b8000a01fd4c023c40743400d8,
  0x80365307119c802a08008ef008f10803e0801021006974804001d4e4003c080082300512480380800ae7001c6480960803d21002d80802208016551a5bfc809611ebf0001808068ef002be08014031408003a0800527025e54804a3fc290005808001cd03c600815e0801fd3003c7c82100c5fbc000a08000d3028d70800c11f2980048080038f504be8812c4b5d3002181b6b600234080067f00c838807c06d68000e00818fdf0013c080340527b800066aaff4000808003df015b0c805e34a2800030080007108000831b44a1005c080277f02f7c8802e08003130800679009fcd0048080024b013f7480a8080c0b5004c1480c00827e2700012c8104084544000a2b539002820806493024714800208003e5027ea880604b9128003c08001fd03e5d0807c08001b700c888838c0801a3f00de4081b00801a03125fe0801c083c5a100004880120814347001b6c802608013ed00141880060801aab1c19bc806a08013c3019de8800c,
  0x8001df0c98f480744bb6fc002e080d60f0002408086081ee4002e0ab558013ac627ac001e3289e802320800dff00506480620803b5300188080520836bab0003fc804e11f7c000a408000c108000e58150490012046fb40016258d68001a053fa4002e0f5328002c974ec000220b2344001492c95400d208047bf02b9108028080004761d520805008013810246408016100002ba4f46c805a080016f2a4320801e0801ce1000b4c8030080039724954c8006346938009c080034709720080240802c0f00052880cc080037302e6e08108da8050004a081ac0f000acc820a6030c800581f9f680014957190002822ecc000443dd8a80030083f6950000f8836008011450068c883a8be4098002209c30c000c08003b301545c80240801d3900df5c802a0801a2f129bd08074026b4800d609c60c000c01edbc005056e01c0010,
  0x2180400fe080dc0d003b488042087962d0001548022069300000ebaaa14007e04ac48001806f8080028080156b08c59880240800aa900d1a080448473d802b00803bb90008e8800208021f500487c810043875c05360814c75000a48801e0c799c000a279b58000608002cf0092948048080023300f4ec800e0800419045dc08058079bf00026080003505e72c809604b488004e09082c000608162a3002e108024059f38000a0808af500279c81f204f53000021f534c013e08001251186f08052048abc00082a9e5c0018072274003c08004c12e1e94823208692470001b08114080016f080022d009d090020080179f000e68805208089db002a84805408003cb0066fc80380802af1007ed4809608007ed033760803a17df24001ec0915000249baa6800149b36000054092288007007cb1801ca0803b9f006724831608002cf01d7a8805a,
  0x3107d000122f319c001e080f58d004e908062192184001c080006d08001610a7d9d01a4094019b00000c82dc084bee100003c80900800025080017f07913500143a9a8c0022200208003e08009fd2752048096083899f000640804e080b1050064848018a8861400840802513000664835801ce6c0018080064d1dc6048056290720004e080675b00196c80ac08000d3080010f04950d00201bf23c0016080732b000300806e087e27100007c803c2f92cc001c080035500e2bc802608072190002a8801c09741000f00800427022f50802c0800d3d0030c8803c05a4c000303873e0009a114bc4004e083877d000090818808006fb3535008136bb9794004204b2d00032081764b0000dc8084080823300a10c804608006b905aa38804e043a1c00e404a6c401ce16d3e802600e28c80024032110005414735800040b9220000c408708001a0822e730002bc8028,
  0x8210b9000ce480de019e4802cc075f50009012b5f0000c0800e59000f88801c0800089771c008042080269b00eba480241021d40018080002f1e0114802a0800fef09d170804a0833dbb0001e48006088447900005080180f45a0001c069ee8001a05e87400882a32dc01be080083305480881e4065820019e044ed401220816ebf0001a0800a0418ec001a1eb0a800220801e4d0264cc808c085397500004c80060804ffd02eb10804008069710006308018080b2f9001bc08066a36e9c006c99146402f008052eb0011ec8012183dd800160810a0f0000fc800e0807e41008ff080181520e0003a0723e400e674072000a0c20a60003203b3e4006c08193e100016c8088793a3400c61754b800aa08021c70007fc82aa08001b7024f6080240800ce301e16880a43277d000360803d19000404802208007db9235208042088db150000548006,
  0x106b30053a080927d000da4802a0833fad0001988024080098501806080206ce1a00048084f5000066cdbbc004e08090230072288078083b9ad0004e88042749e1c02101611ac00780802a97000b8c8028080103906f68480020805a950002f0805a0806731016ba4802208001391db098805a08056d5009e1c805008006d303a7cc80885a561c001a795f40000408000d3133a2880720df6a40006080129700172880bc096c70000a7ebd54001a8f93980084169b8004cc080acf1004e1880f03ee4b8002005a7a8000a080106900191480123bb770000608002a1393f54808008040610007c48006872138000606f92c004c0aa6f400a40b441c001c0802c57023364807e080010f08001b10da929010802d94800120800481003bc4801e3b09e8000202359c000a0783f0006208bd24d0000148046da2c80023c0800c5f1fcc5881a2,
  0x80a2910054cc80da0aca30001662199c024c1de9bc00fc080224b07c88481b001ffbc0014d2847c002808016bd1500fc80aa142d48001e080500300084481028823c8004c08107ef000f30806608006d9010a04800e071ff8002408000a308000b3b23f41000a04796400300800a7501dbec801a315518000a18e844004e08002b300d218803e0800d2100e6d48030080f8a1000a9480f603e920004808076550007d081180801105001fe08104156aa801c6080008304ebdc804e0ad670017072e570005e08029f300450c81582cfb1c018a08009eb0026d0807a0801e0703c394807e5992a0003c0e14d800180800115404a68800449239000200804601000730805e0801b2f0066fc80329e5a90000a0803dbb019b0c802408004250249b48072752610001e080061f269dcc80180e778c0018a215e40024452274006e0297100010,
  0x2115fc0066066000003c0b7768020608000f1014cd48006022210001650c184006c081341d0000cc8020080004f05026c800a048198000867cdd8009c01c73000221b3eac0036234ea0014a0801c090c351c81dc99c87400cc0414ac00a2417ce80040080011903e0e8800610d19c00621ad57800461cce8400420802f4500d6c8800e08004bd0096a48058381b34004e080018500a6b0801408077c50023d8805a074e0c03240803d7b002a74804c131fc4003e27d9b800160800db700444c819a577e0800d8028b28004c08221d10007b0802c084f1bf000038802e025e9c006e0807825000d40804008002690daf40802a080004707092c806c08011f504eec4802a08000c71ca340803c0802a0100124881708d3ba8003608007db00faac813802170c000408003350046bc800c01f734000e0a78100076,
  0x802afb05b28880a8084e6cb0002c8801008002230440b8810e081bf23000a4483de0800e2108dff080022fce340480080029301ddd4800cd26ebc007608003fb00ec2880120800b3f0125ac80660562f8008a08007d3666f84802c08085d500073c801803ecd4002a63a9e80004081e5350013208086080021d74f6848028050e8c0006084e6b3000048803c08000b5013e00805008004ff04d320803608027b9002ac4805e080285d071f5880120801d5d09f09c805a31c4a000448e2c280046080011b3c0c84807a038428001e8cfa64002a361b28012018ce780054081108700236080180801a51035f908040a724d000389515c000ca08002a5065e14800c0801d09028ee480a80800241080025707146d028408057770051d482fe356c400080080047f0059c0806008002c59f7f0080042d1e48005008005090113d88072084ea31000044804e0da098004ecc538c00a608260f30000908012,
  0x80035512dd7c800e0808b0700e8b8800602f12c00400280bc004e023af0006e76fdcc008e080062f0101e8803006c6d80036053b5c000609b640006c416a78004a080037100495480480807969003eb4800601e578005a0800985069f8c804635d79800180a303800360816bcb0002348060597e7c0074457acc03e8125dcc00a20801d53018ae081166ba10c00be08006c53aa0e880080609880042080095f006a84804022026c003c0802683052fec80360800cb906c9008006b350bc00320801d1b0071f081a855a4c001a41e8b08008a080353b0032dc800e0814bff000ab88022081c9190000e480927daca0001e0844245000284800408008a5002844800e08001e700a300800c080024b00825880244697e0004008001d3080026b008fa1000e0893e4000c091b8e9000014801c01ecb40032ae3f50002e08002f918609c806e,
  0x2b914001a53710003c007e88000181540300016085223500039c80424655a0005c0649a80052284b2c00269790e8002808007d3010788803008002bd097ab8802c046cf00036080108510e844800c024be4006608011d10018a08034046ab8001a01c6c400220807195000e40800608665e70000b480180800aed00c00c8030026424001a149810001008123370008d0800808012c10130c0803c0dbae8005808001390800265081d09000238d8d4007e0822cdf000c38804008077cf00037880e60805fc5002adc803c20fc8c000a0873dfb0000c080d208002870229a4801a08045550010d8805408001af056bc0801c08000e9080020b0216d90264ba4bc001e2080139d0a771c805e0816c430000c0800208011f500a7e4802a281948006c026750001e0801583001004810216261003b2082bd870003e4800e0413f0004808058d3006040801201da2c0064,
  0xd42a0005a1c7ffc0042a6aa680040080139336592880c608830c9000144834a1895f80018103b98003c02f72000102dcd800090080445300042082a80800e9500e5f08046080005304bf6c805008001075e446480420801c2d0d4420807619776c002a0805243000c60800e080ab89000ed4803611a02800580c7b780014080099b15dc40802a0801a230e5e7c801c2141ac00cc13cf5c0068080433901e314807030e2ec002a02f0280078883ab803c008007371377a88038080004777664880900805d1900f0b8827608001c9011174811a083385f00006881500c3028001804c468003669be0c00040564fc00420657f0002a0805da901aff480783cf5dc003c08010c937e7a480120392d000020802fa5000884801c080006b05052c804a080098f002500804e04e944000402424c00560800bb7001a908076025bb404c8,
  0x2a8d4003c0bff14003a08012b50082c88002080005908001fd02e095004e0800b470014c880480800dc7010208800a06d9bc010418a3b4022c08bb3ed00009c80020800883046fa0801e14ede4005a8d725000f0080115f0243b0809a4b2b8c000e080ee7b000c40809a2570340056154720000c080023b3be9a8803c080315d042d10802808000e5d2b400802c0801ca502f638812c080567101417080064264cc009a0965db10000308038080d94f002c6080180807f8700043080101ba8f0001e0de4a4017a0801c3d0340e08138081c50d0000f0803e08002870376dc804e0800f4301bf088022358f440068082c49700056c80dc2b5a2c01320802911000e28846808000f1a9afe88024318ab00054186c18002a080133700771c8012080a12900051080380261400024083bb51000058800608025cf00100480180a5184008a08001f700b8a88024675d600024303458003c,
  0x8002bd3fd2fcc0200800511002df4800a080026b2d4d40801ed9746c0042080028304728080142846a80072080586d008ca4808a1108a0000a08000430594fc805a08005cf08e008806c08006bb003540800eabf764000c10000113b8f348028080102122125c84c20801003003e2880d84c44a8002c0800f4735ccb0801c08001bb58cc0880300804963000d08806e092d94002a0804e79013498802a080e68f0003a4800a0800cf75008808020abdb40004c084678700016880080810d530009f880186a7f3800960cd68400e4080f0c000408016ed20a41482de0805c0f0009d080960800cf1001b14806a08214450000908024515388000e080952d00ea2c80105108c4003c035bec00a408029a1000fd4803664b50000840806e3b001e28812a0800115080013901cf15018c02df540288080a5e90003cc80421e11280002081c493000c1c806c08018eb0364dc802809b03400020800cb31f7458802a,
  0x805d3d0011c4800635f940003097bba000b43ded0801380b6d48003292919400042deeec007a039698003c08005d5015c70800c09aa48000608007db2a102482b830385400dc0801d890109a48012080abd70014408128274ff003422e432401500c6e3c00282bd28c003e080022d5f0780803a0e678400180805f110164ac8014080033500a90c8016082eead0001f880620806c7300040c80060808f150008d88040225fa8009c56580000c0080009702d7808002462514008e0801bd9000ba080368e110c001806762c0030080055d05b64480260730e80004081f66d00063080120800827004164808a9c1ae80006080022d019404805a08372b90000488072c8bc14013a1303c0020e03b904024e9c9fb8009a080766f00225c80b6db3178004608014a1002a3c8006b568f000020a66f4001c,
  0x2333c400140801675004f04806aac699800781221d800020800eed10e1f4802808029470006cc80440800e7d0016648016149e20000e08005036c84ac807c03048c012e080fa13001bd08066080010121bfa4811a080006102f59083c00f871000b808002a52778c080140806c83008e78804c0801d09002e80807449f3b8002a0be97c008e0806ca1000d388024842a60004852287000a818ab00001e08000e305f0dc81340801a4d04af148150084c5610001348028080bc4100033c800608001eb080023903e76100180e5ef00038026d40002a4b5da4001008005cf006294803c032694000c087054f0000b4803609ba30002c089d68002228e9240026120e08039c67de10006aacc254000c04f9bc00240801d390084fc80360e55f0000c01a6b800ba091341700003c80300825f5100018c803e08170e700020880d0081b2e90003a8801e,
  0x80077300ead880140845a0f00014081740802fcf006058814a50bd140288443734001602bc68003c10bab0001e080194900b214800c24a614001a0801e71003ea8800408002ab072480804408006fd004be8800608f62c000a08008051948c8807aba2fd4004e0807d59000e18822c085e23d000030806c0801ec101cc38800c0800841002400802c3865e80022885bac002621e288018662fd04010c08005570051b481be0dbfc8004eb17ae4001c0800a1f05ee8480360900780056080116900ac6c8070080375d00333c802408b2837000054802c081721b0001ac811808021590164dc81ca30680801440800de705d14080420c66740048042034007611904000180800067049bf0801808018ad000ea080662df4ec00900688a4021c081bec900027c80323de7180012080204d00291480a85eccfc00a8c9bf0c000406a74c003c,
  0x26580002008016b50e5b4080062e651c005e2708880038027d58003008451ed000068800c08023f30a7e908054080020911f0d880720800409007d0c805e080357b0004988020080017f08002e30489f901de080009701e23481460217c000221e035400020ad5f39000008801e0803ff100118c807808023590053e48018080786d01132c807e08000ef214be080460800cf1003c6c803c0800fd9031e54805a08002653bf02880380391e800126e166400220801a4d003c308066080b13100027c80261661f8003c08007ed151000811e11757c01d00801a210028948058080636d0005dc803e0802f6f0080a880065a9a3400420b2a4a300000880cc419770002a080020908004a90080d501840830d4300048c80240d0c2c003211601800780800c5f90b7e8834c0802d070aac40804808000e508000e901c2f1400233455c000a0801b730028f880780825a290002888024080aba7006420802a020274004e08218b10004508084,
  0x80275f03f2f080ea0801db7002e6c80360800cb311ac5082e00801aad002cd080da0b6a340166080abfb0020d0806e0a0654003c080625f000f8c803c047c5c000a01b990002a0813e0d00248480120800581011b9881701ca73801bc085eacf0001a081181712d00060bf0c100060080ded70075f081c8080026b72b820803208010850b12ec800c0800a7501a7c480280817f5f000f6c80388aa0cc002208001fd009de0800608b11c003c080122b000d8c8002b4c87800f00801981181e8882520bcef401b608004a908007c30039c90058a9be880170235f18008e09782400620803cb5000fe8809a0a6ee7d00000c80140966dc00ca080035b371a4881700800293068548815449fc800042043d1c002c03cacc000c080b0510006ac803c080246b0062b48010080b1a900972c80e40800355004cd4800e08000ad080044505015100340803ea1000d68810870dc880354033f900138,
  0x8015d71294c8803c3da7000042081a61d0013d480420800c7320b81880082fd0f800220800151080030500aa0500c608006a319e0d88266c3f6ac001cce1534007808001df00b40c803ead6458001008001eb04ef48804801d4a800620800139025684817a0800b5125ebc08036cb5a3c00e20801d41186810805c085b0eb0002f8805a0816a09002c74800cdb133c001e0804a41000950801c08036f700688880d488b290000a0800053080019921578500069595b000744a1c8801c808012c100b888821a08011c31a178c81741bdb54002a080561501a238801e08079670023f4800c41126400686d645c006408002e70180fc82464f76d0000e54858400a8421c64008408085ff000484803a080009508000b5033b8900b4080207d012ba080061c566c0084092694004a08003b9007c78803c080011b038d80801808131b30003108028080036d06a800801410607800540463300030,
  0x83180100039480100801ee300348c809c080016f48b46c809809b074016e14f998000605aa9c001e08001fd110660807c08000b3015c1880320277e4000c08004fd003494800c42538400160800c3100b7a880ba180000734b62480fe19938800780fb48800100606a8008408003fd0043e0804808001c101e81080bc03026801b416cf50007e080017503ae0c8252153ed002c608023530007f480160802beb010ab8801801ca28006208055270044e480600803e77001b34800a080ea350050108002080010f100cfc80167df220000602000400a20814fab0002d0803e0800e6b06c2bc8094080032b368d3c805c025b040102080f529000190807808009c7796580803606de64013208001d300ea108064080008b0800095061c3900502b17b801da08005770090bc80420712f0002a35a094001608004c101b270809608000c708001d3079c2d005608008c301c778839c02f1800004,
  0x80043f468e8080962c8ea400120a39f000460800ed10015848038080295d010e04806c1131c4001c08041b702e98c800c081e69100059480a8080bb1f00a8fc80120800d3f004ab8805c08090c5001ae080e80800d810452108006080066500ef7c802c07874c000c55ec1c02341237540388080630500171c80f23a1ac8001c1ddc000048080139f0016b0803601f9a400540802659001404807a0800f250108f880f4080121f06ca80804a908564004c080025f009bac800c4e91d4002008020ab0b456c801e974bc000120804e190060f4804608000f10dbe7080c80801e4d01478080cc0819e910005f880100800b51001c98810e080040700aa64804810aa0c00060801e7103c330801401a528002a496024016608002770859388354080235101b4e081ce08001c90c7224807808001eb00a04480260800b1502622880301cc5e8002e02a7a4003801faa4004853a94c0060,
  0xdd538000208053470005148072080003b143ff0805a021acc00c4be242c0032080007f080033d046691006606d42c006a0800425132330811c5fc33801f208007ed0167ec846e02045800b2080006d1ba194812e1553c80010080042d39f4688018080006b1bc0188024080586f0010e080082644f00022080b30900168c8024ac5564003e3effa8000a08c797900003c80b40807d4d018b64802a02143800200804453006b18804e08017f5009c44801c0800923b8f164807808017d504c824806c3675fc003208b1523000098800401d490008c080bacb0006c8805808006b9027b2880c201ac3c002e080543b00e53880361620cc0038bd20cc0094080840500d5b4801e0800bc30025688156324114003c0807e6b0014dc865c08000a701a92480065475a0004e3132a4002a08002590800419006971000408018770670f880561715bc004208008ad012908803408027350c99308008,
  0x4978b000020802dd30864ac8084054b74008813a61c001a77d4a000300800d8701d2c0828c08005810c178880f808927800c02549d8002208c0f8300006c8014080103912cc14802a0f7288003a020a3c0020071df4000a01bf30009608008510024cc8072084720001e080078d0531fc801808015831e49bc801808d6ccd000024805a08000970800175122fd1003808034c903a2e0800a08003970db4a48038080023b66238480300800d0f0014bc801c1584fc003208003714cd1a0803608e984002408387b5000154829e0805c5100249082e884516003981a1c70011808003d12c8d4080240800565042888806205d3d4000a080478304abe080320b6bb4000a08014712195b8802c0801b3b006850801201ee9c001e16cf10001c085a3ad000048800601ae5c000e1f21d001746da6c8004008028df01e6788024082be070001e0805010001af0940c08094,
  0x8015170036bc8016101eb000060801003088fa480120800251246c00804a5a9f9401c80805b0f000b3c8048080137b0bc804803008038b7022d1480345ffab400181e56c400240801091018c54804e0805179003db080363eaa8c00fc08385cd00009c803c0942cc00120800b2d027c30803002a99000d204b21c005a79a7480284313eb001180800b11002e8082301b9aa00094080c95f0024d8800808035170102e880167260e4000c27ab9c00125a7680005c08023d50318988006080cca70084448016022110004801dd00004e08032b308291480780800a8101cfa480120815fe90002d08026103834002802a4740002080127d0f2ad080280758a00002080089f7dc50c810e2dd6400060080123106d5808054034c18009612edac003c08130c1000314801e08004814438288076082cfa700012c839208003591db628802e153a74004e,
  0xd8c08000a1efcb400249bc9c40024056bbc00480abd2c0042023ca0003c0922c8000c020df00044107ff80028060d6801140801c1300e67080c6033e0401aa081fa35000090804203783c006c6b10e4000809af9c003024ec3c0084080046306dcf4806c080a98b0005448022081339100024084bc081f9e50001c8809c08000e9021390802c08000e507b488801808004d5013928806608024c500bc0c803c080413f00283c802a080f80b003530803c0808639000478801eb3ebbc01200930d4d00001480280800dab0300fc80c010742400420800ae51e2f288014080017f0800377041801002a08e1c4700001480340ae6240020081e9ef001204802e0875e5100007880200800ddb00626880ba0804f8101bd7c8214348b7c00ae4617f0044c0800b5100941880300802a650053d8805a08004c1005eb4800608002e702d0e8800c08002f928fd20809035cf800012,
  0x81db610001808038080924700c230803c0807183000518802409151d5000010803c08005cb0124e8801280dcc400060801df51842e8801e0755d400ae1985f0001c0808e750027d8808c0800a6300f8c0801e59252c00ae4567b80060080138b04be3880a20a833404cc0800f9505849482dc080017f080023302f31d003e080ef6300545880100824997000168806608028f70044f48012081007300061880620800bcf01439c80240800119080019900d75d002813362c007808002774bb1fc80900364140014087fcc700014c805e08005a756296880140618d0004e32ef9c00f00240f40012080af4f00661080241a49c800400b4018003c070d1000b610000b5281b1c8022080c203005c40809e0800eb704ecd48012080281b000e6080660699f401560811395001e888076080684d00114c838608005bf08008530030b1017a08003fb080059300454500a2456e6801c89a88c80094080011908001250f3781000e08002594cc6948006,
  0x8001c1049720801ea708cc000a0b4c900002080014b00b3ec800407ec6c000808379190000d4800c081b529000c04803a0802b5501d32880564da074003c1678540048080448f016a4480b408016ed006d4c80520261180060080006d04b2e884b60d8da4001a0803e0f0014c8801c022350001403a55800363ea7b4000c080265900f58480420802ce3031f608084bb29f8000a14a3cc03cc08026ad00750c800608002c50088e08062080127304ff1c8016080014b0130b080a204b48c001a0874b190000e88066081140b00017c8034081e08900011480080c7aec0034082883b0000848012080ca5b000d98804a0893bf900003480720800c61056f50802a8841a4003c023d3400702931e4045ec50878000c08071e100187080100801607033c30800c087dfed0000788020061108003a0802a6d02bd7c800c02469c0048080031d15923480180805ced00b5748036,
  0xb24d3c001813398c00ba08380b90002d0801801bba0002606bf0c0030db914c002808001b7a7a51c803c429dd40068312b3c00180edf34002a0801ef7002c38810e0940a31000014810607d850018802afe0061808143290009708028080044f003ae08006080031d0a026c803c6b0544003208001c9014d9880121321c40034080008b04e3cc80301a901c00500e3114003c0801b9100497c8042080b07d0002f0805808049370171c08006080076d405d2c801e08002095a30d8801403a4b0005e652254002a080013904c8c0808a0800a5700cbc4800208083ff0047c8801c0ee17000621bf6ac037c01c11c00020811d0d00245084b4080024b1787b880428f292c00620822c2d0008808070080061f0d4fa0802c032fa800a00815bd10001c8800c08082fd0078f0808608010fd00244c805a08001bb01cc7080b808190cf0009c0802a08033070015cc8026,
  0x800c07003fb48008080031300841c80705c7bac001e026658005a68250c012c080391d00180c812208007b52dbd28813c08019b122ff20818c08010af00b7d880a41ae10000b465b978001e01b7cc0042021658004c01a7c000120277ec00540800b290033e4801408001192281b481360229e0021010c5c0001408001a50e6ac8803a080010129ced4800e29519800dc081427f0003f080020800b1b047a748004080918500f534805a02817001640804bd90076b8801c02f9d00008080001f080003b29428100222dddc40008589324003c08039cd00500c800c080035501460c801208081890031788006080082901d6cc80ea08001fd0150288024080c77f000850802a08002a506451482320800241525ee880a208222d300042c812c0bc9ac00a4081cfd3000ed481a4080398b002bc480d608cac00042080013d0818ac80062dd7d000260800fbb001a24804204d8600016,
  0x8000650800071776431003c0803aa5005d78802408000530800359054ab1004e04f44c003cbd44ac003e03778000824bb9dc003208006c500359880b805a4c800602d48a8003c085997d0000f08018080d069002f40807408004e100b518814e080023b0081cc808a08001cd00c978821035ed28001423366000700800053080017506f781005610ae4c00e2075c9000b4080006b1b763880a40801835076d60835208005ad4f58dc8024080128f00141c80da0862f9f000040801c080036d005988802c33a93000420800a8500a65480180a28cc00040fcffc00320807151001a50804003f9f000440800745052f588034087049900006080440800095080025f029799003a080133700306c803e08008270057588030084dce30002c881560804ded000d34803c0433b401300eab9401140624e401400800925070d8c804808001df080023b03658d000a094806d000018803208010790052ac801e4940d800160811b6300315c806c,
  0x80078d005884805e080169302cd0081c82d13b000020839367000124801e605b90000c080074f0041a880720f250402142d1c5c00bc584e0c004008003e50f516c803e080161500353884f0080028309c498802a0800029122d848018282714003008000fb1b40bc8002089487f000070802e0cffe400aa080b1d30024e080cc08000b529e7488004779580003e08006fb01a2ac80120818df70000e080280859135000270809808129470006e0807008083b900228080840801e0100196880503e0ca8007c080370700cba0800e08007bb00325c804804a7ec005808004190236348098080098f0bfe7c80a8048c140594080238f02ce0c800a085457500025880320b507c0096083916d000578801808010f300f0e881d43db1600114101db800460807e35008b5c80660800097360f60802a08021c7048f9c800c080001f080031321192d001450fa94000608000a3080017f08ffc1002208000ef080017503a35d00140801fd30019848082,
  0xc3c72f000004829e02949001fa0449d400548c4fdc00660800883015ba8802a082e44d000814804218000131c6bd080040817e4f001db88012d95684001e07a148004e0811135000114805a04b79800200b9488002a08760c30000d4804e08009490095d8807008000fb3dab68827809f8fcb00000880be58f3bc008c039a4c007e02b0e80048084838009c0809f05004fa0802e07172400063f0e5800502cdc88001ca695600018080078b3771f0809e9eb6dc01d4080202d0515fc840608000c1013500802008034450175c0808e080397d00089480086b00bc00469a09980086080015b00e834800408024df03aa6480020801b05000d7080fa080016100dc14800e080018d10142080461dd444000e7ac798002a08006f70294dc80ca0800eb72bf3b08042097d73100000c80180800d79002b2c80240e9f4c0038080263f000b6c806c0856ab500005c80a8,
  0x80109300f924800e0802345000ca080960800685a6e25c801e300a5800301efcc80046080090500b364803c0800d0f00768c8012080007f0662108018080010f030780809608386c300051c803608039cd005fb8814008025bd012c3880460450fc002c956204033640764801020800a6f002cd480580801e4f00387c8012d7ae4000200802185037a008016086cf1700015c80020800067034b1080222e2fcc02f0080079d1beb94803a9c82f8005a08102f50013bc80140fe30c010008014e707692c804e03d5c0006248817c00ac0802cef00c21c803e08350f90001d8805805a5b8001e4d622c0224080061f002d1480221148d0008c0806aa3001858804c08001eb2a4e0080020800e1d0026ec805a08057130282b88088081eb390001c8800e625b94003c230e6c014898547c00080801d8917d9c481063043c8009606453c00724fd208008001a4f8007e,
  0x824971000708802a08078bf006ffc800c08054a9000da4800831f17400940800139080017f072e35003c080a49b000bf480321fd49800720cb99e900000480220899ec9000090807808004090ae6c0802008324f5000280808e090abc0192311340011408003a1009ee8854801b988000a33d314001e080685d001c0880129eddec00143c36ec00ae081273f003b30801e946d74007808000bf0f0ac480047a9f34001e082eff1000660802007a9e000a80d83d0001e0800eb9069d4c80542940a4001608009eb019080800801a390006c0819883001e2880640800a6f05bef0800e08008c30088b480ae94670803c408000a70a21b082120835f9b0005cc83b408006a1013d448078080badd0011e4801608006070265688012083604d0000b4805c0e46bc006610f780002e07fc74002a086d90001a0803b5f0023a48004231f3c002a083e8390000c0800608036610012fc803c,
  0x9869d000cc0388f8001a08005170d7f3c801609bb08000808000c7197a088046080008305742c8002094bb8001e080195101a30c802408007eb015ca4800c080003d3956fc81a4080141b00114480403929f4001435bbbc0012080003b08001150c377901ae0803bff00834c81e002dffc045e323570004e622c34000408006550072548024025fa400380270ac000608c9601000028811a0800d1300fbd48010080616f00fef4803c0805e85000f8480541d40b4008008007e102b214800a76e8a000960801ee300119480bc66c1cc0028cdedd4008c081b6550004fc8016717528003e06270400700395340044027a0c017a0b4550028e080721700383c83c60800ceb03bc1880664313fc0046080010d080031d011cd10048080098f0dab80802613ed3c003030837400221220d000320459bc00460cc660001815ce10000c,
  0x801307015e34800e3f40b800040800761273f00804413fe9800361a3d3400181995dc007e080038fad29a080be05ae7c004e0801e070276a881680801bbf000d0881ca05521c035201fa4000201ce98001ce9036bc00041c185c0014c0491c000426c4540092080033d4b68a8802808008cb0022f8802a0800089026994800208417790001a0808a08013ff04784c8016048de0000608062ad014c0480183459e4014606617800100800425153798801402929000540807133000388811412a7c002800800eef0b73c080d808001391c22d0804e03d6ec00240270e4007e12633000020801b9d0063ac801c01ba440090081779d00018c81e001bb4c02767e3bb8001406fa0000220800bc3002d0c805604e8f00006091d62300001481020805435004900802e02e40400380a5a64001208001c108002a5027fd10070,
  0x7131d003b80f6c00018c0800137080020902911900ce08405890000c480180a10d4003c0801d751be33c80f4bf916c00300ba39c001408001df0237bc800c02c84c000a08002ab00b448801a2d29840100080017b09bcc480741617dc0034080094900bc0480141420b4001608028210e18108056ce0324003408001b70cb874803e78f520004e08054d10003bc805a5fd8f00028071100006c08001eb01aa188012ca845c004802a68400180248640006080018d27f8588050080015108001f3010839004e0802029067634810608085d3002a30850c09930801d8100008388657880da0800119094474803c0343240060093cdc000a1124b8003e080010703e5e480160803e0f03b580802408000b3c504d880680800e6b0024c8807608003e5596ab480680800d2b1b4db4801008013bb032ab4804a064888001c08a30bd0000c08066080057701b1bc8026c6c2980142,
  0x632b0006008012290859f0802408044c900039883163f825c00c601c5f0005a1afe74005404cac400ba05c40000ea080149f0220a480de08011e7000db0801808009710606c0803c0307f8002c1266b000060806cfd00023c80340800295026a8480260f9890001e081d4af00103c800c0957a4000a025968003e069374001e0800f1707b590810cb8ae980032080c4bb000f8c805a026f2001980800a390312b0832408471290000988448b7dc380018080297500d3388012d3467c0012080015b1cede0800c0802fe700a668805008000f101001880040857515000060807208047cb0003e4804211d6d8008c0b36e0000a2820b40030100003d20b08c805608013f301fa808060082429b0003408004080657d0002e8802a0802b9903fda480080800dcd0bf584802a211600000a02d56400fc0fcd440030080024b03807c80aa08003fd44d0408168,
  0x800083080013705f5c902e201a13c00240752f400f008028d500c99c800e081da070009808036082aa3d000b6c80480c3432300000480220242400230080152b3406a0834202417c00e829e95c002c08019b109a0e48004080bae300018c803c2ee894000809e0fc0034808b5400800801a691db4ec807008001d30dfc748008080082705b9dc800a084f505000168803608002cf0056c4800808042dd02f624803a080045d0502f8807ad07fe4002a450e0000720801b37000f94801e0322600022c549cc01b80803067004f6c828c0800a39059b4480060c5058022a3c9ddc0168080016f080059901a5b50042081002b000820801e0800fad0162ec801e3869180034870a80003c03250800bac71574000c08018d901110c806c0800065029fac800208001bb0cf7608028080000d114db0801208011a500e7e480066a4e20002608000ad07e1c480ca08278270000c080ec0c40b8006c,
  0x94dc0001208000b508002dd0f11bd01020a0f3b1000008800a022be4001a389ef0003a067ddc038a049fc802c00263c80016080236301dcc480260809a9d00133080100800dc71a3af0801e080008b0637bc80060802ff50023e8801208027ef006e7c802607e068000c08001df7cdce080848dd4f800780832b5d000158806a07641c003227c1d000040802a9d0159188068327748009604df9c00640800f590097ec8114055a1c001822bc3c001a08008835bc388807c234960067e134304002008879490000d481ba0800bb7016c508008c3d7e00070080025985c7408044023908000a0801459133d4c80202d565c00180ad8dc000c0802cef01e8d48030725b4c005208002ab14e7b88020080a1350007d880d876d9a8007e0800ce500ed2c801e0c0a7000400809bcf003ff0803621273c007a0801b8303b410804608016db047cc4807e,
  0x726f4012c0802ed300095c80164f927805ac0806949000360805a0800199056d84801e083834d0001508006030aec000e0832909000128802ead652c00060509a000384c0f90005e0812eef00096c808c0801073000e6c8004100006123f0ac80320804a8f000e90802a0800c910158ec80a20800869014dc88024311c90002847460000060c9714005608001990329d880360d450c00e24aab2801b00ec17800202ea27800a011d288021c080035b019200820c3d7e4800ac0803605019410800c6b3268003c022800014a0b2b3c00ec05849c0084231c5c0018080ba2b00485c801e081a7d30000e0804c080089b0440e88012326034001e08112a5001bd8802a028f8c004e0804f0700a158801a08003d70100dc8006081f1d700020880460ad0ac00140807f6d004754806c036784000608039410251608042080187f0c937481ce,
  0x7a795400180803f41005bbc80b6080099b2cf7f880d60808ac7001ddc80200550b401e4080560f0002ac840a0967b63000010800a080075100906c800c080105102dce480080633640016c2fe980044086063b0000408072080446f0053a4801c080006b08001910e3db500540342cc003208005cf17a6c880300804d95006e48801208006470c48ec8030080016707084480b80a9eb4008c08088d30099dc80100afe84000c08015c500f03c809814292401e60825c430005388090082f4bf00005881de05652c000e0800a9f0040008172100010f02b614806c366a44009e0f1018004e081da7d0008ec802a08017cb0138f8812402e8900002080aa4d00061c81200800a670c244c808e2bd490006e0a9354004e2dd628001635c87400300801cc900276c80420800c6d0087a8803c0448b00024080061f004e18803c082cc9b000ab080540b6ad800844e390000180800443096210804a,
  0x848dbb000284804c8a74f4000608002e31d385080980656600006019ffc001e133ce800cc08001a51f2380818c0801e6d07e0e882b2080155f02c05c80889cb67c01d00803fd303736480646817d40006080a4d50001808006049f5c0018080016f0c6f2480260806bbf00b938800a031af40012080041905c1c08054081c5e900013880806648f8000c4e44000018d20e500028080064d130980803e092af40018088634009a07bba0012c08009ad21ac98855e08004c103d61480200c9a2d5000004801008002ab05feec800e08142a9000d10807c042438012c080132d010d40803c061e78000629648400bc1c2e3c0012307460003c175868001236c47c002a0804f91032e10801e0d0f84000c0f740c0016319ad0002c083a94b000058803c023f2000ba0801a3f028b8c804c300e9401100f1d140010,
  0x8008690043148206025e40001808002390953b080420801c33002864802808000df03305480206b2dec002e08347450008a0800eceef24001e0730a8003408000e9139e60800e0801ec506044c801608004d502113880da25b94c00e8324f9c01e2728450005a0803bad01b9bc81920801bef0031b880046b6af0001803c840000c081fcff000e588008167ba800be02496c00d80800bcb00138c817c08004690063dc80ba0802fa5068f00800a07d13c001808001072b02248056080ca7500071080462928e4001a086e5c1000190806408000e90800679011239037208008f91991ac816a0801ebb067a308022959f94003608016bd16db20807a14782c000a083ff590002b880ea08017cb001314803c0800e71008b448036080101f085e60805627d09c000c08e37c5000014801e0800dd3251660803c1a5d38003c083113300023082081dc220008c0801c4b015c9880540f8e600036,
  0x471040010cb76540054083d7b700006c8036080065b0269a0805a0800eed03ebec80a408027b9008e0c8012081e461000280827a6ab8ac0312082b5c1000168801802f778007e0801fe1009eac80020800e3b2657f8808808f26b3000048802008079f300057880180ae472f000008803c02d2c0001c080004f241758803c0800be903e3d0800228e23c00180eb4a4002e0800083080009d1020010014080a1870086c88036305f9c039c0800bfb112dfc800a6fe9a0008408024d9000fa880380804eaf00606880040a9620001eae05ac006e0b09dd9000008805808003b350eb188060293058000e08006550128b4801044973c003e0800eb1303220805a080013908008dd00ec5500280800ae728aba4805408008410297548038020134023268316000bc24b9180018080997d0026c8802415e69000280bc52000cc6cbfb800140880c3b00016080547424c8013608001850601ec8180,
  0x80067f039b1c8024081357d00174c8006080e42b0019c8803008023ef0235688002080003b080043f0406dd006601bab8001ca67bb000500800137080025f00d431000a08b4ac0008080085f01e70480341c20b400260800a7f0333f8801e09450400280800c07004794800608001bb00f240801a08079f7000c94801c080024b00c09c800201b71000040805c4d001b78801208007cd2510dc8014641e34000c084334003c080025908002ab00631500220800061080033d0282490092c1477c001011261400960800d3f6d7928802601d92405e209638801c20261dc018c0800f2501c71480040800f073a4e14807221666000180807c93005f70802a0943140036080022d04a6d0811c0800119080023303c9b9000602608c002808037030141b4802c08949a50000d480125d6ce00048080047f017e7080281088400006245934003c080221b10d61c803608080ab00c1b080840809eb30068e8804e080062f03a9ec832c,
  0x806b0001e0af6cc009442ff3c00b4084354700009c803808018eb009fd48064036ce4019a02d6f800420801525067cb4807008000a308000ef025cd501320bfd90010419a60800720800409006754817a0805da900073080342cad38003c686f100012080063d02349c80e4a316f4000e5116b8005a030e9c007004fbcc00740812b990008fc801659490001d688206402c40425540036080251300272080100805617023640806e0652fc010c095450d00000c800c07e234005a080071f019c8080322e7d2c00540800e6b004e148028620ff4001a847d300054050fa8001c0802d65005d308044d21e28001604f5e400240800043c16fa480020851ccb000370800a0800779294924802a080065326e2188060730608006608005150260ac85360800199016e708046082587700042c8450080154320895c800208001511eb680803a,
  0x1b3f5006f408500390002588014080085f0a0a0080520a9e23100000c80844eb85c003c044e14000ec908c00016378b4c005a080004908001371ed3e1000c30d48800600809ff5000828800208fc00100001480180521b4000a087fc00032c1f51c00249f04340004080036d009924803608002330a0f20801a05d2fc00ee37e090004e0801f0d04617c80301335fc0066286ba80002bb7974004c0335c4000e08002dd00d73081b6080028d08003d701237d000c7ead2c00280802d0700363c80140807663006b9c803c087084700007480821758a800a201af64009608000d308001a50127f90042080074b00b70c80720802a730009c0809c08000110f29b8815e0ab34c0066080823f00760080dc03f0a801a608065210003448028084dad10000548140c27394001c0bb584001e0800aa9a69f9880e4584c10002c080946d00105880d203ca6c0042,
  0x83295700011882be080e80700016480460b9610001e08003c7193d348062080062f18b0f082a0050cf001a409c4c630000088264080006107d900801806cb5000060830cfb0000ac800a01ff500080084767d0000708010086a943000090800c08002693c3408801e0e6fdc000c080017508003a901149d004475388400040333b4009618c52800120806a87000714800c3f2c4c003c080118d006aec80060800d3d1623a880540801d89000c00809c08000fb014d48803c139e30006e0802da1047cfc8028047cac00b6080edf700095881d4,
]

theorem S0 : RSFrame.seg 52999693000000 52999693997744 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004110410000014414404545554505051150515455511554104555451415555150551554510515110501554514554450514515414555114455454415515114554454415455550551545415511514555515515055550551145515455550555514515554554514501414544550555515415454110551514515154514515555415551554455555514545540554555515555514551554514555554511551510554410515554515555110554554514455154515515515454554454545515555514555515415554554541545414415554515545514555510515555515455150554554115555114501554414554110551404515555514555555555555555555555514555554515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999692991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52999693000000 52999694000000 52999693997744 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004110410000014414404545554505051150515455511554104555451415555150551554510515110501554514554450514515414555114455454415515114554454415455550551545415511514555515515055550551145515455550555514515554554514501414544550555515415454110551514515154514515555415551554455555514545540554555515555514551554514555554511551510554410515554515555110554554514455154515515515454554454545515555514555515415554554541545414415554515545514555510515555515455150554554115555114501554414554110551404515555514555555555555555555555514555554515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999693 * 1000000 ≤ n → n < 52999694 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999693000000 52999692991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999693 <= b) (hhi : b < 52999694) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999693 52999694 RSData.cov b hb hlo hhi
