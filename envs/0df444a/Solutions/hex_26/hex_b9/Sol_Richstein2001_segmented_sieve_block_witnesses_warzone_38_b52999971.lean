-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999971
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:19.262809+00:00
-- url     : https://prove2.me/submissions/2e6ec8da-1095-4832-9002-20e203ee7b20

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999971. Every even n in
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
  0x80003d215924806a23a79802f637e274039a0d585800080a1828002e23ec740018080183b0010d480080800d8d04c9dc80c0a00694002a10e2180040203d780032069b74000c434af40070c03e640026080043f0084d08028528f00000262d97400d0a2aa9400b60803551059770811e0baf3c030e046118001208015b5001bd4802a0808663007c60802862ee90002c0838a070001e8801c49e840003e080197900598480760a3e1801500285a800a20801297166f5c801208002830124b080d80801bc50052e08026acc6f400600803c89000d3c8018086ae0b0000f4800608043af0011988052082f5eb0001a4803e0648c80006514cfc004c3cc114006008013f310aff4803c0801f5105ad5c805a1b8f28001401cc0000840276b8004608207fd00009c8038039194004008019a91c8a749602,
  0xf475400182458040018138064004c0b0484000e85600000240802afb00990880106972d8000e0800c1109aad4801c0813fdb0000fc800c1b9e0400060448e000180760b00012080394d001e6c805c10ba84004e11358800520801139006ec4801a0815c19000be08064080016fa4fe9880026e7b8c005877856c002a08006c50057908138080052903c8a080060eb0140008080043f0385248010404454008a0ff5d0000208a04c04aa0806e9f000b0880064c669c0402086dccd000028800cd727f0002a0d1644008209b59b100001880683d5508000a8524bc000e08005e71d6188800a0800281025dac804208034690008a0803c0800685004de8800203a0ac008403229c003a0800611009858803c2e9d700066080ab9d002c3480325a890000ca080ae5900834c80aead3f100072151c8c01a0,
  0x44cbb0000208012d102dcc4806c045f14008a3c0500003c0801d690012e8801e0a0154004e04ad70002805652002ac060ee802a00806a8700301880a8080035bc808c8802408d25b100003080020805ca7004bdc803608000e9010e40806c20ea78001e080dd230015348024c7387c008208008e900ca20803e1253cc000c080116f002e4c808a08068ef01a6a8800c080314b060320807e08036e30017148048081363f00053c80900802e5b00061480420819e2300091081ae13077c000e080586f00489880048393d000020812adb00274c8028124c74008c080016f010d24801e7ed088001608002cf0466bc8044080222b0009ec803a0802c0f01056080320321c4004209bea8005808001250139f8804e4531d400a4080952d00d1d480180804f7502d7dc80461707a8009201d7c40030462bec0024080294700121c808e100000708000f1b13001001208016f70122f48764,
  0x85f657000030803205621c001c5f17a400780806c5f000aec80140803f5f0021dc809c0800335016784801e08000df15288880400801025002778802a0d3b9c00180800c110038ac8036080047f01e13880440800b5716cb50803c0800b0301f5b881200860fcb000038802a08318c500008c802808019990397ec8032080683f0178908148080055119854080aa080033b2f922483e80800bfb2a192c8254056c14002e080d247000528802a438bc40042019ec0004a48b3ec00c408bc46d00009c801a03adb00010234e70007a080824500c02c8034080a5e30009cc804a5733e0003402e42800304865880002080085f14ae9c808a060f80002a08002b3009f74800a33b32800360805d1300bf94801e080154307e7b0806e1067bc0006080106903f9f8804e9606bc007e0a327000240804bbf000f28827033d048024415c5400006080023b0dee0480961d0cb8000c,
  0x4a4970002e089d6c007408049e7043cb4809a0803347015d9880c8aefbd800520800e873017f4800eda9c980078d847d8021a1c152c0014080078d001e94801e08017ff0087e0809438065804ee08e593d000074813c09713bf00000c800625cea8000808002f50f3e38801008000e908001250197e90054080002f080010d0e0dc100082640d0001c080dc610064f8804a223c9400127ba0c0001c08068c5000888803e060af4002808021f10030fc812c0800b930060548054111eac00d80801c8b0245f4800c01e4a4001a06e84000280800bcf028ad0803204ae1c00a2ab4ac8000c05e930002e080a33100b034800210dc90000c13fa98000a14097c00ba083fb0f00015081dc0802173022078812cad62a002b608065c50004448126074ef8014c052f70001808006c51e18208084080c0370001b8804603492c008a0800dab1132988024,
  0x8001c1d54adc8008083da7d00025480589241a4001e03840001ac02cf98001e08066410007fc80060801da70080e08004081c35b0000d8807e03015c003008029e300441c8012133968000c2c6f40002408000472aa6c8802a11b5fc0048080060703b54480140807f5b0068a480c4445644002a0809d55005730801809e3a000cc0800b57112788801827b808002a01db5c00440340f4024c081abcf0001cc8036049418003a078f2400063445c800722bc4ac003038769c03360800dff00ee38801464462004a40749780054857d50000a13a094000e080088379e7c0802a080122b0010f4803a050568003c0800f073a80008014094438001e0800b2902161480280800dbd0ccc6c801a0802807085358801283eb6400520805b670065d080300800d4f098b508060080038b07551080780864bbb0000c0801e01b2dc004a,
  0x80094d1e8f3c805808212e90009cc800808003d1006bbc801e5cc600000c67839800c002dff80024080027705afa08016080db55000894805c081a5930002b480ba4f20680142c8676c01a60803cc7031148809c08001fd0071c0814ec29964008008ae9c000c12bddc002e01f3b0001250c49c003c0802c4105691c801408028f700058480161aacc0005415d068006c080001f32b14081f2080037708007510077c5013e0806731010aa08002277d9c0016084a1b300003080740803167009368801e031ce40048083857500008c808a08013190a2868803c0800455050cf0803c0807907000358805409acf9f0000108028080062b056d0080560407e4006a0800cb509258081fa08000fb01525c809608008a506a22080160977f40014038df4001c080138701e4ec808a179340009216057c015c08020510064f4815019f7b401080813625001ae481740ca1b830000048028,
  0x80bee500019880860801a0504e7048042319498001808002b30800727005649005411e3400082534e4c002a020bf802c4060a20002ac35dcc000e0802f7d0005b0800c540178000c1d234000580334500084050b380014c5d2e0008a080146f00aeec80c6080075500cec080520802ac500b25c803e08853d300002083a0052260006c08004cf0e78b8800e0800d79017a0480120800af15b0978803c217ff000300800fad1bf9d0802e2115cc0014080059901269480b81ec00c04200804aef00183c80180809aeb0022bc80540216e40002084cb3100016080c408077e9005988804e05a69c00360800ceb2d91b080800801e8f000cd08048098cc0003a59543400b408002576522b4800e08f1fc300003880600806601008408803603cdf4000a08000d3080062f0145f900240800035049d40815224befc007c0801c4f03c504804408861c008e0803d730015008002,
  0x800e75079414802208002a5008d7880324bfcf400220824a73000180816a08000e3226dfc80725eef38026a08014b7008d9480100804bb5001434804a024440006c0800a61013f88801208043cf0042c4801805410c00162d51d8000e06d6fc00060c04c0002409882800c6228d6c00c43e45ac00600800d0109f3e48018085396500009c803010284c00ec0801ec117e42480960201b001120803119001df480c609a560015ec8071c004e0800f0b003b48811e0800509008cf4804a0800bfb004e58800411faf000960ccc0c00f0149cc4012c08010390063cc801a3e3f0800be0809e6f0042fc8038080028120a82480240804c3300058c805a080234507e95080783794c0003408006bb02de5880c608007f7008a84802029a064003c080394100160c8076ceeb18010808bb1150000a881704496f801480800139dd77c8811c1d2f300064,
  0x3fabd8001e08008dd003f848096080019908002510791d1002a037d9403626be948003c08009e3300f4080647f40880020080d6a5004cb88040080042d0051788054048f90000603f6fc00bc08016ed000cf480a25a62d80088080074f64be28833245c62c0016080de6100025880661a53bc0012319098004a02fd7c00360802fed0115e880420800b1b009b44801e080006b08001b10cde290004309ed0001a44a4dc0058080303b00057c807a08001df04a0a880a608001bb0484a4830e080327705acb0806aa6314c002071c26c00122c7868013008bcba300004880bc5997a0001208043f900efbc80be22d2800014a9f868002208002a1007d94800208004b194a9b080580801145002e208098081aa4100017080400800233009bd0801e05529c001e227c88007e0800c250054fc80720802333001d588054100006d0aedb083b40804513029658804e26c34c0020,
  0xcdcc4c003601aa0800240cc4c00078055ff0000a11fb5c001808077b300be74800e033f500024080b4b500026880101589e8000e08015b50870d4816c055aac032c55ce2c00462f40900020081027d000e3080160842da30000fc80268478c8000a0800419006ec4806208000e525396082a607dbb40060191ef400c408000651391c4802c080008b080026b05820500220ad970002c0807a4b0016d8805208052c70066fc806208214cd000170800a080363b00c29480f2080e1ad001048800608009a3339244800a048eb80090080867d00cf1880120800529008e1484da0804bf7036ae0804e080009d01e8f4807a080003d08000473ac8b1015408003a105eab882600802e5700abe8802a080164f023704809605996800065effc400160808b5d012330803241d004001ea0f0d0008a0800ae707c72c802a0b8cd800120253dc000c080501d0007dc802e081b893000570800c,
  0x80088348efe8810a086b78f00002c802e218fb8000e6639bc004e07405000281625400038080d8290006708006b104dc001808110d700086c80660801ca3000a2880fc6ac2d0004808063e90037c083460800c5b00224480264a30f8003aa260e4002a080074b0079e080f008038dd013740807a08000df06148480580800ec36ff48c803008063c100033c802c087880b000044810e333e0801f2080275f025bac8082080e22b005be0801408003fb0a232880280218b8008408004c70064208002080e9a100065c807c086527b00014480c801dbe400480a922c0004080064d475d648054080361100caa480660800335005a788126080009512cc54802408001758d615c8044080025100ac3c8046071760001a098b1c00fa5797c8000608005ad868ddc802a064ba800301a560800a221a614008408017bf013eb481140801241000d5c80780804f07000834820a1710c00026,
  0x80223100074480120800ef90036f0803c08bd7c90000a88002381904001805239c00640800fe9002ba4802c081d84b00007c80184c0f9c00060800af30026d88126080197906e8dc80060cd1300004080cb9f0008888030080028d03f7c88036080071300312c802604a210001002f610003229555c003c1d7ba4000a08033830029a0800263d7ec001c0800175065244800231a560001e292304007808000c708002ab0407a50030788fbc01cc0b3ff4007e1800007080003560d081019a03db34008a3412a8001e03a13c000a0873a8002a082d3230000548038080115910da4c80c60801f1b002c48803405c2b002a808003df080046300d16100dc080248500ccd8800808003fd008e48803c0800c610069e08028080b6a5001230802c150ea8008208011fb01365c800611d76800f61d39ac00140835a950002d4814408002a108006c5006d3500a6080850d000c0082e802e650003c,
  0x808e75008d9c8156100028d04c26080a80800377ae7230806c86f268003628d52c001475f154005a0f077000420800b23134bc4800408000fb080025104eec5000e3da048000c446fb000221ab8e400920805567009038801e0805f0900132480b4065e6402527ff400053a0804f6d003fdc802a08000b3036d18803678311c0004080dc51000c24800c08006b904953c80368bfbc0002038e0000048080046900e7b0807008009a9001cb0806c139d28001e69525c00120856fe7000258801801e648005616d0b400460801727000c30802a01d814001a0f0568000634ecec011808001eb08002f500939d003cae60cc00423c735000180800e9b21a800804208551a700012c804a02099800580801bef002b3880380800175d214a8800403f9c0004e0800c619ff27c80a2088a0eb000120801e1014fc00e4080123130c5dc859a080024b3bb5a8838a,
  0x80669701830080480803745036ab0801e2792dc008a1cbae000240800de50f41e880427de7f4019e08001a508001b10a12390012d02b1c001e080041b0047e8804408020630e42f0804604ccd4017633e58802d008049b501bed8829a01a57c0012827a400004121c98006204298c00483a504c00a604f93800d42afad000160803f3d0082ec802a08006f100ce108074080035b094c78805e04bdbc000e08001b713d6f080060f2354001c0a0db9900000c811408000b327c0e4801a048610002808000975c64c08006088577b0000b480140984f400c0921cac00ee080043f394590849e08004430d00448062080038b04b5f08148025fe0000208020ef03adcc8054045f7c0030528ae4001c09a164005c080fb1b0000f480603439f40010080424300b5ec806e08004a3106ca880101fd628009e080121f01e0348016084e7a90001e0802a,
  0x8026cb01dcd0805644c4c40018611fe4003608101c9000128802e4731cc001a21b6c8003c7e6080003008004ff023fe0802e08000ad0800233017f9500143fd1b40012080224f002848812a06b5bc000e08000bf934e8884600800151b23db8848c0830d57000450806e0800f43026b64802e0803bb9008f58801e72794400063a4fd0004401e0b8004c0801ec50009f0801a0804a7d01686481540922db900003c8014461914001808ed8400040e3f04002c088499b00002c801c0826f8d0003fc804e0884e8000c08059ed023190803e02368c000a02748000245d4848000c58002000200800b8904b52080f61da87401e0066f4c0084026ad4017a08001fd0089488060081fe4f0001d8813201a8c400e40800137177364803c08001d3039f8c800a080545f004d40807808103210003f0806008eb53b00003080900801237000f90806008042e3000e708018,
  0x80a40f00163080360732d4002208024df001800811a080007f10e38480a80802821000e94802408027c500305480a82eef8400c808052730025fc82400801337000d6c825e080669500303880cc0c86800126dacf0c006c041e4c00c008010b1002c2c801c080005302dfb4801801ccec00361528c800480800b5d0342d8803028f188003e0e8ae40034080271900081c8012083145f0004b080863116b4000608be980058084d2490000a8800608009fd0061d480ba080159b03a9f88012080034700bdfc802008027a7079cfc801e1ea618001608002950261fc807e07b600050a08000ef1b5ebc8020211ed4044e080161b002af080200801669007bb0800a4df6f400081cfabc006a0805029000318800e05d2fc002408005d50433248052080038f18b19080260801633002d1c802e72dcf80018080152515ab7880ae1154dc00142ae8ac001c08108af0002948036,
  0xa337ac00aa080058f008b10800c080671900239880280256c8017408055e7000420851c1a4eb8013e10e0b400201747ac000c7feeec005a3e75e0002e0805f3b02aabc801e08006f12dd098801405ae60000c75dd78002e68214c000e068630012a083befd00012c80120800d1352b498806ebe4534002a08156bf000f2880540800137042380819808004d518257080280800161c3ab00806608ee6c001808006a302d7a4803e0644d8014e0802285004b548230086380f00010c80420df4a8041208150fd001224800608001f304b46880783567d800420853f05000054805601c868002808000b3189f48800204424c0016081ada30011288072537a2c00140dd32c000c0af3ac005408003cb00824c804208006b9023ac8806408042850389a080bc0810e170004a8800a8a2cac000e04a518004e142e7c007008002090718ec8026,
  0x214bc002a080ebb70007988002080629b00393480600800c110069dc80220804a1d000c0080180800755017b508020080a349000b90801e0800be90130c480a2050b1006640803401001e18801a080e90f006124802e08009710ace18803cddd9c0000c080007104630880080800e5d40e368806411b2f000a20807eb9014a5481c8080309506ab3c80e045a4e4002a081228f003ec8804613c6a40014072b9c00241147ac005e08000df05e590800e081a33b001364801e0801a6b030e1880040801c19023430801e0815a0d00051c80840830a19000774807e286b30012e04378400300811659000dfc87560bad58006a0c1dac0042080314b0022b0800e0800f07001c4c805e0853f80056c5c9bc003a0800d2d00652880740823da9000610800408000e5217338800821743800d00839a250000d8800c1995600036080037301722c802c08002ef2a2dd4805408008330057d4800608043b50014d88052,
  0x80143b1b837480601be8b400f046ebbc002e075b88000e0800ab50111a480040803f7d016e9c8020080151f029804800408c67d5000024861e080063d002640825808007eb4419f0802c2984c80034080095906d470806e0cd7bc004608926cf000078802c0800347006910805a0804e9b0006ec805ec98fa0000e030d0c000c0d192c003a0802239002d48808c08005cf012fa08046c2ec440002080059f09b3908054bfac28000c08001cd080065b00b9f100960201ac005e100032b00586880120800935003d8c802417be6c0018080041b08005fb0047dd0038080f121005f0c80420800aa9098c68801c08069d3003ae0818202ebec00b8080594502e0bc827282334801621ff6fc001c08142610026ac805c0800bcb00ec2481c23ee6900198055be00064080006b080007111f4190110046d78006a398f94003c100004f1b765c801803af2c00062ce6500006081f3c0024,
  0xbcfb40006069a00009a0800c11021abc800608005bf005dc0802c080e6b7006c3880ba02c9fc0094080056500af2c809c09bcdc00560800481159b18803439a980000602a48c001e08154ab00226880320b7eb400a0474234018009a88403b48d0f5401209b3b8c0092222178000a080002f0986dc800e020b88003c48d6a001a8333f9000ba0801cf90f7c14802c0801619003524807805699c002a08013c322e640801808007732c429080422da8a4000a0800593228e2880320800af300a45c80300809c7f003ddc808a19b5e0004008001c1019020801a07123c0072080064900a798801808000e908001330997e9003ca1a160002408004cd01b44880785383b800240803d6f0015e0803c0804c99002378805e080015d08002dd01b8ad001e080170900b7f080b0156e9000c00816da70000b080240800359058b0880360e53b4002e0805a2f000900800e,
  0x8013eb0146408314426518001827dd4800640804ab1005a60802030fc200018221a70004621dca400061d57e800560803161001ff48036080028d10f0008042080127d01fd24803c0dcce40054080183501ed4c807266101800280978a8007208035510050f48014080111500446c81d20482b8007a080029515717482ac0cdfe40046080016f0274e0810a0807217007774800424adf4000608b8333000078806c0828e110000608018529890001a06328400041d62ec001a08003970176008006037e34001e45b63800f408009552a15f0802a0800623017034828208cc703000018803809c0580006080955f000c4c80240802acd0065cc806c04696c05b80807b1700e914806046eee4000408020b9034fa48008180d1c003c08001eb17848c800a080080504c8d8804e080026501bd74801e7716f0000c101aa8000c0800e5d006f00807a,
  0x90598005a0b225c00b80807b7100b45480064a2968000e08010e701bc1c801805b01c00a00801bbf00d4ac807808001010618e480020802263029df88010080063d0119b8807a020f84025e0843f5b000448803648e21c0184022b3c000c01b7bc004203d728000e0f8ef4002e229140000e0811cb900010c803a08c190002a080011507a4b48032081c265000998813e5ad62402829cc9c801de080006d08004bd0719950048300d740030033aa4000e0856f00012080032b1b2ec4804c02570400860800607003b4880100803ec50008b8801a788a4c00220a48500006080048b00b4e480326aa9e000047d2b78003c0ca4a000200800c0b003160803008007eb48854080f008005d10eefa084b4259b180032080da7d002c0c802e080328001808000ad08001bb01db3900245eb9c0001e080125301e6fc800c3ff3cc0096,
  0x8000fb048c80804008006bb015300807e0802c2301d16c80a20800fe90300c08018080088305f3d080d2080028100b6c480140809221000b14829a081bacf001810800a0210fc0030080298f002e8c803c10c224007e01b40801340870b0d0000408318222d9000100e2b30000c080016f03f1f88020080374500f38880640689d0000813b1c000580816c0f0011d080780800dc9001fe080aa01ecbc0028390864003c0497dc004e12db48003e5b9fdc007c080067f7bd9bc804a01c1e0003608022b700be7c8028479b5c002a08035ef000e7080420800d2114e59c807235830801c20801db700357c809e02d478006cba86f001064bd524002408013d500ffcc8098080089b001b1c801608597af000060800608053f501272c8036080142f006078810e08afe71000024818248db5800d216d174023212de0000bc3fc5680018c4eb380048,
  0x800805007380801e0771540038080e8af000bcc8018524fb4001008013ed003cb48048080004705099480440800d1301e1cc8046029d60006eab00a404720800d0f032ca0800e18f5d4000c0803dc9000f34804208034bb002b48800a08003730044348008080ee81000134802a52e4f0006c0adfe0f00000880340808ebd00e1f080120800b5d177bac80420811771001de88024a94ac00068033bf0009abff4e4008653f0b0001c0e71f8002c088f99f0000208058129e1003260ba034011e0aacb8000e7338ac006a0800a97001ed8801a0800239080025f0370dd00b4337c6400180800a81003b5c8022080083f00d068807208003fb004494803c08079d5002c1c802a14cb38003229ca7c0082026c70000e0dc16c0112081c50b000ab0802614c6840018042064003608bef4500003880520754a400722227e001401419200090,
  0x800a9f00656480200e016400b4080011506034c800c080032902753c805a179c08000c080e99500013080360d418c007008013af000dd481629490e00270080015b080085300b28100fe1322e40028080014b01a64c802a04e9600012080703900051c8002080100f001b88800a0942fbb000024804a088750002208001d3018b04801a0348b800b8080228502e3c880087f640800901868f8009c0562c002ca4da674004009df2c0086be696000e20800071021834816e0806f9b000300800e26a95c001e0ae7d800660808ef7012c8c8072080019902855880b8080d4150005e882481b0fb8001659916c001ad1102800be080a58b00288c805a08000fb08002f50b2f9900182789e8003808002a103a5988022080b41300014480260920dbb00003880b4080c221000350804e1aa9dc001608005ab14704880e6080033d004bac807006972c02c008032ed06f934802e,
  0x60a58003a080100f002ab4802a64fb600018127d100002080052702696c813e66077001360802627014cc480061c08780006080021d006fcc80080800c61911f0c800a08033790021788096176f0400720c62e80024043b30000e02381c006620d45801904cb16801580393f80004080373f0016b0800808000e3313b20807654870c001e080030505d708800e1ce104002401ac8c000c0800cbb02399c8082ae9c78007a1b24c402b0a3a0ac008a2081d00014047be8005e08006f70a2a8c829a0801aff002a78805a0804997004aac8032541d600016040e84008a080060d0098a08086041b1c002a0800107c1b14080b4089e28003a08036d10141fc800c5b6dac001409b14c00780da1140006034508004609728400aa08003b909e36883ac08003c701c4d08144080049d023bc88036,
  0x800c9510ad8480540811543000324800207a7c8001002f148003c08002331377c0803208002951e8bc48064080023909135c802c2506e4021608032cf013130805203b1b4000c05190c00125680b00008020de0007c080db1d008238800602382c00b0ba3b5400cc08001f7080057700a3c5020402de0c013005145c006604e1b0001808014a10969c08038080006b08002f90424f10022080dbad001dac803003b52c000c2c78640038087854700006480040800757020574803c073ac400721c7f4000663d60bc002c234874013208038a7009a8880a07eb238012e081eff70000d4836c08015d7011bb4800a08104ed000930801e0800107037fa4803c0802b6d094d4c8032083b0d5000268804208034ff0019f480420214d00034024738000c081363f0003f0801402b71800040811f0b002d6080420800acf01c53c8054d0bd8c001a0800151112a80830c,
  0x809505000d848040215484006808132e90000f480100802b3d0027548014080fe1d0001e48078080083f039a7c808a0802969003b08801e032cec005a0800b510314c88052021324003c3635c40062080368b000518802a08bea1700002c804608001390257e8803203b3840012023f80000a080033501b564805a08007cf00b2c8809e0808dc5001aa482ce08012bf01722080f2325f3c00e80800d871ed4c481b0083f94013e080059304e270806209c89c000c08007516c09d4800c08293090007ac80900a3f7c004066e58c002a0804937002028802c14daf0000a080046914216480740805a77002eac80100800f290562d4801e133c380104a3f7f000ca0e295c01d60801223013390803c01e7b801200800607004e988120d42118029808017bf002ad8801a0800b99001c7c8046617688008401f680001e17f3f400a80a0a59300000c803219ae700046,
  0x80227f00fc548020080078dd62a7c802a09a38af0000108088594a80006611d3fc003202797000360c1c24003c51dec400180aaca40004080064906939c806208001df112ab080b40b1d7803e208d5ec900008480120ddee000080804a23002ad080ca085d03100006c807808011450074c480d847a7bc01dc087486d0000a4800a08000c1080038f0a0291002cadd95800220809b510036b4807811028c0020176c140036080a93700149880240804dd7001690802202154c004a08008e901bce881660d00d4000c0806da50004a4800603d7580050027788000c08006490049708036080fd9700308c809a489750001e1395e4004a08010f1003820800c021128004cc1b510007806f90000f00800ad99859e082dc0800d8b00a5d8815c080011b07c0b08366080979300b78480360800cf120545880320a516c0006080017b03a4a880480414080012,
  0x21ed000326da1dc0018080039704fbd4803608051710006708022081654300018c806608012710a72e0809226c5640012080013708002e3011c09001e85baf400360469d0002e0800581006174801a9ba4a000400804e190127e0802408032c900217880140d11b000180801e49020fc0807e47a38c00540801c81004924800a08006c50ffd68806809e44ff000008800a0ad8ec00f2080122902e64080c676d65c006a01bba0032c085090f000118803608002c50068a4811e0800089038d60800229b6dc001c388f7400c2021aa0021a0294fc005c08099ad00020c804e080ff07001208804c08005e7008d008018080007126db70833c1945380020080900d00045880240cc9d0000c08001fd045268800c0241a0004c084124500004880c808020630044a8809a097074d00000c8038081ce650003a482267fb8e80072048ce400e40802bcd0251ac8134081911700095c8028,
  0x76f3e0004e044934001a022cd0000a0802f6f007464806c33ee5c00500808ee7006d94806447f93401b608001611cdc7080a808176450000c08006cc8a3c00500e957c000a4e8700001808001eb02a8108056168074001e033718007c188af0003eb4508c022608663e9000258802c01b9b000280800d870abd80801e0803119027ad480380800fa100184c8012080070929cbd080a6080e695000ad4807401a20c00fa0802f0901d628813411222002e61fa004003204d5300090080004f03743080900897d0000c080078b0086d8805808006f793aba8805c080035923acd0813809d0c00010025b60000608082930121a4803c4a9c1c00267ae87000be062544006c01f734002608002690173b080160806f0d006fcc8020575eac002e08000890d1e08811008005d5003d1884ba080146b005c94815605a3d8015c,
  0x8048b90026ac80320801675014b4081840800355037ff88164080071f6a8610804e8a284c001c2bcb54003c0802f41093ef4805a05cdf000502aad50004808025cd0755c080ac080020901ec48830208089c3000d548024080f583000ab4803c080017f1b487480822d9ba0005a4fd79c004402b9f40064080365304910480841032cc0008085f26f00007480480800c614426f48064530e440032161f98001c08002a505655080845bc3680066087f90100011483080800a4900247480600809cc100050c81ae08004e1223fb08012080032b0137c4803e7364b00010080075111ffd0802a0800af11be7cc80304332e4001435ca64003c0828dab0004248228708b24018608001b70702e081aa3d5344001008cf8a100008480920800469034328805808000c703e4d880c008006410127c880180832fc50002b880540800fad002700808c033c3800f4080139f00de0080200a7fc00010,
  0x803095007c6480120902e7500002880040804e0b003ba080ce0800455643084800c08002b30736e4808a0f7d78005e0801c0900629480062609d0004e080003b0412a480840365c400b408013bb00f6cc8018084899b000084801a090e2000180801d71013450829211f6c400440876f0900015480160800683027288801203e54400125fae70006e08110e100103c80f408007bb006ccc811a0496c80216080510700044480c002ed4c00ae037ef000080800c9d03dc408006080312d03614c80ea03a2e0002814caf0001e080be070002348048045dec006e08018df01fe08801e3c647c00060560e001260800125080026b024cdd00300561d40178080226700176484140c069c003208009ef4e9728800c0800175080018500bc61001e080050374545c801208063eb001580800a080005910968c801a080595d004d48804c25e0600038c4f270000c080015d080017f044199000c0860f2b000200802e,
  0x342b800a60800d6925095c802c080222b07bd3c8006080263f000698800a084449d0000548002baec80003a231fe400180265440026081d300016080062f00465c80260801d3f00917882580fc6e800e403f220014a080571f00ab8c8024081b97d00162480360803db5009ec8802a0afab40004080629f00054c8006080089f052ad0800884f6a0002816ef300060082e3d9000390801e109df4005a0800ab500162080ae08218b7000e7c8036080065355e10880bc081a245000aa08234086ea80168080eb07000c688024080d6d9001ea080b20c246c0006080116f004f50803619fd640066080004f08006490421f90018081f9ed0001f8801e08018eb00929480c602fb800272130e74000a1ade88012e080059301627480160800fa70df500803001da6000320225ec0076080078d324210800e08b053d0000bc80340393cc000604434000305978a0004a,
  0x9757c00ea08004a305bf88800439baf0003803ab4000360ce52d90000048016060c4800020800d1f5439ec803a080006108001f7030cf1003676fbfc00300f27fc004801a1cc0182265bb00034080019101afe8803208181b10000ac8048080258d0056b480a60800455010ab881fe0802e5700b16c83aeaa0130022e08000c5159474804a0800fa1052fa0801e08002e7010214801808017b9038e54800a0800a7b037920802c022438002e2065bc001a08043eb00f45880040899841000030802a41e86c000e080582b01808080360b966c000a0802969040200802008048a1000640800c08003373ff5a8800c08021f5001010805a085736d000044816c2ca414014402bfbc02ee6401a0000208286b7000254803a0800b6f00ec28800209461890000348006325898000c0807057001d00803c08002a133ff98806645fdfc033a66b9580180080098909a4b8803808021b3013b288048,
  0x4b4f0001e10184c00120800a310441b0800a0800013162dbc802a0807d09000858825a0813af3000e6c813e0813405000608804e027cf400164f25d000440f97b800fa14e2cc005a08003590564008008080af8b0037908036085864b00020c82c4081f35d0009ec82a6177770004808017d523aaa0808e1770e4001e275d48004208003d102e4948048080201b07c704802a4708e00002225d4c000a08039e5001ae880180350b8004205f4b4005406e46c00962046c00114080062f0042d880140800e9b2f957080100800eb112db308032080680302006c8058080020b00ab3c80140cae340160873354005a08016b5005fa0800e02c0d4000a080ab71009450801801e240002cc754d8006408b9e0006e2cc24c00f0080fccd00036481c214f860004863013001500801c4f003bb080520801d63021bac804e08002dd2474d08032,
  0x8370f300028c800a0853c7100004880448b9a600006080a373002414828c080033506b81480542072dc002602e598000ab5a9940060080149909729c809608002ef01723880f02ab568003e89cf9c000a080044518ee0880260b6c6c00845c47fc011803a85403fe0821acd0000e8807e08202d5000fbc8034080044f95d4a480123da010003259069c001808394d900004480060800053050cb0806010c15000e4b70b1800fa06d50c003c080510d0024fc8050038b0401cc180000b567c24c00688d7d800020808b130012ac803a030780001a97ee6c003a08017b901ef1880240257d000ce02738c002e0800043080004f6a2409006e049afc009003058c00b81c6dac036008002230a12bc803c08002815555f4815cbd5574000810b7dc006a01ec1800960237fc007424f61c000c0806221003734801e,
  0x8076b5009e2c80040698dc008a081683d000258801e28d12400181ceda400920803b9b007aa88048039368001c2584b000140b330800d204a77c0226037938025a06cc7c02dc49f2ac003602888000780800ffb003970805a3b75b400181e7e4400948840dc00120831573000420801808005ab26eef0806002b770004808005f300852080300a0980004852d3700018080025100b940805402620800141d4a90000a6196ec00a2080ad5300115880a8d1fef802a811e078000a0805077000354807208038c501ad00803e0364cc0022195fc0000208f17400820740b80086081c3930000a4804c0800c110161ac80320875023000050830c080609d00098880cc056d80005e0b706c00540803ab7001e6c80200801aa700190c8028094ecc008c080299b0a4a04803ac312000002,
  0x60c5bc00522b74a80078080804b003978807e0800d4f4b5dfc801e08000470800101367b31005c0801ab9001528804e08346eb00008c80ae08001eb024c408060080026b098300806c080097159b73880421f1edc0012059780007e29d0a4003425b26400fe17dee0002e0801a5100ae9c814c02953400e407bd7c00120dd6c00006c90ed400460801247043458804a08f634300002c814e064db8034a0807b2b002054800a0802d9d007b3080060800509007bfc802a0382b00002080be1500aad480127b5518000a04a28c002408190090021cc8048084b30100012c806c2afe64025e0807621006d68829408006a10040e0801408055a900663880100800a130075a8808008002650060e8804213435c004e0353080070089846b00004880420800aa93c4ca4800236fb30001c080300d08e2d88008080065517916880240801147024740806408001df095838800e165c44003c,
  0x80013908003d100f541001a025cdc00246c9c74010208163f10005c0811408000f102cf7880dc0801393104220809c08172670001688098080041b01aca8800a080aa7100084c800cb6415c000605c1c0000e0800d85058ae4800408254d70002f4807e167ca0003008000c53dd7c08006080111501cadc802a0801327094f20856c08377a10002d88196164e5c00928e70d800126869cc000a080008b14a900801808006230fc2d0804e086984700003c800e0b205f900000880c686e25c006402f1b4007e08006d302b5a8809208010b1009f3480960ad0e41000008803c4f1200001849a690001e080224f0b549c807208001670ceb9080600800a6306b630801608ccc2500003c800c083c84700045c802a080a793000648804208008e1015aa481fe0802ed304738885d00802e330831488024080b15b004e30801e04452c000801bb440012c1c280007012b8e000140804ea10055488016735cfc0008,
  0x8126ef000b2480040486b4002a26bec000141917e8001e033004014e03984001ee68977c0006bd45f800e454bb1000244d83a8002442718000a80a9630026805e6e0014c080089f007dc880543cf920000408a4c230000188038063f980088080002f2542988054081cde7000150806e0f9fd4001e0bab78004c08004430ad340802015080000160818f0500050480380802ac501f1bc8016081ed730000d880200803edb0017f8807801d0a8000a08000170b553c800808115cf001ebc802a089abbf000070801c0800c5f016ed8800608188c3002334805a0822a2f00010880606af488003c143b200038cceed0005e4adfb40038318ecc0144add314034219f76800280801d0900b7d880062d2a84001408076550001fc802808013190a025481e8081de190002a48006081a0b9000098800608000c702ba44805e,
  0x8f738017a813cdc0016080010f0a33f880620800ceb006ee4806406c72c003808012410046948180080443b0036bc801643707000ae1e24e4002c08085cd010634811ed4b080004a2dc7f400100805a770041c4800c5e392c002077eeec001603bc280006083d55500003c806608013370012f080c60803d3f003f84808c415a3c018608023f902fe4083dc10e6d80024080080f32c4c08006037974005a080005353d90080860802a890248fc801808b0f7500001c8018c9f10c00c608a828900002882cecfa02c0032081c14d000238802208033b902594480200800dc9037ff4800a1308f0001a03514c002a0878ef3000038800a08002230929ac805c16b704001c01ab14001a0a78d0011430bf980268992a7800ae08009f7006dbc8132c2bed801b608000f1320d54800c08011a109b67c8018039c54000e350d880006,
  0x81897d0004f8806696e66403360800b1549a640800808002a1058bb08028080269b02e4a0803e0f7dec019c08089230003b48014d3d3fc0024081497d0016e4800a080169f05f988806808000ef026848805810edc8005608c0a9d00002c805a0800c77002978802a080089b058e4480ae081a7d7000328800a18cc6c008a0312f000060ba1a400b6077128039001e44801aa052934012ca8640400427980c8001e08340b500013480061139600022100001f0ab60c80246d824c002a08020890cb40080840d2588004416b2b000100802027009b10801a02aa0400642289240012239cd00186080f1b70002f4802a08006cd07a7908050080d783000fd08010080008908000e5026611018e080006d0316fc804c0800305013c4481260800e8f0f3a5081380803d790196e081ce080402500135c800608094630028f8808c08018f501da2080062228cc003c01d1a400d2,
  0x80005908000a310e0010050080cf79003f20828801ec7004bc7e3ad8001c01db20001a0800a1300207480241f223c00700801279062b5c80120800ac101e960804808ac30003008764570000f0805c0636580024052ff0000408064150004c8804e0802881002454804808010934d4684800c0807a1b010764801e2e41d800180804c99001cf8800c41e1a0005a0808245002e2c80e41035840092022840000a0a794c00241b1c8c009e0805c8700068882500800265005f2880a45b22c0003a08004a3007a348006732cc000420800191080065b0092ad00ea080062b01066880f04f8ca8002008006493a8e788054080321d056f208012046184000602c3b000a0080004908000fb074c11006e0801c2b04efdc80340803533027f248044068bfc01fe1b50180004b90520005008684000580802a65042bd0805a0807d8d0002948066045c30000c08045e30021788180,
  0xdec4c0030080514701819c808209cf9a900001880de08007f703d6bc80264bb83003d0080350904cad08090080022300bfd0800e08008291cdad4801c085f64100003c8018071db4000e177f7000045cdc7800080801b47167128800c0801073016280801c081ba010019c8800e0804dc9002674806a065dd8000e0561ac00100800251190dac801e0802d4906b760801808808a30000308042080483100b43c8050026a5c0028258294005a08015c10071e8805407a82001d428a0b80206b0181401560801517031280808a080329f002fe4809402f57402a208008050e81008006901e14007805aac4014a08008e1017650801608001fd7ba14c805a09d7100020079510003007cb50000412fb28004e1bb5bc003e01c090000a08004690061148018dc26cc00740367c400641aae7c006008097d3007c74801208476e100004880fc,
  0x31ba00022040a1c007e080029301c3e081440800821011c288272080072700c9048048313ba40048080023b42aba4810208001070800125027231000a0a3e8400420807e6b004c08801e17394c000e875920001007fd40001a40984c006008002a521659c83f6108b6000761c452c002a08002ab0800397006f61005a0810895000414802609908fd000020801e0800053080033502d695001013613400c0084c11100030c83ba080005337c6b080e4080193103a69880449c3b00004e087d5fd00002c801866ff74005201cdd0003008005d10e59508006080236b0b5584802c080bd5f005854800c1131ac00360b8958009a0801b2f017f9480020800e2f00afd08042080134300134c805407f5dc001c099ede500000c8038125e5400400801951065c1c80260800b3f00a2d0803c080037706e488803c08408003dc08005d50169f8812211fb7c000608000fb5742288042025d14003c,
  0x8009711248cc800e0800e3b009428803603ec840010089235d00006c80140801a4d015ee480600319b4000a0800f07001830803208136c700037c8036242e600178029af000da0ee1cc002402a49c03ee080e4f5000108809689c9f401280801633002d64800c52247c002a065ab000060800f530018ec80700811e7300014480302f6ebc0014082b9630000648048081d107000274803002be94005a080096b23ea38804608013f906903c810e29d6f0003e08018370efb0c80be1b3468000c0877e0006e0fa7cc006488305c00140807dfb001bdc806a02580001ac08014e31fd9f880400800779116bc88050238da8006a08025730008f480202a37e4010c1dcd5403e40ff9fc000e0826f53000d2880720801ec5121624802840596c00380800e271516cc801e08057c50017f8800c080128f1e7580809a11d7740050b1b4040006,
  0x4e1e000600628e0000c05c688001e07f8cc0024080487900132c8048080323500855c80323e2ab002f808000c108000d3405f6100c60235a402fc0eb174002e0800d1309c0c0800602082c0024b036640050080d96f0057bc80ae0833e150003d0807208003b312d21480040a874400921f69600004032538003808006530d99d88004074be0023004300000520800641006c2480180800a2101a274803201b2f800160b1b34000e080008908001a30a7c81002e26118c006e080224f015338858086b7b8000608036cd025914802c059b84002a0801b5501eaf080369d5484020e080013304f998802608007610295248088080025745c92480260660a0000c08018d9000cc8802208082fd0007d4804a0800f0d0c44b08030081d1110005f08004082d99500097880ea1fe39c002a08007374d95e0803c080d7ad000ac8809e081d3f50017b480220804511006588802a,
  0xfde1c00480a723400660800e7116ebd8804c0816ab90004b0804a0831c4300083c80540801271003964802a26c500005208023bf000864828a08030df0006988006a354840018080bd5900a48c80066e89000040100c80009c08197b10000a881a4123600002c0806a4b00ab38802a0878a1b00004c8042080ae23000cd08016072ce4001208012b308ef80804808002e36a485080bc081d00f000398807c0800c9d0028808050080655301f06080581b417001fa0814441000e4482200802b33006f6c82f6084dccf000050801608001df009264801408002a529126c80160800cc7005310806e2f1e2400120465b0000c0808551001c78801009445800021f123c00580299dc004e077658000c080aa4d000870800e0801d1b00787c807e08003fb02e56880661ddc14002408040db0392e4800a0802e6f014b508140080018501d9b080c02a2fb000de066484003a01d8800090,
  0x321730028c08127fd000b8881940802da10004f0800603fb3c002808020ff11139c804a0800fa3455780809c135b08001c08000b50bbd1080780804f870007e0800c6f0858006e080007103980c805e080999b000750801a01ddf4004e30aae0001c080143b0108d880d22013cc002c0ec2cc0004080010f3f2ea4802a0800af1024090802c1086b800180838cad000058808e918d2c033610007c905940080962249c40012080056500e5b080260711f40006022fa8007240001c00a24d1d9000720808cad0006748064080160705d06c802413d63403027f7df8004e080018d080025f03aa6d002a0449f800cc0fb29000a00800455299c10800e08006fb0695ec8018080044907d83c80100801e710e00f48018080472900419480121565d0004e1c853400680808d0d0003448012080074fbe1ea080400800b8d022f2083f60807e79000d8c803e0806e7b01baa8805a,
  0x80003508002f906db31001208148550001a4802c0804b65000a1c801c08007ed08478c805c0812f01000ea4803a08abd000441ff388001e025f6c009a1ebd48024c0800b89051a8080b4081825300085881f28f030400300c51b40038215fb400540a4104007e67aa400018d8f010000a080d48d004a04801a08034a5000f88800a0803fd30170648032080399b000830801e0800a8b003bfc809a080002b05346082ee080014b59d20481e20821899000dc080121ce644005a1849d8003c0c5c30001808069c500b740801e530a9400a01446e4000608010f3078c18805408016f7004d10800c0803ed700073880260800c250de94c80840801b31002264812a080032b0873308014562f28026a080044f00d5d48054d4228c001004554c0002080013304bab880940801df90848a080300801e4d03510080180800269010fb0815c08262c9000078803008005bf002f8881d035120800b4,
  0x800841003da48044163a9c003608070e5001b68800c277f10005e0dbe4c00fe0800e2f231548802e01af1c000c0800101080017b063c55009e0801e4f0401d880be083e065000114808c7db62402b20801505000bb0828008026ad0043b080de0800f250093e480cca7a84c0132080266f00dcc880025d1c1c001e08167d7000128808410d210001c0edf78000c04d88000320801e2b00b74480760801b410008d0804e080094d02a51c80140c0a6c001608031ff00174080ec78378800240800cf7122420809a01a1cc00540e8e0c0032744ca000280800199106110801a034234000c0a184c005a08006f702567080f0076f700202080af6d001bcc811c080275304a1c48052162e700008089ec77000040806022ae00016802a37000062b3b44028c080153d00bba4802a283f68000e080a1a50005fc8028086047b0000cc80380804b3b01d0448076,
  0x1b64400088146b500024046ed80018087d95f0000a88018080062f005e98800608021fb000b6480a40811933000634807c086b4d700002482b80805a1100062480380650d40042080b5730001b880400801543001098807e0806ee301a7fc812601c7d0001e0800de702e6ec808a0800d8100b340833c080438d001ba88044087e49300004080a20800cfb008f5c801e2830c0002a0801367022f1c802408021af003074802e42712800325f94a400360209f8000408033730871b08002080041b1d2d0c806c065494006008002dd151f0480480804bdd0028b480549fad54001208abc8001c080040f69ce40807a0818a4f0002748124080306700152481b608005290105d881c208000e5080010d125fc5021e0800107027148802e080d98b00099c8012080307105e638801a0817b9300167c8018080d3a5004ab4802a08020ef02daa0801e080039701e26c807808112a900015480821b8eb0000c080e521001368801203c294003c,
  0x82a6530009248120080026b007ac48020080312702a88c80405b155c032a57b40000500800f7f002560804059436003541da1c800322336ec003c09cacef00001480120804e5f000998803c0313c0003c50ddd8003c08031b1019e70802202820c008448354c00260a0d3b5000008801c100000d08000113fc0010008025e7000282c5320001408023ad0135b8801634470c00141735f4004008009f507bc0c801a08023c9004f10800aa7e194004a08032b3001dc8801802abd80082080db3b007644801843419c0002082fc0f0009a0801008001750f03c080200806ac90004008012080069d00c9f4801802e13c0042080ac150010188276196414014a0800af30424288190080025708d5b883c8024e98000c08000d301112080280800577003ed080022572b40094080047f06c444800e106fb8010241c1ec000a02bb90002014da900018,
  0xcf2f000ca08003b99d4eec80b005547405140800b2d01b774800c53c2d4004209b398b000018803608005d50204fc8098080074501217c804608003710044d080180a7340003203062c005a084351d0000b8802e0800f4700a2cc806c03006c00e408004c70131dc802c838124001e0800c77002368803c08003d70543e080425fd3a40016026790014013e290000c0813fed0000f88006287b8400de08011470354b08030080834d010db080580800df35e578081283ca5b004ec080a3010004a8802809c228009c081af8f000a50805c080015b014be8800608005ab05a5bc801008005cf060f0c800e11ec10006408f333d00004880020803a15000b5480d0201f6c004208024c5002a60809c080545f006c48800e0800259163cdc8022080156b000fa8801a03c19c00fa03f3600036080008302cf94804804860c003608297190005e8802c2a7de00018607d3000ee,
  0x800065080250804403b6f8024a080007f74fcf4821208479000b405c39800100844965000078805a08000e9080011b2f14bd0030a370ac0020080144500e5248046080050301baf8803061c578001a02cda4003008010bb137c2c801e1228b80030a17ef8000a08000fb08003a903b935006c049014002ca07624006608004d50048b8801e08052e50004dc804022cfd40020030b24001808282050000bc811e0800f95001c20808c32cfa803340800301125ca080f208002838ba564809c080161b00121483cc03df5400160807fed000300805004cba0003408015052c2f08800e080065301747c80222acc78009808003a1068af88022080006b02886c802408002ab0208bc801e080025f0060608044080398305bb988058082b5d70000788002080076d145db4800a03c930001a0904940010081bfef0001748018093843f00000c805a0803491002c58805008abd8b000038804c59aa200008,
  0x813b8f001688801cbaedc0007208001f7055e54800e5596c0007808002330073d0804c0813bbf001d58801e06f7ec00bc0815d31002dbc8030080052900f974803608001190102c88036080042517f92c8028081503d001c7480b0156bec007c12b4e4006e080c59b0006c880ca0b65bc000ebcc01800a608027e30196a4808a082a68b00040881740800c777aa3f081880804a450082c0805843b390008406b748001a0800a8500183481b40889eed00009c81e80805a85000a54812408000c123e9a4803808d71af00001480360856f4d00003880180803bd100041880820757d400e008023ef091144800a0283b000ba08002e309b97c807a0800e9b001a68801c080860f0105f08032d5b37400460247e000322552fc002e4b71a00018a8d650001a0bef3e900000480960800acf02167080d208007271363e4801c0800683028fd4804407f95401420806dc1000918815ec1953400ee,
  0x8003b900adcc80101a412c0054630624007408182510001cc802a08005178e90a08006080ff8f0004cc801008000c501ee7c80ae06e658000608000d3065a6c81021828f80056080b6470029d480181b7c3c001e080026900d990806a080009526001c801408082f10014cc8084080096bbd220c805408178a30000bc8004080089b3c9cb48176c708b00226081b6dd00039c834e08026ef014aa88192515acc0186064b180012c775740014080480b02e3f4801608005ad310ec0800e084734001808019b5003544800601edd8006c080011901d1d08066c2555c001c0f74640014a6643c0006080022d015db8804808000670354f8800408004090e87408074080364f001fb880480800fa303f088804607343402d2080166d005ee883a04ee95800ba7a82cc00065bea6800ce080881900053c8004080637f00654c80083fec0c00060805245000358804208207cd000994804e,
  0x8016cf002168805435317000ee0804d29005f648102bf5f50002008c8d3b000050805a080094d021f34805a080110b0016a8801608000ad2058cc80140807ce50005fc80a60800d1f01a088821e080088308e814857a080e1bb0001f880020805deb00419c805408057ef0208ac80180804c9300d0e480160801229014df0801a08002a107af448040080199300216c800808075eb004c4c801608131e70007e080a81a3430003c0271f800500805e9f0008188034081c579001290801e082413100027c810439b8c40012080038f0236d8801c080a2890004b0806608007eb137c7c803008000bf08002e702c2a50008d614dc007e0801d950cc458805a500e0c004c080253d00452480360800cb30054c080180801a05000f30806e080028105f07480240800c110012c4811e0800233080029300f4b100c608fa3c0264080534b00632483660b9910006e70a38c000c0655b4001208005d56ad3f880b208003d702cd9c801a5232a0001208dfdc000c,
  0x806d0f0007bc804841561400c0100003d4f5d2c819a080146f254b28801e0800f1717f50480240205e4003004b73c01540802309001cec860008000f156631c804e3b2ce0002608c9ea1000064803408080bd000624802408032f30062c480509e0b340006167b48002875346800300bd438009e0800f6b2252cc800a0800cb51b4518800808001610fc11880100801f390b8ea880320801d41022e7c8078080c4f700077c800a0614a00018080008904a6d0802a6a3bb400141d0b3c0012064150011202aad400bc0c62b4003c01a5cc0270080577d004d8483d2081459d0014d880a8238b880168080136d005de88016080882100c744800c29163c00062a39d8001e08109c001e08006a303aa708002561a4c00e879cf8c00d208000ad099828805410000b304a610801808001750800199014401003208023dd001ef4801c0ef39400120814ced0015c08014,
  0x80263f00a0dc81483ef4e401580801da50016c483700806c830017c481fa037de0001e080071f00f43c80060c858800040804e05004b9080ae080018d170cc48104044fe400100262ec001a0800d7906f03880100838639000258800c058e60009c0800f4f01d5f88014be9e4001060ed60c002c02104c002e080166d007800803c080001d080014b1011490018080090705aa3880ec080048b53ea8081440483e800fa080083f00a68c80680a52840034080020906a4dc808a06f55801b01c8a68018608008e1006aa48102080100f001d5880c20d4b1c004e0800bb70066f881a2038db4005c080010708001af019d5d0016021000003e4351b400061caea8002a080188f014b34801e56e73800e43e1ca0000c0910a89000038806c08008211777d0803a080016100be5c801e080008b091080805408024430040f880480800241007158801a0a783c00520800d0100f2708012,
  0xeed8c001c027eac0012080ebed000c4880180815b800b6080f1e7000184801875ddec00160800b510398a080028d9ae40076271b900048081188d000ba0802a02c3f400061a0400001e3e8e2400120801d230008a080564d712400282ead3c00260800dc7051868803431c6b0004e0807be9002a9c80920933d000420804453016c0c804e08002570f5bd0836408004e142d128800c080ed650044108078080028701cec08264080059506bda8837e0304140018080037300edb48032a775a8000c0a993000180800da33168e0800c11c768005808f1a80036080303700dcec800c08043eb016ac4801e080df3d0001c880060804e3500030c8032bb08280090084db690000888046080571f00a5e4804a0809bb7002768802a01b2740078033b6c0066080064900ab988010358758011c107e00001e0800665429ecc80480800d3d006a348060,
  0x8020ed0075cc831408187c3002864800a080c4610009d8800e08008ad01c24c803a080230303b148806610000832951dc800e036500003408264070008e8803208307df0001cc803a0807ba10009c080380803db5014cb080285b9b0000b0080095f48512080520e3ed400566c7570000a0520d40068080110b0426d480282364fc001e0257a000320fbf3c0012086a14500002881bc1a6ae0043208001a30130e482aa080c24b000168800c080395b062cd0802adafed4004e080013301fce080022760c400760801d69000f3080141dff98007608008510264e4806c01ff8c0014080a243000ddc800408007373f1adc803205bcf000a8080051b04d260807c0806a9301954880740e3a800016080007f08003f508d5c5000208004e112067080400873bc100003080fc080dff100061880300801855001128802a01babc005402075400368ad7d000c20801c5500efb4837885df2c0534,
  0x10000974b6270805a232bfc00020800043053828802e080074b003d7480560ca5700058082f47100084081ca6286e401b0088a29300004c80ee0845b390000f080f20802e5700112c80280800aed004c5c800806ab4400160801ecb030900801e08011f50accbc801e06cd380080080065b07532881743345e000d8034ff000360805d4102772480be0286f8002410002090903c0803c0285480054080062b024de08020081ad110000e08088081263b0000f0815235dfc4013210001f306e728806c080074b0049d0801c080138b008598806678149400c60261600108080274d06cff081c808079ff00b040802c084085b0000988040030078003c08bd97100009080141e3ad8000608015252bbacc8130093fc7900000c804a082202d0002c88094080560f00cc6080aa080160f0ac90480465dbc40009876dab000f60803c2900b77c8022165f60004808003f5005070828408027af007258818a,
  0x3ffb3800940800061d77b10802a08001df007e54803c08001e7007ddc80180800bfb56ec74801a5710c000400800449011f40802608002b30ac04c804612d1e8004e0626c4000e0800509850cd080100832a0b0000f0814008019a300091080e4080281b0375b880b80800061080017b02869900023a4854001808936fd00001c8022061560004e0803ab700b2d48068080170902a6bc824a08001af0637e0800208039a106193c802ab06d58001c3c6d50001a08022390006ec80240801d690d558c80402c9394045821523c00540dcef400820eec98001e02964c001808000df08badc805a08005b3910bd880ba08008e101eaa481d00367940084087b5030000dc8072080025f080055700a419002e080051b1175c4803e08007f72eff00803445679800081242f8001c4b8f70001205135401140a1c15700000c806e0819c8100056880360265e400160510900018080550d00042080d8,
  0x80010f0658bc805a082df1d0004f88002080013d028964805a08076b500aa60804eb01f14004c2c8ac4000e0952300012080091d8a5a34801e08002570a12708016023a840024080061f0ceb148014626a64000c1b7ccc00a82662b40388080961f00c18c800808042970092cc801603fea0000c971b0800860c66440046080a11b0030f0800e0802dc5000824803a05b0e0006c35083802fa08007bb0e220c8134087be2700003480fa08064f9000498807e08de4c006e08052b102d760801c5e68a80002131d8c003a080050b37809080122ea9dc000e0808a0b00349080240dd8d8001e0800a8b6956a480e414c71c01542b78440020528ab4012a0801145111cd8818808f92b7000028802a71b2dc001e1061f800580805ba30018d880a41a9f9001a808004bd014f4083561dc434000a52830000bc0214580078,
  0x33a2c00180801093004ddc84ca08002bd180c408354080c7070029a8800c03d30000360807075000284806408106c700141c807873809c001402e0e4001832d9640064080024b62d21c805a0800a13001a58809e1027dc001e080007fcf0c108028080b6570012c080660800c7315ede48002094af0002403d3d80034077ac0002a0800c5f10d16c801208002094e7818802a0ab36c0014a1c12c000abef908004e0803c170377ac802004985c00042746bc001e0800b6f9f62b8803c0265e0000c1a3e98001e08016f70242ac805a080085d9ae6d88012082532b00045c802a08009d90023a080480966300006024b7c002a0819a270002d0803c08009e3042a688162080033d08004a900687d01400810c5b00076480e2080069d0266108278080003d08004190cc5c100ee080e55700495c80149582ec0052537d380006161de400aa08009070021f881240800481229c508192,
  0x258cec00300800f29073fe4808e08f577f000060802cc31628001e081c6690001fc800c0812fe9000c94829205fe50002a02538c002020b7bc000a08116770036788042080006703ef4c80a43f0bfc00b2080010d026688801201fb84012e080332502055880a8033c6802f408000118bc9c083848f5148006a0804705002ae480147a5a6c00229f8fe8003015f738000c080009502e9808030233460003e080079f0326e48012080283d01da8081d2095e12f00000c800608000fb23ead080125e7b74001e65d03000380801b4f010000800c0803071004d08806c08057d30002f0802208052bb000a44804e080246700c5d0803602f70c00623cfb00003a638cc400140803a7902b2dc8048080750700c34c80ac0852b6700008480240884dc00180800a8b32118c800e0bc2a8008e08194c300047480f078da340050081ffe1001324802809ea84003c,
  0x800a7f001e78803c0800053051360803008178df0000c080540805897002c5880129d83fc0012bc39d0003e08039dd00058c802a03b980005a0801a8720f264801e08041cb011410802808002d70f9540800608002ab028c74803834e7b401a202118001860a6f440140479c9c004808013f30492a4818c043f1c005209a6f8002aa1ea7c01b203d750002a0ecd7400127b47f800ac080028303ab608020080013908001510978a10042082c93b00007480640800d550037448174081643f00030c8032080031d62bfd8800c2112b0000606da6c002a17ca50002a08011e701727c801ca56edc005a061170004a0521b4005e02d24003240914e630000188146087cf7b0000a480040801d9f0013d4805a8d4a700080293dd001600800469093810803e0800823b6932c8006081b99100020880162acedc00de080d7d1004c80802c0b3af80006,
  0x29d83c0006080038f0f1b408004b4b3b800c6623b44000e0c38b000362aff2c00429876e000221a2e3c00b008010a300b044807604131002c408000670e521883c008000e508001010a2eb901bc49dfd0000eb903a400480c493c0036080a5df000508801c0802fb302124080600801ca3046b00802036f74000d20800161025184801c080033d005a54800e07f258004808d775500005880542335f0000a086edad000054801e08023e3000e40808c04cad800280be30800180800097080009d0300d9006c080007108001992d8251006211c53400360800e270050e08084088768003a09a178b00000c806e0802abb058808846805ad48015c08ae8bf00004080460acc97500000c807429ec3c0006080001f8ab240803014b0a0002a05416401da0321c80114a4b690005298dbac00e4080062f03af5c803e03ffb80028081b1b70000d88030,
  0x800fd1004b0c803e0fece0001c0ede8800180802921001848806608185b70025a48036195600005608900fd00004c809c97b4cc00ca0800083038d488006080931f00032481280809b7700046484e6067f60001e2a7e040016086cebd000078804e0800a1f007854801e08149e90037e081d608001510841e48006058928006a07bc3c005a0207600090023ac000720950677000024804a04250800580801a030017e88020058f88004208002510077bc802a08000a7079b808016023bec000608a36af000018801a0807bc700cde48010462e0400d20802c59000c308018affb6000502f6780016c08a67800e005dd8805700800827002ca8812c023fb0002e08382330001a4801202b29000020800fd3007fe48046a343a0000c080006b08d468800c083ab31000210801a0804f63000a6480221ed9c800422a3564003257b93000a2,
  0x8029d7004bc4804e256bc8002a08954e9000074800404aab40002024bf8000c080013766718080100800373057960803c0800ddb0011e8804a08073f300fb9c801208030df020210800c08318eb0000b8804c0d0380001e080774b001ac4803c4882d4008408165e50000b4807808f2e7500003c805c08003d700ce1480160802875000630801e080159b035cac806c0bda1400660814b0f0028b0808cc3f3f8013008006d30095e8804a2310bc00580821ca30000b480360800d8d164e38800802c1980046021774000808015b51162dc80dc45809400b408007d369a71c80a2080097121c678815c0cb16004ec08001cf07b3188008082d08002409ce76d0000108006132e8c001e04f80800521439c40024092a81900000c807810d49c003e051d100066046ae40010080041b00bed4800e0aae18010e0897d4001e7f72d0000a08072b3010ac48060,
  0x8041bd00039480240804e1700634c805408005db4f258c801e0802c93000ec8801c0812b11000330805a3e675400664e8730001808290830004e0807405829800a80802ba5002fc880be08011c3002754825a080060700a97880820802abb000c2480300800fb32654f4805c097a4400c402d384002c08001070800137020285018c08002b3044d7c832a0bab30000a05dd2c008a08039af01297880023a161400460804ed100fca8802a08000477462148012343aa000cc08004cdb69b988006080551b00bf7c80027acbd8002e01dd3c001e0ea360000299d61c00b22a1788000e0806ef3002d9480be0800c9d95a8a0803e064c2400580862b1900024c8042aeac50001e15081c006801f54c001608e158003212434c0024080c7fd0002bc80122d948801ba0761c401ee08003a121d71880e2080026b31491c8026080368f00e5788276081afe70000c483e4,
  0x9bfe1000ea08068e100406c8004027b1c00420fc15000300800c83004f50802404beb800d208019b100b0dc800e0801bc50685b886487e8d080022624d2c002408001192aa1ac800208017b90230a88028ad08980002065c440006176a880058088188003c099ba00036156504004e0800f6701c3688062080503f000be4806608001f700cff8803c0800355016d50806c260f78004826e64800160800593116b2c8042053bc8002a1c212c004808019330127ec8098b309bc00789927ec00040800097022e24802c03429400de0807159016928808259d7a401da08786df00006082400808a19000720839e056c5c001608082cf0001f8808c080249b0134e0800c08174fb001a38802e080017f01f3ec80660808a230043e0806004d22000149f291800d208007e1b047c480900802bfd004654804c01bec4005c08021130de4548018,
  0xdada4003442009c003828dc740010080010d011e5c80ae1bb1a80092080064d005ef481ae0d3db801d661828c003c99e474005e080013d68d408801801ec180032080c3110001fc80100800bdd011a3c800c08000c708001d3192fe5007823b2fc00624abc2800700804b43000f78804a01e724006c07bf2c0010080006d1f57a480360800a8b01935080b402ba5800060803cbf00042c805c0bdca401d42b3724000c082c0530002bc8028027bdc0030087ad5b00002480020800757205210812408005030cc708810a01f12c042a08000bf08000d33570c10180080018d1308c080862236040024046e8c00069c0160004208133790003ac8094036b0400420800ac11fedb08044027bf800c00802ff9000ce88018189bf8003c08002ab01030080720800f1742581c8034081070f0000e480300822c15000f54800c04c88400540808225016d1c8002,
  0x80161b035adc80100808ee700d6bc8018080009503369c800c080a3db00060c8012080a3e10020e8809e020bfc00c00801b23000994802a10c46800880801a6b140d48808a83118c02180f3224000a10000a30e2ad080da0e591c00b2080e09500034880ea01bedc008c3b9e0c00460835e310006c0818c080036d01939881b202dd24014e05455800240802fd1021c6080862e90e40054110564002a30b8780022045684001424512c005208004eb121b78801208008e900fbac801a08023f900a9d0801208005ab004c0c801c028cbc00026181d0010208000b30425a4800408000890800097023365001a080230b00bf90834208008ef71c1d481a8093a63300000c80a4080089b992e3c8028080023904d6c48042080a0d90002a0804808000595275b080a40800355005998805425342000220801051012f248014084f23700025480100801b5500603c802408026dd00368483920e7d480066,
  0x10626400240800d8d5cdc4c8028c3149400600e6d0c00ae345480006807f4f0000407fa28002a01b6cc009e555cb8002e0b7954000e34dce0003c3d8f68008e08027c1018d74803c080f38f000c848042166a700098080008b2442e080340808159001758802c0804ce7001de0807215b5ac009c02b39c003c0823a31000ac48016029d60006c080008b0f3d3882de08000df0184cc830a289c6800140800313006ef0803c080001d08b9e88018b44958003a193be4003e080143308e898804208020ab0af8d4800a08009a9045060805408001cf080021d022f09015803b5b800cccb2a9000600cad30005208020e301af7c803e025af000baa51774005e08000df3eb560806008001f3007aa080540801ef703e838805a09d8e4000208026cb04a54080460e93ac00144aec84011e0841b790000f080182251200026,
  0x80036d005d3c81e00808939000aa4824008068c500693c802c0817ae9000bec80120803f5f004ac0804e0cd38400120800c83046c008034080496303dd888012031d4c0078080bfe100057c805a0800c5b00c69080b008016d3160ff0800aada93c006803c0f4001e0209f000ac08a3eef000078801408006a1041690803c0801c2d0f34a8807208000ad080013d063e9d00d008003cb0f22d4820a67a7c0016e025224013a0b8670011e08004bd1299548168080c71b0001a480260802c59000bf88010080025702a9488014081d9f5000470809c08021c1000758800408051a30007b08006080580f026bec80540300e40026080403103c290802e180e1c004a06cce0002a51c274002e080006d08000b3291991005a080028308004b101728d0140134ad4006c08007b5018b0c804c0800e710863c480b04cb454003c0801aad03a1248070080122300357c82b4080018508c20c82ec08007c902f7b481c4080040f0148b480be08053ff000510800e,
  0x800175010c5c800227773000ac07e1680006042cfc00020814db5003898808e080004903855c801a08005d1cfa828807c080045d11646081b604aff401fa0c9f80019008a8e4b000060807a1837c402d408103f9001e5480180800b9b10107c80aa08038d701b740801e08067790071cc803607a678000a0d0f2c000622078800ce069224007e08016690abc20801e1402940046080277300ef8880205942a8004208120830002848010043674008a08001d3038ee081100807dcb00ad00801208029f3000ae4801c08012790ceff4817408005bf003fb4835c0812ef50000f4803a10f95000fe0800be10050d4812a0801bef0309c0809c16c5a801581afe1800307f1728000a08000b3015fcc802cb55e8400221436b8000e08490cd000074802408000650b4854801e8b3958002a080222105c1ac801c1a1dec010408109db0005cc802a080018d26ee408022,
  0x803929030c50808a0800a490f1304815a0801f0d000738800641ce2c006e0d2500001608295610001bc802020aba4001e080035b008258821608001eb36ce0c8142080089b011148802a0802f510018fc809e16c178003c174260003a10000137e177c822a117a78006a33bf340098082bab900006481240832a77000054803e084791b000350802208000bf080028308573500060caec0001a01e67c004015047400120802fa50334f880560800409008c8480640809c2b00051c80a4080c0b50004b4806008080ab0018bc81a808005d102b1f480240801da502dbdc80560800f4d1266888294080011508002410b8a01013e0204c403720800fa30435a080c42c56c8002a01c254000808002f9006b6c800a7054e0001408016ed00b6f880660d6514001022f5e4000c0801c81025a94803082effc000e023b4800100800745232c9880180218280006a04454003e080071f03d7208046,
  0x8018f5047610838a01a49c017a080009d01fcc88020080075101bce880d20806c310003c4801206b72000a208045a300219480060c067000340813d9b001d5880080800c3100138880e4080d7ad0004d080100800f0b03fd508128080413b04d4e08018080f13d002c30802e081b9dd0000b48080095764002251e2b000300bef50000c13f428002a080c4bb0003548044081acb700171480e4024004017408003cb075a4c807e5cf810000418e9e8025a1d1d0402b2081efe50001d0800a080089f006d148036080de77000930805428d808006004ae08002a080c9b50005dc801e08001df020328801e08d8c4008a08466d30000a881e60807a05000324802c08400f30001b4800c07b5fc000a08201fd000bb8803c01fc200012beea8c000e08000f103b0208030080022306964080220813f27002bbc807494564c013008008dd015bdc802414d1ec001408088850062d4814a,
  0x815205002b84825cc8d1bc01a01e169400b8b55e9401f26081a8010426c0200034080984100bb988042080055104a40c8048080016f0162b4802002c6fc0042083e9390004608070080002b080003b068ac10056080020b0555ec809608010e70aecf880041b19200002193a8c0006080048b02ec70804608000ef0176c48032daf2a0003452daa800c0092508024866f3e8000a080648d0016748104080032900ac54809a080049d0f466880b00800b4700243880a2080092b00233c83060804f67000448800408000ad080078b015a210006330da4012008090df0019a480420806a75000810803808018070942e0805808004cf0051f08008027a600028675ed0000c08212e70001088192080059900bcdc80381ce88c003603d71800460802beb001bb48030085cf7d000114802037c6cc008a0800b510017c880061ede7c00220f2c28000608032b3001c2c805c6bc9fc021a,
  0x3eb58016636cb9402e401d59c00181185a400720201a000100800b51003540802c4c8878002808001fd01873880320f92ec000a0840595000060801809ad70000c080015b030c4880624ae6dc0114080029500998c809a08234430001388056081640f0004dc802a99c668008e065dcc003c080036d0072e4823a08005cf03051081160239ec003608052ff0003f8804201d3e4000c08021a100096480e208005938554c8806008020a100baa880080f49d8004801af9801b4dd9550017c08003d1421f5881360809f3700549c8018081b04005603af7000f408005650af7b88018080748005045e678007004477800020a3d74001e026338003008005cb111598800c08014cb01f4e0801601d004004401f76c0012087f2d9000028806cb19fd000beb340cc005a0b628000ec8550b800ba,
  0x801549000d5c802608001675a73108090d279d000100805f3b01a9d080504a5190008e08050c9002a6c812e0747c800c49e55300110080004f052210800c046268004608011810025148014082a7550005a4804203a100002eaaf9ac000e052da80028080077300a908808408003550b1d5080900815cb5000150800ec925dc007008229a30001a4804408809400d80e5edc033a08003b9080065b004a890126080021d04adcc82a603aad000c80bd1c0003c0806c55003328801c024630000201f71400120800a85d6bb688018080076101322880040561f00006080368b0183b4806e077348001807121800160802e3f002454807208030ef0850c8805a080560f00033c8056080159b24191880c649ab6405c8080d721000da4805c080098f001c0c8022138270001a0447dc00040803a8701413c8006d183c8000c58f1d000080dc820000c,
  0x800a618a71f4803c0801b8301feb4817434323c01dc08002331bc11c801001e8c400b04a207c00580807fed00024c816e020f40001e0778d4004e1da798000804e868003c08006fd00e4208030865e80004614ef5c001a0800277263bc0801e02451400040800095080015d095c35008c080a3f100838481060806bbf0034f883e008005a70046a8803002e748002208072e3002d8480123c6a50009e2a57c4001204d11000220800355080038f004af5002611c0600054bda9b800b4080016104103083d8210e2000520800239029f7c802a3271c800068926a4000eb9f60000340801a7b0f90188026908fb4000a081903d001cf880440810b0009a9ea204001a0526e8003a0fedb400780805aef000d2c814608017632034288010080039708004e100cdc90050080010f08002e70139e900a808008db0028e8804c08d9fcd000030830c08362f5000048807e,
  0x3d231401f208016e10757d8808a055dcc00880803f5900041481a4080d8bf002e5c82a808000d3021a3c80100346d4008601c300009c08054b3003778802801d62800080a28eff000008802486c66000046ea7c8003c5bb960008c0839bbd000308805213ec3c00626b0ea0009a08004fd03c18c83c2039fb8001c0425d0002608009e3001edc8022080052f5caea0801a080adf500071c800c0205fc002e08125ad000c488020083f9af0000c8821c08000e50800151035981026401de1801840801c271d439080786ccb40005008029bf0006e0804610faf4000e01adb8004608001c9009714802c73b99400360cc1a80286080570701eeac80328a3308002a0822aed0000dc802a092fb6300001080b403b638003430c9c0001427b0d8003c08b611d000020803ad85214001a080100f00c30880400800e7d005448800608003f103471c8084,
  0x3eb3803c608075250006fc802408e7ac100003c802a080064144f220802608002ab01528480120ba4700078089fe530000408006080089f28267c806408024b5010ca480cc71ec1400540800c9d320e4480420a04e800322f79c4000c08006d904c57c802a080e183000278800a28212c0134080c4010080fc803002ff8c0036255550000a08000c1cb4e4c80d481163c008808005ab12db6c807a0800ddb01e6508006023f9c00062025e8002408009490018b0846008021af0078f082600807ed30005908046080fe4d00090c802c08036af01a54c80160364e00030080d03d002880800c9a0068006208005d50b609c8030080031d297ebc806c02ccd4000a080095597e738800c08000e940e8408054427a88001a05954c001cacd9ac00844d7bdc00440808f830002cc80d2080373f0004e881300800377595b18803c08e57c3000060800208390f100064c804e0800c41004780805a,
  0x80396b052bf080720803fbf04f5fc805a024168001e6a65fc001a1510e800040800b93057000810e051ffc00140802fb30004fc803a04d508001208035c30030548072066cc000620800ce300579484920418e8000a026e44047c57e24c007208392690000f8800c2ec8d00018034160001608000fb076a34800209bd999000010801208002870800295006e3d002802a4a4003003b5d4001e08001e736f66080b008000e95b3e80806008049d3005b40802261ba2c0012080006b17ecc8800c2e17c0001405d698013e070834000c36fe2c0010180d4400360802e250385f8803608000b30c0d2c8056080dabd00616080581a4cf0003c02d3a8003208021590007c480340805a0d01725c801802874c00183a98840078081ffc10002ac804e080002f326400804e9997a400b6054f380066071fa400526bc4180360,
  0x80462500d3d0800a0926f40002a77128003408003b905c5b0803008054e9001b30800e0807b770002ec801802f1f400b4085c05f000044801608002dd01ca70802c0802419069e18806a3efa6c000c04f9ec001a6ab9f800040800223080035b03c7510030037f50008697e5fc00d808001cf024f048016111888001208000c50438b4801402ac4c00760b0430000c0ddb08000e0800fbb00a93480ae0801e2f115f6083300db1c0065408004494ffcd880180a6940d000008803408001b700ff00800c080411100a3f880d808007e11d3a1880360800c25001c8c801445d8d4001c080004308334c803009ca6a700000c800283a158001e080024100814c806408003cb1ee4fc800c1ba82400120800115250008803016f9c8005408003ad30e340805608005990f87ac8028212a6c000665fc28000646cd64000e19e05000041559e8002c0846e2b0002f08010,
  0x47f70004a0809e950043dc806a0793c8008008018eb02a99880e4081975f001040800a080c5a10003fc82160801b2f001f8080680802c87000f1080220853ec003e080098f018cb08010d7bd10003007a7f0003608240bf000864832c023504007e0853fd5000370823408000950403e881a4199f0000060807c3100097480040804c2d000da4803008006fb00225c80f819b554001c04404c000208000830271a0801e081a1e300035c803a09ef10005a0803feb015864801e8ec8c000060806ca100089480720275d00038349d200006080020b0174bc80521df9d0003c08012bf09d368803e03022c0004353a3c009c20787c016e0fbd60015620cd3c006e081662b00041880dcdbc060069208021f1093dc4802e1f8060008a22d304000c081739b0000b4800e0828e77000128802408032cb0112108012081848d0000c48010237f24000e,
  0x8016e501a554876008002a508004c101425d00200808a5f0003ac807c080003b08001251592c5001e1a39a000260800e8701e4f480b2080276b0962d0800808e9600036080468d04499c801608ad9fb0000188038080245f0057f8808e05685c001a08004c776f108802e08187c90018b4804a080510b001bb88066082083100107c80b20800f25000ee8803c080016101701080141bf428000a093af2f00002480b404b66c002a1ea488001e6d7f7c006e0801273017020800a080003b16f4f4801456c50c005a703eb0002a773ad4003408015c12960dc801449094c00ba033ba800780808b2100f9888142090774004e080620901ff68812c0310b0010401da88005808b8bd1000018818208000ad036db482e2083e1290000b0815a292074000e080e8bd002020808222cc2c001a0423f80052082abd5000384800e0a851800420fab2c0022080c95f000ae0806e4691bc000a,
  0x80fa43000a50804408716cb0000388042a6c294003c16051401e00c98d400b2052cf8002a0800b6501f9a480060802fb3010068804a084319b00013c802e080002508000ad0b85d9003c080026b02fee080081042f0007208015b5000d0480420a2b080010080526d02fb08807492f3600004080051b3804d8800608003c706999c802c94b28c015a08011fb1d8f8080320803d0300b5cc80400c07d400620e4ed804722f556c002c1a9d64008a080139104a2a880520f7b6c00060a75080110034da800ac080715f0055208126591ccc00aa04b3400010025320001209a854005608022e50213b080a60800971021a2c8126038ad8002a27f36c00480800f4306f8dc800208049e700a2508006ae649c0022153c0000143210880006080006165e7e480d68d6420004a0802e2504d62c808e0fa050005c2600080012,
  0x8005d50038dc805c0801529000e74804627229800780800337948f1880140a852000ae0802f7500b1d48010080002f154cbc80140803f9100058c80221f831800080e2ee8008e2ae3640026043b800046080187d00e19c8032081a1770000d0800a080095f00aaf4807489f07401d80914c40072080e819000300833c08d78a3000018823a08009f795ed1c818805c7bc0006080048b080408800c0836bdd000160801c0e053800c0080009d3656888002045454004e0801a6b001958801208005171dbf3c801e093336100002880cc09473c700001080102a6390000808ae94f000020804c32c388000607f8b4001e02148000201055c00024077c48006405817000320270dc0042080071306ecc8808202f64c04dc0823887000fbc809003bdf4002a08070630090e8801e0807969000694802208008ad005178804208011d7032904801a0808867000be08028,
  0x2ec55001d40801517001e58833408014b10a18e0804421ab38004608003f500459c802608011c5001a80806013b340001807505000060a5ed4001c087645f00009c800204c4d80030084c5c5000058801c08004b10591f0803e02ff24001208001f3030d9080180801d410011e0807c0807f430023e8803e21532c0090092c68f00002c800408098f500090c804808038b7000c6c82421f0ed001da293ddc0046080094f00db308026217d0c000408021dd0631d4802c058d9c007c069594002a0800083080028703421900180807207003498807e1fe87c003214837800183bd1280028147a6800840d43a000260800b8d04ace480460801b650449e88066170994003608003fd1aa93080aa23b69c00780c17d4050e0e17b001e608014e701077c810a072b500090027550001814fe40002e0800ef901c614803808048cd005744801c,
  0x80052f382a8c849c032c64010408050d50139c480120c706000120877633000034801608000b5dd757080303845d000140b2a445000008804c0807669002f10802c02da58007ece33240040154d1c002a080002f0a7f58801810c6c800380804d590005c8800408020fb001ce0801a08000970191a4808e0811abf0003f08006080a98b00686480140803f65002d1c800c9ea674002a153350036c0800cbb27ab38838a18346c028087e0040012080038b3ab9608012080002b0800223303055000e0804f850052a080060804e85018cf4801e080098f007f5880ac0804109003300806617265c0018080715d002a2480e027cb8c002808000831cb654800608009e30d0968805c080077909da3080301e1df0000c01d1c8002802e7e8001e08033a300047480c00503f4001a380df800ac08007550992a0835a04aae4006015095400d20800047074118802c0802b31000d308060,
  0x8145f3000890807c08161d7000138833e08001eb01738c81f608018c7149a30821c0802dc700ae48802613795c006008018eb004ab4805208019ab0145c8801e080267b012c3c803028a994002a931188000e08051f500103c802e080001d08000355d2281000253c04400242b1c24000cd2ff8c005a097e80b0000288054080434f004040801c089aa77000018803201f8640042080969d0025a0804608007cdca20fc804202df9002f63aae9c03b208001c1080052f00a4410006570c840068080fbc3004864801859b9f400ee08081bb01105881ee08001370faa9c8006081b5bd000370803a0d6e3c000c086967100003c800202f0e000120800d7903f994802a08005d10044688012080b1410060f48016cc304800500801c5500beb8804c0802a55079560807e03969c000e080189d0b34b8803c2722f00004029fe8001208027c108abc48050080243d005f3c8016080048b20065880de7b5424038c,
  0x800c0b03f2a0800208115250010b4801e0a59e0000a08d47400020813f99000aa880a8452638000a01ac04000c5cdf84001e0800119590490c0120808baf00c354801e080240b0079508014499208001608014e309b07c806e6983c0004e0800199263fbc8114082451b0000d480c06e242c00de080064700fa40803a080026524a73480180812c7100090c80065c20b000440800f95007228801ebd0d6404c80802fe7090a1c81fe3be4c0002e080259d075414802403d95c005a080204d062d78800608024cb007b8480361aa390002c0800a970acbf880e829eed80078a6204800725872a401320b40f00062088d48100001c806008094670040ac8006743b00000a0802e5b000b7c800c42eebc00440801bf7002774801e083da2f000550801e0441ec003008005270f46ac8088dd31fc0120080080f0b23d480020814be7000da0801c081990d00067881dc,
  0x8002ab1e459080380800923045980802e08006cd00a11c8062080bce10010a0804c08003a103ae4880b48f9d60001808013f9061dd0801aab230c0040b00d3c005a080005908000a75720b90048080036d10ff98804208084a900ad34800e0801003011cf8802402d910000c0aa77bf0000088280084168021274db9c038208000530674d080de08114eb0028a4803cdaeac400442967ec0046d9bb88002c0800371054af08072080012572c99480a2026818009a01a6ac001208003a901e6f08026080032b03cb2c803a5301f0002a0800509003d2c802008534d300010c8016089010000e23e28c005e68b008006637b7140008056114004208f0c800dc42fd800042a793dc00500f311c00e285a868004e15bafc017c08017951cfe1486be080019900f4f8802408003fd080044900bf4100025df8ec002e0810cff0008a0802c0cfe980094,
  0x1a53e8003603e6e4004604968000020803aeb00b0a4805e080621d000840800806eb30004e7cf04c0028080904f000564801e04bd9802b2080035b95b62c804802787c07406093c400160800089155298802a083515500018c8062684c5000043f57d800420a55640020022f6c001e103598001608000e51a946c8008080b28100b8f48042050768002e08000df016014802c0280c4000c08015bb00d174800a08000c515592880a427bc20000a08000e932408480c2a968b8000a0801a2d237aec80960850f800d808001af00adb88006080e9ef0007bc80cc027f3c00120f8010001e08019cf04026c802a1ec90000da0819a270021748490080042d0044ac8158080bb3d00023c816e7e72a0006408020b1000d98802022ebf8000c02cf80000608664430001cc803408004cd093624802408002cf00b42480840800cb917eddc8066,
  0x9b6f00088276000006e0fed440072080a2430001c0842c08059f50023688052081070b000d448194080009d07759482140800191013ca480140808ecf001c84801ca5c9e400360802ec1002cb88056246adc000a2a6df8001a081cab30000c4806c080230b001384802e3eeb00015037c56000360800e87158f1c80060e77080014080ab110037408022080f10700171c805c084b6fd000064801e08040eb006ba880d008000c10793088038080175d005e288042082063b00085c817208010a301e690805a3519840126cdf2f0000808000891e5e00803ca9d8e800425497f40022082887d0000c0805639ca0c002808000fb130cd480f00514ec01040803bc30013948282080005308000a70c1e5900d608c99400a414aed400f4024ce402d60803bd7001170801a0b87b4001273c298001008001c90099a880140cad900054080b8a5001b88802408141410030408024,
  0x800529005840802a2f7fec00460801ec5001fe0805c080028d008b28836c258d3001080800bc343124084e40803e290009a8808c080187f08e420804c9474d8005c04511000a0139cb0003c08000e3bc71988002150fac002801ed2c00420800af1207600800204d8e4001605f2b0003608117df00096c80020803f0d0069a0801c28777800240aa220003c080059931a208804201c32c0026451748000635446400580806dcf00a89c805c30ae1401f808002390d43fc83720806791000230800a08000895b737c803008047050007d48060030bf4028870df940038d022ec00280801e2f07dc7c802a3216a800540834fed000510801e0803ebf01239c80ea6ee2c000564920040012316d50001c3ad38800440955c87000010804223a704001e0804997014db080540800dc7008248802e080bc23004374806015f8c4000e,
  0x8013ff1597bc8030080064d39aa6480020800293719f80808a604a84007008031990131dc8008b6c57c00183442dc001e8935300544080181d094db880365b21140014042c4c001c080276d00582c809c08018b9004df4803201be2000840807c67003db88012082963b000694800a080b13100336080020800655023a6480180803457021f0480420e12a8005809379770000188020080166f000e38802a08bafa300001c808e088398000e080269f0052f4807c0855b470000fc80840801a1100d65c80061397a0004e2890bc033611eab805dc08004cd016da0808602128400544ee39c002449328c00041b4c44001427cbd4005436cb0c000c0f7124003a08079690004808020037540000658bb14001e87962800b8088c6ed0000488012080026b00ef7c801a4759d00040036090000c080011b08001670795a900180800bfb05ec388014,
  0x3953400b028c3ac0106080011b016f0881b202897c0178080074f00918c808a08002d700b97080242984580080302c6800123cb50400c06e9404003043f01c011208da20008625da1c002202979001b601ad9c00d2500280000e0811da100068c80960b0cb4b000008810c0804603034020801e32e4640002722da0003008000bf02618080343b401800c808054fd0039988216080081500c0c480105ce0ec003608024f5014bb0800604092c000e0861a8900017880880805003011ec8806e2d900400a8084a4c006a06b4a800740800a3d174bf0818c05a938043208008c30031ac805a08201970000808004083eb030000d88096996b1c00660800dc75aca80802a0803f5f0009e4801a027d780016bc262c000c04881c002a08001af010f20802430000036e962880b60d8364031633bb80004e,
  0x801bef05fa90800c08094b5000e888126080187d008b1480360800ac10084c0806608036bb006c0c80201d396c004c324654003808003fd00a6c48018080061f0c0484803c1e7234002808dc82b000054800208000892b7e1080180800cfb0223008040080017f080028d013981005c045a88000c0d93700006080003b08000610900ad0048087f640018080061700ca24834679d988053c2889e0001608011ef007974808a01cc20005008015bb001000801e08008210b29dc803027ca0400761250580006080041b0839348014025d2400422cf9c0001208113e3001204802e080051b045e4080503b8a20000a08051cb001614806008005a700288c802a0f92580026080130d03c1f480e41bda2c0010080163900588c801208003df0052e0806208002330136b4801e6f7ca0004808000c508001070e7231001c0800f4f1ca598807298c88c00560992c8001602700c00320800b15001448800a,
  0x5470c012c080092fd93b8c80c60a97c0007601feb400303533f4005c0800a63118dfc8012b649880024080622101a7b08018080092b062920800a8bce5400a2080033d077cb880d24f1c9402ee0899853000078800e080bcd100057480b80800907001cec805c080bb6900071c800436d6a400080801b55101cb4802a01b028000408004e1011c7080b00836ea10000d0806a080076d04716c80020819c87000c68801208227690000dc805408c08400220218e8000e08559f70001e4806c08009050301c48004714c540044b75ec400420800d792abcc08024025b3800cc096d59d000020812c080207d000808804229355400d05a0204002411661c0804a0e09c000208020e300af10801601d034002408011470047048018080033d05fff480120800fd10086e8800208001f702f9848022113400000e08004b100ad6c80062795c8002408008dd004ff08040,
  0x309f9000360802e01011f04806e08001b7009d88800a29181c005a01b2a0010494fa08002808007d3006dc8802008005d1002f0880220a5aa401a00cb23c0532080014b048120800e08322ab00007c8040080017f3c4914800e0333f8006608001150800551012dfd00a82a39a400ba951b98005e080028700d104802a08000df0c3468807208005cf0ba47480f63bc9e8003c080300d00054080380800f1702b570800c08272e10000e8801c08006f7a6d88080e654eb4c000a08000652ae9a0800e56aa9c000a10515000500815ec50032b0813009b610013808018d7005a00816808003e5016ad081bc63b74802ba04948c001e0800d8106c008803c08035bf000470800a077a0c001a08db86f000068817e08000e3021bc4802a5bbd3800380800b1b6c23788004080009d028f8080240810b9b000d6880020b67c400120a0810000a08488d10000fc800208699b900002880ea,
  0x800287010e8480140801367040ad4801008003711cb99c8006ad25f0002a089510700006c802408006bb005994803608053db00082880381356b80016081ec7f000e4c8030083b7fb000144809c02192400c208000b308001330218f100deca402c00700800f4d02c7fc8030080a32b0024cc801e856e4800780225d8002a700a34003c08001e7080050b009835004201a178000c0803235006ae080500812ac7000dc080340fe1d8001e067a1c020016c26405dc080077900f944801818c9f40004653514010208276350002588026b9d44c00040800685203304800846bdc4001c0800d810041f4800c01bb3400142e0a2c00360932d8500002080602bcd2000340806a7b013fc88026080009d08008dd01dc2d00042885640030080007f01ddb4801a08001d3032650801802b2e0000a1c602c009608003b901c1a0801208030370143ac809608010fd03d590800e0265dc0082,
  0xcc8dc00023d5110001808048ef00c52080d808006112182d0803a06d9ec006e1739200046358fbc000c09a3d4004acd5ab8001e081b87500121c8016080017500ec408036080009d08001b702e97500062b8798006c080024b01125080840805e21000528806e0803b9b0018ec812c081dc0b0004c484cc081f34b00075c830203d868008477c09000480800305533500801008868b5000060801a0808dd300334c8010080fe1d00065480020825dcf000f3880280323280012080085fa2c45c8018026d9c0090080d2830003b48060d97c1c0014357694002e03e58000540803b210004988054423ed000ba081ebe90007ec8038071ffc004008003a10069e480060800035189fc08026332104008408036f70007e4818010642401fe02821002760804f63000bfc82e86a4d0400062a4fe8007c02dcf0005a080051100e5a4800e10bd60002e,
  0x1a0d00012113d84007a080715f000ae8804808007c90b921884fc0807357000a5081863404f400bc021c5c00040ec19c001e2bb258000c2a4fb0003812598000901d6260007608015b51db0ec8008080107b21fd548052080115f0177c0804808012b902d0908044080017b0db478801e28e49c0028080c0370086ac801e08003cb024960801e0800463594ef4804e0800b8d1e92b880840803383008a0080500800d4f0648e081020800355c970fc808a080da710011c8809008249b3000d78801c080004924ab3080620801f490033ac85e80801d5d0b24bc800a2125c80090161f580092080be7900044c80160813613000318806c0800f0d02fd00803c0808dcb00ba18814a064cbc00181c9d0400060800185011b9880360450cc001258276800500828a5700018880100808e690006d88018ce6598000808001eb08a3b88034076a40002a080094d0343ec802423472c0048,
  0xd6f6380026080007f03a0fc80585543f40006080071f0023408054080028d5dcc48800c080024b03a98080cc0807aa5000288827c08330c10000f080e608447c01120801ab9000c00810208d6b404e00802c57000a8c8018087d093000054800e64f8d0000608005fb05dc748018080021d080030501fc05000c1c53040054102d0c00060f4678000a339c6c00500b2cdc0030d8c4f4002a08053ef000c80800c0b204ef00000880584df9b8004408006bb09fd70804203bf8c001c051e3400d81f5c24021c08021b500d98c842608023c90021c0805c9776c80024080224b00d040804c2417b800260e9b0c000c13a98c006c08124bd000304806c08001b10afe74809a0804159000420803c08a118900004880084a24980052d5a2540060080156b06606c80120800a3d001ad080140d6c88002a080059917069c819e080286100a1f8802226796c0072,
  0xaf44d000640800653b4f378804e01d0f40020080138b002464800a019f6800360802653015a14803c080127d00168c803626e548002a08031a900767480ea2dba0000201000007080007f71a5c1000a081ca030000b48018190f44000e080e09500016081a409c21801a40de970002808001f7022080823c963908023403ad60000439a3980006511284004e080494500dd10800626856c003608002f50190f880b60803923001b048046098e800042123c0c002a0582a80030356358002c1bb810000a45c384006085fa3400b4020724002a0226e000065add3400740f589c000a045a9800129dd04c003c4766c4003208bac80030c9be180016080092301f86c80a2020d1800140813eef00056080180800035116e10805208077ad00281480087c7f5c0016080179525f7108084,
  0x2971800740252e0000a23e35c003808248110003ac8040080032b00f51c802c030c74002a0802a6b0ccdd080f0712eb00070080332b00123081f408001eb080044300e739003008002bd0800427012279038406356003600800f43024920807c08000ad0800125137e09002404e4e000301ce780004208010a3262be4800c0814aef0004748054328a9400120803b530097f88024080025909cab08038080110504b5e080120801a690592248046080a1ad000e70801e0800095080023b0de835003c2e92840006080020909ac5080140805149016408803408000530619e0801e0fe6dc00180800c91001e0c8038080167502d44c805808008f515fc6c801e17668800181abea8001a1a16440036195c2800308463b8019002afa8018e08018d902e9cc805e0980700032080cf0b000c6480a00802c9309bc048056080041b09982080e203fe04009e080d6610080e0827c0711c80132080065500bb54814a,
  0x66e544003c0aabd4060608000c580a450805a092e7400120800233014e088038080d177001148800c0800f071841b0810208033830014ec8040acfb3c00560dfba000ae08003ad07591481ae2f7828002433e5e000500803d2d004cc08006756ea4001008003a104671c8048906954001a0803cdd0019d0801ea4b9ac000c08005a701249480ae02cde0004001a160001a0800209032f84801e0800cbb019f30802e080009508004d502475d0050085675b00008c805a233c00003001e260003606987401204b7c9c01486b00c400660c1638006e036d1c00760801381014e50838a0800fb500116480ea080037306ab1882a0104118006807e758001c080035504b8a0805611350c00180330ec0028080065b003a2c805c08025cd01195c80360fea50001e086f97f0000f4801677e818000ed5b65c0010056ff40012,
  0x6237c00bc080036d006184804208016c30112308078080159b0e21c0801c09eb7bf00001880bc16a3f00016052c8c00140804111000a1c802e28ffe0001808003730741f080d20b10fc00060f9c00000e0805b2b00325480c60802ba5049f4880349c1590000c03a9c8005408098b1002b50804808e620005407b258004a022ae4011e158748007408028db0017c080e808020b100321080c608000a302f81480bc0804bad000c7c825c0801ddb00a0bc82ae13eb080022193d4c0024080226701b57c8054095d0c000808002770f5b7c800c3dfc64012c0b254c001c080009778c954808404d03400500311d400e40800923211754803c08012530102ac800a0800af3409890802608037f30586f4801611299800140803fdd0027b08102083afe7000164802ea6161000746d17080028081d4e90005288048080147512d00880260800119080064700e2050034,
  0x57ae68003620fbe40012080690b00aaa880660800c110f1864809609937000120b8a840024080f3770042748028081afdd001aac801e0805d1700271880561aaf5c005803c414003c10ad3c00020800c2f8b7060801008020291755c0808a080c97d00183c800e290b9000940801d39057af882700806427002778821c080659300903080360802acd0065c4809c080011508606480380803e87016f9480ac08003d11e69548020080014b080020b099f4d001829f0bc0004080161501b84c806c98907c006c057444000e199960001c14f898006808006d900e24880be1d26a402c00e0a14000a0386e80056133fac000674a950004e0810bb3000bec8004080183b05b0bc807a1736c8005e08eed1b00006c801889abf40008080010d1605bc803c4dfbfc00ae88514803b40800ae5325880802e0482640054b057f400422bed680066,
  0x3d1b8000140abc21d000008802e2ce1c40072080bd170019f88054084444300009080a407d3180012082457d000064800a4251300338080095f001a8080060800cbb0167748036080850d000548805808099910031088006dcfd4c00b6080007f077f6080de0800bdd9de4c4803c08112390011d4802802472c001217ae58001e08021c70267b4806c375eac002a080430700d89080020815edb00031480ac031104002635511800161cc0bc009201e938001e562714000a08090df004b78801e0800827002f1c8066652380003008004ff0088e08084080bac1007ba8800c08016d9006600809c080e7d70004388002080084100f964801c0878aed00003c8162082668f00013880140340600036b7c67400720809ab700df1080a6023bec003e0c0968016c08054370046b0836c083ad83000348805a2138c403542bd3dc0026100001d851ab08018088aea70001008024,
  0x1551ec00660802ec30144808030080038fa9b020803a089a63d00003c80da945a2800ea6b2f1c000a08101f5004170801e24dd34007a08060110045e081c6aacfc4000c791e2c001208002f9025e488078080f8ff001b188074a50f40001e084c1c500013c801c0852e400ec080012504ccb48034080004f08000ad22502505342c7e34004408159c0030080014b02b4d4805a0ff14800700ff618005a056c3400c8081a97500017c80820804ded0005a0800e5e8d6c001008f9d5500003c800208139870000e0808405c6d800063d825400a208007d3036b68802e08003f508007e1003e4d003cc7b624000c08012b5085494803208006a3002788802aac85d4002e2fb0f8000602b5b4000e11252000480dc730005e0833ac030008b37401503d88c4017c080022302f144801808024bb02f93c802e081870009802cb000040,
  0x800407058e9480400e15c40012210cd80008080446f0068388030080187d0d2cc8800a1d9ff4000e0800745069658802a08016cf215474800608019ed03b99880d20321f4005208071d100768082a8058c30013208019b50030f484aa312b1800a001e468001a08018c70013ac80460800bb90495d8805a084f9c000e08002230178d880164cd2ec00ea080431f01e3a880360800be94cb12c8008068ccc000a080159b0195788012080017b03b274803204b01000181902e00058080044902cb50803e20ba54001201e9b000160800d1f001434801e08363370000d880e40801051003a20801412a138008a09ebcc01540809e0b00081c80727b0dc8003e021d1c011802ea64013aad0308019c0470400012080ce0b000ad480b402391c011a080000b080001772d80100a8080078bc03ed0805a05775c00680809af3000ae4804e02ce7000a2,
  0x819a1b00016c800608000b301c39080281f3740004e02163c00060800191012348806e084bcc002e9f1aa0000803a990003c465b08004601e684005a02a0d8026c0801e3d0021408420da758001c04deb00003201cccc00420ae848001e0800b1b078b6c802802fbbc004802619c000c080738d000ef48074068dec019c080043f1b768c80360801e4f00100880060801a2300201c803208005030031d8803a185094001a01b7c0000a08046e5000444801208116f5000468800219e2740006080af8b00020880301bfbc801140807861004670817809b28002d03ec2e004320c65f4002c0544cc00a6080107b001998803808012cd01e488801255f0cc001001ba8c00a80572ac00b0089d9cf00001c800608046c701170880180806557004318801e0800397008984801e08004450082c0800408008690037088026,
  0xd4fc840024080148d0068ec804608011ab016ad0800c08002dd04e43880bc08000a303ebc0803434a5c801040804be900e570837c08002b37d5db880e4b8a43000441411a8000c034bd0004e1e92cc0022026af0004e02f76c01d60820b5b0003f881204f94a8010e52473400720dcdf800100352c80036080156b0035dc80060800049091410800e08015cd014374801002bd04000e124fd800a0080060d006828801a062e94004ebecd48000408008e934fe00808008001b1165d00801603aca400420801855004350803208003fd77078c80524cbeb80044374540004808000bf0514f08586074b8c01aa065130006208022870080ec80480800071080013d08bb65000408002ef29acb4804a08000672f6920802a08004a3121f248028036c5400142a056c00d20801c130ffaf0800c08d4b8004e076ebc003408005bf5d50f4805c,
  0x2a7fc000a08000650572b8803808300f500006880040800ae59d1ee080360d6cec00c608017ff063df8800ecc7e4400dc0800e5900ba6c80a80855d2900027c814acfebb000621d2aa4003a08063e9006c7880540488d000240800935023f88800e0807e2b009b6c803c031b5c021423d12c027e08106510054d0804808036f7000e00807e7cedcc009a080056501ccb0809e11134c000626fcd800160b1e0400c6080011508003730154b100c8080346d018340800608018df007a0c8028127404007e080026b38a3d8815c080f18d000210801e0800d4f0d6494800602d97800080837fbd0002688010080103d001a88803c0802e3900e7c08024495fd8003808001850212788138076fb801fe79aecc024015fa9c002e0345c0003c080024b008d4880cc0bf3700018081a94d000c0080a80800d87111ed08014039b98000408001e7030180804e0800dff00270c8020,
  0x71e4d00084080063d008418802c3aaa50000c081228d0002a8801c08a13b30000c0809068b02000081699f0001c0802bcd008a78805417abd00084032d78010802fb080344081068d002d10801003c870005012a430011ace6924014208003fd84b028812c080085f03ce408018066bd000200802b970007d080220800511011b1480080276ac0034c42dbc003808320c0028071b74002a100000b0800065832b0100143df2280034080f95f00051080080803c6b000d608064075708008008006851682f880360804faf00049480ae03b3b0007008006a30915f08200c4d45005ca0d8c7401c80ea1dc006c080010f0263bc801e08227b10003f88010090b3a7000018801ac7a3e40016080004708001f7082429001e02af840024080283d0b9ea4802a0801de10023a08008566330008e0820063000a14802608019cf0027f880040d36e0001a,
  0x883fc500001c83a23968c80058879a38000e065bdc004646752000304e39c0002677d2240004080050307ae14808a0800511b64a98809c08d4105000060807e081f5110002348018094c44002417d924004eb69df00060080065b0023d08020080040781731080540800595006ae88078080292100131880ba0800283094b748018ae763c001005dffc008a08000536ecfa080060805e690168fc807e0d987800b4080001110fef0802a08006fb04b33c80aa08049d30060f8808808030b902db28801a080155f2647b4800a080050b00eeb0803002007000480820179000fc0809608005cf0219fc818208044c900041082b00482d001b8080f58d001fc080100800047701b20801433e9f80060129148003020261800228ea844000c08017bf02d57c800e080039706a0a08046080467b0258cc802c080167502862480ac08125e70002dc800e02cb48023411e0a00118,
  0x8002390537d480529b2b6000540493f8004856614800020804831013f8480460392580024084a2bb0003f082f08d9190007008001c903dfb080120800419003ffc80020809f91002f1880580801b050a74188020311e78003a0800b1502943c800e75ea38001e080b89300a81c818a0814a97000108812e0801ec100463c82be01d780002e082ac25000114803608011a540c968809808003b9108778806a08185f50000b4805c0953fc003c08000f108001e701ceed000608003770445d8808876843800300801c13019a5880d4080cc590033a0801008001670198c0818808121db001010802e5170a401a00800dc7005054802e2cc83800180802fdd0016c88012bf17140050025e4c000a02c670000808050b70019a08052080259f0fd53c80a20370980006080091d002cc4800c0800305089304805c0800a393448ac80c6080e83300107080460800fd1001f1480020802a970a1fc0803c08030d10014988486,
  0x8000bf045d688128080046321a0e8806c081b919001a80802a08467b1000104818a0818dc90001988006533694005c6a73bc000c01bfd400f6090a503000050810808017330f73408204080ec0b00057880dc08001bb080059900ca8100083893b000541e65d80052104ed4002c09bfec00720802c35000638808206eafc010208000ef0324608066261e7c0024081c5df001164800c0802a1d00eed480c608090e9012be880140cf70000600449c00040080377f000840802c08000c113ac48829e0ac02c01d608ba14b000080800c08358a50000e8805a23482c001058afac00540834c310000848012029328004e021e9402c60801f9702bca0805a4770ac000408045d90008f48038b0e21c005e08034e1001c08801e025eb4001e856d4000080804c0f007550802404cc18005e0802ea5004f1480c608006fb1c61a0806e0809887000c94821608001c9024968826a,
  0x1e071c005a0801bc50013d880401a4d08002c08002bd005b70802a08001e700c45480fc080020b1039f4811408016bd02b2d4818c08013eb0b21fc819873dcbc008a0816fa900230080580438900024976098000613dbd4008c305d04000a080001f07aa3080682d4c00000408071210053b8802c080236b001de0803c08010c9001d68815a0839ce3000174803e0800c5f105428800a0ab8c400a808363f50000fc80b60801ec50d04a8801c083706700015080361929840048080170f048dd4850006f95c004c08028bd05b194801e3fba6000140804177049a98808408029690007f0806a080132700548481be080001f08000b50e97e100ee083353900006c80800803c0100148c803426004c00ba080035b0ceda880540805e8b0084c0800809d5d000180803ebf010600800603bac4008a0341e00054080a4ed000968803a080066500c1d48078237e0400320800d01005ff0809611b0ac014e,
  0x790b8400780805a8501e93c802a7f8090008c080004f0360b880100800fad0036d8800c6ddc4000ce0810f4042a09897000080857c0000a0846ee30001ec806208003132ce7c8803a0333b400146a53040006483f40009a080003d080028338b8cd000c01af7c037401e1dc014e085ea7b00015080489af1a0000e080095f00f3148004069a5c003608006fd00897080261000053124454800c0803d730056b48058b6090400020802987000c3880ca48a7f400540eaf0c00ce01d6e0037008002f90826808150020b2000020800d030028048012081f8a3000488803c080003b080014b1870410054b0c2d8000408003ad27429080cc03f078027c034e000014d4b448001811e0480078080010fcca0b88052080ede3000abc801e10000258efba8801a09afc400ac0251c4002407bec4007a1180f0004008035c30331b0801a,
  0x8006f1004cc88038080152525ca388090080008b02ed98800a7d7294000e082e795000ab8800a17ea64003808007b500221c8022080215b00dd10802c33be58001c0800097099a208062080c7190051dc805a0802a1d0008c8801e0415540016453e40006608000e55eb1ec800608001df0d1478817602d1b40058080774b01a96480800965cc001634eae001e808008e1001970800a02e224007e020c400120080618b017a0083aa08008510166348226124620001408001b70b28b8802a120f1400100801e4001a228d700010084d50001409a678004e01f1840028080443b000e7c8042080220900865880320805ebb00047c80220804ad500b19080383aa440003c080051501c8588006080017b0e090c80be0807d9f0003c0821e4e440c001209092000040805da90101e88014021b9000300803d7b008170804c07f3f800180bc8c8005a,
  0x80005308001250417950052080099b796158802a023994001208000e501f5608020080510b00aca080100800407288fc08018080210d005b50807e0800fa100128480365deb08006202d7ac0028026dfc00de08407930002e8802408008ad007710809808006bb0029608048084e3af00025080940800053035fb88032033ab4003006c8a4016008002590bd4ec80263576680094089d723000030801808000c1061c80800608011c519a124802a08003a9027f6082b20801bd908f28c81b2943df8001008059f501c728801202091c00021d08d0001602ba7c008c245b24001e0800d87014890801c069348002003002800e24aec5c026c08029a7000c7c802e080026b202fe0801e217aac00cc080cd9f00144c8006044040003208fb6c000608473cf000050806408000b3080013d02c539001808011ab021ac880140803d1b004810805a0216dc00c60805c89005c50852008014cb006750803c,
  0x8012af032d3883580577c8000c08002770800511009ba1001208805c002009b99a300001480300d89ec001008001eba7397c801e0b0700002408001e70156a88002b020cc01de06ad88025808031670084a8832c1fe1f0000cce8688003c0802aeb0010a0804c01c63800300dce18002008020ef0022d8801e03a28c001c08008db01a27480183fd794002008064930003a480720293e0000a0338ac0036080026900ba608002080010f0800511014ef500a6034e90002a08005510361ec801a0806f53011d9880a208001670800287075a6d00580238740020080033d004c04803cb0dde40016461190001e01c52402360800e2709a01880060800fb3035ccc80f0c412b4002e083a46f0003c0801801b270001e0801d87005f1c809c0803c290100a4808409e6bd100000c807e0800949053aa880060800557003a8c808a1c9488000c0809a0006e0802be7047e5483e4,
  0x80042728e6c083c0080526d000cc080080808e690010908012021f1c000c080bd170019b4800c080460302d9f4801608ef500044067dc800600200780010080139d066c1880380962f67000028803adadfe40036080016701d83880381cf9d800100800b8d4da9d8804242b01c002c0803853073b5c8040085a9bb000084818002793c00ce3549b000605e4770001008001c900e5b0801e9b16e40008caceec00181f930402500b17a4005008013ed009304801236f53001020803a5b00512c839a08da08008408280970005708042357a8c000e08137a100371080100b7930001408000e9047a68805e06288c0014080349d0004f4807c08029d504ffd480020801b9d00575880a00b6e68006208018f504819c800a9b3d30001a1d21a400361921d00048080038b02ed60801e2856a400a0038d24003c0801c1301179c8002,
  0x80a00d00550080b808002690314108008080015d01918080060809e6f0008cc806a080d8ad003f60805a0803cbf01398c8006080048b01c7a080fe025334005813b144009ccca464010a08008a50023f881ea0804c0d011d848024376be4001405989400343bafcc00385e7564001e080b6330003d08016172cbc001448bd7c00d0080021d00e214817c0497840342080a5c100dd2080241145f8002a08d53bb000064806c09b5c4006608032f9000be0804e2bdadc0006080025f5640e880180801d09005c18804c080a18d00acb08024080004308000c17915f900849a90e00026029554003a08004cf01ec60803602fc7c00ba08001f31cf380805408001cd08004a9008719001a5da1fc0064152184001808000b381456c80420800071080014b0845e9005c0804c7900037082020830e690003548018084a70500009c800608003fd004e3080300546300084080422f035ce88044080606b0013408280,
  0x1e9f8c005a0220c000c605062c00dc16b4bc001ea79f40000215939400c696f410001608096fb0014ac803e0800ddb08d9f880240800c41433b408004080625f004ff8800608001c90f8c64808c08001a338ef3c8016a12de8019208019a9000e1c83da080226700613080ac08000fb0a783880663f29040012080058101465880628a2adc00340801b9d08be24801201d26800320801807036394801e08000e308002330147090052073b6c00309ef91c001e0800067046938806e08009c7051e8c8016617610001a02648c000a080096b0d11d8802014c64800188f79c8023e6368f40014075e440040cfcfb400b008dc1c001e08024f50061e880b808003f5aebf8880bc08008530cebd0801693273c00321b6460004608043a9007f8c8032080214f009550808a0800f6b08ee2c844208018c10d2258805c04aaa0002402cc48000c,
  0x80586f0002c4807e0409b0000c03adb80050298358001641a954000c13e89400745713040016039ea0003808074e1000770800408005171171988002080033708007f700568d00300800871058c24801e0800b990164c88012080493d039db4803a08000b5080033b033e71006e08051b900151481d80800125018b648248081ca210017a48004433734002a0fd458004809691a1000018802608003c728759480485efb7c00883c48840020080249b0805848082089b93b000078808c0c45e00436085988100018c801408096d100becc800a0244f80020080d141000398801201aaac000a2da440003e030a84002a4c0c30002a06c6f4001c3e8aac00120800a81016bc080120801dd70d890c8006080326b040050804e08000c504d49c80bc0811b630009748304090b04005002d50c0136d102c80098080026510ce28802208015f7176dfc80840b5b6c023c,
  0x8010e701bf4880b0081958500024880be01cf2c0030270c6c00aa0800287067bb881ba185a3c0018051834002a08000110f6cc08002169c4c00c6080063d0095b0801c2c28a8006e8f84a4035e0824ac10001e081ac097228000408008f9023100805c08000b3018398804208477e900008c8036080629b000b788028080134f014da880f008ef7a100004880da0a5fc401fc080035900e13c80d4080127d00136c803a080002f08aa20802608042f100122c809a080016f00a7a080020caa7df000004801005184c0054080015101f5b480a8025b6c00200800be10147a4801e0800119017fd8801c08022bd001cb08006bf4e94005401a7b400780563dc0014023dbc00660800455791fd8804003a218005c06eb4001080807267002ef0828608030b900de6c8002081c7030010608016080b39b002e44805a024b40000e082f01100004c80220867dcb000060850634fb6400f4,
  0x60fa80024080009508003350315310032841aa40058495564003208026c900dfd880166ab4ec003008005a708496c800c08149db00018c8078970d940050080838f00036480d2196d2002e20808eeb0026ec835a0fbc480066080578901841c8006080aaab009e50800408011c304d118800c08005570878d080121acc4c00aa9052d80048204368004c080232f00249080c8057bc000400800617bd6cc0800601a694006608003377eb3e88012080ac4500030c810e0801b73001068801257378c005c0b9b04004008000d3012fb4808c01bb54005808001f3078bc481f21a2f200080084c9f900022080d205713c00be080001361740080ea02ac6c024c6e99ac003e63bb88000c080098f68350080060a846c0018081fef700061c80420f0dc0004008269bd0008408036193d340050080110b0056148066062e58004e04198c0082,
  0x8000a7482eb08048080101f004a4080743ccf08005248ea240042160d10003c0879d5f0000d880d40800821790bd0800a02aa44000c3fe16c000c08001b700cccc804e080177b01dd9080060801613025b5480060804c930146e88008095d98003a217c4400ae22126800180800083845bc8803c98ca3000200800959007d50804e0801c27001f6c803408002831f23cc800e081aa67000310805a0807f1300d10c80301ce3f4016601a8b0005415f1c800680b57d3100000880841a08100190100000b280b908020282bb004c20313e4001c080010108005290347650018053cf4003828e5cc002a0803a7900514080120c3a581000004802a0800abd0069c8800cbff0f000840ced58008208353710001bc801e3a83a8004e2ee06c00b408003fb34e2dc8008080002f0cf38c800c064a0c001208040b10042b8802808007d30aaa78801e083d5bb0001a4808a,
  0x807b35017274801406d48c009a08021e9000af88068aca79800d001b0a8013a1a220402ce0806ff1000978803808001610645988042431564007c08001250217d4805608019a312f1c0801208b08a500004480840fb314002808000592ea664800e0812e6b00087880340db240005c80fa58001007ebe8013816dd48002a01dae40008022d44003c06b9cc002804833c006c441b1c000c0800b030016bc80a408003ad0051948012080f1b700599081d4080678100b518802808001bb0ef538800e056584003a0a48c8006e0800251010514803c0975bc0034023a9c00908c2b54008c668cb400788369fc00d245d720023408031f700bb4880340800233062df08008084f223000080836c08001d3014158805e08038d7010764801e083910000c0818a7b0001c88054080199325b630802001fdb0001c0800097080015b1141390054,
  0x7d053000a0080036d00f6f081700265f0015c0801297132608803a0800e71042f24807a08001a308001bb0d77d1000a28251c002c0a721c008a08058970012b080580800fd308ef80800c0800373012558803c24cb70010204bd5c005008008f5309544801c54077402b2082a4f100063080b6667ccc0058086995f0000fc802c19deb4000a0296e800f6227514003694e630002610921c005417a6ac00106ed2dc007821bb1400026758980294080052f49a920811e0802ba50179c4807a08005110090b08064c95748006e0800b3f85bb1480160827df90000608020080016f0ef9608010080085901cd40803c7817e8006e01d3e4006c276524000c080071f0539e480700ab20401340802947001ff4808a08000717ea5208010080df87000480800608038a700cbac81260802e9303d7288158087d1ad000058807e03a474003a080169301de68802a,
  0x810111001fd4803e043d80015a01a43c003c0802d4300b16c805a0800943b360a0802a080033708005770054cd0038027194001e061660000a080157d001cec8032080684d001d7880220815cb9000bac80143a1a34000c027424000a20aed0000e065d2c00460cdff8003c08010692b0fb0808c08175800060808eb1000e448018082c6ab00010c804008000c701cf8c878c081640f00036c806c2d60fc002a5d5d78004430bcf00006080061711dfd4800454b574002608005771611b0803c54e188012a0800265080029304f2fd003801a7dc007241c0b000280678000098080013908002f9042c71001208c49400400801b6502cf94804408009550080d4803a08001f7462ed0800208016f7002a94804802398c00061a4ef0003c08026c30030c8803cb1e7a000460839c7300006c800216ffd0002208012710a6f7480240808411003e94802608019511c2a188024,
  0x80041b00beb8800c053200000a194b140002080281b000cc880464a5a9400aa0908d8000c27f910002410000d30a43f88084080021d115d60810e0803d9d0007b4800a0800683024870800c09d63800860803dc9000b3c805a662c38006a08001e700c0cc8030080931f0074ac806608004cd0388f880300836e80170080018d00921880161134fc00080800f3100dd548054048f14029e080051b007db8824011d6180288cc3d3800500800e5d001bb880360800be1018eb4806c262ab400540806bbd0002b48108c35da4001605bc20000266ba74000a032e98001e080156b00a374805c082e943000374801c0888e61000144802491b2f4000e01be78003a069564001e0801b3b0154c8801808020e700352880a41091b0005a042db400b82d4a3404c2ba06a8021e01a87c00664efc20003a080016f0634a48078,
  0x81d07b0016a080180230b0002808005db01eae0817a0801f75002904802008017330a9c4c80940805bf1001824804a080501d00f070804023c97004da08053f50142bc838c08009f516f244802803f5dc006e080079f00d8c880047515f0000608027af0010d480020800bcf11a260800c09e11d1000008801210e0dc00043ddfac007e08016a90014a0805401c758009c0267000014081b7ed0000c88022092c5dd00000c80440809c670013e4800c081012f003fc481020813ba90010d08006080a9d900b9748010080052f0f7f5c803009dcd1d00000c8012080017b0c51c08020080028710c300802e027e7c000e08018350012c88060080d5f5007da8802e0522e4002608029d7001660801644fd2400380800f4d0094fc803408023270888b480740800c2f01fa0c8046a0cc0801f40800c95182240817871e3b001aa0949bc0264080101f02af2480060805b49018798806e2b247c004c935acc000e,
  0x9a921b000018812e2edc2400e40800a7b001ffc83700807b5f00e4cc80f2080008b080013963ab21009a5838cc0050080e09f000124800c0800b6598b55c801c034c44004a08005cf009328800c025790000a1c66bc0090080013734947cc14c1cc21c00720261e00006080009502c074802206903000d20802eeb01050c801e08136490001508054080033d0800397007429005401a6a000124028c4000804e72400460382e0002468c1780038031c18000401c1a0035624316c00820800bcb00c0f083c209ab64000a08007c328c69880209a0288000a040044003008000350cd71c802a13053000481000053080007f0d7e81001a0d5d040084a1aa3c003a3bbd70002608137530001fc80820802047006480801a13dc5c00460801cc903f6c0800e0800da3001a14800a080179f01611080020805a85018a9c80a841e8dc00e808089db0003fc8026,
  0x8020c30038ac80781600ec005aabb778006277ba6c0034087cf63000144807e08014a100816080de0eaabc028205eda0001a080e61d001a548016290c40001a08001fd024ac480f006350c0016081a77100078081ce0808ce900264c80381a36cc027c23ea3c00c441ffdc0050081cc810019b48036084ea7900012880720800b6fa78094802a08000490315b0808401e308004608017cb002c048014080088319432480e208001bb550fb0802a0801877000ec480022bbde8001007fcf8001401c2b0011808090230004e0807407d9a8018c02fc60004808b8700024074b7800043b7d800008dc9510007c01c4b800180801e3d0520988050080236b000c3881080bf878004608009f50fd6a480b6080489b0045208064080e1610006a880f60851b3300012c80a208098c900040880143a4d800030037fa0003401f0f80078,
  0x836193000078820608014b119579c83600819517000494800c0e98dc000608002d7005a2880040532b0008a0801d95003114802a035178000831bc98006401a01000060a0f5c00c0080011ba93a1c80720b4300002c265bc8003408011690021c0800e06bdbc009a03a710004a08003d7cb4fd480300802ecd0510f480160c3630002034cb10000a08054190014c480ea0802ce102db58815e08006f105caf486e2080172305a708800c87c750003008003970318308068080026b0ce7a08046080384700126c806c098a840008080142116d0148048089bd3700004480240823b930000bc801809350c003427ad64001a080f82d000578801c023070003c0a0ff8003807a438000a08003c7008e1480182426f4000208007091e2da080b803051000ce080161323125c80ea02168000b4086d68011e0800ad901e99c8008080143b0014cc8010,
  0x80027708004b1005aa1008464a288010002a52801b0080085d1498f8813a08118bb0001fc801808022390713fc8034bab01c0036020100014a08026d500402c8078080071320bcd480bc3cb29c006c0800b5d01ae648012024128006a0800bf5004df4802c083b5370006748070080050b0349a480c2081047b002cc8802208052eb000b9480540a4f04700000c802a0e5428037a0805eaf0006348358080102b1913c4801e080006108001cd027c190036040ddc001a032bb8003a080028308c16c800e4986c800101273f8000c240450002a081c835001404808408197b10018e4804a08ef00003c55eb1800d8128de800d2081353100217c8078155f0c00720ab820007e026b04006405b23c001a03e5580016080a8050003e4803e0801b6b005ec0802e080006503fcb480180800bcb00171c80240c510c00781fd7cc015608003a1406170812808006a300d60080ac,
  0x476d84003808d92c006a0800a61001d1081806b33d00006087327d00003c805c08932cf00004480300394cc00a873728400340800107080010f404995017a0802263000cc0818c0800edb049d2881ac0818f9d001370804c04a778004aadaba4001c42039c000e080139d3fc6b080240812e410005788012082b37300019c80281871f4023a0800f07018960818c23dc1800a445e740002a9f0a24005a051e7800280800acf002f58800e64e974013c89b3a4013a7773a0008a6cb0e4004c0806751003984800e0b271800a0081b5150001088002081617100040c820208f1c7b0000308050598b100006948a9c003a0800577497c1080420801e6d03104480480801fa504ba14800c0807e670011f480800a7d14001c04a24400020802fcf000c08803608086a50031b4801c08760e500006c8074397abc00c001f14400520804b430012a8829c,
  0x4879400460800a67019dd0800e043fac000c2e349c001c05f10c00500800455008644800a080010d02577080120389dc00301ffcbc01588ec774004208019fd02bad880821e1ee400780fd7f4000c14fd8402120817180322080042583738480d8055614000c49ef6c00080808ebd00019c802a080455300c9b8801e08006790030ac8028080007f03a85480020ab8a8007007ca58008a02ad5c00200800265d75fcc807c0825ef100059481401b31e4016e0800071033bc08058039e100056080025101d9248006046d38001016d3e8002c244760001c11bb7801880800b2308006880f6087e01f000064800402205c00ea08003057605908006081849f0000cc8096098556100001880bcb00aa000e8080556300183080c8039740016e4eb524004e0800cc7003038806404f680005a08024df012f24803c,
  0xd49e8002006f0b800465481fc002a08005650e6358804e02fc4c028a6cd88801060803853000d8c8206080555b02b750803a08005f301487480480801cc9010dc4803cb1addc004a92eea0001c196398000208d4bb500004c801e8968880018080d1990007488064dc8210000654c624000e4eab28000a0802a8907eccc800e085f7fb0000388048080048b18eba883a601a094000e08068e10066e0805208013430ff39c802408040b700102c80a409037c01fc0802905000ef480420800bf50081f08020080eee100019080281906e00230080be09001f408214095eb1b00001880aa10c5ec001e02e6280016b98efc00062269b000300801025399c30804808000ad7df820803608002dd00b19c80800242b400d80802975004874802a080132d034df08066080309501650481a40552c400580800fa7053c6480680801ec503b744816669ce10001a,
  0x15a44c0056081489f000298802408003cb0f4c408082080928700fce4809e0806c65002f0080a610e9cc006208066f5006070800a081771100024c801e08004cf0059a0805c0800d1f101f48804e22fd1400240be46c001e080124100176880ac04ddf0007a026a4c04240394ec004e080064104dc888026c439dc002e03c570001a080279b00107c800402127c0018080efe100042c801a055f1000180819e2f0001608006080dfc300014c803c2e911400ae3cebc0004c08000830539e8808005441801480335b80216021a7401441f311c004a7d6110000c080253d0ad3a8805e6a5ec4001e1e3b40000242890c0018080146b0e05cc803a08308ad00064880b03f1c880006237b9c0042aa01b8007208076030024dc8370087eac009e0802911064b98801c97761000080802e0d01ece0802a1000025080006530f1c5003a,
  0x2718d00034080157f0015788030038cb8002408012cd07da6080200855f150000a0804008023090016e080860550cc00ae3ac2b8037c1a8440003808049ab00b9f0800a31950c001808000e901643480260425c0003408027af046308808a0800463090834809e0806ac10007a881ae08000fb096a8c808403f3240056080393d05c5d8815a7d9364017a15ed9000ce01f0dc000a0756600038069c50003c09d5f5d0000088010394f68002c41204000222a4d9400360831013000450801e08215990011048026050ca8035e02dda400c8082bec5000134801c0804ce1001554800206e68000780800de73f5270800a0800f6701a1cc82e20803f650271c8800e08a7903000034801205e6880084081b10f0014b080041f5af800566baf040024080544900f85c801e04c5b8007619fd7c001a79d70802860c222c006c,
  0x807fc900040c802e0800c891310b880440806cfd004db08012073eec0040082066300063c805a0800511175cf8806008d978012011dcd8002093bea801e4082464d0007b0823005beb0000608012232825bc80480820801000f74803a0802e7f003c008032080154301a374805e1b9de000420477fc0096080f2690000f080500800da32daff0804041b4d000180826033000060802c32a658001c09fe7000540c0c48002659ff8400b40302e4006627e5280300080013d02739880340b88c0006c0803d7301ffc880c004eeb8003c07db5000e4084968b000108800808005fb00a028800c2a250000c008000c708001f301318101fe0803daf00dc1c821c09d924007608077f30003608024047988005a0c645c00060801a6b0058f88018080fa07001968800c023eb000500800b51001810801e04ca2c001c14acb4001e080002f0e15408068,
  0x800d132e588880366e4ec400ba03a278001808009430e1228801408005577120908040b92e300048080909b003fc0803c07618800b40803c5b0014a080500c79c0003408000e90138788024033ff0000e04eb0c000a08165010002a0800208005fb351e14800a080062301552880c80d78b8000a05a00c00ae0826d8f00013881f80806e95000df880c60800af304a754804e6ab5100020056630001e0810df5002f448036080233300cae8801e6c27040040080303700116480382728540148080105100129c859c08001d3060cdc8028080c73100036c800e080005902b2b8806a0800119016f1480062eeaf80006080af5700021c808667d6b0002257ea240002080029500b7e88046216b6400140825d8100076c8004080baa1000c54801a08000e908000f11496c90030080179b0115d880600d4f9800dc08002b338bc20805408016a91bdcc8821e0809a8b009bb480a008000e3080016f0514150044,
  0x800a7f013680808408016333036d8802c0800047080017b5aef2100101029000050096e2b7000020802e62bd1c00d2036f60001408251db0000c88096213464001608212f900012080243191280086829cc4016608006a30b5a4080c84350d001de080009701ed748020093cc4002a080bfcf004160802a08057b500089c80b2aef6d80110021fc800ae0c2c0c0366535960003c0805435001718804608003d12d98f4802a,
]

theorem S0 : RSFrame.seg 52999971000000 52999971997252 0x410400000110500114000114100000414410414410114504514401115115550515555114514145515555555555555514515154554544155555555550545504555114555454555555555555555554505555555555154555155515555555555555555555555555555545555554555555515555555155555555555555555515545555555555555155515555555555515555555555555555554555554555555555515555555555555554555555555555554555555555555155555555555555555555555545555555555555555555555515555554554555555555555555155555555555555555555555555555555545555555555555554555515555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999970991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52999971000000 52999972000000 52999971997252 0x410400000110500114000114100000414410414410114504514401115115550515555114514145515555555555555514515154554544155555555550545504555114555454555555555555555554505555555555154555155515555555555555555555555555555545555554555555515555555155555555555555555515545555555555555155515555555555515555555555555555554555554555555555515555555555555554555555555555554555555555555155555555555555555555555545555555555555555555555515555554554555555555555555155555555555555555555555555555555545555555555555554555515555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999971 * 1000000 ≤ n → n < 52999972 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999971000000 52999970991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999971 <= b) (hhi : b < 52999972) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999971 52999972 RSData.cov b hb hlo hhi
