-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065388
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:28.132222+00:00
-- url     : https://prove2.me/submissions/73b1da40-93ab-4297-8dd9-fcd7a43999fd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065388. Every even n in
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
  0x27ad4006003e2ec007ac0422800240812779003470800c08003c70d7078806c08116e70000e0801008054d100d0808008080119b003b50804e02ec84004006873c00720a719000c008002bd006bd0800e08005bf00283480060801a03002698808a080045d13413480360a5ce85000008803c0a907000ac27ff4800ec081eb5f0000a0839a0c3084027208044c900405880a0cd6728003203283c001601f6f8000808074e700026880420800223080025107474d009c2b02dc004e08018ad001fd080241291a8003c08026dd016630801c08f8119000018804e0814f45002ea4802008001cd012134803408005b3003054805a01d8200030080046903a80080200269c0004c0800061249ca8802a096d95f00000c8032081212b0004d0807008003d701eed08012082171b0014c480262a9220001e774304004004a7e4008608010250089d8805409c3217000010803a080055d08b9d49622,
  0x80c9bf0001a8800408005d506c8708006029bec001a080539f03029080284e6f0000961a9754001a080052f0681a080120800b5700b45c802a357a780090080128f0012b880280800e1d3e7108804427b39000460800653064d6485d8080154301e1c481e0066f740028080005948c15c80540238a400420806193021be88068082958001c057d50004a0861609000164806008001e785d48c805e08023b103fd20802c08187ab000878800c080024b94fb108018080454100100080120801bc5177ff4804c0896d3f000024800608047e1018eb8801a081a7d30001f48018036f340006080125f2b275880ac08001d3af7f70803c106a8800305d44b8005c85a4a0001c08003fb4dc8088014080027700ed80807659f274011007162400820829363000690815c13231804e60802bcd0087cc804407432401360801a7d02929880082d9ae8001e0f736c00043cda4c000c,
  0x81ba1300012c80a4050a34007e08176a7000398807251934400e208016b5007710806c08011c31ed8488056361c3400100878fd30000b4805008014e7010b1c803aa0df580180080062f02455884fe2e020c00bc080040f0122a4809608003fb2f60f88048d7462800160800cfb5224a4805a020e3800240800511034f20805c3549b8005e084bc400c2080201103c638800c08000c72ef6308004080017b1b03a880081413c800301e0848003a14b104005008010b1001d6c80d8088da400400805df100f5c480060801ca500085880360f6bf400ce0801231003640801e080310303f64480241593d4000a088c02900007880860a27f400b4080422f0096ac85fe0808f53011478800c08014750bf5e0819209cf24004408020c5000ba480280800335032eec80680808d2900165480124b38f00028b18d600096080684500a1c480423b0670005608018f50c80bc8036,
  0x1178280078080017b00d2d8807eb97ce40186054ed001a00800ac10fd570807608002a1005a24807e02e12800140801433164140801c08010a5083088800808002cf006ab8805e080033d0144cc80c6095910001a0820a3b000274805408003a911e454802408006c501969c800a0800edb2dc6d8801a11c6440040090feb50000248098080704f00c9a480a2080115902b0f0806c08060cd000c08823e080159700140480300814137001ecc80140800443080085d0036a5002a0800ab50093a0801c030b580080080017b1aa158843c080058f1a0070817608383d100038c802a08000b301e050804808007610d34e0800a01c5cc0030247b24000e0e2c90006a4fade40020080f805002264803a08018d100ccd8804e080064d01a3048018633474001e080009d21ca80c00c080044306241880060809cbf0040ec80123c8508009808025f7035e58800c0c07f0009c083466700005880060a674400400806fe300093c8048,
  0x80005308001bb0535f900061c8dec00620491f80016080155f01e4748030098394001e17f4c0005408009fd481008802a15515400420801529031ec08020080010d07628080c0080009d08000dfc7ed01007e0802e3901921c802804b294000c020304004e080022d0800515015901004a080c70d00095c802e0801c2b0220b082ac8313480072382044001402485c00180cd1bf500000480340801aff12a074803808839dd000104801c06bc1c0002263338005e08011d10a284c82880805c0900bc0480500275a401480800071080029303a2b5026c0367cc001c080015101a58c8032a50d88000cd1bfa00012085e6f900022c8046080026b0abab0801a0d859c001e08007db24efc080422f86f4001e080002b05320080a02e98c0000e0840c37000044806001c9e400fc08003732a013c8064080b38100014480e462eecc00140807b1700107c813608004c10290b880fc080004775fff08024,
  0x2b65a0003c31dc48007609a02c0014194464008a080079f7a698080640803199000bb8800808130e10001488022369cfc0078160f74004462cb7c00220800f5b01a9888018080afa300583880b4080253d07425083745c33f802ce080684b004efc80181000ec00860b693001a40800b11017e2880f008061b5000cb88004057ae000260813dc50035fc800a01dc4000080800503abb1d0800a08009351e3864805c083464000a14cfd0000c168828007e227d6c005cc7edf4001608004bd6574c8802416aa90007a080030504b884802205104800260802f7d0086fc805a03aa680028118b780008080046901af68802a082d3dd0005748010085f01d00006c807e1a0b9800600504d80230080341300197886126b504c004c0800239b0d6b480080803b39030164800454599400600802405001344803208040610004f0804c,
  0x826ee700041c80300802c5700067c800a08000c77f834880120800e090014f4800c0804d2f0125ac80360800269080027703ed9100900801f3901e3908002080031349069c8124373bfc00b6080076115d2c880780800c2f001d788004100000d0800119651541001835fcd0003c0801c3d0b13a8830208001c900aabc83fc77c88400ca8842680038080142f08e918800ad3019400500800b8900337c807208009fd003280802e04df1c00623f03a000240806265000608807251c35c001006c38400060b0568002a02df6c0078080016f00bea480420800d8507ac40808c0e6a58005414fd80005808001cdb8b2d0805017c8700016080051111d714802408054a9004cec803620aab000060800a3d5f08bc804208122e70018c0820c0c245800a008000d3023868812207654c011e554148001204d6c40002d1a440003008b0a001d42281e80034080005308002590309910098,
  0x80d49300480881740800e3556b2d0803008001f31c88b0805202afcc00061073a00006080136d001c2c801e01ec18003005c208005a081196f0002ac805c0599b4002e080011b03f93081020801f49002b74803608000ad144000800203bfb4000a08001d3022f9880180807735003498802a080067f6c50ac804417408c00a0080188f000f0c80ba097bb310000188014c44c00003a8f0d0c00260800bb7024f40801608000f108004450514ed00480842a1f00006c80ea0db210001e0a0fc5700000c805c2e9dd4004030e8a40032080035b107be8805e0800f172e00d48048080058f028cbc801408036530249148022081012d000de081b873c8b004d88d48000134080b50f0003c8803431fef0001284a194000236fb6800106831480002080b69f00083c800c0801337001e4c808a044c480060043e2800be06990c00320a2908000c3af700002a,
  0x246ed000080801669018b00802abe2d7c001607278000c808014750267d080220550d4006e15539000460ddab4000e0800f2500eea880301b69f8018602d01400520804337008838800ca3d10000440800f17001168801e0a9634002a080048b6dd9d8805a03f254022e080c4f1000248813e0802afb020c748054088f5ff00001c83be08002a13c0318800c1f986000060811e1500012c8066b403d8000202cabc00280804b3101de148042083c70001e08018130e4a5c8066080396b02a7f8804e080010f02619c802008100a5000914800a080d21700085880120809113004344807a0420a0001008092c300bac08020080082120b70080044aee18012008002770160688042080139d000c54803e0970563000028800a0805d190016bc801408001df153164802808002090800593013bb5004a03bb58011455e79000de0821ca30001dc80060802f810088e8845634a1bc0192,
  0x827c9b0000f4804e080259f01ba5880120807aed0044cc806008002330149d480460cac6800543c5400034a08013f32e357483f40892b310000248002044c80006a08003b3042234801208003c7005fe880d4199060001202320c006a08003ad08006410049090008b9ea78001208040df004f9c805208001b70800347028c51002634916c000a080080fbc43f0800e01e16c001208003cb00a07080760800b2d14346c8032a54e200012152044000a080068301a8688048080017fdb481880ae96207c001a080029500c6988004080055d771240801233ac8c003808028f700776c801e0445d0002e2722ec000e08041f9000ba880a208007cd4070cc803434293c00f20801a2317147881180801a1101195883c00801cf90251888320b93498001208060ad01169c800608000a308002810ddcd900463bc7b4004a05f3c80028091845d00001880780801327350358800618fcb400c2076ac80064,
  0x3fd7002d00806ac100c310807e08006df00fdac84b00800425080046900e45d014a08002cf025300802a06940c006429f97c002ac890d00018206220005408033f10014e8804e08002e301593c8012080005308000ad05d49900060816769000cfc806293c5a800ba08005db4ecd94800420256c00123f3a680036100003d08000591e8f4d0006080006b080026508a931005008008cb0059b08030051650000c080069d1ae4d8806c049e20000a0568bc013a100002969092880f008174eb0019b880ca061494000e2efb980046028a4c046e0803d1b006c6081e2080b65f004b34819608015c10057308008020aa000660d5dcc003608029d5019fa8803a080094f0036cc80b40964f2f00000c805a0800053140bc8800c03edc000423ff5340002101d68000608227410000ac8040080040f25a16c8030a077240086080013d2179c08012104aac006a02b878003e01e104000c,
  0x200a0007e0800a7b1eab9c8402188a60006202035c000608049630020b080a208024a1002684806625b800003c08006f100225880a8080170f1594888004080243d00729080269c693400120833d8100064080400890400086ac557400be08000c508000e50259c9000e080909d001084801e080b3e3000fe0800a866cac00d80c6e64000e08006ad00958080060a0b1c006619a168001e10b9f40016019740003c0800dd505fb0880140807a7d0010608024054968007008014e70416b884740801ca307bed081f23d64340066cad820001408687050001b880b21c57bc001408001b1017f74802401dd7c000a01f89000440801fbb038c08800a080046300329480ba08000a72f3ac0805608efea900002c8042080055d162b50801c30f198001a2ae9a4004205eba00030080f04f005840802e21e6f40072a3c800002c080b435001438800c,
  0x4682c402c60800b2323027080240804c070003b880100800071636a38801a4b1cac002a085491f0001c0801c2976d80002080c56b00284c802a02d9d0001808003290e980080100800653202fe0809008000e9080010f035641007e210a440026047f48004c080012508001cf04fb61005c32f75800122c9c24000aa3df700054114bb800020804bdd000c3480780553c400105a0dd4000c101bec0114088e54001805b80c00a8082b2a700029480320869605000050840808000973802008138080010708001df0128b1001c02c0e8003c080283f05aba0800605b4ac000c1be0f4003008198e90001ec804a080472f0060e88118bc48e8008a03ddc40048080135d0ad064806266d69000360800f5b00339480720992e000469aab2c004208024f70106b0827621eb740014459a9400280820e1b00044480920800751161048802213b4d40012,
  0x85a0a300006c803631c3c8000c08897430000f08014080010f011ff8800a2fb674001408003f1059e34803008042190106848082133ae80060080519701699880060801aab1ff4dc802a1e343800960801ba7003924806608009ef011c70808c0927f800760d4a9c003e037b70000a08030df012edc802c081eb3900007c8024085b9130000a4801c07cbcc0020066e6c002e08001a501501881b80716d8023e080037102a57c83b4091d65b00002481c408014cb029bac8022080023b00cf48802a080008908000c52ae0f50002c86e30002408002091321d880460c6954016e0810e890002a080308c4540001a62981c00060845c1900008080040800d1f00463880360839a2d0000cc8008084798f0002e48046080056549fc50800c0800ce5001b78800808000d301f38880120942b8b00002c805402c26c00d2073658008207857c0014bd265c001c08068d701782c80f008001cf00882c85ac,
  0x801b83003600803e66cfc40046083072500007880500cd7080468080058f007f88835408168fd0013608162dbfc74001250c9d8003408000e308001672fabd100240802ee707c3f8800808004c1005858804639fdbc001808001a500e94c801e081836d0000c0800c03b5980018080160f0015d8808c0974b1d00002080700803bff0096008072080cbd5000144803208006ad0024e880042accf000840800c2f0e6208800c05bcb0007455e598006488bea003e00805dfd001d60802209cfb402a808001e701156480280538140032022f78009008006bb0959c880824e45cc013208023630df8f0802c0a2478001608002510140dc8048080038b30756c806c0803ed7002454803e08019932364b880340800e9500c1808044bdc148001208008697e4dfc802808a3d750000b4802a034290005c0810c4f00023880ae0e7c64020408001330da99c84c25ec850026a083431f0000648004,
  0x800b0301b1b080080b7ca0000c0d23f8003a08010c901935c8062080b13100241080480800059514780801808025d9012230804c64b9780032080ae8f000974805808000831f57a480064648c8001a08118fd0044fc809408a23d900002480020803c97029c488012080049d02cbcc801015086400140f333400d67faca0001e08018c113370480ae88756800302d3408001808004e10036a881dc052e40000c02aa28003a08001df00dfd480f2080c461001cd080160624840006080007108000df09f0d90018080028d0067c88180080cb8700013880ce215a9400e201dad800da38ec6402e808001c90200b480060814233000388800c254720000426e0980032064e7c001004d81400120801c270452d08054080033b004908806e5befd400161701000060080001f080078d092f410018967a70001a0923bab000014804008001a318d7f48090087f88f0000cc801e,
  0x80041b00bb80802008005c9041740800a9af62c000c0801475028374800e01e958000491e0300056081ba070015ec802a0805c4b010e508030081d2010014308082021e340002585638003a08006a14a17a4803c08053150159248002180001f0e733880124c7074002a6c4760001e08051a101363c80c0086aec10000c483a86f4184049634f3980030085548008a087cc39000054801a1519c0000402e2a8000c051360006e9a25a400120a8e60004808583e1000050801e08008231194648028268dc401ce06fdc8002a081e8a5000a44800608000fb080018d015d39002c097fde30000108006021f5c001e0962a800120816f9d00025c80540808e1f001804803a08206fb000d988090080e4470018a88056080037713e8a4802a0804c61000db880a6a6ce9c0002080b50d0079b8802808006f719d0e8800c080026928485082961c41ec05a40822c150001448036,
  0x4f0fa8003008014e7020a68800ca9de10001e1be894001c0800f4d04d1548060856e6c01820801a7d0796788042080067f0316dc80ac0992940032721f18004e080082106924480040d325401a0080013d0800329030495007008006c5011a3c81b6083dc1500052881f401dec000708101e001c4080065303e7c8806008005cf016e6880180864283000148800615640400280823af10001a480540801fe70030e48062080220f0699a08010146a00001a080026919ebe4809a08026f5007578800608285d300006c8062080089b011ba8807608000fb08002570ee7dd00bc08021850060d481d80800b510025bc80e0679b8c03520804b3b0315f0801208023ef00a3bc80140832cc90000ac802a082f023000290800a080391d009ce48026080619300c5b0802e070d7c007e083249d00004881c26656dc00da0800f7f55b6408010080003b08002ab11322100726d943400440800419004e34802a08e060019c0aee880114,
  0x4847b0000611c5cc001843bb0c00180a6274006445816c003206c7b8000c10000c1087ee08024083c4130000c88070369bb8029408004097b7a10823008008dd003550830c0e18c8004e084671b0001cc807208003770509c880121a28bc00de0800d2100be18804c08008595eae208054854dd8001404a2d00004082914d000828804808023b100070880321232fc0016219f18001a08010f11136bc804203b95000188ed2400046080483d00054c800605dee8001e63417c001e0819de1001a708180080018d0244b080f008003c702ed70807e0891f8b000054801e08030fd00dff8827608004691b4e84825817e88403b41b7b6c0008252164000c0806b7500b0e4801e08009e31958f0800c076ce8001e8845fc001808040db0169b4803412b574006c21f72c0018080102b006e1c805c416ad4001808006a301c67c8006,
  0x84eb1700014487400801525053c9c8006089c52f0000b0806a221d0c00180802f6f000f24800601e96000120801541236d548024080030101db7480260608c8003c188f50003008411b5000410802208666790000248014080da150004cc807e0801c270018388022080040700960c8042080007f08004a30203a1003008005173fef4080200a8e80003ca7a9b80016080031300d104808c0630bc0006050ee80004081e31d000ab080780803d7b03a2c0802617681c004803a9c40024080013d0119bc80220800c11011cb8801e047814002a0802849002ce88044179cc003ae082e11500076484ba029610001e080062f23d2c4801228c83000565985c4000c04a4ac000a08003b900ef888012080c39500854480b0080011b0f02cc80f42d6ef400b40800dc902dccc800c0800c6d032f64801e71a930000c080020b00703880124a16cc0032080d62d007b70800c10b6680024,
  0x8cac1c000a0233e80054b586c0002462ae580030081ffab001698805c072920009a080c1ff006954805408042b500063c800c08009ef0c0bac8036551e8000080a5b16100001080100898bc9000030809808001cd00d16080280881d0028438c46801c2080f0710032848094a37de4004e168780009608e56c00b605eb98003c0819d050000d080460a96ec005a9ec9d0003c080404501a0288024175cb0001e08010af00c4d4802408001e7016cd48008b6429c000c0804ed100c2fc809c03839c000c0800b5d119cb4801008001150befd4803e1140b800ca9cf0e4008a080009db748f0803239f10c002a0805c0b00dcd880100807fed00dc38800c080025701af40804e10d52c001e0804735001ed8802c080c4b70001f080341074d8001210d334003c71cf94003cab6ce400d803f54c000e0349480226,
  0x80f257001f94803c080021d0246c4803c29fa4c0018061ed4016e0804a5d00a5e08186081267f002084800c0e18d40012088940500008880220817f5f0000cc80060800c77262d2880183e5a8800305ad728004e08000710da9ac800e030e00008a4450fc00165e0d4000440800fd3001b0881c006883802e80830af3000318833c301bf00084080015b080025701f2d9001eab021c001208254d7000ca8800c06f4b0001208dbd5b00003c802041344c00060811c5d001a80802a0801de10ee0848096432b0000480801ec7000a10801208082490004c480400742a4015c0805705001ca480380800355004d2c80060838f8900015880100e66b8002c29a1a0003c0811ff90007b8807804a848006a0818c170007bc801e0804ab10016f880c07a5c980050136ec804b010000593a6e6881c81f3a98016808096d10018f8800634e2b4004c08008bf01a16c8014,
  0x800bcf0565a880e8089a47700007880688b52a8003c0a178bf00001080b202181c0206080058f01f7c080526851ac01ac052bd4007811e7d4007204b7100064ca8f180008c1a84800100800593012588800c41b4a0003c080f8d7005f2880120823d0d000084807e090eb800d262c7fc02ac1bf1ec00de08007c93d8c908014080096b007eb88070080850900bb988032080175d073ffc807e2184e8011401a2000058080004f080011b06429102e4253af80076527d6c00a80800259019be4803208002659fb7288010060c18002c48dab000160800851005e7480028b85c0001061866000200804b49000e60800c277528006408002e307dd00802628c864024408000fb03de3c82f001dc6c0016040620005608002e30aede4802a1f142001660d61dc00180c5fdc005405d024000e080277f02dc208042,
  0x8bff400ac08cc51100003c802003658c01420800c8337c83080e00801e3d00097083cc04e09800be08004550d9a9481b042b6c4006008004c7003144800c08000530c4914806e145e38000408006f1131e20806e22b07c00720800e6b0067a080640803dbb017fb8801401a8700072535a24003a080074f3e7c1881700a2f121000008800c08004cf010ea0803a08003b3040fbc803e08001b708004270084d1001c080451303b748803c7f5fc00048080023930f5708054080af5d0077b8801a08001750565f481fc08017630067a48386080153d0252b0801e08017e900481c8016d3603800380875209000068802e292be400f00800b47038544801a047ba8001809c2911000008802808039910009488042066a4400d4048c5c0052080033d8a4c0880141405d0004e0800de5013304801c0aaba4004a08000fb08004930159b901720800095080016708685d00240801ca502cb8c805cd8d4bc00121dc360006c,
  0x1902f400b80278f404ac0801f9d0027d4801608004c7011a30807a080eee10023d4801c0800371289344800804a74c00060800dc700a498818008000951009d8801e11df3401c2080aef50062088006080151f0034dc80282d0aec0008029a4c003acfebf800121797b400b6144e48005eae7fbc005415fc3c00ae09e4fed0000188002080370305c35c8028080085918abe4801a308d1000640838887000168812e080031301f4a483d0144dec0216ce8800001e08139b5002c1c80140aefbc003a080094300b4788026080d957002054806608008bf07c8d0800a0d32840062080c99d000958800a01be34004208002f90053a0800e080476f00bd04800a7540b00002092cd4001808012314825dc801e080137b003400802e0800827ad262c8026c9f09800720801dc5009ba4816e082d1fd00005880723d79cc000a0364e00012080138b03663c8008,
  0x797d001709378d001ba0801ead00d4ac82120a2d9710000088042320e3c0004753cfc00060800db70cde00801e080011b080028d0156cd00320b72e0002e0800577027594800e0ae928000408016af0bbce080247de27800143622d0008208006410065c4802c08032f300140c8046080025100adb88006af66d401440808bfd00d314810423bc3c018608003a903272080babbaa64000c08020ef0a50dc800a082e92b0003c0802a08116fb000b6480380c462b5000004846e08021850aa42081d4080082902d3e8808a0a258c0004605934006e080127d003a00800c0800ddb4ad2688010089e029000078800e0ba3cf900000480280c909c0012080132d05adf8800c080353b017a60804208000830aad0c803c0827e8d000294808a2eb630002c0800cf70063288034089791b000030802408003a1c8584880e00800de70043e88046187ddc003008001c903cffc816a1bd9e8000a08057d30028ec8068,
  0x420f28000c0301a0004608052bb0002ac807e08098dd0077888018081c06d000768800603c4ec00c2080094f12c3c88078106088001e0815fd900136480820821e75000948801e080265900240c805464104c009c08001c900caec829c0801079003c94803a0d25a0006ecaf0e400180801127088cc4803abfdc6000025169ac001208089b300159883d008a336f00001881f408015d713d11080540e64b8001c08000c12e7430805c080686300036880520803901000dec801a08002dd01edc0800a080099b008bec8030047eec000208053db0002f880160a0c2c00b6b8c6f000b4084c421000088802808011d74792688042080c065002db4802a08211b1000720804e0ac29c009e027dd800369dd6ec006c366a6401a20802c930009c080a4080010101f9588046082085100009c811004795c00a802a7e400160c8a900054080003512b958808408043b50058208048,
  0x23848002a432df4004c08002ddc9f6cc801808001850104f480124a3b9800260800b1b00154c806608000a308002b30467810144080013908001af10337903b20708b4021c05319c00261a1f50000a508a1c0006160b90004268f13c004426921c00540807a9b00d684802408010510215cc80ae7b8458001c0807d3b0001e0800e0800509004e6480120804c0d022d20801c622c0800505d441800de0806283001abc80fc0800d1300211c8058082a7c000c08002770148a4803c0804f91026b14801e080ae8b00220880a45cd9d0002808008155e9c808054030e2800323afb140070864a2c020c2b095403e208013ff001c0880da0713a4014a0801a171216f0800a087133f00003c800801c6340006723ec000d618ce34002a0800071080024b108241001e080128f001b6c803c0801bef000a148014080229f00e7a4808408634a900007480b208006f1bac9a88020,
  0x80283d000f6c801208000ef038b8080aa023924009401cdac019a080223101d2f081c60800067080030517c935007408000e5018bd4802a4d1ae80004080044502130080087aec9000c6080013308069c800a1dc8b00002192b14001613ff20001808006072ab490807a080013905b9b4816c0800b7b0ab4748132310ec002d8a31e900022080058f046f44804408009ef2793f4800c0800ddb00b5dc800601fb20004608178a3000a5c806e0806c050209988090027c28006c0803071011bc0803403f7f800240b1ab0003c065e68002c85684000100814a350002a08126080133709272480140800bfb0a88e482ce080220f0951f080a8080112d00a4408002080759d003aac801e080003b080017b28ac8100520826fdb00050480f617ee3000c2240f3400c608005810f33e0822008000c7076320802c080d483001ee88054080682d014b6080160c408c006008021850597cc804e08003fb0111188020,
  0xc55b2400de080009508002b3057289006e8688140016081450000c25be2801dc08089d10006e0846808fee6f00001081c2084247b0000c4806008030fb0454548072080017f01a908802e0800371006f84805a3d5dc8003008b7ca3000018801e08016e502c814804208000f107b2b8805a0805ad300450c801a1c6810004c088e763000078802c056ba000226e421c001a08032a7004b6880640801b050025208006080055100b16c80a472b7ac000602cb0001360800029080006506dd1d001808001a500e37c800e01a55800460800c4130bea481dc080227504b314814a0814b5b000830800a08002a500660c80120c42a8002693119c007008001af54f32480660800b9b01b0c080267f3cdc002a53f4a0007636ce7c000c9fd614009666f45000bc08001a3020d0880fc083247f00010083a03bc4c00002125774007c031e24000e080009d08001391c0b09000a080111512a4c48078,
  0x9adc68000603094c00a608007cd4ec0f0800e08007370050a4801008001bb023ba48002080496d001ff0803a3180e400020817275000958800c247a800040080195b061b00802c088e88000608000b50304c4820e080150500378080060801f970042cc8050037bf4006601f1180010080037708a1c88018282318004408000f12b507080de080035500e8fc802e0879703000048811c08180490003a0806601a074001001d9ac001e08000bf02bae880960801d410c5544803c18108c000e54e6c80060127708001c454e0004f802e3b000500347b000766ab7a4012608022870e36b88002080eb6f00032c803a08113590015c0808a08008c305bc5c802c0800241009d0c801e0800f5b004fe8808a102e0c00a608018fd004248801a0897f93000044803022af8c000608086f5012038805a08c972b00002c801878ffac00f608000df0316188004080017b0242408006,
  0x44bcc0480080064705945c8112080009502d9c08044080020b1afaf8801c080029333a6808066060bf4000208789d90000b081bc08003df01ebf8803608008150027a4801c0800de50029f4803c155694000e2bc600003a0a7ab400140800265204344803403c714001208001c1009168802a10b1a40102083286700018080027a881c01120457c800aa062fa402d4080074b002244803e04d920001038ff40008608001610132d483120800209080028100cfd102160800bcf00f2cc8040a01c04005a08000ad08e95080900378f0002087afd0003a0bca24001a0a6d2cb000008806a01efe4007e080011b028c08800c6b6c400012080033b00b874808601dff000280800ae594a1c080060d3194000e0ffa48007e080cd6700049c804808001df08003050128d500ee819930014001b67000340853c890001f881c208093a70097bc845608315d90005888038,
  0x10000251eaaa080020800c7300128c808e37d4c002de22e5540252080122300eaa0801c6d0b7800fc293a30027c08456b5000198812c04a760002007e220001208000c14b1e2c800608238c10000b0801c02809800420199bc005c414c2c000a081584100070880180800617006a388056034abc000a0819c810006188026082585900022c8006021ee0003c20777800120800c2504ced48052081afed00012080a41eee1800ac8f46c0037211016c00a2296e08012008009ad23e908801a0800ef904e71c807209e9c0001c080031d0052f8800e0848a25000034804e3468d00012038b1c005e83b770000e25a3d4000602f8d8001802cea800520801bc507cca4800e3ffe68007681a92c001208014591c171880960800065037f14811c07b85c011e0801b410008e8800c0801c810d6ad0800208168530004e48054,
  0x802b3d007f7080040ec9e80014030aa000de40e6ac00100800bb90db72c83860333e800be0802905024f0c83f80802ba501a80c803422752c00961611d8004e08012cd0d412480184620cc007a0876c8003c031280001008398990001e0804808014b1000e70801a08132e9002164802801e42c0032080089b0037b8801e01d8ac0052080f8ff000168807a01984c0084085c47d0000d480064c8100003c135128002a08205ed000074802e1450380032a5d16c0006080050b007f2880b4640c00025604aa0c00480801dc5041ae48222080550d008e80804e0808d0100e4248284031c84007e08041ef0016a080462a0f0c000208005c9074810803608020c51410ec805a1fdf5000b846b6c000e0919300000a08000fb06fd44801a03f9e8001e1482c4002208000f1066df8804e03c99c000208b0f2d000058801c,
  0x8286d50004c88042080156b29b6d4805005b1e40004022adc007e592ef00126080224b001944804401b0c4012c01a79400b208040df042720809e0804a87004d84819c0800b1b1092e48078020724003e3b38c000e280790c003608000e3063b108042080004f06dcd480c86a55840112080004f071568800208047fb007244802e0807879000ca881c2080201d06cda4804a08ff3650000208054024f08000404cbf00020080061f012a10803c084e78001e6e306c04c2080074b0027e8804e0b999c00042c8df4001808001910800529009505008601be3800100800685009ac88018080a8fd000d3881ac086b65f00005080a218463c000c1fc3c4009a08001c1015060806008009774711e080c20800d01008f448022080108705e2a880081b50f8001c378ff0005c204b080028031c6800309d8e58002a02b23c004a080008904de008018,
  0x4fd08000458a970008a01c914001e08011a705478080420c0a5c006608001991c75508080080091d027cd0800a080538300059480140275d40016080013d0f71e8803c08005516b0490806c38512800f008012af171648800c080001f11d780803c0802fed0089588014c171e0001ccfe4a8003e080089b6da984803a0811c230009a8805a02def400420859929000180803208003a1015d3c804208611bf0000288004075630007eaf701c006621682800060801505005a6c80020802bfd0013d8808208055e7025cec804e0256f8054208000590718e4801c089746500002480020d54b800120801ba70feef4809608002770062a8800a1a702400080943ce300001480540800971044404801008000259463bc803216a828001e05fc44000a0800115099e588104080047f006860827008001853efc808022035f04003e08006df0044c080760807a5900057c803608038a70013688048,
  0x28671c001a080002f17d2c0801c8ce578001e02906400367994a00014067bb8006c7e7ca00004054018001a08015832fffe4800c08002e3080037300d72d00420803661000838810008006cd0035b8809008004bd080cb88548080a057004da8801822bba8001008014990046c8801e18522c00800d597c009008002e77b3fec802a08085a30121b8804226ca6400b4155e640022a18a280210080110b000d68806c0819e31000ff0808608ca78700002c800a080bd8b007410800e0234dc00184ccef400a03733ec00843ebe24019a0801f9902835880066beb440018c69e1400100443f40032024ba8000c0800d85004db081fe08047870280ac8012080006d080010f02c0b10040037b300006081a16b0022ec808408002930364ec817c03cb2401020800c73007940806c083f2890000e881f8080321d02e418815021d76800662960e4005a,
  0x8c5df7000044800c08001610c58f480ee0802f81001038801e08001c15892cc808a081f267000078802604b50c002e080136700ca5080080803bad054340801e08034e101127c804808017d504e35c800a08004491498e083e408000891b5508831e11fa0c002c080052f0ab934802e08026c90040c8800e08002091accbc801e0800cb9014c90804e08020fb007d3c80dc099354004a08b078008208b1f3b0000248114084fe4002008072a300140c800a08029a105eb4880440841fe30000a0808408011d702c758800621f544008407448c00162953980008091348005408000bf039b6080460800abd0222b4801808008298e9f7480fe0813f0300068880100afe78000203fdf400660bd058001c0800065649b0081a408018670a1b088482041084022e083315100042881ae05376c0038950a1c000403ed0c00020800b5700aa808004080900d002bc8800c08001b700fd208032080004730ed648004,
  0x81672f000da080040db078009640ece40006059220000c0803ca70128b8801e7aebe4008008b41400042a779400087b12f4003a08000df2e68c08018080021d008d30810a1f2f14001808015650e95b4840832a7cc01cc080002f080039707c7650044080249b011b6c80fa08046270012a88084b05020000e08010bb09548c80600800ce32638cc80ee080071f01d3e8808408003df0b8320807408000ef205fa88012080013901b91c80640804cfd00e58c80207245340004042c24009e0800c892b9ef8800a0b45c40030080008301b15c802008073850006dc801c08005cb3f79ec857c0803f37005afc8014080a075002414813e1f6a000012080042713d7c4801c115434001875a86c00140802ccb00137c8024080107352fba4801e023888009c021530006408034130160c880ec080319f012f70803608547bb0000c48004082de4500006c805c09edc15000014805808087cb0001d4802c,
  0x8006c500c06c80781582a400860800515026aa080ba08005c907619c829e0800043080010720cd3100260802b8d0037fc80160800449008a4880120812337002c7c80ae080534b00277881a0080034708003cb00fb49001e0da554002e086a35d000060801a088263d00015480047c3434004208001df2c6820801808008515c9b5080aa07040c000608004c7004d30805208001b70081fc811408034a50006e482ae0800c310b30f880e40800859477fe0803403a9c80006080006ba6a07c8026080918500026080b80805f270021908060086376900003080de0800d876b60ac802008004cd403f4c801e021308002a08022db001e04800408005ad0077f4813808074a700120c8014080485500053c82522a9260003608181ab00172c805e0a99f800bc08003010616c085f408024790008a8800a0802405000864801201c6e0001408014d51235d8801c30bc4000440805ced0092c880841c5f70000a08086b3000744804816bc24000608001850129008050,
  0x8027b3001c2c803c0a566c000e080007f02d8f0802a08052c300044c806c08002e31d3efc805208002f90099c080d208011c3377544801802f87400380806ccb00f49c800a0800acf4e964880080801aab055a4880188fdbd800a0320b3800300261d8003e26b30c014a082dd150004788016080232700183c80620292b80010136338007e08039cd05e8fc8080089c84002a0801039002bb880240810993000410809a0801073000e7c819a08003f100734883060800dd300971c822c08000f108007c30171cd00e40801ec10aabbc800208186830000b8802e02b764002a12cb280008601148000a0328d400261ba5c8001808006790cddd88006ccfa7c005a0380c800ca080f0e9000294802a08006470132c0802008000c19c7d00801008331330001e0804a0297140022080155f20a85880c2026a8c036661c5f800060bc0b4000a0791e8002a3add2400b4,
  0x800cb3002078800652ef0400fa0800f250244c8800c08000250e64c0801a0803983010db4805424b99c0102080e76b0006e0808a200fd401063dfa400018088a91100003080360801e13002c348042081610b0002a080ae16367400b608024df0acdc8823e2e6ca40014100061f008c4480220f7bf0007a080065500724c800a08000ad08000b5054679002a08007bb03b8ec8020080038f0056bc802209837002e4080112d005d28828208bf7b50000148052083955f0002a0807467d8a80010034938004e464a0c000c0af164000e750bf8005208001850800251063ead004a036fd0002e0806553002f1c803e928dd800ac080ef930017a0800ea6dd64005e080112700e9b880500800a610033e880781ea50800a60804bf7004cd4803608410810000c080840800d2b0087a8804212c12c01ec15af8c056014b90c002a0390f8005a025ea40066080060700be188052,
  0x3946ec0014080085d0055c48006082becd000218800c0800281101a808046022a4c00261e72c8000408023dd01d520805c080006b1f3688807c0684f003c202678c000c087f96900002c819208073e50002b0804c543eb8005c15c460000c0c1f7800100802c7700304880360811ccf00017480cc0804603001cec801a0582b000120825d1100036481de164e50008c127f2800040801093376350800e1a38cc0060830d8c00101616c4006808059e30022fc80be0803be3002298804a02a794006a1ad54000360800eef002b2c80960800a3d0136f8804874998804b808018490cd35880180800a8b0347c88088277de800960830b4b00008480180801813013dac8008901f3c00124d8d18005a0821e45000454840c031f2c009207c948003c1d0e7000340802b970bb4e8802408002ab080c40803205e624003408000610793ec800e,
  0x8003ad008f28802408000c101c20080622ffa4c00220aa26800080828c13000668800a5fce2c005c6dc7e4001c0b967c001402b0340028080b2fd0015548012599aa800023000005326aa48016083917b0000a880120254040014080013d062a5c8004080201b153cb4806204fa0001de28fb5401e8080008301c98480ac080090587461481260814e7500171081ca08005fb475ccc812ac057d8015e0498f4004008000df01497c8008049d3c000612311000640b0a78005a080e7550025ec800e0822b890000e880de01aac4005e0800089069a80801a10e6ac0004080277f00557480601edcec00140ce72c0262044f28010e0806c5b0002348036080c019000c90801e08001cd08001d30176f50002080349704f3d0801808008a50066a08012b37154002408035e7005224802a080152b0d1ba080520676a4007e123e4000cc01a7d802ee,
  0x80055d21259480c4080012594382482a6081fb0b000390804a0806e150009bc8028a9acac00080800151080015b040b8d003c080566b00616c80164e70f8000c643bc0001e0813427001c74800602c5380008080531d000d88800c1cb470001c01a0e8003803c358004201afa400229233a001a003296001561cfe340378022dbc00b8b6f43c002c231ac4003466ec34002a2392800048136fb0004204266c003c08045f7009bdc80fe0a6f58005e083784700009c80200220c4005808001c1080020b021ccd00140820e1500025480221b7e60006c08001a504657880440801ddb00178080640294d800ba06eff4000e080008308003a9023789005a02012c002e0800301b19d98806801b568002e080002508005cf0c983501525c31e804bc08071fb001b108088b53740003c0800503003b88805420a66000147e19580118,
  0x800853024490802a08009f700166c804608000618ef7108068112040003608127d3000f5c802403554c0028080016701b144801e08000b51e6c00806e6a2f9400060f43a8009420025005d20273d4002a1b32080004629070008a0800de70032ac8014055d7400160800ab50965e8800e082dcf500007c8016081a8e10003c0800c0805cbf0182e8805a023544008caef13400120802c0900516882820818ffd00050c804c68ec5c000e29f780006c5d8e7800ac080044311feb080300800cb9003570808001e49000cc0c1ee8001c904b600048080406101d490801a0801bf7000fd4807c2f6f4c00505ccf0c001c0800737002184801208217df0004f880180e4fa80008080092503a4f880462f50bc023c080afb700712c8084080793f003e9c804e0800c3129038080240803e570094b88052654a8c011a2de3a00182080214904c13c818c,
  0x800115cab638802a0850b400d008008e10095c48008ba8e3c001e2e78a800240801fe10065f080ba182cd401600417cc04ca080004308001eb08cf1900060802353003d0c802e08000f1268fe080020259840024ad9b9c01240862ddf00003c801e19e5100020080df99003970801008061cd0086d080c2081dc6b000d1c80b208077f900061880260802501001f4c80160800a8100825080ae08a75b500009c808a080e6e90007e0802608df49f00001480840802a73002854800c08080950001dc8028080572300108c80360805afb010f988054a48650001e3656f400021d825000b40cb1080166022044007a027a58069a36d494002c080035b08004cd01031d0034892f74000864dfb40046255b58001408150c100011080180800089047380805a0516f4003c25cf7c003a0a5960000ea887c4002808052ab0003cc804e0802ac502f65880320601fc0042,
  0x2b4e801140ec6d001f201a3dc02963ffca001c00c85e0005a0805abb0089dc816e080006d08001a31dea1100420800d85143b74802608007cda1c00080720800e870078ec805a930b0800240801591026ae0801e080675b0063dc80060c7258004201afcc0070080044500ba6c80200482cc012a117ea000124531d4000e082c4950000e08028035310000e72e24c009c0d6a44002809074400ba0801bf70028c880fc081624f00024080f008004cf01f3208204080083f076758815e08005d1224294803608ae25d00007080960846caf000164802408b294011808002831ac10c823008032b70004cc80e208008330b99288090080030127358880544372200002080cf9d0083e480400861b4f00015c80860802bbd0120508028080006702cdc0800203b65c006c08002dd007da4802a08002c501a2908010288b10001e0801f7b010eb48062029a500006020af40006,
  0xf4ddc003c080019113d7fc807804f97400022cf83000280809af7006900812c25e1f800542a660000b018e66000645be078000808002cf0331b8802408008ad017f80803a088f94100006c8014021c1c005a250970000c0b220800240800d137462108018097f6000760808d9100075c803e0bf36800c630359c00d2069878003c0627b0019c080009d147018815265dfd404da0801a870ef500801e14b22c0004104124007a080391d0003e88058131538001874e638003c09333000600805e570079b08014080dfa30027e880341e546000440800257006328808e080f3fb0003848020334204006a0800469004008800e1f984c000608000e308001511edcc1008e08018710024548080080077902dd9480b8080065b1d0dcc8032022cd0001008421f90002708006080055701b3cc804208052730041a0807a0802065017e3c80ca,
  0x25c18020a773edc03960800755075dd880b4080011b13013081fc080121f1154b88018080421900c9488006080006d09702c808c09c9b23000014803403ec64003e0803d3700322080040802a73000798801e149ff400240253a400300808ce9000c9c806008025ab09c4448162080015d02871080448d9f28008e14d45c010a08000fb018de8800a0bfebc00380802221003c2c80224da4b0002a0806c9b0024cc80a40800623002df48046080013d027708800808001b10800313047cd90070517128011c08000e900fca081060821d5b00030c81620800eb7024c3080cc89cd48002409b07000140800dab0102288054080aeb900b92080480808a0b00ff50803008000c1017650809a082b7e70002c4809e0800b6500190080540b11fbd00000880be0803571045bc4818c9826140014081638b000104803603319000540321580060074848005e107c940092080035907752883100800af30501d88186,
  0xc43498000408002a5024ab0803601bad4000c19b93c00480ab084003208000436e7cf880a6080032900bd8480380241fc004603681000723a089c00660849c2b0001e08068081417d000c10801c0802c9f001b488042407814000c08e47c001e08031db000b4080020808189006c64800c67798c009a24bf10002410ba38009e42707c02462628a0061c03e0e8000608011c501367480420801f0d067bd8802c1ffe400022086dde30000e480380271e4000a020988001208575a100008480b008dadc004608000ef08002a1010ed9002a0dd0f4001e23aac800140802a25000910801c1add980072d16034005a08000530370e080066b5f140020033f2c001227d39000280800e750016e0800e08007d39fa48c804e0800107596a28802a4381b400580800049080006b098275000c080020943d0c4806e075a10003c,
  0x8047a50024bc801e0801a2d21de688006305d1400780801f7b08932480220800257007f688014025420000664e83c001e08390f1000328800403dbf001880803be300b5408462080077900e95480ee08001af765660805008000ad164900808e01a37c000208fe07700002080b40a2718007c0cac800036080027700906c8024082153500006c803208001a500f30881a809d66800500800a3100cba8801c032dc0002a631cec0012177d980030080955f00c678803c0a5f300014033f98005e080023300869481a4a910f4007a08052970026b0802e081052f0029f480260801ea103b098800c68bff00004080038f26f8f8809e0823dcb0005ec801008023950423b4802419ea5c000608004a9085bd8800e028db4053a080c68012c050dd0001c08003df0047b8828a080073700355c80ac0d5594002602a580001eda906c002808028c006e,
  0x2b55c000436f65400b409ac1400060802f6f0075a880365f4a8c003c50111400329053c000102d50a000120834d0900009c8014042fbc0052019f50004802a720037808036ad0033908638080a7b90001c0801e045cbc003a0be0500008041180003608002a10099dc80243146840016081684d002ee080129de624007e0821107000180808a0800ce300b4cc80200850abb00019c80180d21340006524b900028080013d012c6080385d9490008a0b6f54006a02fbc8003c08021af02f0108038080025f080045501f721003c0876f91000028805408001610800281045d4100d00801d3503042080200800b11006e20804e361ea400522ab2e0018e0800a7f01395481180800c6111e3bc83fc080073707d31c804e080008303a5c0803e080022d0b0bf4805208006f701722080f008009e30f0fc0803208004d500d4fc802235e038003c080325904a3a0806e,
  0x78224000064081dc009c080004308ca04801c02efd4003035099400120324c0000c2000003b4ed08c066155364001e0800449004860808a08005950519b4802a5d9b28003e49462c007664197001a0080089b030cd080a0494730000c08009a900697880360dbd2c003c08000e526c00480260867f6d0000388030080122b010a688012080911300718c802a08013c3154c30808e0b1b1c0014081861300010c80281912ec008a08003370137b880360800a390020ac803008062fb0003cc80303926dc000e08000590aad408012080112d00744481ae0800481078240802486f4d800ec08a1c17000020802e22ead400f20801ab1005ce082dc08017bf0091e8825604cbfc026c080033d01d89c801208007e142a40080a008002c5078b40803008008830091e0800e0855aab00023c8012080008908002b316e5e10012080022d009f7c802208027c100e418802610000c10128cc8048080026b05615c806c,
  0x88b40b000108800208023c9005a7480100d302c000e227788005808114b9000228801a080546d00faac800a080080f004d70800e1a64dc00b2080a8e5000870800eb50ea40004080d459002e448002080026b1b8ac88018080089fb784988028484878015208059e90012bc842a0a0dd0002a080d1690004ec802008088eb0018dc806c08051470002bc803407674c004e0801efd005a00800208242bd00025480ba080489b000a58802a07c6dc0022b6bef0002c0c2c48001e057aac0016080009708002ef0289b1006e202484000408038dd003fe4807808060e900033c80420308b80020649bf800c008005651b998880c405ca30001808003f50069608090078e400074080227f00b21880123c9464003008000e308004d5025bd50052097470024e0800a6f01141c806c0819c3d00017c853a078968003425a3a0004e080ba7f00024c8050080199701001c802a0800647d450308048,
  0x151ed00030080037708ebb0830a084ec0b0000b481f20801499001788801408002dd0242508054c8c528001c08005033a8090801203b28c001e4fe3300050036c5000a608310e1000234850008005d17c187c801e15af28000608023350071d48046156030000202d88c003008012410018c480040814a13000174800602abe8003c6059a0002a08018070541448024025e0c000e08030d1000a4880700af2d8010ac5d6a4000c0805bf10023ec80ba0803b0300461880480800cb9019208804608053fb03618c801e261330001808000495adda0804204df1c005408024f703327c80300b288400aa08003df012b008012451fb400780808d010001cc81d808013c30019ec80ba01fff8035608018df00fe3c80b40815e2100106c830408006df05a53480ce080143b053890803c08204a10000c880280807d750025f8804a10d73400240815ec004602ec20000c,
  0x80014b073e888078174b480004082e1ab0009f080120880825000054805602abe000287f14f0000c03f138004e0803bff043c8c809825a29c02160800397005680819e086da4007e0802239044ba880120806317000574803008063b3000e9c801e0a7ff8003a08001bb00b0dc80c0087b8f50000b4801e0814ef7001428802a08028db00141c8092036fa00078081d7f7000fb0805402d2780094db0420039c080202909cac88018069d08001e08005110063fc802a72b4d8000208041590004dc800c01a2540028083eba30001748072080e2af002ce881920800c1100227480fc04595402d8165b0c003408002410149ac800608005ab1f552880860886c1700010c807e08002590a8dd0801e16a074006008096d100027480062bf2c80036647f840082080138b01f398800eca57b400220282d8007408000950574f0801e08009359740248034080107301ad24800e,
  0x801b31002f18807c0800647275d908066088eb4000c08014b1007e6c8024080008920d624801e750138009c08020b101a5b0801808284b900042080021fda7400460582f0000e08033d3006094805808048e5000cfc802a0800e277380908044021b680064083b3770001208132c6f63c04341879540096060db800b80ca398005c3c5b40003408008e904906880600800b8d00b088800e080325d011854807e08000472219008070080003d080035f0d4761000c7e415800d208178d5000534804e28a118009608fdd2900003c800208016550049888048082d30100008880060d6de4001c080258d0046ec8002080594b0008c0800c0802f41046e68801c0802cff04083080aa080103d002d64829e0802eb702f3a081b2080316700da74803a080201d01ea38828204265401620800053058a4080380800509007e508012030d9c002a0804a2300230880040827f3500009080140a83eb5000008800c681eb000b4,
  0x801dc5001be0801c08018a7024798801e08001b700a4c4806808001e7406b5c80780800bcf0721e480600803db5054a4c8022080094300f288801808013870eae88801808018f5011358807408008e9dafba0801608000f11442048090083c0590000e48006034ff80050032258024c081c17100047082140860d9f000078846e08015430061d4809006a41c00320801d870451d88018084cf79000038804808017b9000cc8805e1ee1cc000c080012508003b9022ca50026084511b000098803408011473788408002081224d0006dc80a801c4e40028299d840020027a540034047a840026080e6d50013b8804c080017501a190802408008291f08a8801e043bcc00960802b990016e0801208000a3018ffc807a623638017a0417340366080107b00eaf8800608000c702c8c4817408493f70001cc8064080803f0004ec81ca0687580066083276b0003d4810e2a87d000160670a40012019c80000e58ffb4001e,
  0x810631000a88807e0806b5700b174802e080031d2304f0805409bffd9000018800209b003b000014805205b32000145a5d3800ac080098504ad6080300803929000600812008e4400140088414f000140814e03084c03063de1c8006e2c3f8c00280817275000bac800e01c45000100800713015c90802c088860700005880122f806400701babcc0020139a740258080094f0a7be4802203e6a00042080074f0043ec800e08003d703b800802e041e5c00b4080040f01adb48018083606100009c802c080021d006e2480c0073b74001c03ba3c00624b5708001e8a93dc007008017cb000c0c803008011390010a48026166d50028e1eb224003008013df00d2648610080364d01062c8026236108002234f9d400380809535008e6c804608002bd73a988801208003cb183324803c0808bf700141c801e23d8d0000c081ffff00007880140802afb063b508048,
  0x95e70004608159ad0007bc800e0800eb70961888054b7af000064080070900283880240801de10479d0809c02a288000e03e3bc00247bb164004608008c3a781b88012080545300039c809c080205100096c8032149ba800ee08c11db00002480c80549bc01c0080038b64eaec816a080009508000b5205179000660859400420800b5100176880b80801b7f016a28801a080092f016cfc8010a303a4000e0ab553f00000880540800f7f002a10800408002d7068478803c080bc7700021080500802ae300481081a20800cbb014e748102080089b01c6f88068029db800120808b5700418c80360803b5900fe7880224e687c0038020d5c00760809f9500028882d2080150b0112cc827a08067df01a7f0801a3acccc001c0801f9716ffa480aa29f5100034081d023000108801e08001c908003b900d65d0054c1de5c00143c6c4c00c00819c87001cfc80ea0800137080030501037900be08002dd215fc480c60b87a0008c,
  0x623c800120800b2904ad1c804808001af02a20c802808019b50f501c80600df4dc000c1ce4a4013801a064001208000d3080032b01df89003286ad94005821cd440140a153e4007208013870039108256080024b02484c814408003a91773b481ca08003590254d88228084883b00012880fa0b120400180800223027cfc80720803ebd0089108006080972b004aac80240810159003114800e0fb32000040800a1f0b4b8880440800e8f001c70800408d4f8001aa967e40096080277700ae8880f009c56800d0c4708800e008002230ca1a8801cc2a150000e02573c002e11d3480036080279b007524804a0840ded000448802208031f700687c83200a92d401f070cd34002c7a7214000a080017b0d5e88805618c47c006408007e10b451c80860393e80034348e40000608008510112ec827e08008bf00195881060800dfd00210c800e082be590000d08060,
  0x83e85d0000ec806a0800377020bc8800628104c004465c9d400580803ec3000744800c080f40900014480600806fbf00039c803c3a0644005a07fec000560807beb0170e480e208000e9c6cc3080e00800c115d10f0801205cd2c024013832c00280c195c006e080044303cac080424bf40c00ba0801127002828801c32f0d000420809b510071c4804e08019490a48b080de01aeec0068044eac034008004e112ca8c80b60801fa5004d68808e0888bd90000e4801808000a38e5c84803c0800a21026e14802a36ace00026080c51b0035b4803408a3db900003c809e080346900ef5080040802e070004f8808a080094f41cd3c80080e2b7c02640801b7311033c81cc082004d000474802638ceb8000a08b31400140800b2339e104800a08006cd00da588074080010d08004eb0132a10028214a100050032c50004208007bb0a6874800408002b30081e4803009d1fe900000c808a080028d361050814c,
  0x80003d045240800c08002bd0eeed88002748b04003a08005ab06ea9080623ca4240030086a6b100019480160826e000020807c81000ea4801c0834ecb000564802a080169703d8f080a2081f6ff00018c805408128cf00027c816e0bef38007408033b900afa08208c5f850057001a850007a08005cb005e1c80120808e750009f8802e080587b005b8c804a2759d8000a034704005a080cff7000420803211668400121fe6b8001808d172f000038805e080328d0854dc804208023c501e828801a080359901f414800c02a43c000cd30a8c006413cf140012080006d08001bb0b3239003208004fd15659c8042080100f00cd108018081d873001300804e0800035080006d2df08d00e40800fd11170ac80343d980c01382a1a7c0128080582b0048d481da0ce240035ebae574019a2d7bb000100800115080020904da3100261e029c002a08001b10273d08048080064d00a880802a08015490022fc80a8,
  0x1f50100012080771d011e048082080e2ab00052881a60661e4002e1d01600014276368000408001c9008fd08044080055100f898800a0801a7b003ffc8014080031301bf448034946b5400120801bc5003de080200875b35000020804c08000a308001f71545d900546a24e0000808004fd0070d080400800511005490808c080010d0391a8801008078ad001c98806c360300002001d74000460a422c0044498cdc023a01fc2801562cbfb4000a080f99d003c78800c08012cd0167a08074080011904c9188010c94db80090a16bc8005c05578003dc09b0e800540eb260004e1b7d94001208000596a02608032080052f290b34806a0800bb904d568803808000b314e538803a0805f570002f4810a08001fd080028100f1f100282ab820001a23ae240064080215906e58c80783467dc000e0800c2f0305c880180802755001ee88016095fc4001804ee7c0006,
  0x9d6ed4001c0800191080052f00e16d005a080017504f428817a08012c1018a7480c0080e61d0007a4800208017f3031f4080060801511006be4803007e814000c31ff9c003608348970000d080040810d93000378801a082aec001c080059301b174803801c8dc0216080035507ba408016071b5c000808009ef0598cc80480465d400420808a6d0091f080fa08013bb00155482426b187802f408073850003d0809c0929f9b00002880220ac71c0012040890005c08001f70800529009e790078c4d2e800d008b9467000018805601f06c00160803ad5004470801216c05c000c0828acb000b7c800c08042d300e6348006081e209000210801e08002d7385a948036100002f2aa278800c08021b50297908026095a7c0010020a0c00c201cf4000fc0801c33001cb8808a02b93c000a1000013280f20803008006f704fec0804a01fa0c000a02cfb80044bd8050067c7eca380014,
  0x5bec9c000203f190005a030efc003c0204740054056854000a0800ae5058068812e0aaa64000a0804717004218805408162c5003150803202316400401babb4003208004d5018f988006080112701960c80720da4e8019e0c590c05a6028ab0008808001c904122080540baa98005408011ef270810801e09f23ad00000c800851863c00462698c800689b49080028080fe57003a68801a08f14c00220499e000060f12840090080028d0062c48036083a71b0002e88060081de8100193880aa080146f002b7c80a808201d700007c805a080b3000a808212a10000a080e84bccf0005a0800d13003414806008eaf9d00002480020802605000988801e4d3bcc001c0802ecd0023348086080055701bcb88012080312d0024f4801c08057d300d4048042c4de0804a4080008b03795080f602fe140050224d5c003408007090800a49001fa5002c,
  0x800175010f20800e0804327000b8c801e031288002408086e9002d8080040803ee1003c488014045a9000cc5ee038002a0cd430d000004804c08001018505fc80e41ac8d4018c08004ff0308c4808614fc60011208000bf15cd448060292dc4045c145d940042080004708001af673a41002c03e1880006231d9c004e1f58c0001e153cec00480843bad00051480640804f4900ae9c805a08141c5001f68802a08001f300d7f4800673a92800020801cf300835480480a5afc000c3bdf4c004c04455c002c1a851400360845b000fc080071f00d868816808020ab0637b8811808046d501d44880a408008e9004610810c0f5298057608003730041dc8044c7f444000a02dbd000060803dbb01a274808a0800209130e90802a080010f01aed4801a0800137011648801c080170900c510801a34d11c002208000c70598c8801a01a3e40046048f780012,
  0x1d748005620f74400180805b4900aa54802ea048b0004808018431c1a608026080ebc10004dc80060800685022738802808000ad02911880800868e8000a08011f5002cf4801208005b3004b008044051538016c06b8e001320816ef500024c800c080095901863c80620801b73016a60825208002330a43a483cc9ec68c00040833cc7000054802c0bf772900000480166ab94800420800dd3183d14804432531c009a01b7f800300801297004a88803c08001910c19808014082bd870000c8804eb5c234007e79744000062ffe040054025ad401ae0800b230016b08024021c7800d2080d837005ba4805a0803aa900e010800c080002b08004d50667f9002a353c0400060800139081df8806e0892be50000dc80b808004b105307c80e4063fb4049208000a308000c10622e10102080570b00092480200850543000214807e080065300bde0802808005d51d1270800e0801c190034dc80a80800841005d5c8022,
  0x835f0001808eb679000020804c0626e8005a51b49c00380800d030034cc800a080062f067470809c100004339d39881260b77a405900b90cf5000004802e08a21000240800d2d008e0880120805707001e84803686c5380008080018d009628801c085afef000090802ad9a6ac000e0cd6c001140808641000a28801e09107bb000014803a037458008c2452f000060802c57001214801e020b7800300801aad008198802e20697c002403a20c00bc81d30c00662bc1c0002832f01004ac026318001c7b17a0002c08013d50045f88012080092f00493482dc0800373013f7c81aa080017b5bf6d8801815585800100804963000768802425fd4000120800fa11ce1448056080048101e350802a41cd14001624bb50000c162cd80006083f27100021c806c046a34001e022bd8009608010870043a480207065d40052,
  0x1fb7800021446740054023644002a0800fa753fe588016186414000201e568004223d584003479bc840044080353b00600480300540ac00cc300574056208004250281b8802038c3c8004c08a46a1000030800c01d3580044080d3b1000c1080361143f402440801a89002b1480ba68f298000e380494001608038210256e0801a0351ec001201d31800040801813077a0080505874a00120080038b1ead20801c0800dbd104538802a08000e9080010f0491c500120801b41017a30801a08137cf002cfc801e01be00001e68896c00220802dc7083880801a0802719005c14801e080d643003c70810041c2b0037e0b6f34008a080019902130084220a495c0034222534006689c658001408004250128208004080136907add880a48f7fd00030bab9900016080199704f7c4800208003cb74e88080100808e00008,
  0x8013491da348821608029a7012564800e09986a900001084805e8e30003c08bd0c1000038804c08003591b55808032bfe0dc000a058728002a3e4474005c082600f00065c806c0800c6101b67c801e08008a501a73880960800d8b001924804615dd100012284ed400de08000c1025a70806c0848a33000438802c10efe0006024aea0005808018670050108048080015d019e60802c081714d0009b88010080be5b0028c880b4080077301fa40804e08012290010ec8002081f9ed000460800c0568a8074e0800067036da4803e080017b1022b0802e01cb24008a08019fd0f5700800208005b30bdfec813601a8b0000e02441c000a0800f0d0bfca080303800003c8880080240802cef0397688014219d70000a1d5ee400aa15b8580088080f21d001458802610931c008201c6c8001249a64c000208021f10020e08012028654001e01bbc000220ac62af00000c808a,
  0x804ccd000c848066105ae00018080263b03c3908024105a6800140800a75001900805e03b37c0042080003b05ab4080080196d0011808000970800581028381020c080b7130005f880b4b9480000600808491014a40801e08004eb44c3cc803408001df00b07c801208006470f04f881220823c6b00020c801608021a1000d988026082808b000b4480b408002511d797c80400434340062088a2a1000050803421862800260800b470020bc804008016e501ca4c80ae0c6180023c0bb148044e0429fc007802b0bc000c08012b52b6ecc8036866e98005c08000c7039940806c035e88000a0807e2b00c1748006080be5d000828806008001f7018d08802c4796b0001e102614007e091d6f100002880300833895000338805a1ebc24000a08008530c89d080900800aed0b56b080de08008e1001e84800e0228c80010414648002c8979e0001808023030019d080700802b6f006510803c,
  0xdc1f34003c0997971000024801e08156bf000450804e08000712e9f8c800e01bfc8026808023f30009d881b01c8078014616188401240387fc01f808002cf005c34801a08077d501ab30802a10f7a401320805147002708805e0800cb512d854802a4924980062a26d64000cbccf2400720335980004081c4930001808032212aec001602469000d2591f6c00da01c528000a08001df080051b00789d0056019bf8002208149a7000dbc81b63e61d800f808000bf04b238831208055d900177481324c9a50003c32f528000408152f30023108008080037306f260800c0800c95004438802e08021b500120c8068159764005e0807dfb00042080240803bd10046f88042026b74008a31b54000424553f40072060288003c11b260010a0a0bdc00766a8120009e38af04005e0199f8030808002a58fa4a88076,
  0x4e13c006a08006cd00acf88198080acbd0065e88414397b30000604d8bc000c08013ed025ddc80b608035510320c08046080027751fccc81c2080048101a19080c80279e0003a0800a3100a6a48030560f3400720800bcf0fa038800806a5b80012258fd400180ac18c00240800fa700311c8018080011b035adc800608434570000808042023174001e080144d0016c08010247020001e38a6e4015e2673e8000c081014b0014b08012080051504066480be080021d02b110811008003ad005f9080780800f59342260857008000970c4f008058083850008c08024b5067d7880c408006b910af70800608000df04bedc805628f52800169a8a7400620813f990014788064080059f1539c08012080377507cd04801e0800833041ee0800c046fc800540800de504ed20805608001df01a6448066080dd6f007048801255f6cc002808cc39100003c8014080a04f007b34800a08000c1080060d0351d9002a,
  0x80127d02d60c801a113db800062636740012080a07500e638803c080092f08a080804608004cf12ec1c80060805e0d0278e8802aab22140020082b740046d57ae8009658b66c00060802e5b0938d080740800f31001e98802e080080f0023dc803cd5cdd400540800061bd35dc803c080041b005ed48014065dac003008103390009d4804c0800829155eec80860804d8100068881cece9f0c009499f42c004208032f90011408086111cf4004203f7d004e60800b936900c4803408fb48300002480420e48b800140800b29019eb08022023ed40062280f58000c09d9d3d000010807c0804f3f00cd6880de080422f001b6c8054080145900b55c804408045a3002f0c803008022f70c515c80369d8e00001c080017b00ece8801a08009712d241c8010080103d2fad44809c080020901df4c80123d94b80018080004908000a70457c90066080218505ecbc8006080005908002570f1b3100120d53b40038,
  0x80682d004aa88046b21a8400060800301080044501b6c10018080079d025f50801808083d500066080a2080006b054e3480627dd03800181a7118001208012bf204fa4800a209310006e080214f02876c80940800d550aead4800202e01800361df9bc00a608008692742f080cc0800cb50245e8808a099482500000c803c7221cc002008046c70003dc87ea0800419030228808608003df03c37c80060801885000be080160849f4f000054801a0b5d0000040808ab3000a688032080306700163c800602c9f8001008001d300e2f8800e0801529002bc4801008000df02c16c800e0de37000364f95ec00c0080102b07223c80040800727848bec80ea0800c1103a9c88048081702d000b58801a080009508000c115ad2500460a72380062080033b0752cc8060080094d00e0e480220ef3700050026db00066024af400720801393005620820408001390ab748851c080016103b7a0801001c680000655530c000c,
  0x8000d3082fb480461d59980048078a38000c0806179012ff0805026a530006031d03000588c1660007e0834b130003e482ee0800c3100cfd880146835600072080035b0a1494808e381c60000e02e5dc0006096f9d30000288046080bd95000fb480e001cbbc003a01e64800620af1a40018d435f4001207bc20012c042cc800b291c29c041c474fa40010080ea2f0002c480180800313079674803801d92c0034089bcf90000b4800e080010706e7e88030266648007808008f502c4288030086602f0000288046080007f08000fb1e14dd000e0355f0002408051b9022c188028123f18003c0802f27022740802a080016f08001eb0c6fcd00267d23a000c00801b6b003be080580800e9b0937b081200800eb701ac10800e080d43b000e0c800c080044f003b8c807e08000ad088180803608000fb3ed57481ea796d4005122eff1c004e0291800054,
  0x58e8403f6080008b610e0080626ef564001e080009d080051b039d01003c08016f7008f9880462e92e40080097c940036080026b08006c500b171009608003351f771c801608b84e900001880a404f6300088432a200006080ff65002cc480b6080050302abd880100214c8006e0800dfd06a06480060f1fa000120805cd7002c1480120800251080040701ce59000a08003770160bc80120800fd300bee08054080015b00c6a8800208024dd001064803006347c009c2f77ac00b808108d90001d4813441556400f00801c2d0055b482d008003590d0a8480dc085383d00003c817a0800f0d37f638809218c754002e080003d07ca88800286f38c004c1ec7bc004a080159105c99880a6080059fb382fc803ea26f2000280802ba5000ff0807a01fb34002a08001df8eecb8801246d08c001e08005bf1a5598800c328af00028167f4000300269a0012208004a90332b481ae038ac0018e,
  0x3ba954001208008bd23cb98807842a338000253a544001c08075b900ab54800e050ea0002e080085d0b6db480260854b3500009880280801b83006318803c080010d01359081b2080548f0007f4836c080b1b90061fc83480388cc01ce0b60f8002208004b113c764807208014750013208018046d100044236c48007c0873f0001220976c001e08020890642f08026080035b04a9d4800404362c000e10cb20001606453c002c080092306c54480120808c7b004a78803a0800b6f011274801414ee3400040b7b7c00780809a6100036c80088f3b4c00308e1624000415ca740050080624100065c8006abce80000a57768c0072080132d00cc18806c29d3f00012080991f00e40c801e1b9810001e08001b708005cb01091501560546480038080276d002ae8800a0a6ddc012e080110b002f0880b20804b3100afbc815608b12800c6,
  0x800cbb063c7c802208020ed065cb8800660444c001e25a670002c2011e8001c08000c7080013d0b69a1000202de5c0064081876f00252c8018276ad40002080015118b960801e080dbaf0008fc80403e8d4c001a080358f001e50804e29f85400720800397423730802e31afac00780b2434000c080179502c22c8026080134300b300802a7afa1c00220818c9d000eb88014080059900784080580803f0d00165080d2080285d04ef9c8204080005966e76c8048080452b000ec4878c080100f00900c801a9e988800167223c400860801d21041ed08010080ecf3000c30800c0734b800060801c3d004a94800c080020902619c80aa0800cf70074e080183ff5f0002408072d7006ba88018080018d00cc288004080124100ab3080505303b0006008007c30dd3f0801008003e50a0230803c080013902f508802a02ac0c000808b784b000064805e08000fb374bf8801a08002a1016544803c01dac40070,
  0x8020e30010a080a6080a65d000654806e081509b000a288016080b4350001bc803808039dd00064c80480db8e4001c08aec71000024800c15048c027e0802af1000580801642b814002a062100003004092000022831e4003008053410015a4800a080096b0027d8808a19e12c000ecaa768002a0822a53000364800421ecf400327e14f80048080006108000c7800409012c081102d00037080ea0801efd011fa4809a3a312803bc082123f0000d081a82ad080002408001df1564f880a408004550ea4108196019a7c00265ae708006408054d1000390804e03d0a4002001ddd400300802ecd00175c801e75fb48003630287c0028342e4c0030818784002a3e29c8002608009f51562e4800a53b398001a088325d00013c8004080055700f86480020b0758007e0800ae703ebac8066081a479000c2080be47981406ba076350001a,
  0x9aac9100000c80960801f510017408008072f1000120353ec00221d845800240800115040f8080060800b7b006bac8060080070900279c801e021318000808016eb003f38800c08000e3351790800408139eb0010c88032080405d0008bc802229ade00002089e0400dc080002508000494c7cdd005a0fd89000660800b650508bc80246c40140002080860f0002f8805808012b90020888006a29f2400900897e4011c01fafc031e04116801c60807877007b5483aa364078003a081c9f700012c801e087ca5700016880260a519400160800f1702ea408090080058f00ca2080300802e190026408030080538100456080140800059080008b0fd2c900180816a23000ce8800a0800061164c04c02c081888d0016cc8022080030500541880560d8454002408006df03a70c801c0c3fe40044089bfc00220d9320000e083d93f0000ec80a008017e10068dc819208002e310ad6082663236fc023a,
  0x802ccb011f5880203163a8001608002f5031f44806c0800eed018384802a0803ae50074d08036082f3570000cc801408016ed0012648052080314b0007f880a2080017f026a6c803008000890800359030a5d00a82ba01c00200bb51c00183a002400b40820bab0007c480d008001cf01527c84c22a6d68031eb032bc00a2080f455004a88803e09348550000348046083b6030000c0801a2b757c009a4fd95800080804847001888800c080512502a910800c0809ce9001bc8800a0636cc0014080008b0252f4803a080211300082880020800f670298dc80183cd7e4005208000fb01c4d0804808016bd007980801e08096a9002fc480380811c3f00019c802a0801aff02d280801e080006b0288ac80b4128b94005a550078005a080380b0009c480b40800e9b2eaedc80460520800020080b999001ac08084080026508003370065f9053a080be8d005f5c822e0802e250168c8809004cfa8008a080a223000304800a0aa220005a,
  0x82d20500073c84d8080028d0069cc808c08006790069d480240abd9c004009bac3900000c80540a9f5c02c00800af322774480a808403190005b480040838a9b0000fc8018809f6400500802e9701d35480cc080032b00644c802e7d6058000c080184903f8408002081106900275c80344afd9c0060023dfc0002552590000a0198b4003019e9fc000c080160701896c8062a9394000120800f0d00e1d480160800e71598e90803c080003508000590605b9001ecb0fac000c5328cc0012080ae8f004380802609fd640168080029301611483ae47de4803d2080125f0fabc480060323d8000a4c5864005436b82c0018080e1fd00156c805a080ae6700a158800c088530f000060803608006fd02298c8018a23fcc00020800b3f00d100801008004cf030660803008000c10da580805a0802bcd00249c803c1737b4002a8f4300000e084ff8100007c80240247fc000a,
  0x5b35c001e08007e1cc7410801208009775839148002080187f009c98800601f814002e0804eaf002f4080180808ac1012150805a09a973700000c800c04dd3c000210f34000d2083ddf900052c829a064888019e15056c00a80803581022de48034334a9400e40804dd7005e74802c0813301001d84801c198c24002054072400e4be1624037201ae10002202313c0032080afd5002098803c01e0b0000a551a840014087e4d900005c802e0803095005cb88014c502d0001c0800e4b0020e8801e1d92bc001e080109146f1a0800c6960a800680cfce800100801f1b0481c880543ec910000608064ab00f96c8024080057700df5c800c05dfe4002a08052e50355b0803c081f2df0005e8801202fc94001e5ea2f8004e1b96e4008a0803ec905daf8801a11158c003a080004f070200801208002e73c7134802c08041ab00a0fc812c,
  0x4c418c00465123e800260804f2d000e2c806a0802eb100c43880360c9e7c004e04e1b001b20a0b8c024a080006b1befb8802a0800b8900d92c803808021950bf30c80ea080982f00038080420807c3700082c80480760fc004808056f3000b0c80120800d0f028e88805e178fec001e0822ef5000e40809c028de8003e080016740aa7c801008000ad3898ec802c0801999067684803c0800dc9038f5c80a808099cd005014805e353670003c0c3d6800540801a4d01389080a20811ed900012c803c2b6a4c003c080127318c0cc80b61516f0015a4ada14000c05e3bc0014be396c00f401fe0c005608008f50039f88486080899b00a66c83180801b41001e64800a078ca8000e088fde900001c80360801bd10ba4d080220aa832300000c802a09425c700001880300880a91000108800208003df054a04801c08004d5055824801ea13b80006608001eb026acc80382858fc019c,
  0x801ea113e96482f80855cc006008008a50040d4803c706824001a080da8d000c08802a032714000608017c91b9358801806324800c03e2eb801d2d44dec004e08014b702440880060801655025fec808008975d300007c80a813db0c008e080b467001740815c08000833d0ab8806e5d352c008a0817141000268800405fa30006e89248c0012080aa4700d1b08004462e88007e080002f080071f05be3d00180800d3d05190c801a08001bb08001c9007fa90048047dc80052080060d009cfc816e080044500d818808a08080950007ec81fa021c1002e201e4540010084630f0001ec802c2d2f14001208008bd022b50809a524b14002608078e5002230800c37e1e801868abce400123dc4d800462ef44c0020083d9990000ec801208008290124e880120800e7d00493481c6080008932f628801e03570c003616bd200246230064002a0800047202440803e,
  0x30a30001c1fb19800020800c31029a1c801016422c00540800251122a548060080006b23d594803608008dd0ebe00808a7c5f9c00e42b60d400b40801c13018534800e4de82000106cb280001a06f4cc007c080006708002930465cd01b20815871000310800a080043f017a9c8002083c1c90000e8802205f07c0054803cc4007e20b3b0002c0801e95049748802a0802eeb00266c80120800683015fa080ca0773dc00ba080009d07483884583436d800463d45bc002a080005912c6a880242001c0000808006d9003e90800604781c00b203594000600801b5500150081b083c16000e420c208000208005bf00b98c80460804a0301c098802608000e5080042d010d2d00060804e4f000d1080580800977049bc0801208101890001a4800e01dc000042473eac00842a1964000c16b1e4009a08000c503dcf8801408006fb01e100806a0b9f1c00a4,
  0x8087710005588048080586d000318801a398adc003a941e50002c08024a1000d588034082e2470005108024080040f08007550063d9004e08002ab080092500686500a29625f80014080013d00fa0080460804327002a6c80865e4c6803fc1b4690011808006f101d640803008042e30006608062055dd400340800d813bd6b48008080028701070c801230f380002a549d7c0028baa7ac002a11e4580042082727500057c8002080003b043d00801e1726f40016083a8d700028880663e5e3c003c080016f00a0bc8018080370100c924801e080e243001008800e08085f9000274802e0800cc70088508006080069d003954802c08008bd4ece8c811808003fb00bea4802ab874780116628e7c01b003ab4c014a0800061105248803006c788050a08005ad3f8b64800c92584c003a08002b30100c88014128b40002808f910006608000d306d77c8020281c14002e0f9168002c,
  0x80136d119acc8018080009507d88c800608005d502e770801e0803dc100378c80020843dc9000110804201c51c0024080a2c5000ae4802e0ba01800b408013f90012c0806606ea0c00423c01b0003c37ed98001e801594001e08121db0001808090080077994d2e08014088c3e70000f88046020064006c0805a1f0006cc808c080df870011bc800c08042f100ca7c80160801bd100082880aa080a987000584806a08020c301d1f080ded558d400120800eb94d89b08050af59100094037cc8001a08064f901180480fa0800029225a8080780806dc300399080141e22e8001208011470086b4806a325cb00042080368b001a4c805a0804a8f000ee880440800ffb42107080ac01e7c800421c8cfc021e08000e50800161259529001e11c3fc006a060f7800b00802bf309adc880e208004cf008d54808a080363b00093080c2d08e24009c083357b0004b483662ed7c8002a0275240016,
  0x83a35100034c80125555f00028080003d080016f28c44100541d53380006023244010e6f54f00026080341304294480a20808cb1012ca081b008004ff5db20080160803463001bfc802408002cf0192e48036080040905c2e08012080011500d704801208015250039a8800e0800d81262bdc803a35b9f800d40d68a002401ba3a004bc081ad8900047880100805c7d001fc8802a4e161400aa0803637028be08052025d7c003008031ff00486c8036080048b55d2b080441466380076081004900030c8068080350901244c80360839d6d000040801008001bb008ee080900801777027a80802c63084800b208004a30032dc80ae08006470206588006080025108005a700639d000c0800c110144b48014080628d0046f4802e02334000c00804c7903c3c08018085dd1f0002708044082657b000248801008089c30002e8802a08002690321cc80de5d65e801340c4f9000ae0856c0300002c8498080a22f000c1c81bc3ee3940010,
  0x800be900236884120800065080042704bded000e08013ed010c78834e10f28c006a08059e3004a8880f208069f700782c80585431d4000c080010d08002f9012e7d000c01a73c00600435e4000e080010708001bb020639000a3d58ac004a0687b000360801b4f00d744807608001f321892880800801c3300fa1880220803d7b00057c801250f550000e03a9cc001801bbcc006a086d5230001b08050084362700013080a8b92de000280e2290006c4a5c68001401abd0000a08029750021fc801223c088021c0e2f20002cbac2680006080049d00ad44809c08f6373000034811e0802e93005b68805a03e184014a762780000808006c5049670807e080006503739c80820805b000ba37187401caada47800d201ca8c00a0562e0c007206ea6000564e03dc005203b97000fc0802a2f0023b88026080006744afac81bc38d6d40030,
  0x1bc0ec00163047d0012202f79400420809cf1000178800c0801c2b04ca9080a008007cf0242708288080467b002ca080540b53f800b608000ef070834810008001f72b0df4820c695cd401680851c8f00002c801c0800af33c38948008039404000c47374400303aeecc003a080091d00b370800604584c00b00800407d2823c803c07eeb4001c092fbb3000024809c0802f4d000954800e020500004c0803d2100f64880ae03cdec00420800ed501a3e8806806c898013c0802f0b001ec083600d8780021c08b5391000018818208004cf0155d4801804b1b400043a06bc000c08097c0038046ab400cc0e12a40030087092500016480ac08027d10101ac80a804a2bc0014023a1c003a08026c3073de8800c0803379051e10801a56c3bc002e17b7a00012040cd4001a110e28006484108000020803c65003034802a,
  0xb84100044086980900003882e2083070900006481bc08069290031e483c44be7fc000260e50000be0803fe9000834801808121af002fac80fe080230b0c45f8800c01b94000180805b2b001190801c080a943003af8800c0818ceb0000c080561143740022589f50001a0800779379934801601c9b0001e0aab8c0030059de400b60815115000158805a0801edd152ce480240828a0900005c802e080023b8774d08042080040f0534e4802c0805e8b01c7fc809c05a62c00120d88f800c408003591c227082f420857802ac0800443061b90837e08000c1032afc801808000c5080020b01203d003cd4811c000203e408003608185e10001b48004264bf4003e0433580024081add70005f080ae0800e2f00ef54800608002bd020288804808072770050f88042088b5c00349e65ec000808040f9015a1c80be4f4dc0003855ce70012a08119890000cc805c18d36c0024,
  0x801ab10239d08006080203313b51c80146f4454015a080268f04d988836208077b301034c8022088ec00042088eba100003c804a08030fd00c188801e0824943000394806a080001708000e93033d900140803455000910803c08001bb6fe7f8810c0800191040b60806e3a765c0004080752500291c806671f13000140736880024080011908003b3011bc1001ccc35e8000675276c007829f1b400ae0800a1f016c5080660800b1105139c8084080011918729c801a08005159dc528802a0801105031aec803a088b10900006080c2085aabd0001fc80c6080075507355080ac0e2758019a08020c50ec384812408035a1059ebc83240800dd300332480ce240818006c08025cf052ac080160a42140008916634000cb7fc4c000a08015290095e88152082674f00016c803a080014ba8cb40802005c6000028080009708003d7035791004e08008dd097c5c80320805f470018b08004080b82d009a08804208013271d112c805008006650035fc809a,
  0x2a7b803a8113398001c08000a31bbeb08024080032908008bd005929000608049e700030c800c5acc0c0060080079f0045b480560801ad700ffb8800a0aae6a700000c81020800cf70ac0e080380800233682cf0807e094a74002408002834c528480e41a3e24019c086ac2700003c805a08032cf000bb8800c080010108001d300fba100a808103390000f080200640d002080698400050080058f004ea0800618758c047a08001a508001c10147e1000453b0c8005c0800dc90501e080706d78800006b8827c002408001af00a31480560800301080043f008981007801de700016056334001e04e5880008a8d5b8003c08135e900122080a2062bfc004e037b40001c4b3768000c074c70000c0800443010a588044080a82b004c9080d236fd1c01ce082de4500007082220a3744000c667114001604f008006c08002e39cd650808a0814e670000fc800e080299b004d008028,
  0x164c0c000c08002a5028574804e01d06000460800b29001824800c080924100051c800c080020934271480680e7c04020e0810e470001f880680813a8f000308800a1ba50c002c0696940030080018d020d14801621af5000140800fd1000e48800a08000b5072c0c80fc08001190800617020a8505e2080018508009050093a9002008113890000e88030055bb8000a080005305562c800808e87e300001c800605bac80004080b8eb001e6080205988a0003426b33800744efe9000605ffb30001e17e84c0004321f24006801a08400065b1290001808002232157808012c4b9a40004080013301152c80680800773025a148040b3ac8400960802173000fa88074699eb000a0992c70003e2b7f8c00526dd910003208010f30a0a4480060808ba90001a080168d8f4c0020ce641c003a08002390d41c0811a04335c00800801a3f00c27481da,
  0x3e814004a155440004e0801a51004f3c802a4555900054080217d13d768802a21adcc00fcd27d4400667861100010093d50021c080560f0182b8800221835400280801d8704836c8002222a6000060809b450025e4802a1f6b800106d67244006008011a500891c80980800f2503dc0480660800191378f58807225da5c00460807895000228800208024a100116c804008455d500045c80620813e1f000100800c080c047000158802231d00400560806f2f0137d880640808b930050d0803202569c0010084414100038480020826833000328802a08099d7001814805a31426002102e8080014201c5b401860801391001e9083440806e3b004fd8800ab8653c005a02ce2000123bb254002a0434b8007a080033700b7748010080b25b0001bc800e044f18010c07ab2000660a3465900000c8020080058f00e134804c0801eef000f3c8014,
  0x80025f080030503d1590020080007f080013d01d1f900160de2dc010803b25c000c0816d2f0001a4804447a0dc000408067370013148020299494004208003c7043490804097ddf0001e37c53c0036080052f3a20a880200803bf501b238800c0801087013f70808a0542cc000a080026907a8c880a40805e1b0002e08010080011504f38080a20f86ac006208023ef126e9880580bf4d8002029835802381ccba801b2552dc40222067e1000100805d0b004170819408000ad04c078808e080006b090b64802a03349800b0080587b005678805e03fedc0032080186706f4d8800a080824500a95c802a5996d0000e353ecc00183722d400067c4518003c080032b833c00813608003f101c89c800608003710428b880300801efd0765a880600800a210255d8801a0804e35014c24808208004490c10b0815c76a538010e0a5568500000c827c08001c11c7d54800e08017bf000b78803a,
  0x1c0c400280807e29000204801a06fad000b808001f3333ea0806008057130084608006c88a34012008000a308002650640d5001e0806ebd000d08822a0801073001f3c804e093b98000a08002572a4e3c804e1c1b980018080005305e758801e0825c13000cb480420801b3717c9e881460803c89002e1c8592083f48100034880d4040a500034080085300874880382e439800120c6c44001608000670235c88084d729800050087e161000020808e1acc1c000e0802225004018800c5b4f50000408016e500f7988018080060771cc288090089f37900004880f24ef4cc009008251d100038c801608001612b1718801e08002950091148032080403f0039f88022080010f2decac800808b1e4002e0b7528002c089268100002080060800e4b00121480480dbac4000408009070124a481f4080065318c57485288ef07c020805c85c0018080a649000954800c0803e570004ec803e08000b5025ff0801c,
  0x1ba140042080005308b74080360c3b340074097fcc00ee6bb0b00036043bcc007a08021dd000e30800a080035b4ed95c80320ac6a800ea100013305389480be0c33780018080112d15e8f8802a0803b8103c06c8026033548007808004190127e8830403d3e0024c080b2c300019881d62782e4006008027350781ac800608019b51b50b080300800083026450802406f488007c080b599000510802408001df6d8078802c08022090032308084080051b3d3108800a0801b4f00e01c801a0806811000280805408016f704191880120833b2300056c80105a9a5c00060e9f8800540800d01001da0800207a404011a065d080100c9c948005408001bb1dd90080080237d000120cb4140064084cb970001d4801884366c001a114f2002a06469a0001c0800b9b005718801408079af003a00800c0807183007648801c14b6b0003208849fb00004c803c,
  0x810c67000f20812c0804dcf01302880700801fe10514c880c06a0d28001a080940900019c8006080373f0005a88004080045d066ae08086099ea0700001c817208003474c6290838008011590055908034080083f001c988032152ad4003a08000c708001670db871009808003f1018b00803c0813363001b588018080064d003998800408003d7003db080020d2b540036c1ac20001c01f4b8007e08027c5021fb4802a08007bb00ade8801208008410023ac801a08006b90b7400806c39f95802140801d2308370081040b8688003608041e700d3ac8052357d98001205379c00182a1cbc00d41ccd440096080028d04b5c080ee7ca3dc023c031f1c004ecb5c7000f60802d4d003b2c800a08000d38d75f080840968e8006c080b041000f3080360801d5300114c818808089c3000c8c807e08193b5001a18807601fa34028e1cbff0006208007cd080080f0029550078080c1c3001b44800c0778ac0070,
  0x8004ff008e14808c08003ad0de80c822c08007ed004ca485fc082df970002b4800a08a6cf9000018800c36e010002ca853080004080233300489080080ea380004062c1000008b2e1f0003008003df0045108048080033d7e520080a0080064d00f5408006334a1c001808000c10800119014a6d000208004190d328080dc03265800142df3a000e20803a6300369c803208047a5000e388066080161b00811480dc0800a9f8d98f48042117990005a080d0cd0002648002080143b0237f88040831c78006808000470368d8806009d1c8031205d49400162bd958003c2b79a000080800551008cf080760804e2b01f164803c34c2fc004a25bdd8011e51ce64001a0800f5b0224d882b004573800b0080496900b0088010594eb8001a08033ad00b644802a082400002a08117670002b48024080b31d002c9c80400b4c0c002409f45c004e08006c57746008050,
  0x55c5700028080006708005810649e1001205d1ec003e0946000012abd63c0012ccfd8800167b8a54004a538b28004008000490337f8802c08024d70069e080a00801ae307e4e081c4080058f01a37880040803229012f30800e098534700001c800aa797600014078608006a0e4eac001e04efa80002080035f165134801e08003b31477d880120804c4b00180480880800b8d005b5c80780819b170001d4818c0b2b9c005a080014b5e099885a835e3b8000672406400245a3c64017e0801f910ead3880c608412910000b4802c01a7ec000a0801b730022e0804e27de8400140a87e40088080127300114c800208001bb59648880300803a87000db8805e0800655006714806ec6d79000100800185031ad0800208cc09500001480362c4140003a08044090193a4803011ac9c0018080049d505d7c806e068860001e080e0d500455c806c081f7cb0002d48124,
  0x800b510513008198085c72b000030800208002dd01330c80ba0808957005348800a080027734310480b6c928d8001608379cd00039c800608050c90010e08008080031d014dd080a6080170900c18c80140440a4002808096cb000774807433d9fc01302ff48400f80604f4025e2c74a8009a192d2c002002a02c000a080887b000270803c0902aaf000048809e080059505e8a4803a08008ad001ab880aa08005ab7de1b4831e01cce80172324c24001a0800ab500518080100800293046e60800e711d04004c0800e3b00bd9c800e099050001c0803eff00b688801e080c18d000f6c80120801e3d000ac880e001f648005a080332500097c807608fab610000188128087e0800220802bcd002424805040cea400a608001c1080049d0082f9003608002950146dc8008081ad19001edc801c05d2f4002a0803071001ef0817c08007db008728808208050ed0014dc834a080159b029f80827c6c521800cc,
  0x18572c0070c9ba540056c8d7e80004035a9000e421928800320801ff3001e1480f0080085d183a6c81bc080bafd00052c803a080004305a9a8855a082cd1d00023c80065bd6d800c40800551003f30803808193ff00028080220800d8b008cac801208001e700a4b8800c080134f008d00803608021f10079d48024222e4c0014084d9bf0003948046081112b001698806c0332400066123a5c000801e9a4000a080121d2209b0804808006a147f940804e1e1d1c00a2080006108000ad030ae1005608b4515000014801608000a3421c0880386c1b98003405c670007a0801de1001f4c80702492c40012080df13001d2880064d6c0400780a2911b00000c804a177248017a79749400520800017132990826a080569b031bb480f0a2a29c02f0186d7c006032f05c00480248240004063bf400120800a3d00c180800808006112b3630805e02b224005a,
  0x2f1a340030080239508bfcc817408008e95c272c80ea080474b0003808058080786d000450821e08043af0004b480c40806b41001be4845e0801ba7000bf08004080303702a228803c08002690872708026080034702cfec80280260ac00720827f3b000090801808327310004e08006080010708002090212f500067c1898000e08038570090d4809a08035650004f88006080177b022bfc809008214e500054c807a0bf0180040090990300004880320800c6104159480060257380054081a101000100807e03b09c002201b540000801f6100012323aac003c080a30900058c800c081be87000ae4825e08002337eca40852222dbe402820800859006c8880100802c87000d98800208026ef006bb4802e7c6f3800320802615001204802237a010002408008511ca5688036135444004208021dd00ded88066485a6c0062dbfcc800243d96c0001008033a101d6a080300807c690153c080240800955003ac8801a,
  0x4e1380086091f1c004c0816f3700021c809808004c70343948030068b3c008e10570800a20800e9b012b6480600802c3900792c80d401cd1400a008013af00122483620bd9b80004171ae0004e0aa51400660907c800ec080049d080079d0057e1009c156038002408016e10397608028b826300020334f10000a3150fc005609467000be08004ff0089f481d60820cd1000f88804203a0c401d409440c001c08000f101656c801e0800443038dd880482a81d8008a0421440018082b1bd0008dc80720800f071dc25084b6080d7ad00051c8044082b45700014c80160803ec302bcb0804e0806439002694802a919bc0000608000130eb2e48068266774004e043f88001208018a700e86c808404ab9c001208059f502c94880a8062c4800040801ad5038ee080603b4ea000781d6df00078080001d08002092e6381009c7625b80056,
  0x2ab87c00c0ad9374001c09fa74003c13437c000808088610002cc800408002410711fc806c15c5ac006608074dd00021081160800c7300215c80c60800d6907bfb88034080010f921b70804851750000f0a0db20008a08000c5288264803602aae001020a16a2b00000c812e080051708005570077c100240741f802ce15f0fc00fc7e97bc005a0800043080006b08679100027597dc00840811cc5002074801008064f1000ce4800205d680000608023f9000b8c804c081a4fd000e7c8008158824000c68a91c004208000b30617b080840800ec30072e8803c0818413000290808e0cf32400362ed898014431cf2003fc0802519008e9880a20348cc00140802209009e3c803c08000ef0146b4801081bfdc009e083cd80066069f8c008e0800137145980815c0f985800020fad44002408e9f6900002c8042081b2270009f8802408005d503b4708064,
  0x8000f100f9b0803c4f1258006664fb4400301c528c00c6080195b061e2081240827a7300016880d2080e8ed0006cc830c2be8dc0036080003b08000c105e9b10384080751f0001f88060082a7c100052880121c47fc001e950598001a080a69100559c8012080136d002390805a07da74004e08c4bdd0000a0803659bc8400421fd47000a81321600054116e48007e08455990000c4800a08086ef006588801ebdec34002c0800bcb2dfe5480100803b2d001104808614f2880010019c6800143691a000f00e60c0000408003470535f88048081da190003a880140289000006080089f0080fc805434933c0004080008b08007b501b565000c08014e308e56c806208055e700911880726614a400304d4be4006608012fd041f1880c608002930066bc80ae09b78a9000010810208088930064248046182ee0000607f28400740a8f040270080292300e0fc8138,
  0xbfbb60001875e61000d2080006d0734ac816a1e2a88003a080286100057c826a08012310bc07080860800b650376e48028050844004a0800869022900803c08090c10025e8803408016af000d208134cbb408009c08064c7007280818a19e2640014026fb402d408294ef00008480260c265000460805afb000b04803c08001cf115a9480080c0934002e5729a0000e080091d003cd48018080009508000ad5d895d008e40801800540718b00002080043f62299c8030080037700ae2c805e0800151012a50803008000a30d42b080c608009251761fc801a08020ef000d10802408042890051b8801c0800b4700171080320817c65000e8c802e2421f0012201cec400a80800d4f1f672c84b60804723022370818c02f34800360800223099bfc801002535c00080801c81003464800a1105c8002a4f2eac00125dc6f0003c90d9c8000c080055d0163808018080bcff0016b08020,
  0x8e31cc0004144abc0074ae75a4002808000b307b44480027eb8d8009c029d40000a025d34016a0918def000028826408000e90188b081180873da5000120803e0841a2b00034c8046a81de80006303414008008200e7000124812c08233fb0002b4816e080753b000268815a0800329c898bc806608025070b0e688062080016100c224801c90d91400060805777001170801207170c0026080346900bfe08018080087103041080be0818415000414803001ae44004804fecc02540a0ac2300001480661f12d00288d0958002340800833860cf880100811ca5000258802c0800f3109e8a0809c08005f3363b98801608145c700234c801e068d00008a0804bcb0006cc804a080101f001618802e0800d85001e3c81401a24e4001e08001e7009ec080220e436c004e08000531181a08032080a5770006c4805208006bb00e02880120802b7b04242c809c0803259000d8c803c09177c00d2,
  0x51eec8001808004a300d938802c15406000460800a8103252c811408001e7061d0481b008080cb009b6481b608001cd034020813a080018d031304808a08044d70076e88076080047f00ff848020080003d04b17c801e09cef00054080153d001168800ac1284c003808001f7080025905f3d5001e080006b08000ef142739009091a3a800ee0821cd10008c48120080025f01a0048008080464000430c15c00303224f4002a083182f00060080d4960dd8001e8e1d44007808032b3000e5480720b5dcc10000088018080008908000c70372c9004805b508006408061b5024e408026080138b0241548052032d30010a0804633002ecc81ba0287e802900b6d3801cc6456f001765ae1a4000a152850001a080314300073480360800b6f0099d0801640014c001e05ed2800240a1f40006e02cdbc000c08002390f676480ee1ac4300012080cedd000bc4802a08005bf115698815e,
  0x10f8d4001808026cb0f9d24800c080146f0073f48064080028d331be48024080172700675c802c1ea93c006008006fd6c0fac858c5ed724012c0800a930035348068080189d002a5c801c0228b400441925bc005804c494001a365530009c24ffb800187628a8018a0806e77000234813a0800cf10070c08048080564d00151080040922680032080151f02639c80040802ee7006024803008000e52a4fa4803e1657a0001008000891376408068084eeab0000d0801639089400620800823277c00803401bd0800f008072d9001f3880da7c99c4022e73d548030008721610001d8802467e3e000102c484000120801ad500086480320314680088080de4d0012d8806c19bff00020080220f0014b080a805fd400120138d0000d608003d7092f6481940d3ba400160801bf7001e008048080007f080029502ca91005a08003290280a4801e6c6480000c,
  0x800d1338ab94804a0803029000718804608025cd096444801e080006b08002230ee441004e0281ac001465665400244c3f34000c0803b5f0009ec805e128ca0033c080132d309b5885480804ccd000d28804e1c8db4001e384800002a080077900bee480180800509011bcc80044f6cd400da59a7400030083d3d9000160804c08003015275c8802c080370305edb080281738e0003801ca5000060323fc002808004d5006c84801e080127d003f48800202cdc40024233704005a0d13d80070282cd8006e080046304b514801c08df19300006c801e08029d500dff880de080025907e1448432080204d054dc882402c2f680018080f071002838800608001fd539b5c810214bde8006804ad8800b4048a70003010bad00070080fd510021f080387498600018021f50004662f31c001a080011b08002f901d8110036043b1c00580c71dc0008,
  0x802719026d3880060840e130000dc8018080012508003d70135a5009a446aa8016e0800c6100321c806e080481d000e0080220a698f100000c802a080045dccb3e8805c51dbd00156a811cc0028b2f59c009c0821cdd00021c820064c2ac010c1d211c00a208006ad007560807810041000480800185044220800808374030000708006080095f0ad8fc80ba08003ad014e90804c023a78006e080d4e70002bc80362517b000100368d0003e11332400fa080079f15cc6080260800101025f94801e080004308000b50f5d99002a08347b7000724800a5b7e50001e23e32c0006036528003ec29354031e01f67002820844bbb0004248246080bc5d0016a0801c080bae30056b8805a080672700a1f480c018cc240012080009708001a30b13f1004a01fb2c001cd16c040012080002b080006118d9e1006c1000139029b68801e0963ed100000c801a08fb48001e080073700658c803a08029bf01c99880c6,
  0xc57d80002080096b009ae480160302b8003c080014b080018d02ddb1001208003df03497480a20c1ab8011c0800649020bf08174091e147000028811a08042610214cc8460082801f00006c82cc080025700d0cc800a280ae80014031660008e1c4f9400180805db901bf3c80124b3c30001a08006bb7f24e4800c03cf14002a3e3d500058050820002c08ab87d000068807e156314000a0cdc0800a208032350005c48012748290000204279400240f33d400100800623032dcc805a08099fb000990804e080094d00a13480060800dfd0a132880980801607039d28803c042d6000780ecef000820d6ca4046808001a5010ddc84a0c692a4004608003fd00bcd0801a08002d72b264c807e051ca00006213a7c002a080085332ef008082070c5c001e0800b9b043740809c08037df04d35880020802b9900968c800a080015d015f908096080026b0b5914800e,
  0x81154f00131480720804dc900dc80802a3df29c0060283d04003c0800805059c7c8026468088000608001bb05dd6c8046080c0d70029d080425ca684002a63d1b8000208096c1000394800a0800a971f2ba0807808053db0075f0804208156a700012c800808002cf00ec7480783424f40022046f98010408030fd0006a0804808005fb002ab0829808006a1011220801e0801777005844801a08019150166f0864e04942400423e64700022466b2400180845c910000548006088dfad000030800c0e152800500497c800480800527038f9880280800293b9dac8804808547f1000048801a03e95400220821631000210804404a728006c019910002808048010003c08002276efc003c024a3c001c082134d00012c801e08003f50149108086080fbc5000214808a01d710003c08012af11d8088010028c9800180800b7b046ab8806c082a9eb0000f08030057ab0000c,
  0x5b43ac006208168000420201dc0100081e7610000b4806808035e7003d9c800408043370024fc803208009fd00e0c08066080109300cbfc8046cb1768015608045e300827481b8c63db400a21f8e6801801a0b18038e68841c002a0801ec50071e880660800bcb00248480260801f1b002f808022029fdc000608003a10543308020080c99d0093708006080023b030f94806a10791000060806317018c54804409e38400068f33300004022e7800540800971015fc080481a8770019456499800601facf800d840d64800f40544b00006084aa550000b4810469cb0c02ca055648027008000652512d88028944028002a0d1a240008a9c9c40010697b9c005a0800449003d2080380bd01000702ad2900024080160f0137e8800cd0a070005a0313bc001e17f700001e3724a40030,
  0x5bfb8002a0851f4d000194804e1db988001208e39c002a08001af00de80803c04f858000c0800e7117b4508024051b48004008038470051d880061843ec00560cded00028119160001a0800af30163dc8076080021d0800233051c0101685d05d0022a0803bd7005b9c813e1c5b60029e123edc00b40802429112704802c23b57400280273cc0068080bb2700043c809a0856beb0001b0801a135fdc0096080189d152cb0803c01e2d800280802b99002e988054080020b4c7940801408023d506dca88034081690001a08000a30800137085215000a0809d27000168805c71c35000961b3394005a080ed11000d10812001b3500022081251d0002048054076dac0276039888057c43af400048031890001491f3d8002402f6c000360811da1000df4801205ff30001c08001a301c818801e080020b1ec59480120801d7b008898802a,
  0x8005fb4ddfb480c20f9140005409ca7800f408439000300806377003930830008111fd00309085d60802875044f1c80140801d87003794801e067c4000160808771000edc808c2522d400240806d7b004934803008001c906337480f488347c0008546154001e08003df727360803001eac0004c1bd27800080801faf1702e880167fd39400625bbcc80006080a4ef0021a48018080729500920c80100b6a0c001a08001f702fe5880123d8b9c00120800199046550800413c458001a7dcfbc00b408016450027c4821a08001c104024882dc080029508004d500c6c100965c36040008080005908000f1330dad0016088c179000078801e08069c100030c80e616a990003c087cde700002880460801db3001c5c817a388518000e28f394000c08027af002cbc80180af69c003c08286150000c4800610001c11118b0806c1d05e8003408005bf014df08132080521f0023648032,
  0x4cb684003208017b3251c7880f401b780017c0255c8027a08ad30500002480503865240052080011b080016101d5b1000c138ac8001e26ae040006080a31f000b1080500bd890002e080144519e1bc80180f642c005a23c61000360f9c6c001e0800f473dd898803e481b6400061d1fa00046da26a400660800101085ff880300870f4b000078801876bca800620801cf3001d148024aa68dc0024201e5401e406672c07ca08458b90001a8800c06b830003c0814e67000368801c085fc8d00018080267662a4002806048c007a0800a67001790803c7637680030080254b005c08801208027b900955c8004080010d078c54800c1b657c000608002691a86c8806eaf31ec000a089c2d7000078801e2e262400200806d3100046c803408001eb0147cc801e7c8708001a080399b0013248004080004f08000c1052c2d004493634c0058,
  0x8184eb00136880140800617008380806c080448f0038d880e80804d0f0003a88008092d98012a080202d02e5cc80843c9fb40062032438007208004c10155748040080b413001a1c804a0803edb022bb080306c2d7000161db944003c080150b004bcc802a08153490000a88060080003d080013d0c3439004408179290001d080100800b7b0032d08056d7b16c003a0907b000180849fab000060808c027ff804fe0825345000154814e0823a430003f0800636ecdc00322bf48000480802d7100065080ee08083dd00d5fc806e080001f12f098800a080159b02ff1c80844915d40042080006708000b3b88a6900060807f39000714809c02c2a4000c08002f508003770101ad00080800e5902132c801c08a9865000084802c0806d4f002c84801207d7f800a21e5a74000c08030a300b534802e080011909204080800800599025b4080cc08162c70003388198081302700039882a0029be8003a080001f0df05c800c08131a10000cc8030,
  0x81b92b00016482b0080110500da1c802608011c50094c080480802a2f000fd0801225bbec00040800f0d03bf94802606e728000cb1c3a00076080038f0339cc80f608a565f000018801e0b9904000e0800ce50bc2d08012036f4c000a08276f7000e88803e0801843071314801e0800e21005b00806c08001377d55c8806407b66001d6080121d002ef4837c0800233053604824608003e50cfe1080d2019aac00180e3c04005c08896d100008c800a045330000e09c394001e049a78003c08003c7014fc0801e06775c00423dcc0000660801a7d000cc4801c01dc04012009724d7000024803c0802cb3006da4800e11004800ba0801c810c4c1c802a080008988ac20813008014a1008400801a4a04ac001808acd1d000074802e0802da9004ec0803e0801c8b003254803c08a6f0700004c802e08002570457b080fc08000e3014b68863e1f5adc002808007db0138b48020045d940022,
  0xd0390002208002f92bcf4480240522240012814620000c08002090c5c888072091b6c006e025a18019608029bf0005dc803c08000c50800509022525015e0802543001f188054168940009423c748006201f69400d0080605f0170f48002253690007c06e1d8000e081cc5b00013c80163c22b00020d2319000161e636c00503b116c00760828b550001c8835c3310400250080018d080051700a7a100aa8074fc018008004490071248006021f40001ec21af4001c0859740038085602d0003048028019fec0042297768005a49f89c002c15b89c00885fdd8c00080806887004cc4800a080df69001d588074080f2ff00016080e208060d90081b4802c046a2c000401f5e4007a08000c508000d30179c9003a087842b0000248122080c2ff00265080d008057890253508054080045d004d88823408001e723ac6081927e23040068,
  0x8003fb1de1d8800c0b44d0000a11f7b4006e080c3950075a0806071a9a000463e25b400785482bc001e08005f3010e1880660813b4900030c800c080fe1d0008dc80fcd526dc00900805b49010b54800e9df8d00084080778100123880dc0920d0001a08001b73fd93c81060235b003da07def40028cb3094002403acd4003c04790401823030b8001c08003cb10533080903de5d00006094425d0000248042080de5b0028e08026172e0400660800b2d003aa880a857123802087dcd4800020875c6d000094802208003df157260800e0e2994006a16845000240816d3f0000a8801a090844013808008bd248914801e080091d00284881f20803109029194822e081314d000218800a2475b4005008092bf00736c8010050ff4009c3b33dc008a024498006e093a5c700002c80882332bc002c4b39c4002a,
  0xa9ce0005a02dec400da080f7800460b62bc01b20800ef903b7c8800608044170014a4800c08355ff000154806408052eb02277c80320836895000118829e843c6c00620806209000c3880540834be50001f080280802c87003180805c8988280046170fdc0024080002f08001671426d5003c0800b0353253c80360a2570013e08b348b000024819808c23c500003c80140817b9300260c807c1db34400da03ca90000a08008cb04bc2480b652807000181b682000540800833120968800c080004703e4a08046058a7c0006080035905f9888054087358900012080140807aa1003a1880e4080044f02453084a4312338000a26729400300807885000dec8020080070900431c808208016cf00195080204ce1d000ac0818aff0004f880320803607009ddc833408006fd330a5c8018d04dfc00026d3eb8001801a128000408012b900b820801808000e304a13080201474100024,
  0x801345047460801e09ced4900000c8044081b4a5000244800c08820cf00004c80460316f8004438d9700058080262900270080020806c83003fd4802a0801549012b18805a0635b4000c4e7f54004021f66c0024038e44000e8e6948008482cb7000de08023c500280c810e0805c39000548805a04edb402d6080010101734880be08057a901697484b257e8d8000a080dfc300693c802a0800a8595a2d080240806283015ac8800c081f8c70000f0800c0b32f80048080159b000d68801ad546fc00120277d0006a08016c301d2ec80563d9cd0003ab7e28c000c20457c001e08000e33e4f188026080811d00a00480180b2ba4005a08023ad001138800a3ec16c009c085dd2b000054807a080e68f000848801e08000b308000c10590ed00be0299a00014081fd27000668803a0380c40072080025903036080f20813283001894814a0805215008df8808848a0f8003c,
  0x8286a500046c806452725c002a2a4b48001408168f1000ef0807c080de6d000288800c080003b083400800c08010a308f7a880200800b9b009988801e80a7ac004c2be06c011c080078b34fe8c826a7fd0a801f60800029080012509c54d00500cd098d00000480ee021ea000084c4e1000541539c800cc4940b000600a90d0003c080135d11a958801208001670800301011fd5004c080b807004314800e2a43000016081f385000a44801a0809c9d0029e0801c0800b93016a88805608026050009d480880e7d740072080800b00c94880080888b1d0000588006080068501a5b480240802519000bbc80880958bc00140812b5700044c805a038b580106080899b00039c80428a6ac801ec506130054622f2cc010203b58000560801993000ae4803603bc78001e16636c00220800ceb0096d88048087e7e1000108805008001e7080029500c809007e215c3c002a0804b4900d6a88064,
  0x80077900207c80e6083bff900056881a8080bd1d000fd880780801381003648804e080199905e524806208014bd014cc8802e08006d9061e8480780803c65000e34802608018c1001bb0802a0801e7100083c80180835929000074800a08096c1005478805c08000e908b88080400800593056a00804ac7af0c0474083be0d0001c48054727e040094084b86f00003c8036082c71f000408802408001c117160080020c8a040012509b7800c01bbe4800640800581ae5250800608759a100006c8020078604003408011ef000e94801208000a70291a883720f23f4005a0818ed5001f20800237f5a400280800257006dd48008080340f003e8c80662f947000100310b00032080025908003a900800d0004083a9150002f480260b6d52500000880d89f63f8003c08085630007f0800a044874007e08003cb03e1608036acf62c00567c71b800ee0800107381a2c806e0803103005ef080880801a2f054900834a6818fc000c,
  0x80160909723080067373ac00aa066a10006a08003b30156e48116081179100035081620800d6900169c8358080a80b004374803848131c0006080a2d7004240805808009a90b7ff0805408606d70000a8803c080010f16533080a20811b1500011480b00dde3c00ee028290026c1aeee80070081e0c5001608803208000650f409c8052080003d080006b0b5231001a080016f10006c80480806ca100fa3c800428dd0c003c07a604001e75f3300030080ab4d000cf0800601edec005402a1bc001208001e7011d78800c080018d0b56208080080009d074c20803a080297504227c80f6080143301140081a008030ef000640805e7db5e4002408002cf00fdd480180804d1b0013a4801494ed6c00460d8fa800800801421282f988114090a90000a3a69bc00540804c7301905c80060805e27015858803e19f38400960de94001b60df70c00a205b6d00160080ed3d003330807e,
  0x477e0c003609d9be5000008801e1f760c003408001eb061134812c08022db0318e480080800b1b54f9c481360811167002e80802a476f1c000c093a77300000c806c02bc14008408054b3002244808c622fac017208023e30dd6e8803e08381cd0000ec82da087ea5500004880e6080085f01033c806c08001cd0a679c80760800c0b0697f88138080082100604880741254a0003c1edbc8000c7deab000dc0801669000d9880b608067270010e480100819f3f00063c800c0800dd50087b4803c0802b7b00d8cc800e097748100002080460800eb11278cc801a08001bb7d6c20802266e73c00f6081883b0013b082d808017bf004d0083581373d000080800cbb00f740807e0802c350004fc802e080091d0054a8806c08000df0122d080123f94a400a402236400120dcb80003c083848007002e54800180fd1b800180800083024d088012080b49d000834800c028dc400600801aa70051e4801e,
  0x803acd001d1c8014574bec00220804fcf03be80804e289f740062b0bbe00064065508002a0dff5c003c080178d0c1aac805038147c00540809bb70080b48040080010f080023301e4a5004a2edb30000a10000134a7714802008197c90004848046081683b0014d0806e0803cd1000ee48054bdfd9c0046080e1ef0054c0827008011fb3b3d6082403812a0059a08027770240fc80140801f99000f7c80783254a4000c026684002e08000292f21a080440327e8000c03098000120a162400360800fd90c6d3080280c0ae0002a08010f1047de48062043c18003a080640100030c80260801297058fd88054080035900ed20802a080295d055714804208014b7000de8801c0823bb70001b0805408f298000206e38c001e08005ab2cc09880460800239047a2480e60801d7500097082b80800425023aa080ee0807eb90065ac821e08002592507388004041c4000380a13b00036,
  0x852fc004a1c0468005e080074b03558c800c0896cb3000054803608263cf00013880060241ec0024a5e7cc004e0801ec114c3e8800e0801ecb1034e48042d91c9800c0080091d243b7881200800d5501fcd8802a910ce4004008001d305631c803608000d322a2f8801e1c07c400980b2c640340080321d005d6c82548249b4000408051170002c480121e6b58002008010fd002438802e081e34f0000fc800205ade8004008009eb2775d8804a08294770006748042080049d04cfc0804c1d4a98006608a9f550000cc8084733464003c087266100018c8042037c0800668b5fe400e4088cd401b2138ce0004620415c004a0809ea100afc0803c08042430196a8804802b0e80054080aefd003b50805e1845540020086926b00017c80182d58c4019608018e50e19d880321e256c02b20805a950063b0833c0805399021c6880100800b650070388036,
  0x4000003b67f80c060080692900d8c080620802683002a648088080786d00050480060802c09022e60800e080058197b6a480a00af194010408053f501287481720b284800f20fcb0c0046080010100dbd88192081449100096c826452d934000e080079f04a4a0803c0814c75000298802a613e74009a02af6000e636dd440088080860f00128480302cef8c003e193c280072037114003c01a71c001c08028df000f84807e30f10800540248d00062080a31f00017c80160833cc1000240808008005950148c0801217d82c004608361000b40d4bf800fe081b2f300066480b408004451bedbc80e408000c1021b24802208059b3000c488030035f88002a080e41700015c801a79e9100028176880008c415ca80144080150b015b60831e080011b00d67c81b612ea5800160803e2f006f84800c0801aad014de480240800aab07bda480c602e6200042,
  0x8001a5068684802e08006070045608078080001d08000df72f8d100fc080049335a0188012080e90f001e3c800806722c000408001f30083ac80de0237000072081b9eb000c5480360fb970006c08068d7000618830c08001856a73408018080aa1700beb080c22d88dc000608006c500df00805e0807a2700e3348002084f12700014080220805579005b14809c05dffc004804eb04001438ec4c00060806b95000400803c0823d9b00009881500802593000ae882220826777000dfc807c0806db10005948026089ceb1000020802e03f59400140811d530002b4802208013ed0102a880020800cc760fa0c800409e739d00000c801e01da9001460c544c04fec79bc800c6c7ca2c00122996f8005e60e964001a4f2698000408001071fafa08006a4f76c00182253cc001a0801387080ef0800613b6bc00040801b251185cc804a0800c7329c2488076080bb2d00047480188d50340036,
  0xef0e402ee08036af012410800c17be9800b20801b23001dac8020054f74004801bb74004c080612d002c04801e080ce4d002e50802a08000e307f38c804e20000079b4f00c002030ee4009608116a50019f080120bdc351000004811808014cb00348c80fc081e22f000c6c809602a6480072080011bc3a5fc80f009b1fc004e18db1800260800e09194b648076080095510b840803e35e4a4000c080a76f0006d4802408013bb003c7480340801b31007314805a9dad78003e6c8b84003003f7dc00300805e9f0002ec807e339e30041402ef7800c00c88480004080d2a3004da0809c0800b2905020881d0080e1710008f880186bc6a8000a080046902e25480ba07fc50002405b0680062080274d0089cc805444201c007802fe6c0016080113900f4808030080b3ed0016e080660803a3100d35c8026081753d0013a8801c024450002a080037100717c8020,
  0x801d39044ebc800e22584800061a4b54005877922c00180802f4500066c80507ccc7c004608000651f1400800808052c300983080180800a930523c080044a07780060080526d005ef88042080d171002c4c802a0800fd3001260821e03a8dc023408004810037048022080260f001de8800601f74c007e08001390179708006080571f0005dc80180835b0d00078c80609d119c014008ecf4d000014810c082065d00054c8020080027716095481600803c8900089482a6d4733000140810fa3001ec8800abd03e4000e0315f8001e07b34400300837c390000748082441fa8003801d3380018b09ae8002836c558005a4fb7d401f4081762d00050c82c803c15c00804f6b140034085be61000084807e080004708001393e1e59000e58f45400361643500054030a1800281bcc48003c6f0420003c1cd3b8004e0804735023c948170,
  0x80b25b0007c88090024eb8000e02df04000c0b024c005424781c00101bef64001a080005908000fb0594e90028210b88002a27213c00322cde00000602842c0004041a0c003008058a900fa14800e78d3d0001208006230233b4800c0800ddb011f8c80100801ecb0fb25c80a2080d96d005610801e0800755002a84866e080139d09f9688310080040f0d4e08806204e0340066107c38001208007730079f48004080064900d3ec8044081eb6b00007c80101867ec001e0801a6b004668801a4e566c0040081fdad0005f4800e08088510012588052019e3c0038084d579000064803a482520002008000e90272e0802812615000263b89940054154dec010c08007b50c6cb48012085d3d70000608060080001d080017b1141e10062568144005208000610800067a07a7904b8081589f00021882b2aa725c000a080260b0010508002091fc1100002c80280a93d40024,
  0x80035b01de2c800e6830480048080a7150005c8800c0938a8b000020803a6de534000c435b940002080292101d530804602a56400080214fc003a060180000e085705900011c81325c6c0000aea3c42c008208217f10004208302031c4c002e080069d02f9408012080287500fb648078080f605000bc48074088401300004c8024081f72d00024480300635440052080026502bae880180806e77008cb88374081140b00092081380800eb1001090803c2f5fa800760815db700168c800c0800af10093e4801808346c000e08003c700f0f880d60801619004b9c80300802a730b7624801201d2080024080161305f3d08044080bfe30008a880120800e4b016e2c80460800907002508801e237954000212dd48002a08509390000a4805a34379000402cebf0002a768c0c01b809fb08300001482204b510c0170080092357e9fc846c1ca70c003047244c00de,
  0x80024b6bcb6c801c080c7a50001a4808c0800cf10657ac80fa0801849001ab88012bf8314001e029688000c080079d0f6900814a0606e400200809cfd00f7f4808a08030fd001748804e080014b00f2a4800a03fd3800d20801073012c5480360801b9d125cb8810a18052c00b80835d9d000504801e03e2080026080007f02829481080845d6f0002d481fe0fd3c001140803a310481e8808208020fb14cf9480aa046b40005808012c1128a30805c279098003008006bb07f678800a08072d9004fd4805a04d55000140813b2b001eb88034080002b0e1960805a08005ad12834c803c080025f90126c80660e0e38003c080a0c90001b0801408002b30061e880823f99e4032cbdd33400100799140002023a58003a08526e100012c812c0806a93008dcc8110034ff4011802240400f808009fd14d6c482d00819b2300139c8046080052f01dd30800c0801807013c08800c32f6a0001e,
  0x800d0f444c9c8008080e32900043c808808024f7001104800808001c108003fb01135500763c618000720800c73002874802c08003cb19a614805a10f85000240801813013c28800408006cd0069c080cc0800871139b48801405f3800006b3cbc4000a28b8a0004a08011d70026b480b41284a40172080023b0067808552075eac00260a0010d000010808403e2e8007e08d25c00368d632000400773a0005408e638001a0800409005e84800a292470004a1059ec005208001010be5a881700806ff7002e888006080013d024ac4802e48537000380664400004080214102854880140800a75001e70808803a980008c08f46d90000288036080097700568c801c08078fb00252c807a0800233051bb0804c080146f00ac0880da08098e30009f481fe56e14800f608000e308c1dc81da863398001033fac800360806c5f016f7480863b7df0011808008ad00c9608032,
  0x8023bf026918801286ceb4002a080060d003da0801c08008c3005118802a08002e703104480141a83240010548bbc000208ab38002a04e63400d2080004908000fb04f99100d0080127102c3d08030081f35d00027080cea9cde400061c220800b4300ac00432080629b00047c80100920f4003608014990329d080ea4292dc0038082998100029c8090088add30000c482d0278ee4009008001017144b4800a1ddc4800142208b0001c2064a80012284a6c000e0256a80016c643ec001808005ab063f3c80320800b7b022c488004168d5000960834681000054808460b1cc00140cfdf400400801d1b06d8b480fc081957900201c812608071ef000510821208012b339511c8006080737f000820803c08002d7063998801c4460d00018695d00004208007cd024aec805448074401f20bc43000260806085004c9c82284b3c1400dc,
  0xb23b400a6080101f29ef50801e51a7ac001803108c0030081466500051c8024087536b00005481c208012cd01ada881267b9834018628b0000030080032b84daa0800e08d2a4004e0d6558000a080445100072c8042417870008c080006d498088800608006c5042a9c803008007e11c5d3c8006ba2540001638d18c00aa200bc00090080014b00e86080109eca00000e0ccd5400365bd398002a0807bb300521c800a08007f76e6c70820c0801343005c7886f408040a90003f0805a03198c009281d738001c01fb0000140ac61b9000008801608010251226f4803004817400d808008cb01a6c4800e08014750185808004ae250800307568b80032080358f016cc48048080218501049c8012822d00000a03afd4003208003fd032e888040810b58002c4667f0004601b9e4002408002bd08003ad0099e5001a08024050020088048,
  0x8011ef001c70805420acc800100bd0d8000c0800727003db08080080001d0c8e108016445bcc00120800b9307134080120800a670f15fc802cd85bdc008a0c869000340800577150498803808014cb0e8bc88046080082302d57c802c2f11fc001c0877c2d0000b480800290b400840801d6900b66c80c60690e801720455f40036080eeab000af8809c0800cf702e020815001d28000081de790002ad51004003a080001d0800049a15f99004208009d91b91d482469fa6c8029c0800b6f021da0820a08007b53a0214801808463b50000c4800a0328f8002c09fee750000108010063ff000540800071080022304b979000e080088303553c800c08058bd000a0c803a48894000b608000a71c41f4805a3326e00060080008b0800107039621003406a1b8000c080de4f000360801a600d9c009a08005950081a880423cec7c02d808022ed00275c81a815173400140245240048,
  0x8001510800481010dbd028808003b301351c81180800241010dac809e46c12000942aa608001e206844002408007cd00237c80aa0800e590f30e0801e087713d000134807208000b508002bd0c69410052397e0c003c0801a870010a480180805bc90012b48036080015b08002330199c900140801369013520801e08001c9080067f00dce502f42da684014a0803d3f009338802208021dd0024b4806008006f12a7494805a0912b650000308030080568f008e50801e093ccf300000c80a808010c100173482a82760dc00a2080547100ad50807808011d1095680808278afa4006015ea840002080305b0a520880460cb994007803a5fc002a038718007428d900001803f3500006081dfc00542692ac0016c88ad00006081c5ad00012c808a08055b7019c5080f61feb64017c0cc93b7000004816c40000034f1dc4c0720c2fd000062ad434007a219170000a0808491000924851ea54a600078,
  0x206dbc02ca3ba968034c4d2500029603bc6c0058080010f370f4480300800d2d67481480180805921003c9c800e191318005408041770116f0801e08003d70219748016080021d080022d0288a9003669fdec000e135da0001c08006f7761448809608007bb02781c802608017cb004a90804808046b1006c20800a0800fad061ecc80a808003a106d734803c0801c3300c2648122080006d080007106bd810054da606800300ef678004e09f5a400460279f000480800aab0065408200081ad3b000ec080f003022000520800eed0022148042080029308002a102bdb9003c0fa8c000e00809ebf0005808024113fc8001e114734002a080410b000a888114081749700068081cc024f48023c0800985009f10802208003050187d48068080035f019cf4800a0800ce3001a88805a080954b010e8480560800d03005e48801e0801181008b1c8082090468004e08015c50358bc800c080062b00b6dc808a08057a101e7208002,
  0x8130ff0008d0801409687800520800a2100920480148fbc5400160800bf501f1708006080014b0d6f8c8014080047f1aa2cc80cc15fdb4013e772b58003a204d4400140800cb900b69c800417784c006c0800745400bb4800e08335b70000b0805808000111eae00800608004cf054f3c80b4080045d015a4480aeb4ae3000bc08001af042298802806f5b8028808019a310069881a6080451300a99c80ac0800d795bb72c835a07cb00000e03a0b400183d48f4009a080075526028080c008000f1022e00c024151c380018751938000805aec80084029710001c0836b8007459f210001e081044500013c8010083555b00036c802408002f50175d48080236e94000601fb20009697f7240012080084115e650800cca2b4800226aaf3400140be0e4000c08001f31b59a4807029dedc00800801fff0101bc8012081fb910013f08042,
  0x800c3128b7ec80e43cf41400249781bc002c080281f0212e480301f0b440022a577b8001a080a9a30007e4801675c64800080803f91019078805e09fbc400440802195004c84802e080bc77003648800c080002907e54080aa052d3c01c008001751130948056080018d01894081080801e0700667080480bbb2006660816b4100012480a60809b93003828803c0800d552bf710801a08008ad0130c4801cc026c4007808005bf0735e4805608001bb03af78801c07077000c002ebf0004a080a05b000364800627311000222272bc001a27ed9800420800371004204801c080016f080023300b4e5008c0749a400243e19c4004c08901c000c055eb4001e1000025d24c50804e39b5d4018608005e717e698830208061c900503c80ae0801d95006b9882760803be1000d1c8126080033b039470802a0800af10287448022025ab8001e1e699c0012b221f80024,
  0x6aba90002808440510000c0800808079cd0003708058080016f29f58080424e27cc00320800de5001e3880460803f8b03c93c802c0ba0ac01da4db00002400846693000080802808008bf10929080020801bbf0c13f48004298f2c004208005a72bb7e0806e03c9740040080045d00ab6c80240801655003354808cbbc4fc00825d73200012cb1da4002a0803c4f0116e880d401e1c003b808311bf0001b080780804e190028e08018032070001a0e782c0006080181d1a3830803a02fe44006e080685d00076080160800bb70a797c8018082f543000054803808056b1000604806604b33800940800049080026907602101020801fd301e864803e080006508e8a0819008001b7dc104081bc0800347006318803008c8353000048803c077df000206dcc10001205390c002a0801c7300bcd880cc0800c251607208142080066500452480fc080305b00066c8278112f6400880801a050020948018,
  0x25e9dc00120b6ca6f000008801608015f7022254802c080109d0108f480640800db7001a4c800e080788b000970802801cc2000560e4724003a0804fdb00630080b017a62000b8cc31b0007a883784003008007571257ec80b2080654d01033880260e9a1400640800e3b05cbbc80240800dd5001bfc8024b3487c001432a884034c08002b3080033b006dd5012252d9f0001c054558002a08d3d3900006c80240b35740012080008b08002570ba859001811dc18004408004433d86a0803c0805dc10078c880402cba88010a021c14017e080033d1f1f88835c115ea000060d007c0028080bea9007fec800e0800107701d28801008013870c97688024080017f00af8080440836a0900077880427f8854002a0800989016b2080460823e910001a4810e081e33b0000788044314ff000400800a2190d41080da08092ab00024480280802b99087b04806c081995500009c82ea086d6b10000408198,
  0x8000ef0800101108219005a5149c400eebd7de800c20f9c4c00640803c6b0011dc804408088fd00d99482f80800685006a2c8008080026902e424800a0801e01000a20801809226cb00003080d20805b1900053480380a3ae400364324900282080a099001a8c807843e3140054080616f00025c80d205317000400802849016c50808408cd1ad00001880241b13e0005a080006d1139c4801209a968001e0716640054098199d000024800c0801a7b0015fc8036080d631000f6080024da9a4000a0801db70d7a7880f01bea18000201abc40042020320002a08008331da484803a0801b5500349880660dce24001808006df0b5854803c50cacc001aaa11d00052a6abec032a080017b17125880c80c73d80030103178004e08143cb000134805208002a50511f8808408011450b82008044080052708aef882800769f802d8080c4c9000aa8801008482110001f88056,
  0xced200186080456100073c81da08922ff000020801c14a528003c110850015e6f9244021a105fc00126bb5e94001a1706c0004203efec000a0803d73000558806c6eea700002081d453000284800491f9bc000c0246e4001e0800a6f0a8750803e080224b00443c808804a24400240458ac00180800dc70024b4805408003d700c9b480c604f6c8012e080e5cf000734804608acd2f00003081d60805399000fa4807e080079f95ca38803c0397d000a0c96270003808002ef209c80812a29b43400bc2533340018a30ccc02bc12f9540114080e2ff0003fc810e808428000c0652500026080296f02411c8012080017f08001cd02eb4100280800ec303c330801e080144d11958c80144347a4006604204000ae0803b030566fc801831a134001608001eb00c378800c090390003ebaff44007e0abfb800f0,
  0x4aa24c002c0801e2f000bbc801e126e3800360b5ad40024080028d78b0d480280807bc7006dbc807a080a1ab00e3808030,
]

theorem S0 : RSFrame.seg 52065388000000 52065388997770 0x410400000114504114105115101144555555014455145105145515555144155545114144555145144515551154555545155155145151145115555545105545155105144555155515555155551555105545155555545145545554145155155455555515145555555144555145515145145155555155155545555555515055555541145555555145155145155555554155545115555144151545515155155451555155545554155555155545555155555555555555555555555555545545555155155555155545105555555555155555555555555555145555555155555155555555555555555555555555555545555545555555555555155555554555155555555555515555155555545155555145555555515555515555555555555555555555555555555555545555515555551545155555555515555155555555545555555555555155555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065387991808 0x0 D0 7554 = true := by decide +kernel

theorem F : RSFrame.finOK 52065388000000 52065389000000 52065388997770 0x410400000114504114105115101144555555014455145105145515555144155545114144555145144515551154555545155155145151145115555545105545155105144555155515555155551555105545155555545145545554145155155455555515145555555144555145515145145155555155155545555555515055555541145555555145155145155555554155545115555144151545515155155451555155545554155555155545555155555555555555555555555555545545555155155555155545105555555555155555555555555555145555555155555155555555555555555555555555555545555545555555555555155555554555155555555555515555155555545155555145555555515555515555555555555555555555555555555555545555515555551545155555555515555155555555545555555555555155555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065388 * 1000000 ≤ n → n < 52065389 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065388000000 52065387991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065388 <= b) (hhi : b < 52065389) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065388 52065389 RSData.cov b hb hlo hhi
