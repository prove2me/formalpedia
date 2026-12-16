-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999991
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:53.241959+00:00
-- url     : https://prove2.me/submissions/7e8ad5cd-b27b-4f3e-a04a-4d89f8155a2b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999991. Every even n in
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
  0x802b7b04a92883bcb2808000a607cbfc00140b025400589133140008080832100ed1c801e080569b00ca3080fc2981080028b7ff7800140801b590171a0811ecb34fc0072172380002a3eb65c00060803c4f029220802a08001df08003550417fd00141435f40012081013300028081380821bff0000b0808801b6000032020ce400040a758bd00000c800212c9d005b8a56ee0000408002e75873b880c0100003509cf788038081263b0042b881420803b230087848042c2dea000c02fbf2000302304c000022ae054003c080024100995c8022081c433000d80800e080021d07d8f4801e082b50d00006880225eb6e400500802a0100484c801208001a500a460804608027a70105cc80b660e78800240800c892308a0802e8fbf44001802511c003804943c0072d7ef00007008001510682e0801414acf8013009e77ed0000189510,
  0xba000c0056af56b8004e0c865c05860854c05000210805aa4d0cc004408664ab000064800c0802ccf011a4c8006737c9000b40a286800185bea48005203377400860800c0b02df68809a080d42700276c80060335280048080083300e8f8801e080d4ab000ce4800804f61c0006091002f00004080240800449197468805a01ffcc001e0330b8006c323b70000401cf38006c080046943995083de0800a61032eec829404446c00b60802c81001600801206dccc00d008d788700005480b408036cd05859c802a08010fd24f180801e080285100083480020800da31636c0802408033f1003518807805d50800427ed564001e907b8800404eb6b8003c08010030f6ff080420f74c4009e0867a99000070804225d3ec000408012230836f4806e3d233800160801fe706ea0c801406c104003c0b3ffc0012081439500021880a0,
  0xb8448037e082142d000b5c80760804717000510802608002bd0e603c805208011e71e5e808006553824001e0373080006a191e40008080017565d11c806601b1d0008a08e718d00001c800a227da8003008020290441d880540f0c60006cd44468001208002c58ed244800c024c5400420ccc48003c0804eb500111080028ba98400040800c250090e4801208001f71534e080240847d530001c88108178a8801f4080020930e3e0817a08014330373fc84440bf1d40016080003b080010720aa6900440803bd702bc3080460d35b4016e080389907abf88068473e78004c0801f4906672080180803ee105bf50801241da5c004408001bb00cf34801e02a278001624354c001478f8d4002a485b6000520806673009c3c802c776614003403af5c006e084b20001e08787e500008c811808000591e1374816808012b5015dec8162377be0001e,
  0x80076d00533c804809f09fd00001480b208002ef007500807e0824ecb00006c807e08003473eec98800808000c108000d30a48190006204f1c00300800b990026bc808a389848008e0800737022f44805608000f1080016101d5f1001608016f91f3e0c80120805b2b0233a0802c080e9e70002c8800c10049000305e08b0004e0806d5d0006a4802208005779be05080b0335810017a1f5b9c013c0ee4ac01f208053db00090082f4138858012e84ee6400700800c2f0043ec800c2e722c006201a500003cbd9c88004e11272c001812511c000408000fb048d7480200234ec003a080ff8b000300805c046028005e081c98d00011480a4b6f2fc00160800151015b588008c47668000a2280cc002a081e67f000d2080140800503929b18802a14068c00240803a790035ec820408006c5096664826a0428000124030fd8000805eb98006008077e10045988048,
  0xa42c5c003225a2d800481656880016044b2c004a1118f800040834357000480801a080d951001d84807808005ab07b064802e080014b050100802c0c00b80016093fbe900003c8002080064d003338807803dad8006c0842bcf000190804e0813af500038c801e0808df5001f28807264accc000a080148d000ea08026080461300049c808a0811a5f000980808e08076210005dc803e085669300012882a608009fd398a8c8364080543700084c801e0800a7b005ce8800e3215e40034080a2950068f480ba0800a3d0088e080120abf8bf00000c805c080124700dcb480ca08000950d6c508014029788002808004d5a2a66880260873e7f00006480840805c89000394800a4b6930003c1642c801740802f41004c50804208001df6bc48480843aca94008cc5084c000602d4c0005a37fd54008897fbb400bc0801e9518a1fc81c808007d30342bc81ea0824b3300012081bc9dfc68001a,
  0x88eeaf00005480065244300006180a74000c11f2440012080001728d2c8801208002a10243b4804208000c106af80805008003a1040760805808058d503027080429fc204002a0a88b800300cd0080056080089f0046e480cc06a42400220800f0d0061b0803208001f301259c82465ff48003780c2590001e080422301850c801008006a1017d6c80600f261c006221bcb0000c1bc638006407635000ce7c0cf4001cdd1aec01100802065010cfc807808029230324c4818402ba4c00904cf974001e0800e75002c58801a7f15dc00160800e271b4e788048084ab6d000048802a0800dc900291c804208023a7000b40800808005d50a71d0800601fd44002e083b84b000078805a08022bd03599480b408d6e402640e20d4047a08155f30001b08024074238001408026ef00b800801e081cc9d0000f48036080134300c308801e08000a334f5ac8070,
  0x118cf0010008006bb04a1f0805008004a3007d50801c08004eb07f428804a082106d0015648024781f4c000a0800cbb0c61688014081cb71000220800c458fa8001618ec940008090165f000014802282d71800fe080184d0057ac80d60808a790046208134080284904436880e463c070011e0800a1399c08483021336f0002e0800b2935d9b4802a08006cd004bc08014080671300b308803c2ac2600058080029508002e3005cd100e405005801f80821e83000498800c2b51e0003251256c00183f7cb400240800e2702320c8006042bf8008211bc14008617556800603f6b78003a8e665c002aa1dba000960e50ec007a066100007808015bb0027d085ee81518c004608155930005288008080023b00b7f8802e0802ec3017db4805408273470009fc80564510880180526928000c055e100016ca7214000c0ac212f00000c8108,
  0x807087002afc8048267b04001208002650db6308174080230b005898808a0801ec102ffc4800206739000580812713003ae0800c080016101a838801808002f902f0288038d1d8c8000c08d190003a4d259c00fe08001af059a2080280810f00072b3eb3c0042878e98001404fdc0008808175eb0015908030080049d006b1080b0869b700522080982f00ae1c800a199bd8006806cf58003c6cdd50009c2b4138003408001c90a203080260885bb900012481aa080296f00fe50803a420da400380805071000a1c801036d14c000608001e70800283056b81004e0271a400848105c4003e082097500016081243a831800260419a4001601a0a00012080067f004b9c8008ace0a4004608051710169e0800808017770a8010804051da70014a0800125396bac811408000b304dbbc808403e1fc00d408003cb020b4c82380681b401b2,
  0x8004d50b002880064b75e4003608071870021f08012083c5ef00024c8066080366d057540801a080069d00bc0c801c08002cf5561c48018095544f00000c804808000fb0be74c807208072a3001350806e080352d00e78c8004048bf4000c5258340024080d603000a14827009bd65d00000c817a08007c90d0b78815008029230024d8803801fbe800dc0818bef000150804a90413c005408007cd03c28480640803191016d4c8062081741d0000c880961c94cc001c0aa2ec000c08079d900747c802a0801fa50125588044080011908001990f50510030119a1000360800ad900cb14806c0afb0401b008002c505c5cc80a804e05c0016080c36500075080501d2c9000c00ad5f0004202e66c005808004c74a160c800230ddd800160804be5008604804401c19c05160c06f8000624a1840042081dbbb0000e880400802353014f58800c2a6390001e13d27400480807eeb0071c48060,
  0x4f043c005e061aa0001e08003fb00606c8068122f0c0024080eb6f00184480cc032204001eb371b800660a0fc400cc40341402b20ad95000be0800c9d0013a480742fb054002e080e59300159080360818a430007d4803608006df3ed018801a08013f318907c80c408b9bed00003c802c08243bb0006ac8022080417701c440803608002930800313008c7d0042080021d0800607007771021808a29fd000020824002e22000a008146c50001e0803008001fd0800745009901009c080ca8d0004f88060356628003247bf6c003a080289f0a4250804a035be4003a2327880018a990c8001a08181a90003d4800a1284f0004a034e74002e08afc0005a0374c4003001e39c00aab0951800060800493004774803a1b7f68004e742764000e1a25e0004e08005ad00461c803001d2cc00346e325c009856c89400d208072cd002b1880a0,
  0x802329000f20801c0800871005028808c8c61d000760802da103114c8104ab928400460802903023b50801808000c7058aa080060800e8f09b55c80660c631800780800065080017504f219002c08000d3012940801004c4a00030080010d055440803208080f5006adc80720800a490d40c8802e080017f00e964803208036d1000b98804657dbfc007a064f28000a08d127f00003c819279aa00000c11e008004408000bf013220801e0b6d040060080011908001250ad8fd006003922c01120800c5f0b1480816e176c1c02e2044d6000a208700b10001d48032080158f07dae88036080a6ab0016f48004037464002608001c104b84880540800d810020b081d2ddb04401040f2c7400ee06cd08001808003a11fd1188050643b080024080017f08003f1014271002e0a424400081f508c00c401f74c000e08003770171e08028165db0003216898c003a08006cd00c648800e,
  0x2c05600048080098940a9f080280399c000a80800107080013301fef1014a080011908001f704fd9500200359b4000c080063d017cbc81fc08000f11a75dc842002ea34002408019c7002004800e04b15800c40819bb500036080ce08006854ff72c805a0801b4f002350806c0266f80072c787e400420802185000a10803682955c004e080438b011878805ec2373c00320c3fe80006410a640004084db3f0003e480060ae67800480df0080020038fd800300805ced0151788012082550500071c803010cc54000c08020a1001d2480ca08019fd000d08800217218c003639cd78002e0bae34008c677704003c085b5cb00007c808a080004308001612fb9290010266c280054080b647000b10806e2fc624002471779c0024b81a440006081596700188880c008023a7018d2883729fff0403004d61f400420800337224c30800a080b56f000aec800e,
  0x509a60004450a568000c080adf3001cc0807650c8a402f00893b4004808006111cc364820a0857ca30000b081680816e5b000680806c0801231021328808e1364340044085eb7f00014c801e080061f014468801c0800e17014eb0800c080021d080044901b22900085c57d8001608368810000548012080227503cf7880ae080af13003f24809202ee2800480825a6500068880d00801b9d006888810408054b3000320808e08006493cba848056253888012428000034fcef0c0a250d63c008c4d6c5c004c080133700a77c800c048c9c009e0c3d28017e08028bb002454805c0d1d4c00e208002e301fe9080060802ce9005bbc812204ae400018a35ef002320800c5b0d9e54804a091cd801de080972b0001d4809e08006490d66a081fc0501a80084068e20000c080178d000c18805c0819c370010f0801e0943cef00001c803ccc8a04001e0801d4b003760804030cc600020,
  0x80007f080009d5e6f2900ca08002ab06452480500ad024008e0801a17009ca88164085dd15000050803c0a7af8061c0816df3000120803cce26f8003808001af223e688054080023b032030800a08a4a40008908d34002810ef6c008a080089b1ea57880140805abb002260805a08ccf23000014806608035710011208010080f35900030080240808cdd000fa8800802922800dc28d790001208041bf003534800c09105cf0000248002054d10005e50ec8c00a4080349d0039c4811e55173002480842a970000e082aa051e4c004e0800397025b9081aa080277f00912c803c080160727e8d4800c08b174500003c800205c76800120813b1f0002e4800a0800cbb04a3d0807ab2ffe4001e0816711000c2080122aa3b4000a080249b000bb880144bdfc0002808002690199b0815c080b2490011b880ea04857c007e0807825005d1880420801b83000d8c800ed9c65800061b953c002e,
  0x814ec70006b4804a080016f00b350802e080093573db8c80060800dab0e9da8808a08000592f7dec802608010fd0014c880820800aab00ca4481ca080221b033530800a080134900213c800605c010001a080d2c001c0801093051a4480180800d3f0050348006080156b0271f8809c080195b001230805408001510591a880983e9ba80012080033700acac803c0a78cc0010033fe4002408005b301a004802a081362700024080c8080030501c1f0801e080037328a2cc80120cfa300058080856f00d5608218672170002e0802573002274806e080044500444885260800251077b4480ec04055c002e08008050171d8802abe0fec00800800dc90194ec80280686dc000208016b5002150808808004c7635700801a080496d00046480120b46e8001205b2ac0084312a6c001c080bec002c022d0c00460800043128ca0803c08009ef1def68807e6c2514006235a6f800b80812b570008288008,
  0x13ba50005c081eeef001598800c0801c090328a08010070440006e08003a109964c80fa27dcb0001e0801877003e94800209b100300001080280835f8d000060801eccb25c000c5fa174001209f386b0000188026039134004e080748d011600809a1dc934003804ced4003c080043f164f3c80060817455001b9880c40804d81005eb08014080169711b2c887d4080035f004280805a0369ec003c0809b9f003364805826c964002a080068565823080187c9aa00002080006125644480160800c5b0227d080060814cd1001254802008003fb161d2c80340803db50032c48056acf37000220eb6d400081c2cbc003a0800a63090618800c081d34b0013b0805a0b2a34002015f88c001e0801df9001480807008003474fabe0806807a0b0000a08005e724984c806601a6d0001808002571f7040801801a9100050b5a5300004182868003c08647a50001508006,
  0x3bfc4008009c26c00360835c110005b0801c0803c1f06ad8880720800ed55b968c802c1bccbc00180a26dc00580b2f5c017608005bf01de3081a4035248003a0800a7f0fe61c80420311700006080015b0229ec80060802683000d98806211b31c02d008020ed000df481ec2cc20c02100e7d3c000408a56400240a1ea4000e05a710003c080b69b00029880160801eef0082a4803c279f54001203ed90000c8470f80072094cd400060a93c8000e0e55bc00420806409001f2880ae080102b02737480400800e3547b194803c0800623003bdc80f2080058100421080f471f508000608e6e7b000024803c0800107022c5c80120813d33000ae0800803e35000580802abb0100208042080035b0f7cbc82cc03055c04783f8dfc003c080026500a14c805068be5c001e0800185056bc0805e08004cf8b51a480020800a8548f8008028,
  0x5c93b000780800e3b0038e0805e27960c0008032ee40060081cd410001c48028a8989400660855480002039f4c0042080df130001f0800a08016190072b480600d4304002c22d17c007c0b7a1400da080074500291882ee0804fcf00fba481ce0817cb70005e0806a0802e1f00117c8038080c8290002248012187358001c080006502a3008030080359b0016e0800e269f5c001c080397d025a9480120800a85004608802407b8a0005a080012502f34c809e1857d0011801e24001c4084be93000038801868349800160817c2f0000b4802a082ba8f00097881ac10002770f19f0809a0807bc70020f4801e0a704003bc2362e80030080023b1833b8804c0800b89053af0813e080043f67e324801e03571800022ff5540012080078b007010805808000ad02bd40803e08008c399b86480640800dd30027fc812c080180700228c80aa082109700035080240807f870002388016,
  0x35c5400040800a81448404809808009770c39c4801c0817c150002f4800c08000e9066abc8030d89b4c00061c0ec000680801c81012b3080180802c3905a940803a035d54013a081ec7f0000f880ee08b5fc010e08001e709d86080921d6054006a0800b650020b8806c98df9000ba08001b108a234802a088e7800080838dad0006088016080071374753480802274c401320b3918015c099670012c0ad2f390000088070080026b0874088024080003b08000fb0dbc91003e374324000c08001c10ada7480821af6e8001801da78003e74ed0c01060810c9f0020a080b0091517100004080d8080222b003eb081ae0800c5b0c16d480720800ce5081b10803c08047cb02b2d88168731118001a6086bc004c0825f750000b48008039d0c00104a2c4400d828968c0020032ecc03b40a8a0c00460de0a80030080107b013cc8802a0c61740032,
  0x8022db02ecec80ea0943b0011404321800f615983400440633c4005408001bb08007eb00ad8d008a35879800480801d090007b88024080031301840080060829e1500009480be097a293000018809e080f961000fa483120c8e58022011c868002aabb0ac0042531600002a0265740012ab547800260528ac001806cf04005a65ff98001608018eb0025a4808a084342300028880620aee84007008001eb23d1a4808cae4dfc00c0080766300075481ae0801625020e808056080f01d00067c80820802e2d00c210800213519400060808189000440800454fb5800120835a7100012c804e8ad54800200a98f8005e063fe401b8182f8403baa93e8801bc5cd8e0010c08001f7017d1880180acb78003060f91800141fe650009c080045d33de58800408003a10174f0805a61f02c00800801021024af48054,
  0x8000a30165a8803e0804bb501a14c802408020c500a42c807c0c363c007e03f990009c080006b0e566880360825c7b00015c81a608000b3080013d0be9610054054ea80172076be4011c0a60ac0034080002b1507d4800808030fb00258480220801835017be0805008059e3000e8081a20801d41079824801e25da00005008002f508007790069a100f00bf680021608178030000a4808a0816aff0001c0801208006d306c944810c080a60300c024803648c31800480820a4d0005b880b408008e10028e08072081cc03000414800608003012eb9f0803c09f708000e080015d046aa4803c0803703001b8c806021d63400360803d9d005d58819e43692400e2080b7d300013881dac729fc00c6180002b925ab8812c08012371087e081a6182a6400160805f9500a9f8800e2e9544000c080035900add480641b554401101ffbac002808046a9000ef480080931eb7000014807c086ab7700018c805608013930157e88022,
  0x9e61c007a09b680004008000b54cbf00807a087ab6700008c81b64b9620004c083c1ab0002e88062243c140228042d6c001e0b46355000008803a1b7f14002a080021d0327908024080017f03e8c88090c2d978003608002bd0347dc80f208236ed000208801c0800f29046800803c08365c30007988018084560d0002b8807e0470c400660800107018150804a0800fb301118c80580800fbb003c9c80e608276f700008081fc08005b300bb088044080038f010600800408002dd031608801a0800cf100200c810e08106af000298811808df0a5000048801e08006cd00879c80240800a6100c924800e0560980028561a98009808000d308002ef01c779028008001e7080076d007e190050661a9801420843fc014c080253d049184800408001cd01c1ac80240800d1320c18480900800a6f0b47d4814c08003d70060f4808e3cd8780078080013d0145988008080085d003598808a8881e400281645ec0038080694900052c802e,
  0x59de4c00cc19e6e40254080891b0034cc839c0800199080031d00956d007803d03c001c0800137042dec805caae5440046080c92f0016e0800608001191735d4816e080078d01a208801a01fedc004608013c30046c8804e08011a118e934813203901800060800a31014514804e08003f10461d08042023d3c002c0f81f400520800059182c70800e08034a5003b2c802e230028002c0801c2b1dbe80807c07f6c80056c71b1c003608004cd026b9080107133d0004e080061104f6d4803808003a10428fc83ac01a5d4010a0800a7f00d2b880e208169e1000a1482101444a400020836fd9000050807c1ad108008c2a00e0001c0800581014628802608001d3011d8c80a008076c300074480020800a13003d488064167c10004e0211ec002004532c0024080a38700083c80360800329cd13c0804e9ce384000c08003552f393c80780e23e40034086d17700009c8120,
  0x80122b0840b0802808004550550e080300800a61028380801a0854f35000034806a1416d8003008003775b68488032126634008e637998007e02a1d400c20a2e7750000088006080018d08001af07f6ad0190029f7c004a0343d80012b61bfc001008058df0002ac805a08515d70001208162024b4c0048cd695c062608118e50004c0800608004bd0093ac80586f996c002a2a3570003608000e301b714800608993170000d880080803b45018cc8802808004cd26c658803c080011b0ec7608024a71708002a085b7f30001a4805a0800133501db0803e080bfcf009d4c801e08003f10511d8802a0800f47222fdc800608006fb005de8803c08528e900028080a81414700024084ffed0002c880b20800ce319704c806207594000300802a250257e0809a33feac0032046498000603095c00180804bbf0003f4801608002390387608024080028701b2888018139128006803fbf8000a,
  0x211d0001204cf54001c0800989105e1c807207a7f00024080843b010f08806608361150005dc804408005fb08007b5004545000408054550006fc80300818fdf000924805418972c00060803581001ab88030427608001e080015d07115481aa08028bd02cce881f473f700006419c6c8004a080913d000344801608000f1127848801e583b6c00c60806a7500135080140800251006268808402be80001618a1c4001e08024d702b488800c4a160000800806c67007900802a0dc534001c08012370018b480440832353000154800408000ad08002ef05e5b50090a4733c002c068f0c010002082c014c080b43d003fac81080807ced010b7480b40324940268080ace10024cc8266080011b05d1408012080476f0085dc803a879df8000e08002b300e824804c2d549c003606112800249a68c000502775e001605db160001e0d64c40026114c980054,
  0x3dbe50009a0801ebb00351c803c08003d10b3f34806e08024f500ce38802405d580004c0820dc10007088018140dd802940806f2f00c57080c8c2b100003c868f28002e05fab4007a080119b0056a880106d5d3800de1e24cc0002070c48002808963dd000018812008010b1022c6881741cb5a0010a0be4bc01780800c950045b480ead21128001a0813969000b2480220878739000090800e0d2634002a0804f85004ea0800601a57c0016140e680102bdbc9400020d526001960a2af4d00000c800e08010a53adc38808a080013d0abeb48190080321707adb4802a08009232ad7708182080af27002014801e0a595000340801ff30019c8803608000b3027d8c8090062a540048080023309d56c80ae0890f2b000030812808033b9016b2080720807e550009ac8096093e103000010800437099800482a6e5800020eb6ac030008450490000648192,
  0x18cf3c00680841e9d0000f48052112e78006204b16c000a08009ad09cd50808a1f692c000e031de0007e21f6ec0034082b5410005948014075a0c006a1f6b0000900800175080085100a921000608014a1000d44804a0cca400030025b20005a0991c4006467a5d400ea080109300225081c8080060dd3c20083860801021229d24806a0800a9901b2a080d80867c7b000030804e0ca0740030de1df400bc0800943019bdc809c080087100eabc80060723f8002a025d840006080599f0035a8804633ac14001a0801c9906d5c88130042e88003eaac9a4003608016971b1eb0803c080658f000358804008171df000798800201cad4005401e6d4021a01d5c801dc0802501001640805e0251f4005c5a9cd4001c096a123000024802a080013707f5c08008081af8d000c10804e3ad84c00e412a6340072057638000c,
  0x2d3950001664bdec000e6598d800060b54b4000a08009e3191ce8800808141c5000508807c0800b89105000802008010bb0db64080040800481080074f005bf900148cd710002808012790cb940800e0800f0b0012f4802a08008150379d0800a0a7f3400a4021b0c00040813fed00186c803802dbec008408008cb02b7b480c604a8d8002235a63c00da3fc9b00046080004337e72c84100bc14c00a208002870a5380833c080006b0753c88046086deef0001a4807209ffcf900001880e04a35d8000a0800d79003c84802a08005952f6250803c08c5b09000078802a73335c0012080631d00ac808036082bf010000cc8014080008b0437e480180804b6d0016c480180836f2b0007b4802e08392530001b080f60811b6f00078c8062080943f008f8080424777c400421033e800fa053c34014008001cf13275481e61152880190ba0798004e03efac0038080e65700047c8298,
  0x800335006d108078080d03d003ca0801c3d99c8003208003cb0a766c824a44b050010e0800e590202d4803c085244100027c806e1a7bc000361c9fcc003c4260c400421c6a18000608026b30080fc80540800e6b0124c480765fb63800d8d41dc800ce0bd60400d063f44403621319980034023820003269445c005823fb8c0014080124112115480060bfcf8000a0363240036083aaf30002b8820c57aac000880802d07003e10802a086980900003c804e0408c00024080040700fa08803808032090049488030092968000a745d6400500cb46a9000004800cca10fc0016434f70008c08da19b0000588034083981100015080140cf388004e18721c0028084dd400bc08004550402a4848a080002f072db082f4080011b08002a10232c901da4d72c4007a0800745004580801e086290500016c80880800c6d03933c8062,
  0x801bf700bb5c80386a3a3c005a5eb0b00006080307d005524807e08babe7000028801218623c00100946d1100002480540802b9700186c80964c1eb0002c490bf80106080215f00f9e481fe1b9a50046e0807f6d00156c803e0800443047798803444f6d0007e9a69a4007408051230005d48024945764001e075e680018726ae80028023a4800a8b810b80002081a1d1000094801c0801a2d00561c8002080263b0006e88030c0eb18003a08002c5080050300bf05005c213e9c000608000e300fac080220800125095c34801ed6e9c0008c08ce180046080c34700033c802a5b53480032080038b0130648060031bdc0012084c2ad000400807023a5a00008237a70002208011a500114c801a9b5888000c43f580001208005c9016694809c1e29bc003a0282f0007408006f10026c880ba080038f1467a48012080071300c6b08030,
  0x18866c000a080059f0d7dd8845e08045d9008854805208003b901d74880120805539000834800e08021d7001538807c0802c87005c4084b6062fdc002c08064c100f464802a34be08000a442e24004a08002330800593012501001e08001fd2a7e7c803033274c0006af9d18000c26b9c000540805bb10110c88004080bd6100ab30802ab49f9c00960805f5d006f90802c6a2fb800180472780004080039700b580801a0814363000f3480280e34b400020800139049c28801208018d9002414802a080050976138080e80365d000020930f6d00001c80a003794400440e2b8c00de08019a3008bb8806a08033f100272486ea6ee38001860800b3f867fcc800208ab9850000b0807807868000060801979143e24801e29cb58009c03770000040800af100ba788054080013d07a5b0805c15c3f8000618e0fc001608ca60005c08075a7009368802408294c70000a08016,
  0xdceb64010e08002b3009a38830e5bd42c0240828434032208001d300aed88014080019920b480801c08001cf019f988006080064d029e2c80180834fc900033c8014393784001801b13c001e08006a10029088048080704f0005d880880e29c80026194234003c09c116d00001c803c02d91400de0627a0001c062838002408025f708ad2080060807baf018894801808001f704b23480860d21a80034080010f38d330800c080004f08004b104ea09002a0801acf00e4b48038080642b0019b480f00802e3f01fb44855c0801087005a24802a0828d510004f8801e0800c5f01454480cc0800fd90649448150080033708003f500f00d005a02c940000e0df72c00068882780010080002f08000a70eecc9006808011ab01d398801c08003b30315f0806c05e8a8009808001a508003e500f1d9004e080011920b0348012080263f010138800a5095bc00380800d85001c648028080ac5700018c8042080014b08001b108bdd100440802d9d00117880ae,
  0x10f91c007002781c00360276d80006080016108004ff00f74500120b4eb80042466074011c08340070006ac81ae0402f000ea1904dc004227adb8000e080056504990c800a28d0880020163858004e84c2ec000a7514280006219ec4002a8a5598002c080a6f7004fa0814e080360700110481b808011a736ab44830401d40c00c808155f300067c80120317a8005207f65c00b60800a3d059188803c0209b0002e08263cf00006c802408012790012b481520202a800e8d958e800180800cb90133688024080079f01f80080120800bc3006294803e233960001e0800f6707d46480640800dc700ca74801a01eed8001e2d105400520ddaa800c86188f80024d76870000624e68c002e9d726800120272dc00d408002a5039724808e645060001e424d7c00a2c6d9e0007e,
  0xdcdf400024a2784800e60fbd0401c80802a6b00546480ae0fdc4000de1d3e04007213cc60005e4eab54019402f7bc045608002590171508066081236500052c8036572b480028cbfda8002a0800269042144802a0800067114a20801208003594a7b948012a7c388007253c64c0002076c10001e089a040010080033d01854c801401afa4000a0872973000078804408006fb0856708024081a6a1001a38801c02d030002a0b4fe400240543e4000c12c9b4003e01baa0002e77147402d807127c012c0f64f40022194e68000c2e3620000608062dd00fec4800c080010d5621ac8006082061d0005d0806608006f1003804804e08020c3017088807208045af00609c819a0b2910011a0803173068e54801c09246af00002480240800f59014034801a0805db9003f28803a091efc0024080303b000f6c8014,
  0x801bd1004a5480a8080c577003a34805e08019db073b488026080296902e1a4808e08003b3006000801e08001c90315cc801213872000b408005d10591d8810a080e93300307c8036080018d26ab188184080623b02283080120800a49032b74801a0819f97002068802408003710075d08070993b70003c080006d080035b02932900080507f8004e080d14000602fe0000221146b4004807632c00540bcd240078079b3c004202b4d00026080008b08000f10dba7d00a0071f940002080064100cf80818005818003dc38b93801ca30ac64003608009eb00c2788060080857b002d2880900802f45001b3880040245a0012e080c3ef00143c80220800b1b004bc0801409b588002e0a986c000e0e01e0009a0800c6d0be3a4809c33852c002c0800a7b0785848006081a4c1000a9080100800517043ad08072080401b000a5c802410000592bec24807208007c34445a0801e080221b008e148012,
  0x802c4100ff00816a0855dc010602cbe0013a3f2d4400a20802d07002a58821c0f14f00480080986b0059f0803408000e30455b880060331bc004e080033b00fea0803609431ad00000c8020084a7790001c4800a080c6410011a0804a0ba0ec500000480160836eff0005a080ae08000b501e7a480543256ec0032086b180040080269f00169880240819457000390802a47c3f400087e77ec00460807c6900f4808092080037100971c80040800c7702d36c8048080004308001f7266cf500da0805f95007ab08004031728012008005cf00fe8880786b71c8005a08013f300db2480320800e1701bbc0803601de9c0036080017f0bd96880540800bb74480c080d8157db001062ff9f400c6083c4c30001988174456ff0003208009f517080480700802b27056c9481100806be100a82c81205c4cc40258b8d23c00fc32e8ec0028080836f00141c803c389184000e0803ba70033208036,
  0x80013301c1b8807808007570063a8805a081afed000abc8090097bfc00140836019000434803a080007108000c70693490084a714e0000c29d3780006080b1f10006cc80300800527275cc4809008000ad12b6ac80320800c0b07e188805829ddf800360a21acb00000c800808002dd044dc4801051a584001e4374900018080025f008ee08014080036d20ee88800a52320c001e0801ec500d158806608035c3000e3480300f14f402ae080008304e76081603517e0001e0800067080009784240d00d4085248700002c80420800ac102f338804c08008efbb25a080543373f8005c08002a148db40805808012fd20f79080420809539001dac800608ef8000cc0802cb306940880124ef4a4000207aa40000a0877ec004a02c0c8000a08005d1a0aa24802a453d5000b60586540006044a880084081a16d0004108048a8a1e000522a8cdc0006080022d0c50d08032080a60d00062c8046,
  0x337e3c0024a52e2c001e083a033000708800e0f5c9c006a0613c800320808477000604801e6e115800be083fca1000294802c095187700002c810245ecb002c2080007f08001a3453ce5000208000ef03018880d00815d690015488024080263f0be860800808005170292d080100800209056b5080020807edf003674800a08003770162d8804a08a2ad900002c801c26a24c0044080808f0002bc803a080006d08000c13eddb1010e08003df00caec80b09619f400725914f0000c080015103b678801c08096a90002a0802a08000a3080016f216bdd0072547f38003c08008cb00297080680803ca7023da0816e74c1ac0222640b40003c4d94280028560928001e0803127004ca4807208007515caa68808c0800ddb580c40808808004a3010770802a78753c00020800dab01b448823a0827d39000b0c80d8042b6c0004081b865000804816442485c001e0806ccb00cd288018090a5670000388088047bf80030,
  0x84aa37000110807e080135d0034e4800c0808411009dfc805a2fd268003a0dbd44000208049b50019d0810608037ab00474c80180802f4104710c80ea08331cf0000c0804e0803b11062fac8062080015d01ca60819e08009fd2b912c80a004f7640012080002b5b5cc08018089365b0000308008696b0000d208085eb00280c80a8080024104b35cc14e080114747e2f0825e08044db039e0480260643580016167ed400140812b570000dc802a0800685013f408012072a4c00160800095080021d0479d10030080005304a79081700917be7000010827a4699740114080534500162c801e13a958001e08006bb01578c80024f0538002a08038e1003ea4807e273628009004b21800460acd9400440804505001b1c8034080064d0b862c801a100001d2358f8816e07381c003c08003c71d83c48006080ca39002be8803a073c8c0056080041bccba88802e2f306402240801db305a3ec820490a96c0028,
  0x4fe8800120befb400a2080648d00176082d008000e3080041b027b8100c4bc12880272dcef8c004008015bb00330c81b824a204004c23e8b40042091668003c3353100068082278f0004c0804c05abb8000e080594b00070c801c08ac8c100006c800808016cf0ca8dc80b808240fd000084808a080275f039fc080303a5660005c080f209000368800608000c5180ae4802ed0bb4001e00838cc300030082b8020c10004e080003561b15c80060d36980026081d63f000344803c080026536ca64805a738fb0012a0c7fec00b6080254b0665f0826408227650003f88024129260005a080341305542480227cdce800360800ae710e96c8020080dc3f0056a4803c02982401ba04e630001408038d7000c98802e08010f300525c80d8081c2a30000cc8038875474001c0800107357804808c080b60900058480ae08198eb001840808a0215fc0232047448005c,
  0x8037f100044880120800a8107f33c80a80800f430012048040b308d4004201b0c0000e08418e500013c807608005a700a848804a0f41fc000415ef04004208119a500085880140800fb3002f5080f0123bb0003a080085d002064805c5de984001007dab4001e08008ef4bb658806e08013ed0666d480b802a39c00180809917001c7480486256740066923130001e0800d7903d4048014080f0bf00209c80884030a400ba02a1080600080062f0114188044123dc0005e01a3040020080413502fd44800608008ad0572d8805808013f300dd288002080a52b00d1ec80c008018c7000c8c80b413b574001630aa10003808090e90005008030080edd7004c6080400801db3000ae0802410159800b0080858700b9d8801225294c008e0ab3480044024250004e0801a7b0021d48028083f05300003c806602c5f8005c080018d0e8340814808016130912f08014,
  0x80059f11a7388374080017f3ef93082c4080031d006f58801208017ff014e4c803a0823a650001b080243d48f8001208000c708001613261fd00061781b800c8a3cfe8001e080014b3d5e0c80a23a6c1800400a23d8004e055e0c004e080d9f10004b0802a0813feb00147c8032080022302ad58803a0800a3d2e93d480180862389000264822405062400060800905056c00800408004ff1306f88024080c0190007508048080004308000610b45a10054cea8b802840800907027610822657794401aa2363d00042905f4c008c08035dd00206c802803d11c000233fce0003052288000a801f430009a05b6a400420802047004398804207efb400147d197400be080078d00c3308006d412dc0078080177b00102c80aa100400003c0801183006f6880123d6e1400ea080d5370002b080340807211000eb8801e0891bfb000054800608002cf0079e0835c0865b3d0000288138,
  0x16e29401820800449008458809a01a64c001406440c005408025f90b72e482a002f954019e080434f003de88004166170014c0800509a63858807008036bb0419588048186be8004e1052c4007808082070009fc8014083c1ff000044801008016d303f41480fc080326300594c800802053400c0064c94003601bc80005451e9980070080114512cd9880201bf4e800fa0800fa3008f7c8050041c5400be052cc80026080e1d10005b481900808f15002f1c80bc82410403d009af9ed00000c800e080cc59000e688004080353b023100802603d3c4001e08013430012988022084079b0000cc80866d9d08008e0805a11029a54804e080008302feb08006c786540054b39db4007a0803821002698800c08012df1380b080e4080084150db388084058ee0002421878800460800f4f01dacc8042080224f0064f8805008018d1129668805a08024af043cf4811e,
  0x1a6e880022d36e24003039365400fc0282540114080aefd00aecc80321fffc0004caa09e80126055a340006435ab00012084018d0000cc800c5f8194001a0800061100220807807c330005e081354d003b0482d801fd2c00100806a3d00a7c4803808002a500a2148024080010d017fd480fa0800b3f03af98801ec24c3c006808004c12eab9c804e8d6410005a080394100295c80a201b20802220a4b3c01fc080032b0167648018080028101367480300806dc301cc1480f0066c24000e081b5930009d0809a08000d30800115018b95005c081f55300060483520804d8d01dc408054089250700004880d808046270039a880180800d2b05a4088032080156700737c801c08379d50002348098213c1c00060801a110029e0803c08005db002f0880180801a3f066ba8801c0800d85057600800208005b3005e3c802e080011507986080021508cc00d24afe180078101b780016,
  0x80206903e648800c08027c5000a6080780800d2d018530804e081e60d000514805a08000ad08000bfc30461001608052b100042c8014bafd340006cce00000ae0800f4d004dcc800a085044900009080480800ce32dc6008134173498008a0681140030081c49300031481600802add02970c846429d9c4010c083f41b0000cc80da080022300b3b080580809ff50052e0803c080002b109bd880560b216c004008335e100006c81503f963c00061196d000128b7d0c00181c4dcc006691d4900030080440b00d230800608003fd03ac5c808606eee8003c08016d314374080a6136824000208013d9002d5080128552740028d633d400ce080982f003e2081f00800d8b00618080bc080684b001418805a08003a907aaa48088080094d015ad4805008100a30055848120080020b0800313012a6d0336526bf8002e080017501020c804432a13c004607dc880018080ddab0006788032080084182df148006,
  0x80aee5000f78800ed2e96c005e0814e2d0007e08018d1cd9000080f4420005e080a9eb0006e480ba080070002a31efe40042177d38004a083b1350001b4803a08002a5008610811c0803095000ef880640801307006c90820c01c47801061f68b4028a02cd0800786ffa18010c0802b330073b0804a12d094002408048cd04663c804c08087a900081c801408074390004f480063ace88001c082c5a30008d0800c080018d0124f8808c088180000c06bdb80006092a0e100002c800a08005c90f4f688054051960000c08003df0773b8806c082cb7f00051080d4033238002222c7dc000c2bd874000c362ed400440a04a150000148066c430c000a2b4bf0c05082fb0a402e208004b121eb98806c114c90002a0803565057d14801e08041ab0021c0803e0840ac004e0820e2b000938805e080161501bbf4800e0802fb3001ff0800c,
  0x430498005abf3264005a0800287025f00802a08134b7000b2c80a0080489b03069c82e4032d3402f80803fcd00e93482ba37eac000420811d4d0021c4806a080001108000e535d6a900263bfef4009a0800115080025909e23900200800eb90042f880120826e690001e4803409a745100000c8006bbc830000e0831a3b00004c803c0502b4003681ea500010087b73f00003080180824c4f000240802a081282d0003fc803607d88000122f6904003c0801871004d64804408080cb00521c80b208127610011e8808c08050fb0123a0800602e6ac009c1749f40016225db0000c080eab30004c88024c715500008080051b063500804816a8f00036080121f045d7c8018080d20d00068c800a0800061025740824608000b313455c81b6080e525006df882f008032f30049488054082b17b0001c08054080011901e80880420208e40054087df400f6087e2650000808096045adc002808077b300bfdc8006,
  0x80089b04e020803a080012501a58c800e66fd90010e08021490c655480a82230e4019208037d50110c081560396ec008208001bb2c69d080800803a6300b6f0800a01baa400262b6510000a03771c006c0848fbf0001748042080028d1e27c080625d4fdc018c0802ea30004dc8036025f7800420800d1f073a6c8246c22d3800160807ebb0007ec800cb2172400300801b6b00c93c80080800dbd1956f4803c8bb974008e08001c10eb920804808692690000308006080314300b8ec802a080009d08000bf0c1a1100060800cb900399c801e0847f8006856d848004c08008270a4a0083920803775000a9480e808002f908004250082ed017c100002b5369ec8166080103f086508801252f5e4019203300000147c84a8009408000b5401730800823cae00022080003d08000c703ef4d0020080504701c94c8064080a355008fc4801808001cd050db481260884c9d0000d88014086659f000110800abdd8e4001a,
  0x3b1e400601f7b2c0036047f1000363369fc0074081b5690000ac81ae08001b1021420803c05bde8002a086c04027008b33f5000084801208004bd004d70800202721400280804505027b94801e0800dc7223b0080865ad6ac0004029094003e0802e2d0082908024081205b001298808408480290002e08030080055d472ac0803c4a6438003c08001f7007670801608b4b5d0000548198080001f6bb50c80fc0800b651100c484ce073fe0004408018d902be588030433cb8000c08009eb1428a0800a02100c00440259b40024084aa5500007480540b63a4006a1e198000540b1978018c0827ccb0006c080084f837000120804efb00ae7480300803071044abc80180815fe9000194803a08002510161e88026080098f003704801e0800b1b16e7008082136494009801e33400ca080166d0b00588164080474b00f6b08028080215b001ce0801e081678900057c8002,
  0x2bf4b8004a057d34005a16a93000040f2c5800ce0801b6500257c8046080015b7df7c085600800119049f008136cbe3a4005008002f94e4dcc80220801f6700081080381e0bc0003a0800a7500159c802402c27400deca2768006e0c7664004081408c003004b8940050756fbc000c1888cc001e083b2190000588018066cf800880800355027888804a27ae6400c0086a4c003a08005db48ebb0805408000e9053f58801e098b58d00000c805c081352f0000bc80946b6364001408d454005a01d53000600800329783710800ac39e4c0014680554008ea4a49800260805df100388c8276080164f07762080481e6130000a08001df0b4e4c80146460f40036080385f008218805808006df0800859002e0900c83d62980006085b22b00004480720800d0304bfe880a2105e74033c1a49f400ee080010d0668a08012,
  0x81c8e9000bd48352080360500063081c808001c11095008020080253102204080120800ab501c174804802369c0028080a86d0027e4800808183b3000104800c0800061b8a174801e08001bb0ca028803a02e3ec000208002bd01d3e080c4169a5800c00b17380044081259f00169080a20809b2f00170c808ed86f9000660a732ed00000c806808003fd15a5148018caae0c001041817c002c2b5cf40096150080001208020ef0ff014830008112b10020ec80d2b8b7d80136080096b001e6c802a0800be102f328814c1422e00066080e027005bac8004080127d0fa92c80180806f11000d8c807a0c4058003c08115cf00227082fe91d0ac005c08842350000ac80be05994000560380b40034080b3a500c1d4802a65caa8002008012bf00402881b6080fadf001484804e02c6f0000a08012c1002814804808003fd096c248006045360005a08003e500561c803e080263500b950807c,
  0x816d7b000194801c0803ea100ef4c802c5b7aa40006080107b000dc080a80409f0001809c1400076080334101e294802a080000b08000713000010006080fe9300014480680801c190093a4801e35e97800a2080020b1ddd6c800407b72c006e080172700fbc080700800265041be08296395894035a0800ac12ad000819e0fa93c000608029d7000ed880460b825400180802f4b000f5480ba05eb78001e083b5850000b4801208005950030a8800c0801f91002df0806854adc0000a248cc40036080371b0323408038080008b5466d080041e9228003208154d9000124804c0e59ec0018080cde7000f6c804803f6240140591dfc004608000c5065b80800c809658001e08039fb01115480929d115800a0080026908002bd005e0900d250079c007e1fd83801d4125b8000563fb2240018084e8c001207a080008408004eb037948801c40e0c00086,
  0x83a351000088823e080e1ef00384c80321c718800520805bc9001b6c8002083675500007081960802405004e6c802a1e11d0000238f42c000c08001b10e1404801e081c0c30018c880240800761023ff0806408039eb0503e8801e08002830256d4802003853400f00801369000c74800a08a5d6f00001880500830b9f000628804608000e3080040f04bd4500200808641000dcc80d6084c3850000c080de080377f004c2c816a611ab00034396588008a0860bd700027c804e0d1808030c0800007589800806e080c8dd007bac802a080059528ee5080120804b43002ddc801e0800e9b158fb0803a080099b06c99c8032a2b85800061212d40018039adc000421ff6c00060e6f88000c0801871013dd080140802e6f00363880a808014e70ccef880280800b11002028817c08001a30756108052080003b05c634824c033bdc00e608497090002188018080be9f0007b880be7b921c01f20800c5f5db9e8800c03b7c00032,
  0x1b870000440801d4b0043a8805e08000972141dc8050085c9fb00013c80820800761074da881d00804d33000cc8827a080c7bb002b4480062416c8007255cefc0002080161516d09080240801c99006478801e364d2c001608000e30d49a08012080d9b50017ac8008080065b02e15c803408001df0f2814811608010870c62188696082f8570001c4806a08012311083a8800208032ed000bb4801208055c90003708040028830003c328878001a1d52f40004080055dd523f4801858e90c00de080434f007350806675e0c40012080832100456080200803299000e2080461f0b0c003c0286140014080045d006a84800c25a5b4010203d168001c08076850001e0802c08073030002c880041419c000a26814ec001e0800aab00564080360800eb100255c801408001151bc5fc800ad8ee98002408001e70595b0803212a8f4001c08069b300c294817c080307d00054483e20556980020,
  0x8a5ffd00001880021d98f4003008026f501153c80060810a0f0031188090024f3800400806421005e9880420800eb900717c809203be40001208044fb00d2d4807e087c8610000208070080003b05f6408234094744900001880088f5e88000a0828411000174804e0800ad915d038800808028bb0babc88028061d5800200800cc7076e08800c1f7e60004c08019cf00dff8802c052c9000a8080207d000be080120844e4002a080968f0001b8801ea92c5c023808003a10226bc8258080219709e634803e5072b0004e19d0b400700806fd7000924802602f2780004080f89f0018008008080035b00d390808a05427400162bb33000bc056fd8023a0800469083d0481860204280046094f6c300000c808455d91c000808ca53100004c80520800bcb17d810801808001b708007130110410014082dc730006f8805e0832e75000984801807ece400080803445005654801808091f90037e48076,
  0x80e62900365c803c9576f4001827058c002e080156b01ad1880560800b65034954801c0802f2904164c80fc08e976500003c8014080175d02b69c800415a43400a8080be8b00144c813414d55c004897dfd4021a074f4000c008000e5d1b740802608032750077248034025fec04440800107080011b03c9b50146701bd8009a08030bf00062480780800035080058f09d795001211cbb000266b6944000a07a490003e6c706c0024080040fbbd9cc8042101e58009c02e4f0003008018b91b01908046269f340002080001719f0a080360c1026900000480400804879017cc4807a08003b9071c00801e080b047005ec4804e08107db000158804808009d905eda8805a0bcad4003add46f0000e607c1c00160e5cf8002c0759d0000c08011a10039f88108081271500027880e208000170b3f4c84b00a94340048cd23e400020249d000600848197000050801c,
  0x800b3f002b5c812607ef3000320817a590024dc806008020ff0f3214803012010c000c0809793002a9480400800a3100795c802c01d48c00a6adb53000240450d8006c748d10002a0805c05018eac804a080229f00132880a60867d3f00012c8008080158f022ec48006080003b10000672a5c810100080332f00078082c608005ab0edbfc840e02e3b80018617ac8002812418800027ed52c007608011d7008178809e4b60a40034082a30100095480380bc0e400160801349003e58801e0801c19010f2c805408000ef03545480bad068300020080e2d30010108058080013785f7a080180800b510016b080080801231242120806a1550340036061560004808005770a1df080380802cdb0132e081b0426100006408022e50044888104b0c7b001f0100001da8f4b0825411d6e8021009c8a2d000008805208003ad07a49c801ea0f12800320b439400221f3200001a,
  0x801d750025c4802e033bd000c00801b910604b0807e407d8400a20808ad70002d0802a493884001e0804bf10096c080600801db7001980801e0800ddb001ecc808404bdd403a208002d73498d88090056fe80030080010700f018800808000e9080011536d649013008008f900fc48802687631c002808023f90065c480383c335c0022085ba80026dde7e4002208008ef93bd48802c9b78b0005407ffb8005a081d51b001abc807097baa401460800551c8a4d8804608004270b034c801217a88800360801a230019d4805604c3c00048080010d01d330813808003cb18ebc081fe0803217006e2c846009ef0400140804219000fd4801e0805527014c20802e0806857011e44802a08018070e6cd08012080038f0b4b1c806e080059f0b2e108016d1ce140012057a2000201b30a0003a08001f3037284804208008bf271698804408000470b27e0801608000bf4ef504806e08038a7014798802e,
  0x20892c00140800cf10050a480d8084861d00004c800a0824c370001b08038c06ce000280800aa94f08f080900800c950028b0807a0800a9300150480160800557088a10801408003373fc5d880160800b2d0035c480080b92bf1000004804e0ef15000660803c29005d1c803406fce4002408000d364887c80020800ab5008b7080121eb39c005808e247b00006c812203f8d801422190e4000808e894002a080090706a810807207ce44015c0800a1308333c8582080160f00349080d8209bc0000a191154001e080001308000351fa371006e080796900d234803c0881683000044800c402964000408005a70032ac801e746040001a43510c00345aa74c00380800761007444802e08008cb0b4678807e0ee94400300805cd7006114804208054410004f8803c158a000018080a0330001b080c068709000320834eaf00024480cab5f5a8001208001f36b15ac800e1a59d80096,
  0x8003b90129448016aca6100044b5a5180034080013d08005fb012b41001e08003fd08004b1005acd002a08000fb032a90803c11ac48001a080063d13a2f48036089eb7b000068802e080041b00558c800e033e20002408000ef5d2938801c080006d08000ad06a7a10110155680001c037c3800680ad8580012081596b000514800a0817eb50003c0804e65831400e00800af301801c821a08002690a4f1082b2080521300198c80540805b0f008ed4807402600c00120e98a8003c0808af100e0e0801e0802db301b60482166ed988000c2930e001662b9824002a081275b00228080ae080766f014b74807422294400120804d1b02216880640800d21037ef0802001ad50000a080b885000624803001aba40008039d6400221fb34800140800a215a41e080040804291010c68805a0a737c012608071950029e880b025eef803e80800665009348800c0832ec10002d0802608008710031548004,
  0x803eff002414801e035ba000300819859000280804e061b64000a08005f3004530806611522400089d64fc0042a97c50000408002e306e9e8804a02341400840833d9100039482c4080873500034481860245d8022c057ea002700c84000020090d6c900004080185139b0003402bdb800660a20db300000c80060800923008af0800c0805b1f0027d8803c08000290b61c0806c080050900aab88024080033b00d26080080808551008db0802a9a780c007688a7f00006084b71300009c8018080b587000dec806208001250191908034080a2a90003d88008080281b025f58806423a4b0009e4d517400180800a3100643480060d84e80034026f7000440801445077468802ea39efc003206fae8010ea65b7405da080332b007c088030083cd2d0000788020080307100695880a208028670091ac822c080101f11e2fc80e4a0b68400140859d4d00002c8048,
  0x80059500845c8414080715f0002cc803408034190007bc80960800a81225588800834f8e800180801e17001358800a1998840044022bdc00161e4890006e0800b6f0492048034081bcb30005048006080011b094b60803608caebb00006c801a0ee70000525b005c0012081be7b0001688186080048102e0a4802c0cb3d39000004801008bb4170000b480980801003002234808e01f2d800a8093917100001881e6080187f21ec7c800e08004ff007930803a027f9c0062c1ce2800340800773ab4f50800208dab1b00001c80ac080107b03b58c824c080082901641c81aa08000fb08001b107e0d9000e0f8bcc002a08016a9000e68803008368090000588042080179b000c8c8048081a7d100008c803c0800bb9002864803a083724f0000d8820409efd000b40820695000408807819171800780803847017ec880680800eef0d89888090080066523c6d8802a0c0154003a2e3890005008008711537308058039c600002,
  0xc6be80032098bb0700001c80460801aa71dc50880060824d6d00017480180238bc001e08eee11000030801e0806c8300e8748026084e4ff0002f88028028cf8004a081d417000cc4804e145dc8002808000b30800139038449003e08004cf031da4816e0472c002c408023bf001be8811a0803b7b0019b4800a0835d050000f0802a08009a93fca2c8012022a88005402403000540800cf705da38809808794ed00002881b009c5bed0000088150080e22d0005a8806a4e4c44001a2b8590001e5abcd400225cd6300024100001f19fcf8800c080364d03597080b4026988001e079b0c0060080010112fa8c802a02f5f80012080004704350c802a0800125080014b021de100080803d8501a5f08028082380000208002bd274cb480660912700058080083f223800803c0809e87005e3880a808007f700d998803201c9fc01f04f10ac015804f3cc009a262ef00014096788011a,
  0x299cc00220654a8001208126d7001af48054080065500a7c48042080298300c28880120803d030129cc80aa0800779d73180802208011a702e4f4801204f5d8001e08006bb0081248020080358f000cec809408001f789e20c82ac0800935003954810e080001f0cc000804e0801c4b0074dc8050090db1f00004c8012080132d010720800a080012500c42c80c00802ec100c0fc84fe08199a5000a5080cc080007108001a50501a900140801a2f0123b0804008003d71c8ab0802c88eb48002a08b552b00002c801807af24001008001a30ddf4c805613ee08000c1b39d000c0aa3d50004002b0500140597b50001e0ed074005e02e63803020b52c4000c0354f400105351c40050afd1c4000a08009f50045d88014268b800040081a107001200801208211bd00006c80c077616c0018080692900690c807408015110a13fc817808550c022a2f9800007e20f7740016,
  0x76fb4c00540822a1b00112c802e03d95000300800175169fb0803808000dfc8444080be0803f3b03741c805407da2400843fac8c00a25bfad000240801c5505d5b880900801b3718b0888026a41adc007208016690041d88012081a857001354800c090b56f000044804e0800cf7003e60803a8b97dc006eca43b0014a4fd56c001e082a799000140864e49454c0004081449d00024c80180230ac00120800fa1447bb8800c0800d8d035fd0802a097b499000024803c080179f00171c804e080efc3000108808061ee78007c08cf97f000030801e082ab9b000114801418a2d4001c080001f08002c539a08d000246207000403f5550001e08005d1003324800c2002ec003e080760f00022080d008d54000260e3b9c0084201cdc007008000a705b3bc807e0808f9f0007b0819a0805f63009a6480f01eaae400220801bd7015288800c080127d00102080082faf500042,
  0x86615c002408185b70001fc807e4353a0002a080024b018304802a080a5801120805a5b029a6c801808018d700653480240805945010a9480060869b230000308026031c4c004c6e65d4000e038830003008001eb0b9e1080b80800853033fc0802610000d306d9cc8010092911900000c80240801e2b0164dc804e048630008408d3d5d000018805608008ef0019b48148080477d00b55c86c227e3080018080080f002b28800608027d101933c801608008dd0c06c0801e0f7e54003c030ad4003608133810002a0801808864af000030803808001b7080057701d001012a080a795000f6c80662e66e000060800463009c54805c082e2590004ac800c0ec0240054080071f003524804611a870002c01afa8007e08042f1001b3480c01cb9d4002a08007cf0cd10880880ab61800a4214ff003363b0dc4019607a14801621f13f4009027477c00020802291016fd0801e,
  0x80124100138c8024080035f01d07c80a2080006723fdc0802c082f15b00009880c60289fc001c080224f001734802a3eae10008a030bc4000c0800e57002ba48006080041b0670f8801808013d9003708801a33fdf4003c01fd4400720801b59000c88817808014d50049c8847608001010df1ec802208070a50068b880240813d150000f080322305640046080042540920081880814dbf000110802808068630028e080b025fb4000100802ce9036a2080300800b6f3cffc0806008004eb18540081140800f470013088056080491f00337c8004080028308a75c801208000ef018900803e0804fff015ecc800405667c007e08001e7595980800808041ab00707080120815035000104804e086bb450000d0803c080629500731880340801b7f000e1082240801e250034488444280f000082080033b0067d48014082b9a9000154806408170bd000924800c080494501053c807a0800511110e0080061415a400160808a1900220880060837c750003b4808c,
  0xf57e8001008204fb0000a880920801ddb00174480048a4a3400200c09a4001e080007f660df0800c08000c13c81088034080cbe90001b08032080a5290064c4800a19a328003c2aff60002c0847b8018c0802a9703371080a008000c10800509021c91001e082eb310000cc872c08001df08003f500f30d0014080417700364c801c0834ca90002048056080a4ef00cef0802808044a5007680801a71080400ac7c551c00122c367000320804ec100602c8070080059906ae54806008008a506c15c80201b45f4005e08020b1004ef080500211f00022864c6c00860830581000860805a92e3240006080496d000ca080cc08085a30007e8806008001af00a808802a080245f11b1ec803c080040f28c51c808404286c006608003a10800665004799055608000e9080044f01782d018e0246e00048080071f007df0802a080285d0460cc800601d6b00016080003d080007176ee05000e181978004c02d2d000809a87f00022,
  0x1800017145c6080b85874f0002a080058f01fefc801e084f7a100006080260800b03003c7c806408ba2a1000024811608000b508000c5a049210276d82ad4037803b2c4000c026764000a46f1b8000e47e4a40010080391d008f34800210d9d800480663e800a00d99f80008152378003408001612fa39080360800469006d4480b406bb140024080008901c80c80080800a5703bcec802e0800dc91080a88006080acf70049bc808c75be64000a080019100bc1080501cfa3000d60814f3b0037d48032080006b3879a0804c41695800180d20d8011a080da8d005c1c8690080038b005dfc811a0800ddb008e5081024b78b40014080570700062c801e080227504cce8803c080021d08005cf008891001c0e3f880032048de4002408003f11a7f4c805a086cc07000058805403275000400324f00008085f91b0000a0804003b8e000260803bf500e1c48006083d6a90000588018,
  0x800a493b7608803a0206c400d808008ad01b4ec80d87c8c9c051808053ef000364803a0800ce30112e0800207c5d4000a1a12b8001e37bda40008bcde24001208044bf007508800c08086ef00218080a80803f3b00109080b40800b6500a5c88046080071f8c0244819adae64800e40801c09007dc081c81dd8b000400807e3500207080060801843074214805a080348b00051080540a2f18000c0f4fb00066088126f000024801a3f959000220876c2100009c80300801cb7001194826a0e1cd802849019d0004c0855003000228803e267cbc0096046ff000280806e81001860804a0819201000d3c8082b3f14800380c569800526daa6c001226df90005005005000b808000c73b1240806e08000a3080025901757d013e7b4b28007e19f01c00648ccc3400d208052e5003f00804a080249b0a654c815c08001df00e09c801608138ef0012788074,
  0xdf61c017808091bb00021c826608ab00001008008c3001c20802c0a85c8001c080014b33cab0802a11d3cc0072298c3800200800257012188801c08022e113aee080143a0fb8000c083774b000460809008029650050c0818a08057d3001aac80b0080083f0d94b4838230d2d8001e080074b01497c8002080673700a5b8802492cd40003008199cf0002e080281be970000e0599b4001c08015cd11925c801e55140000200805aa900124080a202456c037e7acc8000780800d2d230e30800a0ad3d7b00000c80ba080009d08001d30e998900780801a89004668804e117da4006609dfb000ec08001eb0800223009e99002222ded400440810975001c3c800a0831a4d0001f88080080079d131f7881840652b0000e080139d000dc4809411817c002a0807a23005388808408010c108f3708062080f4ed0024ac803c10f204004808100330010dc80220800043700d4080a48209480030,
  0x27e5d4002a06fb70000c08bb2170000188018069d0800840802d07001680800808149530001108016317874003253ff20008e0a8e5b100000c806608031ff01f84880a85a0d0800060a6ee1100000c807e080009d5238608008080011525f1b0800a092124001a5891a80034080001d1393e0c00e082383f00088c807208029d70005e0807806ceb0005a16004c00cc0805c05001594858208003f50282a081cc0801777181ff8813808015110046f8800e08582350002fc80160b301000080802ba50037c08034cfd1b80026256c4c00401c1db400120800df3003d68800e03aae4001e08021c7035b30804606e7b400140496f4005e025e6000ce0800ad9014f2c80a8100007f14e33480060210280004080ac090025e0802a080c8a10001ec81020800665160248801a1530dc001eb7d86800282c212802ca16161c002609308590000288036,
  0x718838001e080fa130001548016032f40000608000d30e1f0c801a025a0000303607a0000610f484000626cc480042080013d08003cb018075000a029a90004e080683f00480c8156421788000e080183700496c801845e59c03b835f8a4035a879a6800325f9d4c00ae1999a8003a0801ca510604480020800c89145100800a0801ddb0bb794803e0822b8f0000d080041abde80098081f25f000208803008042dd00689880d81d11580036080026505cd34803608097390060108052080f42b0004bc80120800313006af88012080002f080011905ca6d00320800649039d0080a20801b3101b68c805a09ec4cd00000880600ae9c150000088006a20b24006008001e7cbbe34807c084ce6700027c8054081cf5b000a44809c0801b9d0c3024808c080319107804c8012080127144f9d8800604bd1c007e080006d0800139020b61000608065930076848438084377b00010484260826d29000158803408244150000908006,
  0x800ac16631c88008080545300e438801e4e953c001c0800e4b00a26c801295f7c000561b430c00580806f17003054820008000b50800727020cbd01300800db767bb7c80200801e2f000ba4819e0800d21001e5884060800e7104f13481640a3dcc007207bad00030038f3000160800043080004f3bd5dd001e0836d75000198804401a080001008005b309fde0800c4a53f800300607f80020024388000a0254f400143da4dc003a08004090b52a8807a08006fd03541c800a080205f00933080ae080963500066c80060801421100d88804854ff1800f2080113915220c802208000e30bedd0801e077a6c00020825ef7000190800a392844002c08048b9006de4842a08000df03db3080f2027d0c03b20212b800323429bc002a033130001208004811ad25c8018305ec401780874df70000cc80480bb4f400489f933c0026b0bee0002299ae9c001a,
  0x8005ad0c0888815c7605c00026080895700079c80ac080011908001af019885006608c22a3000030842e0807a9300037c821010237c001808002933c7a54801002ad1400080817f09001d5c80401db3ec00782c3e8c00500801bf7182a8c804e08014a10833d880ea0800b7b00d0cc801218a2b00070080664d00579080363d254c000208025190ae380804e6b47c400288b14fc00140816f390004fc805250bc98008485be4000a8d05ed00186080040900ecf480fe0ae6721000008800a2d3654001e09ec055000018801e038a0c00f61495b0038408b2ba900007882286062b800740800edb04eb90802a3da75c002a080007f0800355050e59002808006a10024a8800808022ed000c58801808000970a12a8804e03aaec002e08005578fec80809c3ae9780008a243a8001e02237c0012080049300a8e8801608008ad0042b4802608013bb004e20800c053cd80070,
  0x5725800d489314000709bd060000601dc640006080027700a12880240805d1701c200804e0c875400fc081082f0018248014280000539f0a4802829e5b40048080008b03ecdc805a08017b30045f080a80e6fa0003209a7049000014801c9715d401320800c250025e080920807ef70017d480480801085000ff480062654600016080005903a3a4801e080089f008778800c0877ed300006080240804c21016c08805a0802e010073a480c0193e6c0062080028d0072a0845cb3a338031e2714e400e40800805003ee48012081727900010080280869bc50000308072080135713929c800c4f8a8c006e080083300f7d880420debd400a03c5c1c001e559c68000c01d0400038b066f00088080092b3a65c0801e0e31540014080aee900a094802208001cf08002a5027ac9002408050ef0026d08006156f6c002c5db35c001008006d300d2b480121d9dd80018,
  0x22d5800080805b2b0025e8800c2cec0000581000025d98ab0801403ef6800ca0800bf51d813480840800e2700134480927fdd68000608087a1000e5c802408004cd1192ac8066080b8c7001d1880ba08072d7014074802a026980001608b6c5d000024802a0800199bcf4008038059c900016a3bc24002408001c949656c806e3f454000f0393160014208037df00227483b01cf574002225c2a8004a080458f00fefc8046082905d0003d8800c08000593e43008030082dccd000060802608040f9003c14804808050d500b774807e080a9d9005d58802a08011a104dddc80840b011400d829f68400ba08375e5000458801214d7f4001c43f92c003c080fe090025bc80201d4e8c000a02fbe000b4080055143b648800808017090575f8822e0800f5b28dd1483fc2ccf14003408006d94bf21c802c02260c0004b557ec00184faf34009208095ad0055e88028,
  0x800f4d0021e081f268bd24009c0585c400ca08001eb063510803608002e7020e5c804e080220f002b38802408024df004e60809c12e9280030080011503bc588008080025f021b38804808000610800071046689002a062a4c0004814e9c00360c6ba000140811fed0047c88024080f1210008f080840df8b800a0080f941001518814c0800dd301631081247454e800cc2a0db0023c0800ac11d9c78802808009890244c88026080199900539c802404222c00b4080059303363480d6100025f0e1d8082f4883518003608702850000248056080073700838080060843f070000dc808208069f7006630800c4b10f8003e4242ac004e08002bd40ef40801c080193306862880180500b8000e1c559c00240800e210023748046080df1f0050e8832a08016551adec481fa1e6c2000300803023000bc0809a0800fb3230124804e08012533275d0806802c8a0002201a31c00b0309014006a,
  0x661b4c00ac1a31fc01820800ad901fe888340080496d020b9880bc084a89100011080280800761272640800e234b2400a60230e8002c080481d001c00805808005510087f0803008002819a09b0807206ef4c00020839a1500042880541182a0002e0807aa5001a4c803208013ff01a2608004080085105b3f8800e049d3c0052087611b0000a8806208001e755b7248084083013700007c80120800bcb40a64880ca047c94002608009e3c04f8882d67984dc01969da79000ae2bd454010e0806661003768800c08000bf61d4608030086f5b70000c0808408032ad003a98802c080a98b003760804c4a4138004a08034190037ac80a0081125500170480b0080062b0eca0480640824ff1000294803c1d9afc0026080c3d1001bb8809a0804a1d00087c806c0425f400bc0802a4f04185480d8027f440072082ff1b0001f08304080c2d500241880020820f5f000464802802c85c005a075d200020,
  0x279e7400dcaf7f7c01e2080075105a50081b00b7ce0036602e24400660802507002158810004fa88007a0804115000f0480280800b6f02d054802a2500b0004e0704c4006608077e1000768801a0800c110261c480460a6ba8002a080071f00318c80260ace68001818e128001c080645d008f40801a0816ac00160800013080026ba71a2101260800b5d04eaa48072080080500ed90830e082b1e3000c448022043e3000bc080267b0045b8801c08019c7015720802c34952800ee4e43bc032c08035c300c89c8076080025100da2880d40801ef700158080dc2e0098005608124ab0038cc800c16dac40010052884001ec7207800360801db700c5f4800c020e14004408098f5002584801208000c1046f78802a080651100505c800601b60800420813987000fac80a608313e5000528808c080302909db70812408f4d2d000018811a083192b00014480321de15000f6,
  0x36a1000960800f290a6aa4800a1151700036080bfb9002cf480360285d8000c08001010270608012080894500c1ec800c344f7c0036080521f000a0881640800abd1d73108346027edc001e934d58000c08000470534308054567e88001e2e355400320803497000718800a3d58dc000e01bf280108d1dc680078080099b05c4e880ba0205f4004003f4a40012080009731d58080b4019ed80174080058f053f1081ca080016f3046ac80160804b2500231080aa08001192a79e4803a080207d01a748801e0803a4b0010a48008315b6c001e08cad45000020808e0800b89006dec83720801ca3013da080c60802543006edc801805e1f4000851ce140016080663100ece88068080580300fcb880ba07471c00885361b400da080014b0be5e0801809152af000010802a026a74001c08025bd027abc80024d812000240803b45029d888016080040901f8fc8038,
  0x86e02900003c803e0800815001ee08012057f1c0070080a5f7008cc4806e0812fc10005808010080188f01f02080141f2388004608005f32d86dc8042c56898004ea56d5c013e5ed49001e808009c70cc5c084620800071943edc81180809efb00047481560806ee9000720808c08660fb0000f880160800c111141ec80324732e800100800823132b588008b2cd68001096cb2800440802353016a2080120802ba50073648048083e3f30000ac800c08009ef0d0144806408002955cfacc8024085c2ed00003c80480805afb0003e48006a58dd8000c0812cdf0000f0801e082718d00030c8048080015d080058101a97d003e0a9657300000886180845fbb0000f882f4080dfc7000910801601fd0400240801c3d001f44800c0341ac00b60800edb13fbb880640808cdd0001b0803008005a702a210801e0805d1900c684802635d5a800100806fd70002e880080e8108002a25e38c004008affed00005480367e94680044,
  0x8048e50036f0801a03e294002a080dac9001bf8801ca42fb000ce13549c003c607904004e0800b7b0730c08030026a2000483fe330001008003371e8d3080500f8e700064081186d001ff8801e057d5c000608010870aff80803c0800e21004ba8802408000a708001990459c100440802d6500150880160807dbf00902480022bc7d80030d22be8005a72284c0276080024b027a88802a0a88e40622041c10003e035024000a08011f52e75e0800e08040910009bc808e0803c71000438802c08182470006d080060800cb57c35bc80a0dcf80c002ab004300002080090700239c800a0875f8b0000a8801aa657fc00400d4d240006080076103c8e880140db5b0003a08006c54b366c80383ad36c00787b6604000454f87c000690f408001410fd20003c08016d90586e88004087720004a22fa6c00280809b170003b48030,
  0x8006fd0047a0802a080013701cb9c802c34d144009c0800c410583cc8036086890f00007080c6080c905002d7c800a0803ab70193b080780219c0000c0733c8003008037f3029bc8807408088cf0010a081624efbfc02d60818a5d000df0805208009f76250d480360802e37008760801e0800b99078c54820608029e90810c8828803ffe8005a0802b330006a4801c05a00c007ad7ea3800707b4b18003c9aeff000d80800a39005ca080242e14a8000608ae6070000b4800e0805cd1000950802e08416ed00003c80120801b7310d6d0803808000a301c6c080a00800eed004f808038911810007201d67400225b75f800202c4458001c041b500038080016708002e3019d01007208136c9000a4c802e0c50400060080006d05910080a20801ab10033b4816e080305907ed20802a080003b080004704bfb5006808b619100003480066954b001de0648cc04e205e6d0001004fb300030,
  0x8086cf0025d4802a0800e7d115cb0850428765801d60802ce103f22c803c1c8e6c00040319bc004a0800d4f035848800a0801f75042624805008016f902b85c801001adcc000ec06c08001008006f10cd1e8800e035734002e08042890025e0801e0815fd3001dac800e04d58800a606a884001a081aa67001c78801e0807a4b0017e4802408707f90001cc80700809355003a2c803c093d5c000c4b8ea4003c080326f00ffe4802608060d900077080a81c2a0000760987ddb00000c802408052b100044480feb98490000a1e246c02c0282f4c01c076a5d4016a0800ab5044eb8800a492a440026086adb1000028806c0407f000de08003590185ec811a091133d000040808e082dbfb0002ac809c08007c30035ac800c083c1eb000084800208e43f10000108024027718001e08058d5009ca480160801b25000ba080120801241043c748062080009d069ab88156617f240076,
  0x9c43a700001c806c080698300251c802275bcb800e408000b502fd608012080166d001284803208006071bf3c8804e2176dc000608000ad08001cf0a3c11000a088282b00005480420819f5b0016088008080224f000808801808011390a0238800604693400400b9004005008011a5368f54803a311b68014401afd000140800aab021478801813df38009aa81d6400083136fc050808035410135e48024046dc4036c080079f26d5f480bc04d5ac0016080038f23c580800e1d678c0024082a4990001048012080085d04abb880340800043067a7080080800047102c80800a080b37700027c80020802203022f888022d944e4002c080ae05000b6c809008017b300836c808e49a6700068080011505c740801079b5a000380817afd000190800a01ce6c0050081d1c00a208065a1000f68804201f1a400343a9044007208003f10332588014080016f0b17c08028537b100036,
  0x80006b045660805a1fc434005c089e41900008c805401a09c00a812ee4c001250f938001e0813af3000244803439264c00080ef54c001628abf8005c08000970819808010630060007a0782240010080fbc50004a4805c08054f70005b4800a4aad8000c22d163c004204dcd800480531b800060814c1d002b7c80064b5fb00244080fccd003be8815004bf78036e01a74c02440815d450001bc80421d4e400026b4a34c0012085e067000230801ea10a0400182bb47c00220ba96000723f5b2c0030042054000808025bd0385ac80040800b03001bfc801e0800773003ee880b60c11ef3000004803608000e5a99df0801006b190003808004450867e08012055e34004840c0f4005208000ef3c11888050080015b08005c9012519038e09fc0c100000c80e6080682d000ec083d01d5b60000608070c7001fbc8008,
  0x801df5003670801808003972f9a20800a08aef400140e3d1c0010b2590c001493562c00e2080026b37a56880620802c5700b9ec8048025ba4008a08052bb01ac30804e0810ca900010480220345f00038080177b02bde08030081d6db000b0081aa08083530003048024084134001c0800223b8e93c846a83e2880186080f769002a5c80540bdfac00c60ff988005201a274000605b0f8007e080f4df0026c480360800815004500800e0d81f4005209c840005a104b5c001208205570000d880120f97a40014051be4001602ae70000208043070016f480580801ee3121f8c804e03f2a0006608079cf00471c80c008001673bf16c805408002f922e6848006998a600030080091d4cf8c0800208019b1001a5c800a034d88004e371814001404f87c00840818a7500019c828647a9f002164b6f6c0210080f8710001d48132,
  0x51edc00682126e40036190ee80054449ab001aa0800d8d15210480ae080512503620082f8035b500032de1edc008807ce540090cf9abc0006168630001a90886c001c7ad62401e82332b400e408295c100031c802e2b1e50001e0803daf03bcac808aa86b4000f208000df02180c801c08001cd08004bd019b250012080001f080006111b98100860842e630000f4807cbc1a5c001e080751f004bc080480ca350006808026290102e0800408e8253000018804a02c2e4009c08002e75508148042c5a24800060a4f240040083abbb0003cc801a24b2d8003a083d34f0001bc810e08056150142c8802a0800527161034809e080ff07000448806a0806dcf003f54821610000e307bca8832a08001bb0389f481ec1e210c00960267f0001238337c00240c4fd4001208042d3041f40801404b7e8003c1c2020002a4b0afc019e,
  0x8001750800283019439004608805c900003c802602ee2000660804087019514804e01c26800060800d790031f480ba0446380064025e9000363766a400120806887002ca0801424c158007602736c00021514c8003a080008b01dc7c802a080015d18dd408044080c4bb000578801234408c00a2051d1000a81cb68002447be59800d408010c90018b08094154638032404c92001e008c746f00006080841ac6e8001a08053b9000604801816e854006aa38720006808078d9014450805a91ed04002e080006b080020b046501001208003a10800805005fc5002008058a30002bc8018080128f03b0bc804c45ad1c0080080349d000c1480340803653059ed480d22107c800020800049038884803aaaa2d0006e0d393c01cc02538c00443e023c0016080038b0614b8805a080259f0042cc8084229ecc000c080c6b3002c94800e0221f80052,
  0x80098f1dc9f4801208158c50003188014155cb0002e08043a5009b348056059468002e0800e59011e2c8020080062f047984803008002e300968c8046173b80001816c11000120c1ddc00a80ca5e4002a08020fb00ef28802a080064907c554801a08005176fb300801c08017090020288002080024b01561c809408010f12fe14c80061f053004fa92b5a402e861517c008e0240f00074080d523000b68800a2d97a4005c0807d7500047c801c08000a32ddaac804a04a7d0004c0803167000bb880fe100077300a6b48058080025f021edc8020031a44002208006c5080078b0030a9000c0808cab00af5080141f1008001e1e3994000a0800577011d7880180594d80086080266500496c8016080136d099750801e08005110128f48062080148d06277080644dd2280066035124022e468d8002b808059f300333081f40685e8025c545a3000141a50780048,
  0x801b23001b2c80180810ba900185c800a081005100171080086f8b0000e808000e3759390809e08008ad006d24803084c63401fe65c66801140802351135d10855e080157f00151c8052080035f535c50806637e8ac0042080183b00c540800668214c00503946b40012080dc3f000110804c23c2c80018080025904cc388066080010d00ebbc805a083cccd0002b8802602d97c001008015bb15414c80060801ec70041d08050c9311000040671e800200803d85001388800a16d3ac010e080050b05b24880320805e9f000cbc801808007bb004f84800a2faab0001408000351c3828805e080026500b6ac8036031fe000200808f530006208064080130715d8d8801808008bd014d18803c08098f50001b0802ab575d4009e056f2007c20d847c00b80800ddb00444c80c20a9b577000008803008013f30041c8803a080685d009ef480240804ce10008f48018bfe3bc003808d4240028,
  0x8016e50ac37480f0080425300039c80b409abe4010403269c03b80803d0301eb7c80140802c3900e45c802a39b1a000ca5335140018083c5b70000fc803604101000740a2b08002408002cf0667408114080078b0057f8810805123800c602653c002e272fa000060800551003024802c08029030006d48022080247f0464e88096080004308000710cecc5006e500db0005a0450bc003a423c18005c81e6900028081d1e30000c0801e50b404009e080254b0326688004080c19700054081400800161012bc0809a08007b5035b8c82280800161080028d047a5502109e31840306074cd0001a021544000c080003b08000430458e500820803e110021c0802c0995f8003c0805e1302429080900802ec3003bf080100ea450003c08020a1107d488036080261500f954800e08032f9000d30802408013df0121b8800608024850d3e74803a92af78005c0800c2f016ab080882819a00026,
  0x1ec0380042080015d6a2bcc80540802d1f0071a480f4080006b02ef74824608381b50000a8806c01fce000240804219000d0880561a807c005e1e3f90014605b8d40120080fa51000134800a08006d902277080ba0800cf1011004802006854c0184080022d0341c480480800a1304bce48012053e20000e0800a8508d8bc8006083f9bf000058802e080022307aba4808a080e9801b008043ed0148f8802c08005bf003e9080180800493007960802404353800224359e4006208a082b000050850827258000ea083a19300060c80ce080ab7100313080100802383019650802c08004e109b2e88004027450019a06e8b40012080a8fd000758801c0801d7b02af00800c74cfe80026a379cc0052080036d010518803202aecc002a080169f003c4080be052b3c0006080006d08002cf065629002468ddb000fed0b6ac016c08002f5868a4c80200b4d6c00362a2cb0000a,
  0xaf2180001e1000047a17a2c80605cf8a400123be6e000aa16cc6c015c01e24407c8080b2010001b4803408142c90001ec80503165f400120943a8000c08001bb046a80802e080022336b85c805c6d231c004c10da54000c0800fa3090ccc80081e621400460803ff10007208006080163301d3f4801891a0f4000c0ed1d40048080058126222480120876955000078802c9189400010080071310fc20800e6b6474002208018b9000cc080020203b40028024c84000e075bb0004c0800209024798802c0804025024b60806a0800b570507e4819215b838003e080b5e700038c81c0266d2400ba0894a800f60805d4f0051b482306d193c01b6dd09c0003008006413255a0816c08015910428b8802608014210020fc806c0232e4002801ea8c003eac698800341bc570001208051f5000e34801408069e50049c48006,
  0x2292dc06160802ecd0a28408114a29e58002603171400169256e0001808000950800125137d31003e6ca4e4004e08000b5819ba8802e08014a10fa0ec808c082f69b00004c806a7b86d000020c1b0e1000004803c0374cc003c0800a81002fcc80b215d21800261e2924002e08008c30957308008c2ff80004e0801b410256fc80160824b6b000948808a0800449004524802a08000a71820d080382cd3e001aa080bfe300068c802e0800ffd042db08062080101f4cbd9c80100801acf00291c808016c66c015a0803c89004cc8845c080db23000120801807ddf000cecb6dac003a2272e0008c054c88006008001b7bf958881260814ce70009a480820800649008ad8805c08001b11e46c0801208010c100301c80641bfa5c002a08076030193808018080c0d9000750807a0800aa9688c4c801e0805f990015e0803a0800ce502f004802a08026f50166988062082de750000d4800408006110078548006,
  0xdb9900001e044fc4007e080024b11d348812603e55c002c080046300358c80d810a1ac012a08001fd49392081b80d7e90005808021f100ff00802008011c3013cc080060800a13018454800602f1c800f003ae980064080004308000490cf0010024020f5800620614b4003c08007f7c6dbd4804c1527e4010eb037a8026008038470015e88028080b40d0001f880060803a7901a73c8014268e5c001e1f428800889f1968009c080000d080015b4074010080495d00007c2d2fe8029408003f504956080c07fbf6000c802c5300028153780002408009fd009948808c0805c2f0227e0801212e8c40114024d6400601e8e6c0022134550003223f95400100805ad3007c74800e080c1c3000bb080183fa40000543ecae80046080273500149480380e7cf4000c12bdbc002842d70400621a123000a2,
  0x51dd0004c3c7ff8001e29313c0044081230b0002fc802e080de4f0004988030080009508006f102ad9900141dc7b000100430500006080031d2169b48024cbd414000e1b4a00000a087777900014480180268bc003608083ff00705080020783a40006081f8a90017c081380a67619000010804808000df08001b7032841004008002f900ef408002080030100a49c80ac08003fd003a7480620800419012160805eb29944013e05cb38017c0800de700223084c6021c0c01ac0841c4700013c8076080d5590005a0803c0817789000bb880141a8100000c02961800120310c40018080038f00824c801808d40b9000044802a4619f000e80806b27000fc0802a0802cb70009848054080006b02b404804203d14000080801da7003530802808000df080010d0232e1004e08c295d00003c802a6fdb300024083777700004880060803659024ffc803c189c54002c0b555c00a208001e71b4b088004,
  0x80d1c3004fe4802e23c100013a08002810800509010ab5023212412800560800b110022c48040080580d0253448050080006d113d14807e020da000960801c2d01677480540bf89d500000480124aa0b8002e12e514000e0800d010068f0805808000b308003ad03cb41001203225c002c356e04002402ece400a60805e9f0023d080380481c000c608017b90c995c816c0816f370015fc809c0c7bcc0146034ef8052c0800cbb014ac080065bc134001208006df27d410801208009f501e3fc802627842000460805213014b5c8024c27dbc00502a6104004c08001df03dbe480960cf918008a0faf44005008020c30067e48066afcc88001c080c91f000e70801a0b09a40022091a7850000488014946db0003c341dc800060f7ed4004e08000fb2d5830803a0b2674005c0807dad002c2c8006557908006a08017f300213c83ec05953c061e,
  0x813c99001068803c56e9b0002a08086e9000684807e08000b308003b906dda10168987b1001da080048100627c80aa07c2e8002a53b3fc003002a7ac0058080c48700021c814c095c0c00ee081192f0000f0808c8ef50800180808ba9000b3880280b14f8001201d1e40008080c289000c448016de1f08001408053fb00035081ea080d021005484801e0815ffb000a80800214db54000458ed5c005008001f7028e348136080024100acc881400819ba3000c3882f40800223129400823408124130008788042217f840004da688c00540809023001044805a42b9d0006608000c7c5544c801e080136d009738805008000d36d8338801808242e70000e880220dd664001201e870002008017c9007a50801608016db0042e480080808b070001fc8030249d0c00be0800cf703a188803cd66aa0039070f98001980800f5b11ba70804e02b7f400060fbc280026,
  0x80035908003cb0125e900020668a4001c02c934001808040b705594480ae0800da30051f08020798f1004d80349e0000c0759480032076d740150081b5c005408092d50002d4803a08008e16a5978826a085d3dd00024c80060801ead00aab88008080028d04c628800a047454009c7ab35c000e08005cf044990804e22766c0078ab3434005408053230024dc80c41d3e2c000c081127f00023481a47994ac0008080048102fbac80764b6438001a0801b8309b8b48058080201109e81480023b85100018195620044408001f32d732883100817ef90003a8804405abb000060802ae3001a3c804802f6d4002a01b4c00064080511700c13880300c2cb8000e0802e39004bd4802208acd80006083f67100009c8014739aa4001c3d331400420f7458002c1eddb000c60800cc70153ec81da3635f000760a034f500000c804e,
  0x279fc00361594f800301dfc58000608006bb12a2548036080142100afb0800268512c004c0809a55001cd4801805217c0030a226ac005ac0c930003008008e910ae5080480800f6b001800800c08000ef09d038800608089270002948030080399b02a8f4803208002cf0c85e88010d686d8000e10f02400360806449009e30802ec5ce8c005a080009d06db608042da016c001aa8248800b80581b800f80a18e800c40800985039b4080b04316200586080281b0023f480ae0fc2b800140808951000490805a06f43400343e573400420820c7700087080a21c655400080803cdd05fe9c819c0823251000abc800208000e90649a080240800c610015b88022081e94d00023480360802e3f0010f8802a6cf96c006c080a6f10003e48032081749700026880180234f8009c0805a2903079080360bc0d55000004804627c3a8001272cfcc001e,
  0x1fdb00001240471c00242b0f3c00240d08f4002a49e3e80076080040959bbcc803007323c001a0801fbb0023d8807c080001f08000b50e658100969b57dc00322e03300022080011901ef6c807a0800551015778824a086d3eb00003c81b802e9b4028e3f5c4800fa105f0c0206084feef000148803001af1800040845d1f000150806c7758d800740354b0003c080042707abd8800a08017ff02558480660205080008767428001608000e3041fdc8030080af2b0021e4801e053040001a6e6b3c0012080121f01e928813c080bbf900a890801806f84000ba045edc00a217c898005a08007c30e1f3c803c06e064005a083d0010002588044089b9890000208042829a14034e9d1200044408496b10001588042080ce2f00013c80340848ff700003c8002080022d0253a8801e0800d85001ed4801008008cb007b5480067960e00006,
  0x800061080006d03f6c10018150390003008000e508001cd024631011008305ef00083080f6081494b0027dc83ba0823035000a10806436466800c6085bd2100003c80da1273d80046518dcc001e08001010d22a0801a0800abd122f9c801c381a2c0044081270d0017d480780800a3166d3ac809a148b1800360eb614000cc740ac00300800bb901437c8018080026501f32c803207fbd000c40800529029118801808051b9000c488024035910002a080215b02d384803c51767400440835ca700064c800c4181ec001802041c015a08006bb96b400808c0801867001dd8803440cf80026408005bf419bf880240800955838a10801844c4c0007206a2cc027c0800d3f08c2d481fe1562e8006e0ad2cc000a0820195000af88008040af800d208026810638ec802408006fd002654805405f954001e080067f2a8c3881f0081f1d70000d8800c08004a3080057700852100260844d9b000134802a,
  0x81fc7b000468803c080010d10656080060801e6d02e7ac8020080091d266a5c802a08009eb041740801015306000120805fc500042c80600800515398dcc800e0810715000620817890a7d000fe048e44005e08135fd00103881c808000e3080015b0120d9002c080df55005350800a7633440002099c38005a323dc4001208003b908004cf00ae2100b20800be91e9aec8080080023b01de6c80160800a9300f0f080d208005c9009b64800c16e81c001434e71c0030080007f080092b01e58d00960836ed1000320803a080006708c364800608032d100072082ae0800d69052594824605f2b80100587f8800fc08021a1015cc080e0933e8001c8ccbd70004e080308504faa4805e08046a90013c8801a080863f00326c803c4d8904003428000038189f480d20800ce5009060802615fee4004608007e11fa598801e16ade40056085ace50000e0802e06992400020805f35009dc080dc08054e9003378800803d108001c,
  0x81c9af000a9c801e0329c800160800e2168f22c8048067f8c001e08001f7009990801418d1c800a82e128800283fbbc8005a080413303134480545e48d4000e603a30000a096ef5300000c805c080051b2591e480ae0205d8004008044a100ab4880500441e801ae0800a5785188c812e1216f0014e0841c1d00011482d00803ec905a444803608e06800740816a150007c0807e10b8b4002a0800469448e70801c805908000e099e8c004c2085b40014080023368bb2c800c02779400461468f80204045cf0001e0801bd10028ec800cd8e6f4005a8819b8002a080353b085ac480140802d4d042f34802e080332f01e810801a0dd7dc009608006790035b080cc044fc801f801ecb803a825ca7801b0080017f01f1a8805803f2b80006080031d093ce4800608163150004b080449c9e78008201e1740006,
  0x99a51c00841df3d4000442618c007ebedb980006080fd67005e748026080a289000b0081500807efb00052086b477fc18003c0800dff001b8080ac081d8550000a88030040c68001808015b5038d78800803ce6800583a4e6800900808c390017b88024d040d0000808009d90c146080182ff6f000160819c93000954800e0812ccb0010488022080098900483c804e08000e901a658802a08000c10efa6c805a0800251406800802a080032b03945c8026081e9d70006a080060800d4f0024c4807c1568f400660838597000210800e59fe9400c00c1dcc001e08009e300426881121a80d40014dccfc401a2441dc800e4080155f00942080540825cfd00097883f60800db7075084820a08031430008e880322141840040053544005008001c108004eb018855004601b07800aa0d3ed4001827767c002a08076db007a30800c0800b57002588809c0800049044c80801e,
  0x4c378002e0800d810d95e4806608006a310cf5080782c2c80017a0804d8103537c818608098830052808002080005308896c80342e8ffc001e08021c1031e188044080550700065080a2068854004608001a3104b8080b40329b8004a08079c9006434807808001df68201c804c08002831a2fbc8074080780700b05484720800b8d0018f08006089a54001208001f3012900802008276f1000c40803a080c5db0072e4801a080012508002a1064b8900540ec8d00034080022d009828800801bce80034080a98700015080ba08009a30042548008a5178c00ca1358580048336108020608009c700709480580448bc00680c01dc000a7d3a18002adbc65400303f17ac00301b0bac0026080064d00816880040800a1fa198e08006080017b13c3a4805008007c30262f4801e9f87f800880802b33000648803802906800c608003d700b5dc807808091c100f14c80220800af324cd9880aa,
  0x8077f300174c801a7b02f8007208017a504b6bc800a080236b01d40080380f0950001c080172300157880d249b99c004812ba6c002408210b30004748026024250004008003130074708032080230904ccc4806a0b8a5800920811ddd002ce480aea1f4b800180802c87001d68802a0800101014504806008022750019dc843896490c03780352fc003608008270023f8806a0376bc007e33f468001a080ded700044c80346a78ec0006082b3510003908006080321501eeac804a874c70005208385c1000294801e0fc3f0001802d060007e08001a3012174803c0487ec001e083cfd30000f0800c0808215003918806208000490a43bc802a08164710001c0802e01f68c00360a8e280044080cd3f0002308022080d4330026f48008173c24009c0805815004fdc807c0800acf0f89dc806c08077e100021c8066080b165003288806c080de19001770802a080043f0546fc8002,
  0x3141c000253cd70001c080d6610001c8800c0835f830005a0800c08054190038e8801e08045f500336c80446edc64001212bc20019008009a3004440801e9a4a54006e38543804f818f12800fc0800ab5003dc08030080096b0080208034080011901e3a88030080129700cbe8802a0804219004f4480960802beb034fc8805608105f100059c806a0800115010cf8801a2ebea400405e508400180807a0f00063c8006510438000608781af00003c800c080084118bd54804201f20000180f2790002001b29000306f44f0015408032b301ce48817c080a6ff00403080240803d21018e688028080008b4fd26880240cc9f00050080587300f3b0811e0801d35038bbc81e808002090534a4800c13af9c001608013eb08d0c0804e080069d005b2c82a808adcc00d20801979000d70815408005bf0800653004e49010401dd80003a0806340048022f7400660341100042,
  0xb969840034080085900308480141ac9e4000a080004f1295d080184da3600014db07a8003a1755b4002604a94800c64fc6340126025a6000d00b7c0001b80802ecd004ab0812a092b95d00000c8006080a18d00027080440800bdd287f3880300800209069cf880160800ef92271b48146080059f005590805e080e61100492c816456455c01120afab8000210e7b4000a03d8300012787164001a0806ddb019da8800c08003ad0051e08004080050b53b248807403e710005a237f1c009403353400660801039005b688248317a58003c080025f09a840801c054c48009c080048b21c510815e0c729402ac080063d016a0c811479d804000a0b100000ba0800301057bf4801803c63c0002081bc610001b88028083c9f500025880c80401c8001208024c500629c80880810795000a4480867ec5180034080076d003ed0804e,
  0x27810006e0415f4007e088288003408007d30cfb7082c0080013d287db0809a080122900bb5c800e0803dc1001c0080a09e16c00006236cf40032080244d031eb0800a080a693006894800221f68800ee0800de70085bc8110080014b01fdec80ee0807091000de080140811813000548802e0a36a4004add1308002a08018130225c480400465fc00860b3656f000008800c063a1000400800329028350802609332c01a2080b6b3000b4082b4163628006010faa800700d3338001e08003b3007a1c802a08008dd48862880440808329008660805e4db10400f628a11800e008015250159b88040080035b10e6a880180661380056080055d66e95480de087820008e0cb79c009e0ae308008e0a9e5400bc080d34300150481de079398003605d83400e454f27c01ee0ce94800b8080404500622880e608044ad043b7c803c,
  0x7c28c0028069d74002c06bbf40018080472900d33c80063c9f9801c6080254b02039482e20804ac3000ac880b60fff7c000680eac000b80806bef00ddd080660803f5f011b1480ce080136901916880d2080035500445c801c01d0f40072080153d0167b88066980afc0012080edf100013881a60856f210002ec815c08019ab00ab9480a208001af017f908010979b900018080021d0fc6608036082c5eb000984800c2060ac00a2080fe930002b88026080355104054c807c080031d2e72ec81ee08aa2801aea5e82c009808004ff00364c801e0800b89001810800a0802c93000744804801ffec0098344fec01c8080b71300aa8c80482b9294001c043b0c001208000bf0e9b20807e088fd40050080acd900914c800608009ef051c988124080030106615080d8080038f036f0080d211fc040086026b3000642e49b80020d5c72800102a28f8000c,
  0xd7c30000c08029e303d588801e07c214001c080026952d424806c08000c504ebdc803895fcbc013c082f4bb00074481767f3a48003c080018d008f60803c09c28450000088040302b38003268141c001001e8940014071e0c0030080f04f0057dc80060982087000010800c9d1228003c0363800018198850003a077ae400240828757000414800e08003d7177d18801630ab8400362ecc2000360961b9900002486aa08011630010a082ac062018001602217c0030124194003808001856a805c800411769c00020826c810005c080220801e07003864804acc5dc8001208006c50067fc805412943c000a68d948000e0800eb904b224802a1004780070080030500c978801e080006d161de4800c0239f4001e1832e800363c2d2400de08000350800139102c0100087a7f5000180800e5d00a4c0802808007ed038d908002,
  0x80b9d100822880520802a1d00563483e00389cc002e0815a1f00241880f01f18c8003605574c020608013370d055081aa080173301e19c80be08002934289a08038087fb0000a0a6831b00000c805430d0bc0002024950001212818c00664800002a5d20ac040022c800092084a9cb000064803402b1ac00260804bdd000b68802a08001f70ea76c803a08019ab017ca080ae08003df03d6d4842e080022d080026b021cb9002e081c1b30000b48018d8f9840012273528003202b7e400e4be9aec001e06b350008e08e3a4036c23a54c000208001a51c8fb8800c1f240000160806d0d00720c80080802773005534801e0809a5500017880640801cc9038940806e190f24000c080113900efa4800608001af08001f7037dc100360813c250000bc8022080109102cfd080540808735005448803008004a300aa28806608004d526405480260800ceb046190803c08045d90328e880700c7db805e4,
  0x8001330800287036721018208008cb008024811e08043eb007e60800664ef24002a39270000260805713000a3c804008001f70bb764801208006410039f080b005533000be0828459000bc4804a0800e1700dea080460800557008ab48080080b98d000f14812a03aa40010e06d65c001a78f43000180220400028236f7000381ab880006a08022a30b95148008920df400048d56c4004e08000471a6508803e080060700454481ea5b73e8042e1862a4001e080010d0533f080e408012d1004ad8804e0800ef900137c800418389400429b37600054099862b000018801408006b90a6a30802808023e3001500805a08007452350748030092ef9300003c81380b82fc0008080c49900017c802a0802f81003ba8803c08000e982a8a08012aadf5c005e28ca40006029130000da0902b4002a080006d080024b02253900040ad6d0002408004eb748128802c095e3650000108024,
  0x8020ff0221d0801a07927c006a0280c8000c08000e30ad790800808008a50104008126080cfb30008b4822012decc007a11af8005e0231fc000181ea77000920802ff90035548022080062b00e9b880240800071080016f214e6100120803cf100e51480080806d2500134c80360801319022dc0801e5113cc004604dfe8009c072240012c1a1af80008065378003c0801849016160804608905d700006c800e8acba8006c0801ca3003f2080a0080063d2dd7a0819404608804c80800d870977c8800a0332c4008c08002870db5cc800608415c9000170802408002d701e3e8801c8a6390010a01e3ec007c118b6c007219a940000608004cd342a148050088ffb700001c8042080153d0bb1b0801c6b76d80048080169701594880740800a85a17f20800408007b5011478806242298c0028080334707c4f4800648cac800420812eef000114803c08000c5064bb4804e,
  0x800ed15e9d30801809825490000208028081f13b0001b0802008a1e1f000070801027e61000205eae3000286380a0001e08006d90065c480961b0f48000c0801039003c60825208012b9004adc80b0035884016e0f1cc004a80800251013b30800c0800419793518800e0801f970011748034a4c3c400080a4c9c000a08069e3002130802c0800d8d0d11988006080dde70002548034080cbd5000fb4811c080b5010004cc802e0575d0002a145ee40012af3638001408002dd0117b0802a1662ac003408032cf000cb4807408001df2b0e1c801c08041f300216c8192080006dab7c50810808000ef080030500f36102ba117b2402e60805cc9000f6080d259768400448492bc000601f5c8006604270c00180801d69001a44800602f260001c085e18002408003c73796e08030081208300024080148b9af8009c0830b4100056080be13ba2c000212e9e00058,
  0x3cd428005647e694003411637c0014272cfc001e0802f7d00be008090c5fea0004620e68c00320800685002a10807807bb000046088afaf000024804e080340f001e488006080075100519c802c0b885c007e08000df016fb8803615cb14001608003710040e0800e438754003ca4c41c00cc080151f000bd481c20ad3f0006c1e5ed801bc080510b002720860cc12e780024d5c980000a080316d002304802a0800d2b00214880121b8fac00060800d4f417438800e03698c004001c5cc002a0801c8d0efe68808a080024b00c5048092b60740002a5533cc000a0801c0900bb08800c080a24700084080560804165001ef4802208011ab01e3f08012239a24002a08065530002e8803c0804c990007e0802a080518f0004448006080017f0800185026701004e0804c1500d59c802c08573a100007480340800c9d2ef9ec8012069480002453c6580014,
  0x8003553f14e080700800ac10a2e40802a09b2d4005c045b540112080a76b0003f08002154dd4001208232bd000088800408006790240608002080051100401c8010080081547f0048018048ce40042087b9e30000788044080075502b780806a08010030a214482f4080052901d664804402e68400900800b5700fe1481960dfdd003805928d00042031c7c008208005fb0044e8806e1af1940064080006b718e3c803c2f09040002050a9800120800d4f3467b480041f805400260d99f00012088d24000c2dee04001e080166d0013e8800a08048b90061ec802a08003371395f0800603305400260843d1b000058803c080024100736080a60801d5d00bb5c80440b2754001c08008ad05913c802006f68c004e08000c70874d8809424d6b001da908d6c04b00801d7100093c804e080004708000490baea1008a6702540084d1667c00020cbcc00064,
  0x3e07c008608005110efc3880580474780116082351b00010c8004329274003e423cf8008a0805d0500205c83a202dd30000ccecbe800b2080002b08000710a8fcd00240810a7b00045c804808027c102441480146da18c04723e65b0006679845c000c056ae40006af3da0004808005d5002a3080080b960000420837dbd0000d4801e4d2dc0002808690ef000090804a080eb01001304807e08047dd001760804263a4d4005e082d871000120808c033cf8002408022870123408094060198001e08034450022d4801e070c200036080093509ed9c801208000179c94b0808626ab6c00a008000c1740e2c80440808a1901021c81a2080963b00bce880ea08000b3080013703ee15008c0804ee9001594841e0800a2112249081ce080e37d00111c800e21c868007c08003355db5e0801e086d78300018c80980800aed165b0c803c19e8e400160854ca3000090801a0bfda35000004801e,
  0x800b51008c44804808068090071b480400805623000534807833294c001403862c00102f8d1c007e0a479000120800c0721810c801a3851d8004208000b308004c7021dcd0016080510d001ea88014140de0003c01e7b8001608047170026048024af6e3c00500b68dc001c0498fc00360db7500014080012505f1c8806a0800199129a5c80920786d0019808020c30300a080ee0803299001eb480360802f050030d8817a4dd09c005c08000bf07343c80100fdfd4003e0809ba10017f080125f17840066081f6910000e08046087b46f000054830008000d30b43fc81620800c833665d082167e26dc000e080033b50a928800c0da1700004080189b01909880ba08243b300011480568b8508001208003e5009bec803c56dc14000a08007eb1020a88038080692900f238801e07e59c01bc08db0d900001c8018094aec007e080048103636880040815f430005408006,
  0x801c8111d28880180800fbb01714880b4080007f095df0808c53c7c8004c080009508001f7031fe1001278b2440042080067904aa1880ae038afc0006080128f200910806e6fe5fc000a6789600032d025e400880803b1100b55c803253b148000a0804adb000da480a4084749d00005c801608000a308001df02f581002006b840009c36587800040800a8542ba00802625e5cc001208ae9001d8782760004e080305b00066c803202726005221ff4cc019808095050010cc805e079a7000c604461c00080800b232d9074808e036a98001208015bb0017ac800c48a914003e080127d08984080228e55ac002a29b5a800087ddad8004608005abc89814803e081c79f000190800499ae18006e080024b080047f01405d002220d5b8001ab2d68c00a01da80400aa0808bd500f6a082ca08055d900054481120808be1003ca8822208021c7041cdc8248,
  0x8319b800220dbc9c000e0803209009b68802a6c776c001808000c503a0548090179914004c0dd40c017c100034006408020ef00237c801a08734270001188022c3b28c001a08003a1005140800c0800d3d3acc288012082ecb50000dc801208077e90069208024080efad001598803a6aa55c021008017d500576c82940832ff90000b484620835cad0007c880300800035717618801408142870005f0800c7cc16800343632d0001208d18c00aa080926b000908803a0813c210014dc804a0800cf1053030800608c0f3d0000148004080e33900060c80080800d2d002f24800c08e954f00002c800408001b1080038b01dab500021e6248000a080362307fa948020228a0c00480800745088cc4802408007371633ac8018080109101ed948018080f99d00262480ba02e4f8002ec5268c000c7ec86400560805cbf02946881f8080114700168880fc080092f6748c083e404292800a20806dcd00467c8106,
  0x8008710025d080a20800b8d07f44480120804b49001798802a08019fd0a813c808808090fd0035048002080002f2ab98084621052bc0208051a14018608061c7000360800c3b4678002c08008510048b080100801ba70050708018039ea0001a08128d7000124807e080283100b63080d6173fc4002c083aec00400806cfd012a148006080089bd9cc20802a08000b3015e64803e01ca50003c0f4388001008024c50013688002148084001c08edac005c0800649d161a4800c08004cd0073f480943ad8ec0120050a9c0014080594b0046e480700802dd3001734804402f504004631d11803f2080615700b954832e95e608011404a940001a078784002808e01590000248056053cf0004820db00000acb9154003c0806a870004d4803c0529bc00060806f5300057080020838b430003d48030080e48f00027480340800a81010be480320cd640003c,
  0x118e380058050a480002080016108001750b426d00181c8884007208017410056808072021d0c005a035158002832ed88003e080105100c0c480540612d4016008002411477ec80da0800185775000817e06fb9400a419180c01360802921000bd0803c0986c89000018804e2db5140014047f5c02a61cc7a80064080328d005a008014301588004e2bcbac01ce04d8a0001e0803661058264801208d26af00004080160802047040bb4803004f9bc0006080121f066c7880cc1148d00122080044f004c3c824408017230056648036080545500aba8801a0812715001e5c80240802f83001904819e073ba0002207e264003008005cfdc51a4802a0800a4981ca08803c27e3d0000c08003735bfcc8809208063ef00dd5480cc029b7c00cc08002397c044480a60800b2d00163880ba070b0c00f00d131c000c08002875976cc80509f3ed4004e,
  0xde85c006c080dd15001964808e0800c9d0085c8807a0807217001cc480760814fab000108802a0256ec00120801edd021d2080e4080040901add8804ab42fd4013002562c002a08001c9039d508054081001b000738816808003710125b882720800e35004bdc802858aebc003eb9898800ee080002f08433c81d010867c002408002a5049da480fa2e6ad000fe058c84001c08055ed00081c801a149158002a2ecf3400304336ac00402a00b40026080010f08001190318f9000c0353b0002e0eabf4003c09402c015816528400ee08021f50020d0803c1d37d800c004570802280803dab0053288006084fd5900003c8030080e2c9004eb4801a0eaed80100080005903a4588360080017508001fd08cf59009c0609f00014080035fa2410880720363d400b408069e300372480420835b7500084880180804115032ee88004080008b08002770c5a01005a6b28540002,
  0x52e8700002af477c004603b88000a40804f6300c248801008053e90137b880308f1378006608004cf00bf04801402d6a40052080031d3973e0806c03e328011c0800f7f0098b0821608006d300b1d4802479873c00180806a3d000d4c800405985c0012080020b0468c0800c2bba080006cec1e400240801ec700117c810403454c0078082ae8f0000c4805e258060001e07ab1401820800821dbfe6080b2080bb4f000cfc806e081cd410019608046080006ba0f59c80024023500144080db1d005d3880e808049e1004038815c08000c508005b302130100380804ce7009f50806cd20ad802f8080017f080bc88014089d20008e08062dd0003e480180802e1f0015fc809c0884b71000114801a08000b50174f880121a2274002a0293b0000c0801615000ae8806a0800d810069cc807e08005092237b8802408011590300c0800e0810993000d9c81fe080132d0a2808809008aa8bd00003880ae,
  0x4c8d8000c08025d9017d30802002c5d00028080023902e5c08060080005313560080180805945002d3080f008007db0065108062087755d0000c48096080028308002bd034a01013c0836c670000d8815808005bf007e5883047cd8b002d808033eb0395e08012093bbe300001480700801ea10018cc80261cce1000040878b4d000048804208000bf6c3fcc803e08054eb0005a88012869da4000a080015b8cefb0800e0800ed100212c80040271d4002a0a039800e035b1d8000408000fb2a0bd0802008028d50019f0801602204400ba084509500051080c01b7830002c08003f13b95a881e61d016400ca080be93000468800c1bb760004228800c00780803c65033edc8036080014b080015119c1410080383cc0019823da7000b201a8d4002a08003f50ff348814c080383501984082a66dd06c0018080f6070008a48010081e3050008ac802c0801a7b0048ec801c08038e101cd3480028688100040,
  0x826bc100095c800608000830800137056a59001608002232b5ffc80680801dc50037fc801060e06400329d20380414098780003a5e9dc4001e0fce10000c180001f2d34c8801e0294e40008d78bdc003008009f59acd74805e080085146f110813a099f2c010e080728f001c40819e023164001008008692719d4803608002811719d88008080026501281880580d4988000cc8b86000123699b400360292b000320266bc00c43b640c003217c9c000100e65e00024080021d01ef78800e08567310000c480d808116770029cc81080801c8d00220c84ec03c544003a080e25b0054f080306292b0004808002651b8ac0807e08005fb0df8e4806e083dfdf00047881320446fc00940895a670000248026023690000c08082850017a8801c05dfc00032080121d00b0cc80403d233c005008024af001f1c80040802a8b00063c802a08008cb0320a0803c,
  0x800a610102c881d272a56c003e08021a1008908802a081db150002ec806cab6134019c080080505cdcc804872b19c008a08007512df360805a080085f001ac480380903f400460805ca7011a90800e1c489c0016067878003c0803b710046b08024080103d013a8880da3becc40186080139f3802b8823230e97c0050081909f0026d48028931e6c013a0d4c200030032ec000065051d4001614c7d80032c44f8c026a080044f170dd080406accb0008a0cd10400b607f7500064080008b1120688014341320002e109bb4000604b378001208012c1014a54805a1396200044064a78001c080268f0109e0804a03958c03701745f4015c08048ef0070bc804e080017b0dab088014d437b00006120db400f6219148001eca277c003a01bee800360802c770210e4800c0885dff0001148008,
  0x80321500399c80a8080243d07f29c8036155d0000600800ad91c9bc0802c4c0d1800ea06b44400780803a2700316c804612cfd8000c08006c508fe80800c08003ad2dd5a880500a0d4d5000008803008000bf02be58800c02501000480a7fc0004024204000b0086748d00016080600800abd0031608276080017f0c812c807c0886f2d0000e4800898bbac00161a0a0000080801f49001430802e17480400606f6b94008c04583c00542e472c00d6080610f0082388038941e8801d80800ab504d5088224073900001e08002c5005fbc800a08004fd0a69b0809226015c004008001c10173c48014084be400ae0806241000cc88016196b840012373ff800e41646d00018075540007208ebaf90000248002028438002a08214bb000d0484a20802c390132c080020245a4001e742480001c08002950d5918803c08001610a047080a4,
  0x2b68400cc080002f141e5c8322106f20003004f44000785f079000a23c9c6c005608006ad0fc62080042505d8001a03639400041687ec005a7cd928008c027e3000120723d4000c4fcc4c004c93e5a400a208001c9041418801a080474b0003ec82680805d410077f4818c080074b0028148048080999b00053480e602ce40033c92fab8007c080083f0b1e7080387289e0002a121b5c002a083862f0000688088063948008408017cb00462080141c6928000635d5b4000a08000d3030c18805c0800139028be08012080040907e1b4804208005ad00455880221e7cd400180806317004b6c80120814b790001e0801408003a100ad98801e0800259a49c8c800a06e98800480679c8001208003c72893bc8036080059326ae28833c080077901335080b608001b7187774806a566670004a11d5a401502bc4ec0250,
  0x8fc0cc0006054470004e088d2fb00011c800432b254003e5fb9d000360cc1fc001608001cd339ca880360800d4f0377dc808009da5400601db6ac010e0c271000340305e801bc0919d7f0000308014974e28002408003c7007940804e08022850016348072080307d0196c0801002b1a0017c032fd8004008000ad02d918803e046cdc004009233400a40800d8d06451c80c00802e01000904815a21edf001b00816789000150818e03e8dc0012080033701f73080404432b000600dc830000e0801f0d00469c802e080010d618768800eae995c001279eed8005e02ac6c004e448ec001280800a7500c19081e40805ddd0144a881a60250fc00460215d00024196d880020187a480016080477d0003cc8008035a1c001608000971c4d6080083e039000880800065041c4080a408012d1403088807e,
  0x810c19002438802408000531829e0802808057ef000390804a01a1c4009414dc3c001203189000060822f9100015c8012061c80001a5983fc006a047e38000e3a3b8c000c080012501462c802a3ddcb00010bab3d0005a4930140284081d7c00060be7180126094ff40010db08340054095599300000c81c417a4dc01bc0238b4000c08001b7009b14800a08002bd0165a880441f8940019008005e700fc60800c080023b0082c8802a0800e570089dc801e0801e070013f8804208024cb000aec806e08012b5002f788022080034726ab7c80620847f110000508004052428007e14670c004e08277d9000450830e0801d990ae68c801c31dcdc0020db950c00284299240030080065b0027fc8042080050b006a088044042da000240830aa9000068801e086970f0000c480d208001fd0158f8800408000df0dc8f082f408024bb0d68788236,
  0xd2ac8c003026d57c004e081e5bf0000c080ecaca6f8020245024c002002b55c000a0800bc301d790803208005fb024e1480480971fc00102a260400721001b8003c080d8bf003ea0808008012372405e08016711da40038021394004608011fb1e7bd8805402b170007a25813402ac0500e4012c3a534c0028124eb4002a8dde4800481aadf8003c080007f080020b149e810006520e0c00360803a51023b98801408003fb626c60800c080102b001d788096080067f003d2480d00800683af8ccc80020fc428003003adf8002803ece80026080008b2abe6c8028084365100003c8078080092f5cd4ec811c0ed49c05ec08002a1090e34800c08043f9000f248002073790001c08019fd004f6880029d4ef4003a08d95b3000060801a02c5dc00467a42a000fece201c01b0080457f00188c800402e3a4004a,
  0x11767c001009970ef00000c8072b879e8001408bb0d9000040800408005ab456be8801a08266f30006d4800c01f0f40022cd27c800f6080358d0155f4803e08887830000408034080139f004608802c08009f5b6ea8080540800abd00153880340821ee1000990820c0882f570000f88016080007108005030547a500c6080009d01f9e08066073e24005c0c1ab1b000004814877f2a40296080406d000860815c080010f08002cf08d249001846bc5800541a6fb0002807098000067004ac0060090d44000c0d431c001a0804ac3003118804c1a85300042080d99f0001a48138080109d00105c80381cb1c401805c375c00300796e400120803ea10011988004080fe090044a0802008007f701f8e08096029d2c00c60533a800160800581002f4c803c082b7c50002c4805a0800aed008910802408013af00f168806608011c509ff0c82d808020110ffb2c82520419a8006aa673f4000c,
  0x8b81a1000030801a080708d000a64800c9b4b54006a080264b01113080840854485000078802a08001cf07383c839e08010250065488124080017bcf2d30802008002b3007970803c0fc9380016089b4230000fc805401ee7c001a07ead0003c0802ce100a8888400026e9800540f79b0002a0801b9d002c7c801a08000c71ebf18806c080026500a2b080282848e00066080002f06e3ac803c08003a9145974800e06bc800060083621b000140804808016c3001370806c08008a5018448801c59b0e0001e2d0dbc001a082a3350003108010099390000c9a78f8009c0800c6d052d40834204736400c00800469018e1c80541725fc001a3571a00006043094001e0800fef2186f880120805179000cdc800408080c9000e648060247e5400982b04bc005e032f40000808087bb0020508088a3a2e000200805189000e60800c0800355013c2884de08013ff00498c8050,
  0x803929012ef08342080432504ad148022037968004231b4bc001e0eb0f8002ccd68d0002e0802c9f00117c801808006f100f44480020816d7b0006a080881abcb0001401dd08000a0800599014514806602c598002a080065500305480ae6ff5580002080396b0385cc806c08b84c00c00803d790075bc80580800283028a3480b6080008b08004c701df61004008002b3080045d0082e1007e084684100003c8278080f637003fec80ac08024d700072c856003a46c00dc08059d1000294800208224ef00022080a80800049036dd0800c1354a80010d19b08002c046fc0002e0809e95001ac4800608003fd034278801e0806f830082bc80083de2d4006698b940000408000b308000b5d0e139005a080470f00393c801a080d34b00029080240804dfb000a7880280800fa10aa5c8800808000a702b6b88054082272d00010080160291fc0036080ff4900082880f608018eb002d84805608003df010e5081080fa3400028,
  0x800a31030c508028080044527bbe08014587c08001604089c00600812f79000d4480600819021000abc806208009071da848802e09a13400728f1b58000202206c001e086818f000068804c0800017157a70801469f028001c08002f9645ab0800208035bd0140b4800c0805d19001d3c804c565f44001e080e7df0043208164578228026a02a03404a202dcc0005c0801147052238803a072bf4002008001d308002ab03b9d50048080465d0035bc8028080040f00735c80780a3b8400420803ab70004808006104094002c08005c9050af480421996d800420817c150013c4803008040eb03301c804c0804459008d9c808a0800d8536e56880605a8a180014080afb700a6a08070080035f0099c080540c3d680012172e8400123a101000023c57a4003a107b38006e080064900349480640f9eac003208eecc1000050850e3a9e0c0104080e3c900061c810e,
  0x7dd44c004c0800dff0037ec801296cf60002407dcb80054080005310a850800c090a39900001880604dbbd8003028c638003808002a50104d8801c096896700003080445fd188007203838c007e0800371005f78805e080169300c41480d808008a505ce2c86a82e7acc018e1a021000300801f7b099a70800c0800065050498801c080033700c8a08068050a70001803136000520804d2f01cb24805c362b6400881fcf14000c142b8400148df7840018669a840018038eac002e0800283019cc8806c02d6600002212eb4002220002800e60802f0b04285c804619e84000020813bbf000104801605f9d0002408290330000a8802a17d234000e08ae55900003880181d9b18004608002ef1e456c800208dba800663818bc0166080151f1590008392080041b0043b482a6081d07b0008f08142080da3f00122480ce,
  0x252df4004207a0f800042a62d0001811e440000c01bbe8000c080254303f2d0801208004fd08e9a4806802285c004002b8e40032329cc800ae080012508001c905ec950166080122904be1085ac08031d5000f488084045690004e0804955002a9c802608001d30a9948800a2b8c84006203857000340414d8009ed5fcf4000408001fd3464f4802608009f5019208801e09427e3000014803a83c448004a080c3e300227c804808ace7d00009480280801a2d00426c80322a4930003609403c0070080011b17d144800e1b4c28004208d3bb9000014803a080026b1384b080200800611007d508016080061f28347c80080800f5b039724803005b69c007208021350eb3d080840a5e98071a08017b30b03d480d20358d0001e080082100929c804203ce30002e0802513068cdc80ae0805a2f018f1880140475300010080079f006150803008007450ca6b0801a,
  0x8002b302989080060299b400040803fd304ac1c806c080b827001e5480320801d63022900806c080007110218880222a9f840012255cc000306743a0002a08008dd034254800c0800d79003fcc80da05e34000240825015000328800c3fdae000960800df300b98c801625e7f80102080016f01ec6c80120804061001620809c08001a3013fc880540800f5b002b80806099d5c0009008011a50dc02080a403323800760218f400120800f530016688024724500001808002d700bfd0804266c1a40054080036d0527ac802a1f3dd000b60803eef002234802e0800e5d0d44d8805a099e2ed00000c801ab0c620002e091b50100003c81680846e370001a48134646b64017e080040fabb0d0840408043b50010a8804829cdb80012085568700002c801e7f84a80064b8da90006808014d5019a8080605e7fc001920364340052bd055800061c55640038,
  0x2c1ce8009c0ad32000725ff14402025aa78802004965b800180801d1b02b9d880a2082facd000424804013296c001496288400228abb68003608019b10088d4800202b258001c08151bd0003908044114608005e893d240012081a1cd001ae8833040e378021c01cef0000e08045af02a7dc800c0801a5108ceb4801802d1e4002e080094d00687080ba0802b99000b7c803e0bb4c00096080080500749c806c080022300bc0c816644625000985e27c0002808006ad1abad0800e080534500079c80961552b800240800095034b208004a527480072088e45100009c802c08001bb746fa4806c08019db005a148016080c24d0002e880320801229034e648094d6e5ac005a0809d27001428804e07f62c003608001f727b8b080780ed42000140800551155458800608023c506c3c4805a4d2e6805140cb850033ed3805c0042,
  0x80109306d518801e445ddc0012788478003e0822b470003c480cc28a1dc003410e30c002cbdbc54018c1353bc00b208025930010f8800e11cf5400580800049080008bb9ff65010ecb6d300020082bb9b000070806610a9ec005e0802d4d01ee288066028adc000c096497100000c80120802669000960800808001e7026330804608000c502dabc800cb3fc04003c2eb954037e0827bb3000888826c021fe00108080bf5f000a908024083f5450001e8801c047f700104088f3ab00005880102c06b800140800edb170b0080a006354000020800e7562463480160ff5d000125d177c005c080013d024db480520fa290001e0807187001344807e036948000808100610005388024080003b08003d1085a81000a0800191037d1c802408009ad009ccc803050f4cc032c0875fd10000dc80700801ba7001b2481b60754e0002008004a30060a080160801b8305c70c800e,
  0x2029cc006c048364008a06eb000052376284012016a8a4044457590400128665b000c00357f00066178efc002008332ab000364801e0802029003ab8801017f868004403040000600800b5103b2c08018080079f4c1ed0804c08000ad025998800e1eccd4003408012cd001d4c806209da90001e08009891013e48042578a7001b601e7b4022e3999c8010205ebc400340800281017124801208217030004c880180803067006ee8806c2e581000200803b2d000a10808409d68800b408001cf080036d0294e101260808af5001ae481440800a810023d4813860f2cc00ee0801b47016d4080142969c8002e080049d489ec4800c15e6f4006c0e5374000c0be1f400140800c6146f4ec80281084d400c008027730162fc805601b89000180800c6d313060862e08000ef0275f48008051a4c000a0859cd70002a0800c,
  0xae53c00043c5e2c003208145cf000ac0802a080c203000424801268c21800540815cf10000e0800a08b8b4001e0800cb90017d08104c3e648003408000b50382e082a203896c0006080033b02e8d0811408017e908b588834274521c01bc086b2df00014c8004020424001a080135700485080a001c8f0004205f22c0042644f88006c0830f8f0001b080140800ae71026e8807e080055d034ed4803030dda40024845aa40016155ce800300800425168df880020c3104000c08021b50150bc805206f76800080aa2c350000088106080015d00a65c80d808001d332e70483180801aff00a854815608001bb0a8ff0803635d9e400ea080003d080018d0832b101860800161017454809e0d2398010c08007790223b0812e06683c000c12afdc002a02d338003c08178c3000850805409f2780010080088300268880260774bc00580800f531033bc8020,
  0x557894007c2ad29c000208006a1022a50812a08016ed021bac8062402fb80216dad14c011e08109930000f0806e08001370fd00c803c7350dc00121d3a68001008017c90012a88032082034008230c75000860c5374000408108b300017480443e821c00c00fb8cc0136029da802c428e06000da080037700890c8028080048b0d1604801a09f938006a080d9430007bc801e12c618003e2f59e4000c080208913bfc48040080085d026f7c801808001a51ef3e484c4d806640016084a6ad0000608056033004003002a11c0024080097103869c80406506ac00060807b4f002ac0808003e74000582a32d0002c3eb3e800060ed38c007c3557c4007408004e1012e6c803c037b7c00720803ec30008f08058080312108274081c80805d950017108048080004f080010f060ae10126083fb3900009c8006080035fbc0a48800e,
  0x804bbf0022888018664b2800760802467000b1c807e080005308000c59cc421034e108c9c0054080017504d76c80180814d410001d4804e2a52b0002032dfd0000608268eb0001848024081309f0030c48028080157f000cfc807403460c003608000c108d178801c0f8ee000ce05018c003c911fd400160808ce30001e0832c029378000c2a677000729774d400f608009f7008560805808003050b34f08014239468003c0806283023cf0802e08016af0f8acc813a080265910b700815c084036f00011880a055b01800f20827c2500005c801e0819b250005a8801c08001af00cf3080620803c970027d480a608024170008a0801e1fc794003208009a915f200800a082179f00015c805442ef4c0020080159b000b5480120c4a600042051e4402ca3bc5e8010008187ab0013988042aef5c4007808077f900e0c4801e6c7758003225885c0058080505300bc04808c,
  0x56367c010408012410f892c80043d29cc000695cfa000740808ad100a348801e08036ad000424800c081a2af0004f4838e1714c8020a080003d0ab384c00e08e60e7000038800c6efc80001208131b3001684803608220810011f08046080048b34b18c80aa08fc90008e080015d0168cc8042080004919b63080500800463053e308054a87228001008008cb8a7938802030e8d8002853de8800308cce68010404cf9000ea10001a30099dc80580830553000a2c81a408013c327ffcc80e4080625f0102fc80020434c8002404ec700054080474b047ca8800c08e1ed700001080cc080019100a148801806c4e8002e0800c410036fc80140c472c0022080011b4d93a080080a4a10005806b0a001620804bcb011f4c82f4062454004208010a52bfd70801a06c1c4004808001df080038f00a33d003c01aad4002411f78c0070047784004401e43c0066,
  0x11bbd80012082ab5f000084801e1d04d800b608001a5080062b0175350052034548004e082b30700030c801e080121f043da08030080096b0297008050024ce000e2100005308000a70539f501ac269d0400585cc754002a0f0840007a080280d00ea8c8042041078004e080c56f001c1c8006082da43000a608076080673f000d448030069c6c00c67c2a9803cc0d7af0000825e46000060801b5916013c8060080187d0014b48064080023300b5a482f608003fb0062e0801e1b13b4007202b300008a1725dc005e0b8ef0005a080010708001b11b282d002c025f3c00660802f1100075880180283b8004206be0400400805abb0033b4801ec23178001203c24c00a26f6d800018035a90000c0df27800320803eff00a744801e34c948000a08034010015cc8012080080f0503a0807e080063d079434806008005b30285b480900800d8b03120c81a4,
  0x2908b0003c0800827183648803e07cb5c00b20853dfb000258804e0803841008184805c0945b7d0000148156645ad8001e081723d0026e48094020a6c004a1080a000c4080098f0fc288802c448f0000a00800295007d40802408013bb0f63d880300808c8000c653100003208003df262f3c80040801b47053334803c3de0fc0036083850004a080015b095c74819c0800db711cf34805a081c08b000090804208026b3000b7c801e100001373b45080120801ead0cf81c8042080254f1059d8801208002393035ac802419dfdc003c5fc70c049e0800a750520088020085e6d90000388006080c9eb00014c80060800eb9119410801e05b9f4001e080bedb000ad8800408023f90a10d0802a0e9fac005c021d840006022bf8004c08002bdd47ae082c00802c2f0a9de0802406936801021920c400240801d7b0f37cc81620804fb70002d8801c0801a870d40d0801e080026b08008bd007fbd0096,
  0x8001c101b4a4805a0800b290306d880540801d4100102080127fdbd400080800e4b009cf4800a08000c105a2588026080332b003634805e08030a907abb0801a08029d502b8d48010084665d00017480b009b519500001480349c116400140802f2906524c80160801db3009de0800612fa5c001e18000070800089964e49002073fa98004c089340007808000e908001df011d3100c008001a30800223019051015c080202d009048810e08002d711ff4c82a8482744002208011ef071f888026449e54009a0e55a80152080501d004b5c8046b4eec801160d8a0400940804847005d5481aa080472903f45080321202cc0028080065b050a2480240800ffd2f37e4800e08019a319047880060821fa9000974800ab44d58001e05dcb4000218ea5800886d9f3802e40dc540012c08001010e4a1880541102c0003a08001f7080040700bbbd005c080422902887c801e0805b87004288803408008293a707080141ae778004c,
  0x87e170006a08070570006e4815e4e7300000a08003e5010b0c801401d9140018881bf400401da51c0026080013301af18800a080010f04bf3c80446bf1c400220804d8d026f288020080122b050c788024165ee0005a037e4c002a0cedf800786117e8000a9be05c002a39f000000e02db0c004c98652c003608003a100666080141521f8006008002a51c0978804e08ffbc01380bbcfc00a80800f4f005a948174080110b023c0c83b411dd6c029a08037610025d8800a0804bb5000f84800608000831076b88008080b17f001118803a12bde400a803dd1c0006cc98e8001a0260840016032598002a0800fad0322d480300810a2d000f248024081bfe300195c800208004c1005c0880220817eff00179480e04eae4c00280a980c002402091c003008006bb5dceac801e06498000de05586c0024,
  0x4b4e0000608001fd3fa764800e080383506c388807e5b327c000c0802dc7000c34801c080059301a16c80ae1f3f50002608382af00014c8028b9cd0c001a0800f534339c0800c080017f031f888022080059900c99c80865db228005ea68d1401c8080834d00036c832a080f1750006a8810e8654c4000c57c5c40002080032b202c00801c0d3518003e8cebf40136080003d042c608380187120000c0800d01028c588036638fcc000a08013371778b8800ea000f40042084d2390000888024080c6b9000e6080641e7968000208077210153d4801c080018d0149c4800e080050b47a940800a4cb8c4004a96f2d800180800125251a68819803ff98004e080dab3004b748018088c8eb000094801615024000120806e1500024c806c08003fb019794810e08000710b85d88348080015108001bb071d19028e0802593060744806802af4c0040040824003c0800a8103108c8092,
  0xe9840021008001330561a08010c1fe0000c6302364000c28979400440477dc00160951d950000188030081b13d000b58803e08040210080b4801e0804e3d00dbd0801c081be870010088006035a54002a08000a708003a10281b9000e0622ac00c40803e290006cc805a13ea2004460807af900126480be0948a8013a081727f00010c80460800d1337b168802414ea700008a237400016081285d002afc8044d2fde4007808e064002e0800fb30c00c080060803055050ebc806edcea1800280802681001b78801a0800907009b8c801605f53800420454140006109ba8004401f190007808b8a2f00002080fa08189d70000cc8066,
]

theorem S0 : RSFrame.seg 52999991000000 52999991998244 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100510455054110511154511514115510514451455415545514410411155455514555545450554454455445555555555455554515455511451551555555555551555555551555555551555555555555555555551555555545555555555551555555555555555555555555555555555555555555555555555555555551555455455555555555555555555551555555555555555455555555555555555555451551555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555551555555555555551555555555555555555555555555551555555555551555555555455555555555515555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999990991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52999991000000 52999992000000 52999991998244 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100510455054110511154511514115510514451455415545514410411155455514555545450554454455445555555555455554515455511451551555555555551555555551555555551555555555555555555551555555545555555555551555555555555555555555555555555555555555555555555555555555551555455455555555555555555555551555555555555555455555555555555555555451551555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555551555555555555551555555555555555555555555555551555555555551555555555455555555555515555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999991 * 1000000 ≤ n → n < 52999992 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999991000000 52999990991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999991 <= b) (hhi : b < 52999992) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999991 52999992 RSData.cov b hb hlo hhi
