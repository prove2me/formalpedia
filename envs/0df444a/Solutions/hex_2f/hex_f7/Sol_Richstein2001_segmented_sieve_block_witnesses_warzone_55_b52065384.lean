-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065384
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:02:02.806374+00:00
-- url     : https://prove2.me/submissions/53c3dd5e-5377-464d-b56d-44b4e4c598af

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065384. Every even n in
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
  0xf7c6c00880800c610097bc8032524d40000401d8c8007862b278000e2c7b14000a080012504879880025951bc00781f14ac000a0801c81005c1080b42825e8002c24785001aa07ca8401480921fc022406a7d40012080d199000e8080160801c130010a48080080187f0821b48018080575f0004fc803a04245001681cc320000e099d1f500001c8010082cec300030c802608000710950c88066bfc624003c08006ad024b6c8022100007f2aa0b08024080ee63000ac8803015e5f8007408016ed025640804608007eb00420c8008b2ab64003415d4dc009635aab0001826dd20002a08001eb080030100adad00201a3fd4000a46f2180044080038f0052d08084080bfd5000788802a080635f000d6c80040802cb7001bb480ae080268f00c750802408002e302ce38800e08ce36b0000748046080028d03b400801a0800cb32ddc8481140800883006d7c92d6,
  0x7f068c001a0800c5b001bd0801e0800e6b000f8c81560a5e25100000884ae4c7f34001808006ad4ad9fc802c080352d02fa148046396bb80002080071f0145b4800a08031b1007080801e02342400180802c410010bc8014083252b00074c8004a0effc009208050450004408024071bd80012700444001e388d38000c08002572b9d008004080058f9541c8804e093144007e08004e1a67220806e081048d0021a4813808003ad00f35c80a806e7d400100700d400241e2634001208007bb0083e8808408220c10000f080120804c790248ac80240802d610031d4802c08002390184c480060800da30197608036476ee400040800347023364803e0850c270000d0808a043a3c02c8022be4006c08000470414b4810a080582700ad608100080346900ed6080600234600054084b0d10001f880140801169085130804008007c3057b1080b602590400ea08003b306fa708082397974002c,
  0x31e60001a02c744000aa0bd98000e0802327004e4480947bb22c00720b259000500b9ab002e0080214901c6b0806c0803379002f28804a07e10402760802c93009518801c0800377017e80803e0e00b40046357fa8007a08004bd09d1ec802808000df0380ac8006080266f000e8880a815eaa8005c080d50d004e2080120803e6302905c80108baa0c0036080121d003330806008044d70005708074c0d7f8007808001df080020b08720901ba08007cf0178bc838a02b650002008015650463708036591a04006c4b0c7400a2152d98001808023f903d28880781055c8000a6b5bb4000e17bc28004c081d4730019208014182758008e0800d3d018114800e080109d01a440802e9c336c0050080021d028c1c800c0859df500002c80a0072cb400201e6cec0010a6faf4000e080767300043080460802abb07238480600802fdd09fdbc8180,
  0x3f31e0006c04d328004e0bf37c00320819865000358802a080096b196d2480160800a49003d9881a002e538005e080251302ec2c8006a1814000920801aff0241f482024d6ce8016408016b506091080100801ab901c4d08036080a3d500bfac800e124ee80024080299b004160802e08000ad0151bc80187e9a74003c0800c253232bc800e080285b02c3c0806408007455ec008805c1e2bc000ae0805c51002804807208064930007008082080059f0256bc8050080a11b00e39c81260a45d000661d1ff400c6097b2800280f442800380803b2d001b3880400807163001008801e1700dc000c08000650e718c802408018d103087c803e0804165007160846808183970007d080040277980012025e0c00480812fa30008c4800805075c001008022a30118d48054080d6ed0007ec801ac63778002e07dfac001a057f08003a0800b99002eec802c093a12f00002c8046,
  0x4ce320007608009a3097e54841408b83c00620228580022146ed4000e09711800240800acf002ae0801e79ba04000a080134902f3708006022614002c080630d0006d4809408005db158b748014080085f02943481ba9e8c68003c0805a01002d908038080139d01838080283cf2d0001e08243af0000b4809608006a109db4880620903b3b00001c80ba080022d0317b0805e080170f005844800c0a55dc0002080094d0c1da88012020f6c00409f87fc00600354e4000823bb7c0054070a2400a80cb00c004e1828d001600719d0003ca6f3380216080a985001ca4802608372bf000200800c08020ab084bd880a808572d1000038802e3cb37c001e080658d000c00803207b1f4002a08036af000c08803c08011d7000cd0807801e320002a701f6c008a080059f00ac588018082874d000838800608137c5001a2c80723dfbe8001c,
  0x80348b00070c8060080083f0d7bfc80ae08012b907025080be801294007208007c9009210800c0800a391b3f48802607631c002a828788000a01b96c003608006fb003258801a0800b150688cc80540801867151c048028080690b0197dc8002080169f0032c880b40804f85001ea0800a0800a7f003084809e034b10000c0b12d8004008058c70245e8807e08000c1015504802a5e16e800a20800ec3024864801808089d1000324801e0800869001d288020105748057c0804bf7027080802454f998000c06c760001008000536d2f0080020b041400483b5ef4006a021168000c2b368000e4273e88000c02c6a00002105c4c0046063ff0002a32976c004411a32c00120800d3f00a910808208000b3080010d0ee94500120800241006df8802a453e040054229a1c000e0800d0f00c590804608000a712ac5c809c08564790000e48006080006108002950d98010050,
  0x8010690c60748016d1e8c000749e94b8005a08368e70000dc800a3d6710003c4bf348008a081a0f3001344801e18d45800a29b643c00140802fb3003aac808408017e90011fc80302dbfcc006408005ad004614831831904401e29a0568002408199030002308082084c2d700003c80360800241029d0080320cc224000608055b7000550803c080013d143a988004080d4f5005df08032080075500aa6c803008013d502c404802e08012410e6970805a0806839002a9c800e096931b000020801c080969d0007f880500803581003638800c0b2330000608003cb00ad9c80420c41e0000a01c65c0006080179f1ba0808014052a080090246688009c046a00001608e50c00124078b0006e08007db0021d4807c667c74001e08000c508001af0b8b6100d80b6490008a085cd1300015c816a0819db900011882bc09411000962a4cd40080a66b1c003c,
  0x8002b3016c28805405e400003c080013d053e78800c0a54300150080a421000370808408008330253b8800a08050fb03acbc80120800233010950800e01b50c006461428c00380800f4f29cf8484f808002dd0cdf1c800c607f9c00540ead9c001095fd9c00540823b0f0002c48006080187705f9588018080092ba9b7388024145d40004208113bd0013ec806c380b74003c08005a7005fc4802408003c718c18c8024086b4a30000b4800c0448d4004e0800bc3148cc8805003cc580022082f81f0007ec809601a538002c083cb150005c0802446cb280054080d7a10016708004080010719bcd8806247c5ac000a8313f0003604c04401ee1a1c5803a802b8f800040284d0002a1cd34c001808079b1005db48012022f98007408069890002c08018080014b022cd0802e0850e2500009c801a0800bb90cbf00804c179e68002c080ff4d0019908012,
  0x2ea2400042308bc001422387400160800853001cf8801408026d5000b80807808009f50800a210016f10010174f30002c01b7e80022021834009602c3280018269988007e08001254545e480060895b000140a67f1d00000880467e2424003c0c909c001a027010010c084a7550000a8806008954d7000048801e033f2400380823ac500008c808a1d1808006a0b613c00e60a9e3800040c3bd0003202816c001e043bd0002808002810ae4e08042ce472c005a5dd90802ac51177000a20804061005d0c800805b26400ac080086902f9048044080a3970001dc800a080006d027c7880063cf9b4003c08000b359871c801208001e703c12080620800517619fcc8034084a66300006c80120800aab1a1d50802c0824b1d000f68805a52b544001801bd0c00040489b400260800083035980800c0800bfb040b388060,
  0x62ae10002608065a100107c801c578b8c004a06d3b8001003e3580150030978008a2152a40050080a04f001dbc805813061400b47d03ac0002080030500bb88800c08015170258b0803a10032c001a08000c752b118803c0805dfd00bb108024b9ebf800a80800d812d0328804e0313e401fc05dd14012e79d9980040080710500b7d8800897ba88001608001eb00ec94810a0f55780018099d48009408c7e7d00006080b65d17840054102dfc0022157e48005c3d6910004629928c00180802ab9060bc4802a080006b05d840802608002c501706cc006083bb6700017880420ef4d4000c039c5c009c02d2740126080013700d328806408000430800089078c01001408012fd0028188028080110b005f8880140393e000100802db50036c0801e16ac340090085b0a50000848030080016700cb3480f208047a500f5e0834e,
  0x8006790d9dcc80100805b4900d2fc800e04745800100805957011d188008080064d003ba8804802dd5800105ebbb80066080357700a83c83f208d1bc9000058802466d2a000040801475001db8800c08274a5000180800808008bd007eb080580800fa71b2c40801802487000080b1880005215a1f40056080667300979080f0100f90000a1b0c9c009608015c101d010821623628c005a08023350180f0800e08002bd0053b480061977b8007608036b9003bac801a08016e5005db8800c040f1000ea080035b2c53b48006080094d0019f0807c08014a10762a881fe08056230008048068080016f0746a480040803daf008fdc80ec03e414000c080269f03ae1c80282cb62c00140800971001fcc80a80260b4003c081a9ed000bfc80061640a800540803d7500224080280606f000200800cf1084c10801e0808207008ffc8066613c88000c08016550ee2b080b80801ae30520e08018,
  0x265d300108080011508001f305a3410040152c40003e0805507000fbc801c039d740012080017f0614b88014080014b2abfc08028080103906045080480b4420005c08b354900008880be0800f17173a9c800e197ab0002e080098f00282c80561371f800660804bd9028cf4801c0859f3b00003c8018080096b03cbac804a19bdc0007003516000e40800d01006af880f00874cb700004880602e40b801500805cd10009d88504070b30003252ae0c004ea0f1f0000c0804e8b000538800609bccc5000014801c1ae524001808001b108004c701080d000208018d9039a40804625f17c00380486d4000c05f1ac0016c0ab00000808002bd00a25080280805a9d0149a08012080157f00e1b4800841cf9c002a08000d3035d68803c080023b027a60803608003cb9a6aec82d6080121f0f7558800a08001af00dee4804e084e7a30000a8804208000714546a480080f400c004607f2180182,
  0x9b3268000e08017f50014848004da6f340002038c30005a0805d4f00160c801808034bb01d8c4802a05f07800a85db438002e025e9c00121fca280006080052f01d3f4803e0800463003ca080fc0260d8025e056f1402aa0801079001e78803c0801c3310b8a080da0c4e9d900000480240802c8709b73480240c3dfc00040811a730008648008030a7c000a57057000e614f594003a080221b0368d0801859ea40006c09b598000c4b0bd0003063a3b0001e080766900b9ac80080805afd012e4480180800abd588704804e0800bc329bec880820801445001e848006b4f0a800185745d800081f3f880058080005320e45880960800c5f0016d480c0080010102a0e480200809413001154804c080012501eedc81a00897c4900007c808a0804f91007280820a0800a31832ae4802e08000d308001df042bd1003e08039cd00a5c4802a08003e50307c0804208020b90011448036,
  0x37e3800042731500024181c08010e078a14000205a4a8001c01c2f000660a7a84004e08021fb00700880843d788000060800af1247a4c801e0801bc501a50880060801933140e4480240801345235c4480780826b6700021c80901110cc00740ab3740022090c0af00001880ae0bb4dc000e08002f940d0f0813202b68400e205c4a800680800599005ff881e0047848003c080e61d00010080400802531002280800c85e8e8000801f4d800760801b91001af480020800ad96e7a7880120582dc0036081f13b0002d88010080254f0461b8808a08243bb0010bc80500861075000034809a0805d0b01dd9080660803805006fe4812c03e82c00bc6a83c401720800859066bd080aa0801c3d04520c804c044fc4002a06dbf0002c035f68001e081b2170001b482260801a9300369080300801391033e708080882e3000489a34c00034,
  0x80006d080013309eb49003a08016e114940c804a0eb8e0000606ef8c0046a188a8001e0801da7004a4c802c187fac00721554d0001e0600140016075af8002004e898001c0800fef295b3080320800af3215bc4806603af40012c71d868010e5d5a64031e080067f009d3080120802bbd061fac8046080109101f5608084084cd800301c25b80006355ac400962c07c0002c2225a80060134f1800222787cc007807a694003629ca18003e0802ba900142c80282713bc0012068688001a080229d0192dc805e080015d0924d88048039498000e8da19c003401a16c00480e0d3c000608019fd002838800605b35c006808005cb81aa0c80160803ec3012b108032080035501994c8052046b48006c298dd000301d02500050042a10007c2bf4b800600c2d180020,
  0x6223a800120818c17000ba48046080059f41ae888068086b0cf00021880041000065036630800c08005ad002d7880ae18aa64007e0800a1f0ef2e08002211144002a327ef800400800a63004f6880180800db71d35c88008080ae8f000c58800a080605f02394c80120822b470008108006b5920c0006171858001e0800bb902e02c801e924f00005a0842b8100003c802a0804bb500d578805c579ec000a81f6970004247cc6c0004080295d03e6c480506b01ec001608013af0b1078801e080010f00e88c80e40805e2700216c808a080002b08001190e2681005a0805bb10012fc802a08007e1c22c38805a10d97c0110080006b080019105132d01ea0841d490002708168080277709c300801e221814004a063050002808e1f3d000060805c0941d8001208071630034cc803608067e5019088808e11de7c00b00d1a4c00be080002508000b30ad521000c08010510078d88032096f340010080559702f9ac800e,
  0x8001c93276d0800631fd240022166b00007408002ef023ea881a208411401d64afae8006c2ddbb0008e09f5b9f00000c804428c33c000c0800c9d120b3c803c26d0ac000a080008b08000e9054f1900120805b2b000a148032080047f03ef80800408006b90a3698806e1474fc00b808016ed0d61c480600801709001014806e0805383000a3081180812c7100012081be21550c001e0801f910590d880045929e00042080108716d334803c3bd06c01d0080cb9900929c814a080179f0362f08006080c383000f8c801608090c50001c8803e08155150005d480282dda6400380800251080068300c2ed0052080048b00e118800ca697400006080160712fbc480020803d430004308034041ec8001208011450018b4804e08003f10da68880f20820b6f00009480286b1c24004e080cfb50004388026026d4c0016acfbc0003e08008410030dc8070030864006c4ed4f4025aa647880300,
  0x80114501083880489cdfa800280800283019ab8803e08031c706286480189c0f4c000a04831800140800623008630810003d4d000c80800047080006505ab2100640800e5d0eff58808a03099c0008d7d9940016080c1e1001968800808004b10c555880340802c69069f9080440395a800fa0ed684000c0803ea10013d4802a0b839800120800e7112a29c80424d67c00032787b4c00c0080082908906c801e03ce600040abd9e0000e0222bc0042080c1cd0016008042080040712550c801208082bd0001d8805e080025f00fe1c809606963002a81700600288087c76500005080040800455056e98806008193790007f8800c04575000744528180084080013308001cf00f6410046080028308004cd009025009e08f7e8007e081a94000a08035a10005b8804202ff1c002c047f14002803c8dc00440803b7b000b448012080b201000b90801608000a3080017f27b4b5010a,
  0x25e8400123c6690006608017d5195dbc80380549d4000a19e420002c18f958000410b780001a08010c901f454801809473e300001c805438d67c000a0847177000120816823e6b000440805ddd001568848602657c02521c5758000a0800107073e54800c0aa9040062081e697000ea8801009b501b000018804808008a5014898801e0800281080030100fd5d002ac6f288003e095395900002c8028081764b00042c80420810e490001688030cd8fa8000208019db001acc8018832c9c00580800bc300c1ec806e99ed98004c084b0c5000060801a0b82baf000004800408001cf074b148042080013700f360809e2b748c010608021c701738880240800e211e9e70812c22ae98004e08078fb00057c80e603a31000be308f340342089bb910000308062063574001608029470028e0801e0459540074080008b21dbd4802808001f70074648050080134526368c802a,
  0x8005ad0107c8807008007c901951881ca024944001c08004a32d407480020869a8d00005880e40815f91000e6080760de5c40014080c9af00061c8010073cd4009608000b308001cf147601001a0835df700008c801815b59c0022082a22d000108837e0634740006b294d0003e08013ed002fe48004141d14007493c754007c080274d00186c80324a39c8002232f25c0054080b3a50065ac803e0dd56000960800b2d01ec34803008006230d71d4804e06e078013008154510001c8801211dda400ba080061f0024008038086d70004e081684d0001e480240851f2f000034800c080b5ab0006a4803a1c7160002a080050900300c80861e95c001680808fe1008990810e0801cb7000eb4846e7d00080018030d88002e0800b11004af4803608000d301560080240802da10027a8801403bed0000a085a10f00024c80480805491011c4c807208006230f5cb88030651168002a,
  0x2130000420907f9f00003c803226d748000447e170006008010af00519080a405ab38017a036854001202b6100046053b74000c08002bd16bd448012080011504b078805008021c10039f8802208005c980496c8024c1eef4001265ee18003e080160900edbc809008034a500091480640808af1012b64801e08003f1080042500e9890042080024b08007f7008b75008a0800b9905d4e0804808000bf080055702ffd1018608000df08001bb1c445502060a7d955000008802813b378000e080045d010ffc801006b9dc002c0826c400100e6d2400b402a2f400c012c65400687c3214004608088f3006ed080080219a0001e08081310012748006100010712c86880cc13e1c000a2560f9c004e08005fbc73ca080823640ec00060756f000180800bfb00a9e08006080016f1752fc80b00b7c2d9000004805801fb3c002608023bf12b768812a080048b11d5c4801808013670416ac806e,
  0x922314000e08002c505c94880100801f0f1900688012081753d0004a48042080040701bf908048533220006c0800b7b005ef8800c0377d0011c9ca5e8001008005cb214878800c080006105ed40805a37e834000608016e100120080140801c3d006d7880700bd858014a080136d02f4cc80080cb104001601a0b8000c059af0001acf00d400660800185022970802a1237dc00100800b15006e04806002c70c000e08003f1041bc0804c0802d9d030f18800e5ba5dc00dc584e5c003c0802c87046a34803608049df0045308110080b7c100455082700803f3b020230824617c26c001e080028d14c288801e47df74003402ae94000608018c1079fc8802430ba30006801fde0004c02be1800180c32b8002008181ab000488806c0835c770001008024081564d0003b880220800b2900b4e4803208078e500103080100af3b0004205346c0036,
  0x31af001d2054a440036085b1ef00006081824bd66c0078081d3b900010c800c0576ac00700d047c03020ef3500034259638002408011ab0d5fc080140319e80028080006d3103088002080916700061c802a0800b15002cf0805a080118100cc14801801d324000a0883e1300004880963aed2c00780800f435d8304810ad10198000a080153d00522c8122c3b89002581b5240000a080056515ac4480300661ec00300804db3001dc480200802e0300085480880802a970668ac805c0802fab001b44805808092570005348014350d7400160800b8908cbe080201f3ca0018c0800fa3000e4880a277bec400cc08018fd1b93a4800a251a1800a808039af0005b8802608e5375000014801c0903c5d000024805a2952f000140b37e800b80803a4b011bf88074143830008e02bb2400fe0801ec513d218815c01ba40000a5c46b4000c,
  0x800aed00864c8036080021d0203d0801408c4b8000408006a300684080548e8fd8002008020c30af0a880220d1514006802b09c004850c3440012418c1000060803611025c1c8082080002f080004fc8d00102a20800a750022f4809622f0d0003a080048149d8ec804a058a080010080285d001518800e08000f1010b7c800608005990661c0801e080044f20f38c810c08001cf00bbec81fa08032750030688010a969380054800c10009e01a4ec002a096b161000020808221ccfc00140b8958d000004809a1f77c0001405d03800365814940094080085f02178c80a227fcc000240807d3900046880383fc41801a2758cc400c619eee8001208027b3001df480327b59b00010991d100014078cb80030757c8800340431a000262264540006081d9ff0013a8800c081fd5f000f5080fc22fa1800d00228a800d4,
  0x8004e1003ba0806208001a301f78c801c0800e9b19d4e48018204f0c00c608042cb00058880260805345000c44804e0806e7500088080060429d4002804d64c0024080f35f000b04807208ec413000018800821bea8001e080c3ad0017e48082080003d04cd5880140800a9f9b608080e805de7000089839e001360802f750044dc81229971b0029e5ec04400202aba4400224558b0007a08459c10000dc801c0521040002080200001e080183b1276cc80160844a910001f88042080110b005574805c085a5e300017c8028467db40036080038f2ec9e08018460ef0003897d9000058187dd000382442e00108080129711aa908142080245f0029c480ec081755d00251c8046167bc8001e08002d714bdc480080800a310273ac807e2b3b20006c089b789000098802408028490032808040080290503e400801e08013bb2cff348282225b40006c080014b0a2ca880c6,
  0x8b63d0002e49b1a401520ae3b0006c8b55d800b814d348002c1480d001c6080dde70002c480b008006851031bc80060ed8d800468b782c003008006cd00a2fc8026080002f08002953db1c100582f4ab000840801367006b58804a0827e9f0001dc80540805347004a0c8022215058026408003b913b2408038085f9cb0000508016080079f033b64800262c42001a4ad96780024080022d0093d08076081572d001cec8048080095f00bcac802008081bb00ec4480460800397005ec8806e184144011434ad94000408004a36c2fc48074085bc7b000184800a080364d000cc081e6080064d002c34809e04ff18001c080017f08001b701ab810002990c5c0048080028108002f90223850060089a94000a0800fd1013128808c192800008205ee0c031a0a1738009c5d629000160808d9b0017c4802606a978000a1db62c002608090e9000a88801e0800c116cf47c802e,
  0xd51ec002c08096c1005ffc80180228ac000c08006f100526c809a1081f802e8080067900256880181cb1380038080087104e838808408a9d000d608007bb080092b001f45000808066eb00a934800c08015370028fc805a08bcf63000088803004d408002408004bd003760802208064f9000cfc803e62b5e00010a88f40024e0689840016080384b00088880260800fa3002fe48040081507f00017480180802acd09ffb4802a080023b13a628806eb9bb1c000c7b143c003408003770bb3d4800e2bc210003c0800be911fe78810e6e5d6c003c0249bc00700d26cc003208000831045a081803445a00022786a74007208004fd00436880c608004e18b61f480d452d1c4008814187c005602b148000a080048100f4a48014199814009c083555d000064804008030670031d48240081d4e9001be480140802cdb0009ec800a02e068003c0800e590187e08008,
  0x8069c501118c801e08318a90000b08072849f5c00e808060650042cc8068052c54030008292b70002248150081b8170008e4807c080074f487a7c801e08006111dcfe8801e064c5c008c01c6fc00103649d40032080946700bb40802a0800dab0fafb48018080067f080e4c80d208509f90003888004080009708001b10ada91005a0800779006d2c8032388228008808024c50178c8803008a9423000018800208415d900004c801c0634140042080467f0355c8803608071fb00924c80480eaffc00540801bf7008f64806608149801680309a800a408006bb005fc0841aae01f4006a04abc801b206424c004205f4b0000a0957cc00140805623000a3c8028130d9400a82352240002603b50001c132f78003c0c21c00014080326302ef28806057b3f8000604fd6c004008015c5001f8c80786693cc004e0801c3d05c040800623bc14000c,
  0x8007e107d640824e06730402980802e39002f6480120806467022c5080b0080cf3b000350801e01cc840034080175d000a1480269e3780001e08040450157c4803c070d6c0016081cdad0001e0802c081dc210006c88030051098000a08149590007ec804e08026ad00061880c608002773e6394801e1a7330003c027dc8003608005290fff0c8050bd910c001203c02800120457e40022080195b000c608012063ccc005008002f900d994801e74e0a000b20809feb00957c80fea6730002f801cbf000d408002f50c15f88024080029300c9e080f008272e30008c08004156978000601d4fc0072091038003847d628001c01b360006e080158f025984801008007db6e16cc801e08292990000a8806c06e430003e53c14400400800b2d00399c802a2ecd40001e08001991577dc8012085d6b9000060800c4a9598000250e5f4000c,
  0x83e4c004c08133d90006cc803e0642e80082085939b00005480e608071db000838813255a9540024080010f768b9c803c0801c3d09cc448036080033b006938803408004193b8260803e080134900217c81d2c91d400024041e980042080159b03e97c803e09713800a20804e17000ca48004851e14000c0466a400c6080019908003770394c90020080025f020918801c65f010013a049fb4017e135ea0022e0974d6700000c802405e56c0024080006562fd6c800608001cf098aa880261282c40016080028107b1b0802c084d08700005880040829f230001b0803208000c701a0848006214fa000180801357101dd080040225a8001a1ffc9400060aa914b00000880961afadc00609d9324001c522684006e08005cf01ee68800c0a68b000642450b8000808001f30686388078080035b00ce4880043e2200009c08e7c3b000048802408008330800977001f810060,
  0x5d4ab4006a0800059028728800608016eb0c6084813a067b98011208030a90024b481aa3c4020011c08000ef0800469020a290066086109300024480b808039bb00249c80080800653007fdc803a89d43800540886b850000c0804217da2c003008135c500018c80028508b8001806e998000408042230008a080240819a27000738800e03a274002e080b173003060800608001a508001bb090dbd002a0e520001700800329006d608028080010f05a4b0800e03bc8c004e765c58028c1a0100043408075f500098880282c35f800180803c890016c88044023710000c02e3b8002e0bf61c00080f27dc000a23e0c80006082451b0003b480560843b73000140802808004c108005930087f1000214935c0030231a540018080011508006c500f01d002408009c709b12c812408694c009e053390000c41f588009c1180c000040808621000558803c0702c00002,
  0x5678b0000a08030790022d4801e672cc0001a0c34ac006004f874003a677868001408071050003b080782789c000fc080011500dfd88004b9c64000600801613026b80801813941000540b1408002008324a90001888004080ea850013e080780801223010e9080720cd8240006080172305b980803652653c004208008dd0028b0801a0805ca70008ec801008011830dc26c80440251e4020e01d1d8027e116a74001e323c600010080144d13eb40805a0821ca70000e4803e154c3000361d674c002208008830127e080660806265000a14804a080092b2c140081800800a8b011b0080340803b11000ca8806c082702f0006c08056080051503cc748004080062b002c04803e08000df080035b016f31003428bbb80006533fac000608001a5043650800608005a7496a4c80260505a800040974d000200819500004080577701723880560800fa105b36c8108,
  0x802dc700140480140801181021c1c8016080817d00217880440318a000105eb480001a4f41dc00100870b4000e0807759008b90800a0800aa906576c802405fc94000c1000035080004f28002d402409064a700002480540801d71008a9c804206ccd800420801da5010f8c810a0a6310007c7a428800ce080f44b0014b4800a90328800660809cbf00a0d48012080021d008d18800e0804e0b01937c800626bd30006608109b700031c810c06a4dc00021d7b18001221ee7c002a08009f50385d0800a0806ca90208bc801e08088930004e08104080025f375248808e080d1590009fc801a0800f950040d880960a380400a00802fcf09bd0c802c080060d00c41c80fa080013904377080aa080016f06420480b20803cd1012ac88014b0c1700058080001d0ccd8080847a8128003220bf9c00e4087a640384080df6700143c80344b10d4002408004430e93348084089142100003c803e,
  0x800419004448809a080023b0087e4801e02b428008008006d900c398800a7ba8fc001a0803b9b0007708028223d4000b0ba8da0002406ab580018845458000a086cc8500002480a4080193300294481aebb6ef0000e086765500005c801608077cf0013f8800808003b900ad78804603b154001a08006fb1996d880ca0801af3085494808a08002512a1f50801e78f354001aa35e00004208008ad002f4480de08000e91765c0805a22643c02e20215980072036bfc00540bc75c00fc051dc401560801ca3001ad8800a21b46c004e089aa8001e03d89c000c080b8b70077f4801e2a25f800443e5490003404d988005c8b771000282a1da00012080074b00336c804e080055d59c220800208075bb000254801e0801cf9071260804c08001df04ba388024100000782fe008056080970f009d94808208011d11abad082f027a73000fa,
  0x501b4402440801ec700d67481100c06bbb0000048318779b1c002e1ab350000e0807cdb000784803a080166d05c7c0801a082b6e500013c802408b154002808104890002c480c608002590591d8801a8a380c006a0800d0104b360805008013450019c08024081a25b000c08802a0818e9b0000c4805208019b50c1380803608002831e7fa4802a080040908dcc0802a08372b90002c480d209bea0d00001882cc080681100625080160801a0513536c81e20800265162bc080701ed320000e02bf4c00241c7c9c000a01dc8800380803b7b0003e88034dbbe50001e02451c00920803e650008308018a6538000be0944e0b00000c804821aaf400300773dc001a03952000b808014b70051f0802a04c08c0060c4dcf400325d26680046083d3730000b480aa08000ef148a9880b45c19d001661b51cc02be0800d4f15e028803608001a32a47f4800e8080a0000c,
  0x8001cf03be90815c080028dacc768829e08001af26e4048012081f9790000a880380815d31001688801e0800f6b044c0c8028063cfc002c0810d2d0000d4806403d62c006808003cb00df4c800a0357d8003c020400001e1c5aa4003c085b05d00023480120826063000528800e0801d53003ea480b20802285002a7880240f25e00002080023902b8a4803c4fc25c000c0803be10086a480a808076690048bc80d07ad4bc000e085f40d00004081a2100018501ad9c81920808957003198829a0800d87076e2480147b4b2c00220307380008080144d001838803008092c5010438809c042e90002808067e500f240803808003f108f750805808004cd200be0802a08002e700f0b480362d4aa0004a080900d0019ac801641da2000445291c8007e32a92c005a11b588001e022244006a080d8e90043f880022615cc001e69927800340801a7d15f99080320b9dda50000048024,
  0x2be524001e080015b504458803602716c000608006cd063d00809008016d902962080700bcd00028480c158007008164a70007f8800c08001c1043500803e0801f0f02cda48058080075108007ed002cf50048080b3ed0004d4803608009c7014778809c400da0003801fc700054080087100a0488012080350901108480241a5f9c002a0802da1024068800c0800d3f2178b080a0080013721b8b081020a9bb4017ccab41c00ee05671800023e301401d408b043b0000a4814a08002ab5148288042181da4002e080346d01e8e88002d67fbc00d20969d0001021fe70001e478a34002a080075504a2e0800c2ccb9800060853fd5000264803e080004f737a8080c60bcfcc001803ccac00a0086281b00009c8066080e1bf0001088006080011902bd7c803c080009d07b4448018080cfc50035c4801809ffc6900000c800c08e724100003c8120067974016e01f7a00008,
  0x80159b00438480161db6c8000602d5dc005c080071307995481a4080277f000d6c8318080385f0411ac801c0286d4005a08009adb663d0803280d17c004204a24800960804bbf00ae9480fc28481c009406dcbc0018993864001202884800360817c5d000264801e08c2e13000060803608002ef20240480180c4014002a0800c771a3c708012080018d060e7c8024085c1a90000cc80025779c000220802a8b00456c802c080096b001b2c808408006790037b4801e08042e3001ea0800a01b9cc005008003a11384f480d608004a35ca48080d2081c09f0005ac813e151920013e079d4c003c0220ec00082bbd7c001ea67360002408016e50e42f8801008016af0206e880da09a42c003608002cf088e38801e5364f400ca0278880240080f9cd001d8880540800dab00a020808c0839bbd000268801008008ef23bc9880a801b5280020080dfa30025a88012,
  0x246804003602169001980394e0002c08026f500b55880040a47c000840801241218928802a08abdc00bc08005090185248064081991300218480da01c1f000400856ad7000090802a11f3040018080652f00807c825e08017ff04de508090080094301899080021b87bc00525c84e800140800a85002b408012080074b0038a4800c6d74f40028ab153c001a059080001e56f53c001808004e1005e0c80780ba3dc00840618ec004e0800d1f1f2280811808044a1000ed0806608012bf002034817a080038b050d308222080f3730002c48050d00b94002a991268000a0439a40054080042714430c80b408003a115f90c801a080003567fc0080120ac3c4001e080863f00f2208024077b8800a61ee1b4003e08044f90016108012080356f07939c806c019cf4000a08004450076808092080006d66012480ae47d200005e081767d001c2c8050,
  0x80103d1565c880040802c5704afd0802a08286a500012c80140801d8908b4d4801e08000c70800581018a8900220f5ae4005a6f4f200086080759d0011848142080019901bb7080085cfb40000c0801f01000ed880340801f0f033fc080bc080037300bc98800c08000d3080017b0188b1005804e4800066268e9c0006080733d009d98800c0800a13197490806e08002cf00a7bc8076080c9cb0002e880780367f8004a4f3654001e07ea7800c00801cc9010418809608066e30018a481c0084a9e7000264805c04127c03ba0800bcb180d90802a08062ad00d87c806608048f7004d90801601ee1c001403103c000408082cf00174c802c0800e750bac1c800a01c8a8003c0823bc1000090808a086b8f70001a4803e152b40001602d2dc003c17f58c00626ef06800700800ac1011568806208049b500a8dc8042080006102a4d080040801d6301db38804828b558006c0814783001ec0802405f058001e,
  0x80591b0003a8803e0802cad006b6c807207c92800ba0802267015824802208006d300e7c0801206000c0030041d84000c3e820c00420801d950101a0800623cb2c00082c725400760801e4f0118c8804e0895ec00180800185074214804e4616d0002008005f31ff850808e3284dc005402f16c007a057968007008a6f2d000018802a1db37400380800ce321a19c807c16bdbc00120800445013cf880ec0802b970a29a083120bf0ec005e496a40001e080080f004d64800c7f66ec00200800f0b22b5bc803c08000a306cc94801c081f55f00038480540ee17c000e04ca3800cc08003b3010ee081740ab908001c080247f0109808042038b14000e09b0e00012bb4e64000a043968001e0393b4002c08000e5080045503632d010e073ef803340805215001ad0803286bffc006a034f080084351750005c,
  0x223eb4005a0807c8b00823880483d92a8007808005f30a4538804e02d2640188080020b6823c483640e3a540036080026b00a5a88164080238301ace0806a0741fc001abed188001c080107906e5e0800206d13c004008127210001ec80120271f8001a77cfec004608000d314c2f8801408027b9000a70800c0802f51048508800c080a86d0003a0803a696e64000213bef8001688c5e4000e08e5a0000a08074fb0146ac803c29bc14003603247800aa081546f00104c803a0805a7f01d2e0802c08046d3016628816c080049d082b30816408102590001d880e408003cb3dde608030221b4000b4259b08001808074150004288010080baa1002e6880480837dbf000048811035732801c6094e36f00000c8096080047f004320804a04bcac008a116278001e0800773bb9d7480282d369c0026080188f1b9e208016083559f00030c800c0e79fc0042,
  0x17c09804de080156703801c80800592340060080c5a7008164800a02f65800180807d8d003e88807e080c4d3007af4806e0839a3700052080e8059f10006608178f100054c800c2014a4000eab7c10002808002b3069e40800c08033a30007f8804a14a97c000608001c127d058803608eb1c00300992d4002e08000e9080028704eea1001ab92b7c005a080083f266f7880240800925006c70800408005ab694d888012071bd400a832501401bc0801a89011bec824e08f06000367ed96400102b593c00424d2fb0003055527000060d07f40038a23a64001c520884019a0808d23000218805401b9200024080122b00431881265b031c00121a82b800a09c8e9800140800a61055780800408101890027a88032080d70b0001ac801e08011a1039b688006097cdaf000014808e08021dd013410803c0800829012f7880620809e17000eec801c,
  0x267b800226fdd4c00062acf4800301e8cb800240881767000090801808008e10109e080440496d8000a080061100bcac800c8fced4012e08002a100ba5080240800b118f67b8800aacd7e400680b9cd4004608000bf2284c88036084aa4014408023b1002a8480120800011080002514a0010008d8af10002a0800ceb03235c81c60800595006b1082ac080aac9003cd8801e0806221000da4802463dd34003608246f7000288805c083313100005080340a993800980801ff302c0988018081d20f000cb8801808000e3014968802408007cf019f30802a14ea7400fc447074001208006bb2e1da080700800fe9013980802a0800ce30078cc801a0801675004e98803a059e8c001a0800599065030803c0807e4100159880180803109000698801654c5f400d2080366b0045d8801801c008002608071e1000b9c804e08000290800035c524c1001c080063d0bfef8803839fef8003c2f2a200054,
  0x8006a3006140807801c91000b4196a78032a0804fb7003c5c80c00800c314049ec80240823987001004801c0805803004f5c80060800449004ab88072080042d0978848014024e6c00342f36040012083aadb000090801a08156f1001b4c801c08047a502aa748006030df8000605eb2400d2033498003c0800061080006d0ecdf100060803ed7042504802c032714006404a274001e0800283008cb8804278146400682c05dc008222e4b00086080033700c704801603dc9800120e30c4002a08000ef080057702c2e100360800dfd007674801a3677c0002808000e5098670800e56c95c001c08005150c642c80120800815a00668801e080008b08001391ab74d000e5315e0000a03f7d4006e08002e7050210801e08516b90000ac805a08010fd0cf140804018744000380aff70004c1bf73800541008f0001e0804cfd01602c8060080020b01910480802604a40006,
  0x14728000d8352490001e080fbb100014c80880800d4f460914803c0806fbb01239c804e7bdb9000086a2020004e080025905749c80643aaea400180801675000c5480123a9c38002a24b66400204c1b7c007808021dd01ec4c807c01bc54004a02cca80052d4076c0140080d7db0007ac803c0d401401b6bc6d100082092f45100000c80800a2904010e080801501243081381d0800002808015d706c270801e029994003c08000c1080025117199d004274d8e800240800871372bd0809c080006d3f7de8801205afcc007813011c000608048e502a048807490ec5000a0080154304e930810e08004eb1a4f3c806c080121f01389c80380541ac0010084fc030000b480080805dc10015448064080204d0a6ca480380801aad0ac574815008053e90278bc80ca0362d000d806ed00000e81986c00580804b4301fcd48018081d86d0019748062,
  0x149ffc003a132f18005c22540000582aa71000260800acf0152248004080201b1422b4801a11a6b80048084abdb0002a8802a080060d00980c80c6080274d0e5268832e08925070000cc80a80800d5506b37c8020acec74000624a9a0004802e5d00084086b98700005880121000061be627c80a00fa47c000c0ddd84005a08005c9093a3880d2356dcc003c04c794017c08087c70082048018080337300656c8016076818005a5dab9c003c08082450034bc803217bee800460d578c0002add278001e0807a1500028480c0080106905191c8042081b6a1001978800c115ab0000a0800083080009d0af28500067decb0001a24fadc005408049d300eb548024080f6dd00019c804e0805213004e1080160800623053bbc800e0805ad300096880883c8a1801c8080044500bce8822a081a579000c34802eae0a3800089f6c3800161f962c003e,
  0x8785d400020696e80028031338002a77684400780800d79012bf480141a81240022080008905d498803c0818143002460801a67d90c00061a37e000f42836f800327b2ef400220800373096e70806008001df0721b0801408006bb0110388004080472901ba20809008001cd0e16c08074080217308f4e88060055478002408000951c2af08034b99b680060127ff800ea0800b294bdcbc8056080dd9b00095880643daca000027cef5c01380803a63002da480be08001750a3590820008011d1227ed080280530a0001e01c7040030082668f0002048024041754000e587de00006801784000a080003b08000f11ccb01002c0822a87000148801c08001d302193080de082d72500059480e453af840018057b640038080010d0bef64806c01a27c0042099981f000010804c08001850be66881da0801c1901e33c80080800ac100e0bc80762dbbf8003e,
  0x80141b0030908096019d9401bc081699900027c8060349a1c000c7c9a34006e080373f00fa78800a7faa6c00140803bcb00afb4804e080022d042a0080540835fa500015880d2080121f05d8fc800a080083302646080b0a7aa400034080160707e2e8807a0ead0400840800f4712e4bc80d0492a4401b81a73dc003c1fca14006608029830237b880c406cc00003c765e580062080134f00182c807003080402520800af314ea4080260f59fc000c080049300a5ec8010ae3c240008db1574008408018b30009ec820a080c2cf003ef08006034994001031a34c000603847800143b7e5000220a717ed00000c8032036bd8004008030d7005bc880240804c0005008046df00fca0804208c25ed0000148070080226703978c8008080051108007ed003b9d00581158e4001832a7d4001e0bca90004208003cb095f7c822a0856f2f0001e882ce,
  0x8003df003ff8806c0800551049480803003496000180e5910000c467c780082080092f051bc480ae01a868000e08001b1032f8480960538d0000a01bb7c002437370400380809a250079ac801c01a424005c1b1acc006408000f101e3e48096080900d00198082480498b000d20832dd100074c8162080044505f288806a0805c39001c44804808bb3c0014180000db47d14800a200000792a2e880260802e97004b2c80f40b5e6c00240926c4001e08003ad1119f0803e08021a10013c4801c0a37340036080002f29b4d080080812f310005008004081e3350000a8802c08001670800259033ee100049e1408003e16193c00546a358c011a08003b93c0dc0800a08002e300639c801804a5d4007808005fb08508c80060fd200006208000975942248070080088326aa5c805016394c00400850bc0218080efc500687480a04c449c0030093234001e,
  0x800c4159d26c8138a6c2d402c444c7f400280806209024834802a080026b029898804e03b91c0042080018508001c10d6ff9002a38d09c00320823d9100028080040829fe90000a88018080d957000588802a080023308002ab006b9500480d386c000208009c721916080040803611014da8801e08007370122ac801408256e700011c809c60da8c0036080425b005650802e0cdbb400120801529002190804408021f500a618800c0809401000290803402d6a800c2084bda50000a4805e080552b010e18806e08257b90009ac80f60ed8c0008e0816b3b0001a480f80243f4001848b0cc005808003df0048e4802c0589ac00120800fd104a668801c01a220000c080021d0caa8880d8031f0800b00802635004be880b403c7900172581a0c0024080109d28b144801208000956504c0809050676000ba080016700c69c802a0800125b706d880c606a71c00480807f4b0004ec80ea26f2080008,
  0x3bae340036080dfb500489080f665aaa4003e08002a5080037702cb49001e0438740028080016703471c800c03d74c0008023264001e080042d017bb8803a080001f08002412678ad402c478acc00be081929b000630801e08010a500282c803c04d2d400c21cd2a80052a8ef9402760809b450029b8836624093c0090080147100ae54801e080008908000c70238e1001a26d284001e0803c710023508012080050900a274802a070418001e0800fbb01232c801204f328000408068870003308062080694f006784800408001c124f21c8014067024001c08005d1003aa4800c02a984002c0800f2502b40c800a0b5b60003e086b59d0000dc80300802ff500063480220800617034a40800208523df0000348036075cd0001008033d30016b0801408fff8016c080044301881080740806f1f001228806c08095210016708088069ae0005003754000480802fdb01a9f0805e0f3dbc0080,
  0x2263dc00520d1778001a44f5840046135a3801fe080028d00b70c81d00f955c001808011d10dfae4802a0800071062e58801608000c50b5a4c80488d6aa400360800ed1013440800e02aacc00660800a97018d78801c080a3090046e08044080b9f90005c8806423cfd001523a75c400fa0715380164082a1910000d0800608006d93e533c800c027274008e826890004e5b57440006083a463000108800208003fb0055dc803020530c000c08739bd00017c82fa080079f011908807e0dcf84000a8f05380024080026908002d7011641003c102e8800620828efd000094805208032170370e0806c0449b80030080d37b002c8880260bb294003408ff16f00003c80a80803f3d02f154807e046d28000e07a1ec00b808259f100033c801a08012bf06a77880404b6438000c0800b9b08727080123d0d640026023e60001205ad3c0070,
  0xe766c0086142da8000a3d203c00329e8d800064080224b0ab768804e09813c010e08001eb40b900802a08000c5bdbcac8012041088001a081f72d000124802808005033836948018100037703bba4802a0800ed541ce80807808048590029d080080802bbd01d780802e66219c000c1aaaa4008a082d91d000918801e08164170015fc805a0794b800180c4908003c08000ef02c16080320800463023a2c8156ac177000fa0df7c400800f75c4004c091a1c9000024802c08025e100c6f4805208005a7003d988012080ee7b00018c807e080184d04fc0880181f6de8001230af5c00440800dbd4ad5cc800402a7bc004851a9ec005002422c00900aa5e40112080003b08006df04a131025803b820002a0800223046cd4801a080202d000a28805808004b10ad9e8802c34b2300042080c2a7004c1c803c0e34ac000a26be00000e08007ed167404803c,
  0x5cc000001e08cbd2900002c80124b1ea0000a08001c10ba93c800e0196f00036a82e7c002e0221b8006808039ef006688801008002b3005cb8800825d408000c08000ad025330800a06ecdc007eb6b98000140801acf138418801608075eb001d34801a080099b0282b880061fc72c00c4080091d03807c801462c74400482433140076042540000e0806ca9010984804657fbb8001a046e740162080188502bae08040022f20004208653d70001bc81ca35bc48036c77c0f0004c05b638003c0800bb90160e0807e08007610da0ac801829a81c000608002d7005028802a080dd15000114802008cf80b000034806a08014b1081600802014a3400028087bc95000090803c1864c8002607f10c0004329bbc006c6000fc001a048608000a0800191009f3c803803c4b4007609e358000c040cb00006,
  0x80a27900e92480408102dc005c0806ebd00140c800605f938003408013df002f40800607611c003608000c70a7598801a080010701af3c802e098298001a08013bb006be480840804fdb000c4c802e083bd5f0002a0802a08001d31ef9248002080a793001d4880a8082e7c30001b880dc08000b50f4ec0815c4928280608080b3ed001f488006d63e4c0024023d7400222b8960003242871c00040800239036bac80620a1f90005a264454002a08001f30cad68801c08095e30011d08002080189d01b34c803a72ba78000c1a17e0001a080a3550040f4801e9d5c50002201a22c008a08018e518ffd880200803085000808805208009250170f480620803857015dd0804208c947b00001c800408005e71ad38480560349d80034080010712fcf0800808000f101ffc0803c028358000403b940015c08002ab1114f884c201986c004a039d100030492f500048,
  0x837793000078800e0806023001bdc801208c67d9000038810608008bf03cd2c82ea080193303fea8825c082235b000c0080120a5c05700000c8030d72b0c002c01bc64007c08031210022d4803e08385ab000190803003ebd0003467a598002ac467340012522ab0001808004431f8840808c0812eb30043788054081012f000680801608044ab000ec48062080006d080009d1a2d3100463e4e7c000c0802bfd000d5c802c0da27c0072080f7730003d0801808032cb01e880800c3421e8000a0800e59006fb48042080b66f0002d0801208135af000e34800603c120007e080002f080016f13db5d000ec53c78000610a2fc00460880d710000f0805a02529c00200804a03000d04821aba55680078080031d005208819809a0d4d000018806e08141b900055c82040801b41152dc481da08087dd000290800a8cd03c00240800ac104a034801e08023630019f8800e080296f09e66c802a08077e1002be880461197fc0008,
  0x801e2b03749c800a0502080048080055102e788805604b01c000403eed40012080189d12d86080020800cfb02a6bc801008190a3000444800608081af004c50801a08001cf0231048046080246b07f710800c03b86800080866faf0000288004080016f885b4080803335c0001228a0140030080826f004fac80160800f0b005af080260800bcb00874480040802ce301d724801207267800e408451000667c71e4005408093e500401481040803aa500179c81183cb54403f212c040000a0915240042086fb6300016880300d90c8004a058154006408000bf103734801a0802795001028802808006f13049c8802c24bfb0002e2ed85c00904a49fc000802568400347f32cc00660801c2700867080380801afb022420800a69a8fc00021e49180028043cc800ce08136210013f4805a0808261001f88800cd1047000040800ef90097c880d8,
  0x80d04b00114080080415f000281276e00008083ee030002f080220807a69002de48024a27ecc0038233284002e08007550048a8806e18327400ea1241a8002e08002090470f480b40801f490068c4820a0804c7f00051082460a7ed4001e3c1038004401ee2000880aa490001442dc28008e4f347c000e080004908000e32986d1000a08000c10262d4802c14c69c0024125b6c012a08e1287000018807a07b064001208178c90000b0801006aad00002086e81500008c806408236710000b48002081d7fd0009e0806a06a68c0036084e727000120804208203450007d480060806917010a1080440a385800240801edd00d600805a28573c00066ae04001141920f8019e08c99bf00004c806a08000a704d5088012080035b05a9cc804208018710095a080180850755000030805a0a197c01d008008db27a2dc81840edfe40096280a2800e6,
  0x803d2d02f06c81b008041bf002cb4800adc19d000382aa2400036080045d7e2f44800a0802513000fc0801a0921631000044800408068ef002f4c800c02cafc00720574c800661851b4013e08009550fb940802c76a5180006080357d056cb480700878c1d0000b480120803d1f01bee8802c0800bb700f10080120820ed900080c80220914517000018808a0803e1d02232c810e0804cf100c2e8801e08079ff00b244806c61121400540802cad0027fc811c14687c0042084159d0000b080107c191000c00832a95000450808c2849a8001215cdf4002802c0c4002a08000ef080012501b451000c73d02802ae0bdd1c02440805b25024b948026368cf8005a02bbf400c0080fe41001e1480701b8bbc000297c2100036080022d0813f4800401ee940032023858010e0806efb00c03480d2082c1350000e8804e081019f002ef4805e081f8ad0013208018080244d00b1f08018,
  0x80d71100070881d408001cd0193e0819204392c0020081190b0016ac80163580b00030418f50002a09ea54009c0801c810400748012081373500024080140519e8002e080055d02fe14814614d6100004029b6800180ac81800020c22f4001e08003352a5eb8800c080157f00502080301e0dc00036080050901461480be0802a97003e2880140805341002650802408000a7016058819c0ee1d000b0417370003c0802c9f012b78803453a93000082a70a0019e080017b1e00ec82be0456980154080a3fd0001808018d2a950002a08004cd21654c80120800905015528802a10eb0400269fac48002e08007e1388c14801831794c0018080621d00108c800827ade4004008001d32c8284802c02c8cc00ba080064d115be0822e08011630037948042092eff50000408040080032b39b940802a05bbfc002408205ff0004ec807a09ae7fb00001080c6,
  0x80068501e510803c080871f00055880380ce878000aa2db6c0006047478005c0927e6b0000108012019fb4000a080fe05000258800c08006f70678c0804e08092d500ae2480081962a4001002fcdc005407d1e400924eb828001808221470005a88016a68f24004e080011504aa908092081bd5d0001b48100025d6400bc096bfc00c0080022d5d0994823a0817a350000a081e04c99600052085a53b0002f4801208001336ac278802a0802fcf001fbc80560bfea80006080605300031c8076080084107bd20800c0322c8001a0800313171ed4807c08001f3090f0c80120801499058668804408001fd1f7cf0803a0225fc004279ae0800062f12dc007a080025f20d818801c0800059055500807a080058f08006fb00313500120804db302d988802804cc98003608170e90007ec80867b1d6001da16816c000a0215b8001276c44c0012080122b00ee508084,
  0x36b58c008cb2bfec00040826d8f0001448078080b76d000a74801e080146b03951080ae0801931018714804a68914003520803be30003b480aa3218a8018c0812227003350805a02a07c00101032fc004e08195ef0006c080060f28ec001a08008710c838080061786e400460800175041a788086042bcc0058080042d44f184802a03460800422e0fa4005068266c004002d624004261daf0000e17804c000a08cb800026082be7900089c8034080f67f0001ec80124dc47800ba74f394001a335600002808b1de7000030801e080195100494480423ce1f0000c0800b1b003cd8807e7797fc005c06656c00040806fe90002dc815e08008330783a08352080215b0a9bfc804a0800a1f2ba01880103816d8003802e748004608006472b0fd480da7f32c80108083858002408000ef016000807802aeb000a0,
  0xae7f4000408000650752dc803608011a7017f408060080214100c480803204deb4002e08005937290c08030080064704fc208042793d4c0014083f7f900040480767354c8002603613c008208006fd4b2238812c0800f430ea7e080080801ae3002590802a08369590000dc80660ade1001602a3630014010f39000ae02089400060800e59004b58808a080773500176c816e423ea8002806aff80006080316700432c808c107324002e07618800122af38400380800b6f002b94804c1d62bc001201a1180006080010d98393480620ed68803ac080c659000bd08042081e30d0001ec80181934040008080132d009434803c2598c40064080013300d32c80a21c39f8000208013f303bb34801e8d77a8000a03c504005a08002dd0249c0804408085a5002d98817408003b95a1bb0800622586c000a08002ab08004250089d100442408480016,
  0x341aa8009608002d70aa094800608007610bcca0800c1c2978003c080033505bcb080481b5c4000180932f1f0000308002082cf590002bc8066afc3c001ea050754012e2826500022cf543c005008030e50057d480b4080143300694c80160326b8004e080123702577c800c0e5e8400200834de9000044807e04ff4800a608001e700858c802c0803941003cac80b408005b30453a4814e033000021c08053230021d8802608002f907321c801808004d5c68f6c8010029874002c05b7bc000405e9bc025408011f5011464801c527e7400c008004bd7d9a0c80320808243001028803a0f9e1c004402220400220815da9001818800e035b3c007e08005ad38a230816c043c08003208262bb00011c8034671f4c00f80804a1d03a1fc801008000d308002410151ed01d00800d0f35074c80fa080055100b3e8803c6d2cf0001a3689d4009008909c10000bc8174,
  0x4e5d8000060800f4d001234804e0809cfd00d6b88006301b5c0018081ce89000a3480a6080002b080016f06c9f10152080227300189483d2080abf500c8c8802808003a9013f3880081c15180070021b8800180345d800500800fd903d3b880be080375d0028ec80e422b15c001e0e5f68006645929400140bdadc00120800dbd001ca0800a09b7d6900000c801e0800f47014c108080193250003a074fac002a080017f0800685009679005a10ea8c003c6fcffc008a01eeb8003634c6d4009c116364002a08008270057308104aa1fb801fc0805aa1008fd0808c0259d800180820821000218802a080ab19000a54800a12cea0001208007730298d4801208006f1415de8800e07a354000612863000281000013080005315fea1002a0800bb70755dc808a080024b080045d0090d900bc0848e530000408240343e400102059d7c000c0af9dc000408531ad0000548042,
  0x1a41e00014080042500476880780801c4f018cb88022080074507956c8006080153d020418802008021d704c23880100800133012858802008002dd238ef8802a01c06c002a0bd11000360800089019fcc802408005db06d6e4802e0801faf0aa0a0804e08006070844448048080743900021c808408003710bffdc807ed26c9004e6080003d080042511409d0030080316100198c8096080008b7c8be880e40710d0005404636800080801625001a68801269db5c001e08004ff047af88048080156501c9a8804e0d2d0400421d70c8006a01ec6c001408008831f156c803c0801633001acc803c09ec1f30000148016d0d7300056080f0e300139480220806241000240806e0800989026554802a358970000604b08c0018178564006a080000708000d35c490100120813c7900033c800e09356f7000040800658d8fc00165f9808005c0519b0004e080312100114480660800269047f388118080862f0008b8805c,
  0x803c1700aed480763618480012080ae9d0001bc800208005a702ed6080ee081023d001df48036086d78001a08006cd13bde48036074f780006080640901b2e4804c0c7adc000686c838000cc9a0b00012080356500ba54802608000b508001cd1319810046080f5470000fc80ea0803d7b000a208254566c68003408003010213908002085632d0000f4800c082a42b0000c48022080ecf5001bf080420b937c00aa2614b800400804b430015d880c2080059310c78481d80804f2500306c804408025f700a1e48048083e371000164805806a05c001e117d2000140801393052fe88024080922f00557080e8080008308001cf0e772100120282fc001406ad8c000432ddbc002a08001b1080024107b0a9002402553000360f2e8c00082295f400845581e4002208004c1003498805008f9aa500003882dc0ffaf001a208110c30049ec828e0800829085710803e080316d0014a48024084d5130001048046,
  0x180c9000140800ec300a7a8800c08005ab0090d0800a080253101abd480e60801ec70015b0808e08011a7008b5c80360802197011ce88020cabef8017e080d4810003cc809c080cf0700020480320803bc3000df0800c085044d0001b8805a20321c0012080116f068660808e08037a3026b74803201d0600016080146b067cec800208001077c81f08036c357c4007004f86c000c0d077c002004dbc400b4080353300782c801c0962fb300000c804e0800815021cf0805a0800a7f001d4c818e0805e4900238081141569c80058080006b092c2880920806d3f000454817e35cc5800322770f4002a063b90009c0b6588001608e3eed00003c802014ec34002e080cee300513080c20800fa70bf534813e0806dcd00d610812c08000492d8138800a08001f705b2848012080f7e7000840800655e8dc00180800a8b0091d4800601ad4800060800a63195dd4805c08223ed0006dc81000822a0900006c82c0,
  0x803b81003750802a08725d7000024802408005b30057548078b9471400720800dab005c408074025b38003c0801e07000ee080421eb52400d808096cb003b24801217f52801a80805c0b0002888012033fcc003c080101f03e10c802604d69000900bfbf00028080ceb7002d60804408000fb141388801211608c014a05ed2000f0058b40008807ca70007801f44000428cc10c00140802113031ed4800a0801471045d808048084c9750000308026080189d004114805a08001b7008750807608007730027e4821c080022d00dcbc80200800337014884802a08069df00a688807e08000e307121c808ebdb820005a08016a9004e8481580883d110000d4817208026cb07aa48801a2974940018080139d0201a480100815ffb000b7c80180800b9b86d05480080802e2500173c801608041110136988080066f6800e28f2b6c003201db4000ca0be71c02666eb4600088,
  0x7d10f000d8019f20008c080039708006f70043d900ea08006fd007a1480120800d01005230806c0800d4f102f0880780803775000a48807c2cf25000da81f68c00d2080022d008c78802801e438003e438914003a0872adb000168806e01dca4001801c0b4008a080265303dda88046081232300057c80300805f7b00099c805a080ba650083b880a40805671000df08010080018d08007cd00f2d100200800137046ab08010080017b0484b0813808005c9284880813e08dbf40032080442300b8a0807e1db52c00ea059b1000060806a91008fa4801808057e50099148004080091d0be4f4802001b3c4004e0800223d6f61080461c5dbc001e0804d41004fc8802408000b502b6e08074080c29f0027288030080ac4f0014a880b20800a97679b0c80f0081c20b00021c803e0800a8500e698811808030d100f85881d60806dcf00050c80e208000430cfac88098080009504d918800c08044fb006110800c0806989001ca8815c08717ef0000208058,
  0x80035500acf881b00801c2d00bf88800c0801849046200803208afbc00640369b4001a08001190400608030a46440001013fda0006e080e19700014c800408200f500009c80b6082c30001201f4fc00180c9b1400be54540000380887de7000070800608016e505c72c80222df6c000569727ac002ebd0ee801ce1124f400de42192000803e3a2003be0800c7700198c80200a39ac005a091bf6f000010803c0843651000058803a08000532c310c8044080fb1700011c802408003370a5afc8010129c9c000c801cb4001e0800f6b00bdc08020ba7d00004e0802597001afc804c08017090031a4800e12fdd0000608017c9001724800c665b84001e424e100004080006d7f747880060d8c84001e080002b08000a707cb01000e0806f2f00075480180800943025d548016026958004e08005d5323b14804a0263480060080245f0006588004,
  0x7c7c580002080019103c88480300801dd7000d64801808044a100c0dc80100800b7b1c3e9c80021232c0002827c810003608018d91288d480380be064008a080003b04ef8080528185bc0072085b9c10000a8809208004814212748052080fd85004b30801404cc180078081e7af000248800608ee82500004c800408044f904040480142608dc006c0804205000dfc804068ef8c002c08028670053b480160800aed05cd0080200707c000780a405210000108156203aa400be080103d003648808c132bb002ec08124b5000198801415ddb0007e1b8be40060300bfc001c080021d0d1c64803008012bf04eb4c800808002650472b4800408008a5027bac8050096550b00001c803a0800251080052700807100628abc84001805e9f400160802be702e6b08042080040f07112480183a89e400120804f67015df8805601d21c00be46fa10012c080199300103880500802b4f0059088340,
  0x2539c003a08001e70f6f90800c0e47980024db807001280801997000ec0830a080005312c75c80063df9200020a1dce0001e36572c008e115398001e0816a7700162c80320803e2301c7f8809c08018b902ac7081c208008cbad4de4803405292c0012080001733c5a0808408002b301975880660800397008d9c8032831de8001e0819f5b00019480880aba8c003c29475c00180804adb001044800208017090135d080940804aef003258800608002e705ae6480500802eb10087f480280814c23000144802403acec003c2309640030080096b007014806608000fb011460800e08014b7097634800a1664700018324480003c084888006e0331cc00100a5141f00000c80320209f8004608002e329dcb480b6080158f0014f0800a0c939c002a080010d08006f1019b49009e08689fb00015480042cd03c001e0800a9f019ff880240b838002a099fb4003e4,
  0x800c772feb78801a0809a1300094c8028080068506a464802c08030bf016244814438aed400a65ec0f8001a42d90c008e0800b1100ac98804244eaac000608032b70034c880620804cfd00ac3c803c0803ebd00056c80280801e890017dc803099c744001403c6f4004e08003c7083708811e1c8ec4001e08092bf000240801e08000ef148efc80183b9454001e5d7d2800b408007cf010cb08146080374f000df4803610cbc8004802ea18001608006fb003a14802a080028701699881da32190c000e0d48a8007601e03c0072080074b003c4880e04e06f8028008021c1000fd8806e08099d7006334801827584c0030080023b03bdbc80122a473800289e82a8004808000b5080015d41aca9004a03f724003c08011450035ec80820802fab012738805007161800c4080003b252ba0809e0563a4005e080115901d9288092080042701fd548036080786d001268805a,
  0x2d28400ae0802f11003418806008003370190588022096b53500000c807a28f820009474f208002009bac8004008001195915b8801e12c774006208092d5000218801c08068110003c080360802dd30168e4801a08000290d3d6082200800053080031308316102b2080352d00f2c4804402832400165adcf80018080040900b448803812f2080024080058f0136a080960543bc00126117b000420dbe2400a80800c7312f5748010080018501be1c800c080011b080032b018a750054080017b04cf8c801208018ad24a66880620c899c003a080007f08000e9a2390100f0082620007208000fbc400d48044080a0f300193c80b2b1075000aa7381f4040804c7d4005a085b88001802c1e8000a08007db01d6048018b82ad4002001cb740034020f040006a9cdd0000c080037706bf58808408406a9000210803c0805ea5002f88802a252324006008002e35e8e048036,
  0x43ce0c0026a48d9800160d596c0002504fb8007e0822f910001b48028080d171001014800204a0d8002a083b74700009480340800f431d0e148006080b07d0007808008080025719a77080480ed9e000120230ec005e080063d3a9200802a0800c5b00449480189425f4019a13f1d8004608325c700005480de0528000014116b8800280f250800a21dd45c002a0800a99021e708122084ac5700007c807e339af000a2080059500d6b480fc0806bff00163480222394f000200804aed002030801e080aae9004ed48066080914500029880ba08003351be4bc827613d0380034082c8430001e08054212838001e08359cf000144800608000b50172508066080131908bb84805a08194a70000908110080067f0b44d08036089f67900005c800a0804bdf016ef0805c08005b3007b98809a0803e090010148014b973f4001c081197500018c802405cd6c016208112690001c88002,
  0x6568c8006208000c10155d48010077124004e0804031005838809e08018d9000adc803a0e5bd8002a080064d021f84803208003cb4626208004135d98001808155f30001c8803c0b523000060802e7f003984806e068468002e01e21c00ea08074b101828880440802e0700e630803c4eb1e800ba081c1cf00019c80220800935001e60801e08041ef01544480600800d4f01218c803c2fff7c004a082d6fb000098801206ef14001c13cfec00241c07f4000608000530705a8803e081ad0500011c80a2081e680010080114700f7f8805c466030004c08007db012678800e3b842405e608a45df000030806608002690254348026060fe8007808010af0d0258800a0b71d4002001b16c000608007370089a8804608011c52f664c80c0080078d48672c800608000c5059cd08020189f70007c10000c104d3b8801e08b9fb1000024801a08012fd1b5fa88004080035f40a7608006,
  0x33f3c800301b08f8004c087c000002083e89300008c80b8080150b03737480b008000b501f4b4802a685318004608001a50140f4803208011d700680880284a26c8006c08001850800419035341004e0eb0bc00200829dd100006480540801dc5015adc80100802597000f3c801e08001af3ae8a0801e3f6dbc0002487720004e08002f510ef64802a0bcdb000242a6f2801b008003550509d881d808030fb000f1880960801c09018fcc818e080035f08008c30057d101f80814fad000fe08028288c90000608000b3049d7c803008751190000cc800c08023c50007bc80540801e490ad6048012067080000c0d3d2800547d96400014080a4270028a880280814e8b00091880560800dcd00263c801e23536000040802fed0057788014080024b00c23080180400000046080e28700032480060800aab0024a8804208008f903fa2c80aa0914887000010843e0800623070c4c8022756db00018bea8e0000c,
  0xc690c001a080048b3b54c0809a0807a57000fcc80120800ed502e4e8808a3cc6fc000208011e7025610800c0f4eb80058053f88000c08023ad021e10800e0b5954000a0802a550315c080c0080006508000e9137f41002608012710668cc81000804d3300d86c80360802f7d06e0e880021850ec00b4d27abc00280d7424002c0803d850061b484b419644c001e0803c35002f70806e13b6c4004002951400300800e7d028f1480841cb0b4003c0805fbd01bd44805007aad4001208016d30066d080221787c400620802a5f016258800c0830b0004608031f70009cc80300803b9f01a46c80266bd1b80012081023b003eec800a08006ad1032c0803e08233290000dc803687a8c8009a080a37300327c801e0805df102bde8801e080045d006bf4803c05fe440032080d3690035b081d24b8bd4038053e2c4017e08003970273f080060800c2f038b5c802c08003f17e406c802a,
  0x80745d0178ac8190150a8c02a8080338304862c807c08cf94001408002a101001c800608006110027c8805a07d68c000430a43400180800257007614802608024a102ddc080a05d75000002031afc014208072cd005aa8800e080e17f000964809a0d82580006085910100006c800608069c50004508008cc1700002a0808c7b006bec804e0872d9d00011080bab398e4000408000a701bdec8050380aec018c0802a0100d75c80f46b370c012008008332c8bfc808a62b32000fc68c928002c01c5b0002808050fb000300808a08011ab428bbc802008016af001da4801e04cd90006008010212875d080ee08008db00cdbc81ee0884d800280803215010128802408013f9294660807a0800175014744801c080074f00261c804203597000080486a0004808036f7000430818c08002a5b6c5d880a20810ad70028f480a80211c4001e080044500db38804e08322e10000bc804c,
  0x3f9ec00054080079d01d278807680811c002a08097cd00eef8806e080a64b0018d48028a6eaec00600800f590096548066080002f0800097db47a10014080b65f000898800a08005cbc098c4800c08003c703167480123979980002706754002a08003135e6b10804608a384000808015490020b480340d6d7c001e08006d3013d1080061b786c0026c98be80004080009d503cd0808002e2700052456a2c035c05536c00ba1a4b60002208089390001ec804e08002b3013b00801496c878008208005d52eb42c81b8080055710fb44808205dde0008a1bd2b40164080305b00acac80120c93200030028f00002808019330011d080320809caf000cbc801e143e30007608006410032948006038c58001e08006ad025c14802c08202930016cc8048080c02f00085c801817a0c4005e08025010008588014106fa000880800fb50054f080a80800edb63138080b6,
  0x811914001a1cc9d000e4221918003408004e111ac0080360822e170004bc809008001390454bc805a0818ed70000c08084a53c4800060803055000a14802a080003d03c67880b4157e900012089d08d00003c800c0804ffd001764805008005a7080060d0035450066044558006c080017f00e7708064080227313f45880120212dc003e33d7d8002e44114402b808242e70000e48032122888002408001cd7e8650803c089c1c90000c88070c609d800060f696c006608028130389a0808a8f5e9c00380800fa30b404c8112db9528000c292020001801a5500044199ef8001602ce2c000e08006a101d4e0801803707000280800c7711f4608030c420c0000e08081df0030f4802e080059f7c3f08800208bb84900005c801e08002830a5788800c15b5700004080006506649880a40a856004b60662d4020401dabc0006082d3d70006e08030,
  0xd4a1bc002653e3e800100811b67000fa8802c08046d30016f0804e080772d0052948028080a5fb000f3c800808714950000ac806a08000590800265048d8100360c9a5c003e082a9850002f8800a0802ce303a23c800208001eb043e80803c081de67000608804608036e3024abc801208008e95a6e288020088789f000038801c080b1f10041a084be080064900b0ec8054055a2c002e080018d0177608060d7fbe0000294296401860811da700013080e80419400018369f90003608012bf036684803c02472c002aa9ccc800380807441017c788022080283f07598480302ad41c00206a024c001c0800ad92aa1dc8042881b38000209c3ec00780800449050104802a0800623002e00804808001af0154d0838a0801ac900a21c801c081c447000b648074080055100f0bc801e04cf00007808000fb05de5080047e5c88001e21594c003608002dd008b2080740dd9a800065736ec0004,
  0x161b080008080050b039268800608d994001e16ce8000040bb4e8003e0801c4500386c80105bf11c003008462a100023480142aaa74000a72ad4000240800089099198803c045a8000e0080044903c040802a08014e30015048004080b2fd008f6480120324c0003008001f3080037300cc61000e089921b00002c8012272020002e08016ed04d9c480380822af30000d480d00465e40056b37a28007208023030959b4802e0916e970000488002080017500c094802a08002f9080035502785100820800029059afc801a081022300018880220800d1f037d1c80b60497f8036a83784c0110080eb610064b48048203324000ac9b9d00042ac611c001e08016390b01f080369bed0400663df728004a23d074000c411cac00cc0b693c003c08008cb001cf48010089776900003c804808004090377dc8032084ff27000038801e176cd40028080d93900024c8084,
  0x802fe7000c0081040826783000e98800a26312400560347380054081a2c900097080040800e5900a2488066080144d001d4c80480800313d6d994803208044bf0022b8806c080157f00e830800a080016f4fa48480320804a1d02d6b8806608019b10036f48010080153700183c804a05f6780070080098500382880b008049ab0022d8811213bfcc01d408028210afdf4824e046db000840639f800a8080116301d9f88024a59350004c1aa73800ce08017c902b82c801c08000fb023364804a08043eb00115080602904b0007c08022310166f880260800d2d00ad84801201cf1800101d461800540798c0000c080005302bae8802a080177b014a6c80380977e9900001c80185f6344004c083b8db00033c803c55d9c400ea0800a39019ef0829c0800eb942ac48801208024850026cc802a0800d03047fe0801645a1c400125ed2b0000e04da2c001e232598005401e3d004fc,
  0x80cd3f000a94813c024f6c00680a802c00d2acb50800de2e1fec01620804d2f004e888138ba3e98000a16e5f4001e4de248004e08002810800329006abd000202145800040800a6f01a1c0801e080065b003474801a19d57000040819d8001a0800301015734802a08003f50c53c0803087c62000402213a000180800805002370809008006650396908104036fc8031c25c230005652dcb401c20809f7700d82080460800cb908b644800e080044f7aabf880420a45840040080015b08003d70126850018701a24006c0429b40014081c7b70009c4800495ee9c0006376ef0005408004b100e898806808017b903e888800a02b4ac000e046a4800580800ddb480dc880980803209089618817801e4f80036080063d3ee104800c02955c002601e3c800520803cbf032214802c105ee402fa0800f7f0f4d088016083c3470000848066,
  0x82d1b1000114802a080062b0044b880080803517008168810c313da000bc403ad800e20801c3300c39c832608001c90a9bc8803602b5ec001008002c501d6dc80120802b3f0160c880060803457002cdc80260901f93000010804227cf1c00480809cd9000e9c8112080e837000a68807408004930b8ab080360805b7900b06c801808002590242248046080058f00586880ae080bb6d0002048024438e9400200801d4100e1dc808206efa0008c742f48005203b3c40026044318003008002c5080033b00c819002824dc98003208ce0400820802c87000a80801e0a9d7c100000c825a080c133000410808a02c15c008e0800d8101fc208012081b8db00195c800c080026b066594800c0b901c00440801c270c781c800a080041b0be050800e09c22c00cc0802f2900460c805e080013304c2008030040560008c080b8750001b880402443f800ba0802fc3071214807a5484200006045afc0180,
  0x6447cc000e0800565131890805e082a0250000fc800208001e7169450803404ecd8000c02b29000620a4104001602b4400006080055d57eacc805c08097f70004e483180801e2f0011148082655b4800180804ed1002ce8805c080014b045560802203c0fc001a31238800780861ff100002880280989b8001211dc3c000c01f20c002c080e27500100c81a8080a9a300147c80aa7b553000520800665022164805a0800943011418808c0800f4d1e3980800408006792ded488008062738000a08032ed00723c8012080098f042db080aa080149f00cfbc81da081052f0025d88006080033d10d3e4805a07ea180022174264001e080049d00325880120800161021ef4804801d8a4003c04f0d4005408003a9009ad480b4080092328902c8092080094f002a68807e08008e9003d7c80401d7a8c001e0800d0f01dc108018080232f0025e0801a12babc007603b28000d2,
  0x2c650000c08118a9002c188010081c5c70000d88014081ca8d0013d0803c4fdde8007c08000490499208012081e9730003fc801e2a1980000e523a54003602a56800180801021183368803ccd079000608ccef0011a040574005e0800e271068608014080b2f90008a8803001b1a8003c3a29e000480804d0f01819082226ae26c02ac042e740012080080f002890804608002c500ec1c800608002abc64f38805c09790000160801843000b4c801e083633700073880060800139030bdc802a27238800185907d80024080a6c900c6c0810e0803e63002f94802a08004c703d710803e220f04000a075540002608007e12f4f5c8010061104001a080016700cfa0802e6cc564002a0800dd5004410800818fe20003430613800f60e334c002a082a2800180801ce10272288006082be890000b4806c2e623c00f238a7c002da,
  0x80015d080024b01f70d0018037174001e3cfbb000280800065080008b1bf3c100440a30ee500000880a00379f8006008021e900af68802a161b740036080061705194880c83d9d180018076d9800060801733153b44800a09a548004432ce70001c08003ad0f5e3880540836b2900015080bc0806d93000db88556083ed4000c0b9c940020033cec00240800f7f004f0480a20a2968000a08000e30463d480127c665000180801d4b014ac0801a080123100401c8010313d9400180801307013be480321f200800241b9bb000360513d40010080078d165114803805f794001e080f277000578800408000b305f0108060080015103dd10801238f7b4001a080254307928882b008010c91fef48836c02178001bc0801ca30010c88030039dc800200800d81001e88805208017c90176dc801426a53c0040ada4ec0098080047f04ce14800c088195500001c8012,
  0x80085301496c80340805209000c0c80e408004a9024a44802601d3f801bc080038b0861d0801007b75000962744940066080037100bda8802a08005178f01e48030080366b01143c801a6492500016080013d00d41c80c6036d68020408169030001b08012080654d01a7b4806e0812eef0005b08046080027700636c800208c9e0004e4f8d940088080028701fa64806e0dcf88001608f7f3100003c812eab881001c808006bb0ca3c080ac387408004808006a1010788806ca32000004a088150900004c80240adbc4001cad8b24004a0801565050408800603fed400f608008dd071f60804e08042f100327480c40bf7cc000c080768501548c801208003a10ca20080b40812adf0001c8800c080004308778080a408788ef00006880d808301fd0001b88388080316d0015d8807e080154104403480086c60640052080080f00223880c2673dfc00040d9d04000c08029a10008ac8014,
  0xcb3870006408008db010188802c0801073134f3080280800ce3126180806008000d314a6c080480ac53000080802065013fa0805e019f2c0008162d1c003c080035f126434800a0803d19009a3880aa08001fd080025900b5550160081e93b000bdc817a08053410003c0805a02ce5c00da7a7c08019e0210dc00a208446d50000f88042080c4550088f480120800281006010802a770c5401260815f00004a0a508004808002519bb3388014035570000ad4d03c0030122a24000631e5d000ba09306c007a0437980100080763d0004f8800c074e500044596d680118080394103c7688074089d41b0000b081e40805d470102d8801814d0d8003c08000c50ba84080380bc330009a080900d00053480c8b2df0c01327fa2a800c4080010f03f360801a080384102f04480e408c0a8100001c8138080036d007774800a69aaa0003c08004935d40088002,
  0x8016330e4e708002080085f0d9ec48006081c71b000e60800c3d356800240859039000040811e6e1c6c01c8080007f0800185065e150054080090704e3b4809e07699001980804c2d0028a0806c95d9f8000408000fb08003d7017d01002601ff54000403669c00248dfaa4000e08079f70014188090d77f680124251160005a08068ff0012fc80444a8564007208025ab0041c082bc0800095104478800c08011e7065730803207b17c002218e508001a08001d3bba26c80240efc2c00720800a4900fe7880a60802f0b0005dc8002080514700033880ba756b5c0046037218000c21f0c0003601a5d400868d299800048c9040001208000470e0de4806201e338003603afb400a001aa9c035c03deec019c080063d0900fc81220801e4d002cc88040080ee81000198806e03f1cc0016113190000808010c10068e0806609e32c0012,
  0x20cc9400023e9ef000cab63a24007401ae7c0004080058140bf0c805c08012411b389c803a08000a3080013d0480c10024b7d3f8007a0eeafc001c0efae4000e0380f0004c14f268001e0819be9000444803608f63350000308066080051103c71480363ccee800902d5418002a24cd4400240800ceb1bc63c800208050ef000f88810606786c009c08a86d100003c807208000bf0ddbb080686cd2800204120f8801ccba6ba0009c081e26f000078802c1ff3d00028080236b050400801a080a03f00797c80120803dab000568805a08059e9000e0c804c0800851b064848044080a9390012dc808208010bb0065d0803c6e9a78001208001330101948002080446f001bb0801e2f03cc0096c12f38001008021fb024bb8800c080011508002f502d871001808001cd011220805a080a4c300048c801a0214a80082070a1c003e07e36800240800757851ad08040,
  0x80ba29000a8c80f20806647003658800c23bd0000468821d4000e57eaf8017e0805d0b00b07c805008056710002bc801c095904002a08004bd02be308054205a8800920800fa12553dc81305c8f74021c0800acf320f4c802c080181d00142480a07e2724017408006d3013bb480020800f670010d88060244bc80036046814005a080aa830022a880a210464400220826dc1000060802c080fa970009b8801602d1d4005408098f90004d4800608000f105d0a88014207e800022041ed400c850b24400a2088efab0001188022080364f0028ec80500800e5d004a14805808000fb024204803208386db0000708010080b3f9000630802a080b0b100111c800815c16c002201d89800b40800b5d11d2408056021e0c00d208000970c8650807808001d3080050300ac01025208b65bb0000a4810e08003710068c0800a0828ae300009c800208071c30073a88010080046300e088806e08243d700017c801c,
  0xb126f4002a080015108003df00d7890006b3552400020804a6b00065880120957f4009429dda4000c0815fa700021c8050080006d08004250977fd00220802cff0005d08006080007f080031d03d465002a2684100048080386f03582080140ac538039608006df074d64c0de08007f707813080300802b3d01a990804208102df0001e4802e01d670005608005030107d4803c152ad40016080022d08007d3008581004208002930799bc80780802777049074803c080baa100b2148006080ba070002e88030080079dd309f8800808ab0b50000288078276ed80052088f1400de08015f7032fb8803c22b63000680805179007180803c080a1fb00018880e22a0e34007e0800445132c4883ea495744004e0800683006018802c288c8000120801e07000d248010080881f000a74801a046bf80078080019108002330661790024091056d000050800408026290010088042080425b014c1c807804d454006e6e5bb800842be190003a,
  0x80043f1a23ac801e08293090001d880240802813005fb0802e02a834001a081268f000500806408030e50044e8801e080010f62be848054243c2400a804eb64003808062ad01e79c806a08003370054c080140a04dff000008800a028ddc02580800679006d2c8032080afbb0012b080060800c2f00c9f4800a0801b310022b08050080574d0014f080040809a1b000d38801408068d1000880804e08002690306dc82680251c40032081f7ad0004d0800608023530011fc806008001990800337012c1500cc647234014a4932080088081191b0008e88048b9f23800244cda30001e080703900a0748066043ff8002a080127900222c803e08000e508000f1163299018c080a7ed000460802a08002ab2c31dc80a0080b6b300020480125102e8012c080010d08002b300d6b1000c7fbaf8000c19ae200024080020904e5e880120da1fc002a080004708dae080660800dff08be2480380800e71001bac800a05eb3000a403e4f80046,
  0x18f95400061364a0007a088f8d300008c80120801c4b00a888800608001f3ad0b54801c5c16540062835cc000a80803c85041b10800a457944008408010e739ac74803003588c000e080094f013f58801e080006714f914801c084771700021c8020281cec004e08136270002f88072080002b08000950613550088050ba4002008013d9048284803440e0e4001a050758007c677040019808004a956139084340a0fcbd000008805a081c0d500009480160840f69000078800c08066c500081080e437f2a800140800da3396ac0806c0804e8501fc1880522fc39400a4080af6d0098848010636ec4000e080017f0800527023441003a084251700024c8002080c953000a58803c08003974a36b08036196bc40010080044f01763480060800e8742c9a880e40805789007fb0803c21a75804dab32a7c0002080021d0c3c40801e0911f55000034800ab466900044080002f1e9a88800a0800119034f448020,
  0x83b87f0003cc8050080016127b5348030080074f0214dc803cab10f40042367a98002203c63c000808ce087000064804008106450000fc808ccc0cbc001e026360003c04c4480018201938001602574c003e030490001008010c90239708048311fa0002a0800c3103ccfc801a8b12d8006ac123cc02a20800a4924880081bc08014bd0151d8800a08016cf0024248012080005906081080020ae5e4007022019400aa10000294ff5f8802e0800373080055100c06d00180800d6903aeb4805a08c8723000018806008002cf15d5d8808608004e11c47d48024041b540052034ce00048080016f12b6d08036083bc9900006c80323870400052080c4f7001eb4801836a6d400380801bf70071d48076080b5fd003b708006080137b027534804e080121d003b58801e0800133080036d0324e500021255880004080025f00be20807808010871b00f080ea70bf3c036827334400d0,
  0x46d7c000e080048b007900802408055b10033988024080703301967080283dabe0000608483df0000b4800e3f29a8004009487bf000018800c137220006c21ba180006080019909edb4801e080004908002a104bcc1009c080787900601880443a8e80017208054eb00141c80744f56f4017a08052a5008bc0801c0811d3b000168804e0814225003654801a225f68001c08064f1007c80815004c920001808016690463b0810405ec88021aca8e4c0008054694000c080fef3001234810c08322ed000114802a0800e7d1d06a0803c2e678800084669b800ca04455c0066080358f026ad880143804700012037b2c008e08005cb191af0800657ecdc00320827f91000160803c0800c91005e78801e03b504004008104b30028bc8146080c8e7001d20801826053002f8080038f0072c080f80804dfb0023f0803ab009ac00d20a39c8004202eb540078,
  0x1e1c8c0042080006b8852e8800c081e33b0002a0804412b5d8008207b78c016a080015103608082a60f510400280800c952329a4802c3ec06c0076c79320000c08c5575000018800e08003050dbb5c80480472fc001208000f1019b28806a0800301007d94809c0801c550ca38c80800807fed00514480960801f390014808046080154304f644803208044090358108010080112718ba90807830708000180857e47000030801e7fc7dc0032080b08d000790801608000530f4c2c801809370e900000c809e081a569001df8803a4dc754001208037f100588080060536f40012080008b04ce3080080802cb300064080300801f970022a080a20449e400be08025e1002ee0800c1e8628001ec3995401f421367c018609861803180836ab1000098803061e5d8008244eb6c002ad89270000e08003d7003e1480283f6fe4005429b0ec004450e9ac001c,
  0x801c13049510801e08000c59aba7c800601977800827ea22400060800355a713788054080292101d130800e139fe400340800653080076d002c7d005401e1bc001e080051b1d76488014ceda4005e808932c5000050800408005ad14cd18801207dfac001e8cd0a80032da1fd400160806ccb00c5b8803255e47c0040080092b00abe4800608003c70044888038883858001c08000f1036660803c1fa2f8009c7748d0006008016c302d0f0802c0d0918003a114e7c001a08003fb1c4c30802808002870ff2a0800c080010f3a1358803e1991bc0012080170f006568804809e0457000008817208004430080c4823a0800199073800815008006a30485a0821e60f914001c0398940078080846500050480b008082b10005d480100800dfd002274800234400800120800371054d1c800c0f01ac001e315e000006025aa4003c0802267055de480244597e400dc,
  0x8001252d092c806a080181300520880180802ddf00d068803203fadc00ae04fe68002e080224b0008dc80260dff00006a0878f01000024801e541e9000fc05bba80030080963b0005b880e0080035f365428801636246c001810527c002c0801d21003c1c804608025bd0006d8801406b4b0002a085227300013c806c080756b000ea481a2080003b50be00800c08170ab000288803c1e80d0003202fb1c0196082cff50002a08018080161b033ff08026d84334001c08007d3004374803208046430091e8800a0805a850002ac80060803d7b008e38801a084a8810002bc8082080008903bf10820c7efa48022c080010d08001c10bc701000c082543f0001c880260743ec001e084ef710000a080d69a8d5c004a75c4a0002a08028f700088480340826a9b000e94809e3783680034080993b000cc0800c1628880026080038b02761c80060801223004550809616960c0060095dd6300001c808a,
  0x5f3c8015c3c2f6000c60824ec007c08214190001bc808a080013708003050153490002300c2c004092484c00180f0f9c000c08000c702793c801a060b08004008005b314fef8809007edc8001a08006d301574c804c491d6c006c205c2c001a080a9a3000790809a29607c006805854c000a080164f0054a88012080d55f007404806808025ab01de6c8006232c88003c1403c000be08079f3012c3c8036080e8db005ec881dc34972000821b8154022e0800101099e4080ae8ccc7c002621dfb8001208040eb001a0c800ca3dd74000a0804771015f18802cbf28b00090033bb001ea03b01c000e0805ced0013a0801626a0b40074a4598400300808b5700022c800608001e700b620801002cc400054cacff8005a10000615eb63c807408015b50027ec841a09d288004608005bf07bf84802a0800e8f031ff8803e,
  0x8005c9574d7c80420719580014019730003a08041930021cc800e0800fe915d120801c080025100bb088002a9bd3c00161800025068478803c08013ff08d6c0808a0269f400241be19c008c0802a970a3f64827a080bf5f0002b8802a08003050f0024803c0802cb3061e248006080106908e8008030207d200002080029506d574801c03f24c00360800e3b479b38805628cacc000c08014a100332c803c080022d02a1848066341fb0006c020a58022e0784e4018c0c05ec90000048024039544009404959c0032080d7fb0065f0800a1cc944009608013574011f0800c454188000c08000e3010560806631abbc00440801bbf0031ac80fc04820c006408008233f2ea4803005334c0002102e780028081d4cb000198801e79f7640030080aa3b00485480300801a8902bd7c81560803ebd0306308032100005367d8dc806a01c518006e080438b0060ac8222,
  0x6e1c3000122180ac000208417fb00033880180800b23003758808810bc180038032e88001e118f3c001614c9100014080063d0044688006a66c0c007c0801a03044d3c8122287f60011e08024b5002c048024080132700825c802c069a9c00f002cecc0078020a64041e0801cb71c2b888014080047f0a33f08078d65d6000065b29a40016080092313e7c880840802d1f00bee080060d2234000208000f11af9f08046228c9c001204faa000423f8b7400502a140c004e06f320001c0810c8d003f48800805a718002e01faac0012037ea8008c0800827001b40805208015290592d4808abf110800560866ca900002c8204143b64013e06f488004c5d12c0000e080074500d184802819cc1400ce080149f0abfc88024080357d000970805e094fecd000024807402762c02e00800f6703ea6c8018,
  0x81b38300017080b41d97b8009c039df000221ad7d400061aa54000148008b8009a0b3874002c0818b9f00037c8046083048d000180800608116f5004c1480500809bbd0001dc80100805f11020db4803630cd08002679ea94001c08005ab23d00c80325ea1a000e8027b7000bc0801505000ed8832e1a28840008080019901d2b4800c08610cd0000bc80220bcb500056080aee5005bac8090080039700f3648016036d08000c085390b000240800c08002812125f88038080585b000578801e08016390f91b4800a519ca8001e0800c77007e54801e08011fb1b021080080800e090440e0802e36375c006c0d3b9c005008004690bca648124292104020450a99c02b2080006708000a711a3790104080006b080070902c6f1000a88674c0002080867500045880a208039fb00061c801c0532a400a2080013d01087880140804511004450801808002810357e08040690a200048,
  0x3dab20003e08006a3008a3480b2080010f2d180080026d0f9c00e408001330753f4829408170db001cf4804c0800745066c0c800e080078b002888803c0d702000ac08002f905b8d8804e11e44c0036081afdd000d8080120805aa3009024805c080ef7100010c81c808029650007b480224dfb5000083104c00064080051b011c8880320800827005b5480b878d4f4003890e4bc018a068520001e0801085001b24803202e600004c080079f002b988032611b4c009a732ab000440801a0500c688800608aa44f0000bc80240784b40010080377500af8c813e04a29800200800e6b00192880360817825001564802208c6833000018806ec94f0c01240800167864b4c8012080831b0149a0803201f36c00100801d9f09030c806208e25a1000038807e0809bb700086c832a044de80190bfb638002a08080150006cc806810237400760800fbb1860188030080cfb30008e880a4,
  0x8001d35ec81880080804a7d000698804e080432500035c802203c73801d6169cb400ee08008cb006ab0802a0800b11007584803808039a100242c806c41123c01ea0800209d248608158080024b9e231080640802a9700cf7880080800b03002288800c8e8800004615446400426b457000420aa25c00c6b608e000080801ecb00aa5080ca1058f40030132aa400180800eb101134c801a080023b5110588012080fa510020748010104d9c0006021c7800320956f2500001483540226fc00662c9650001c08000f1080010104f609005a9cc7740044080d9f7000104804e080024105da4080240b4493f00000880b40394f0005e093fc49000024819e197298010e0842dff0004a48026080004708001b7043671002210000b303c36c803c0858699000084802c080004f0a1da48052d06038001e080417700102c8030811c2c002c08004cd008eac80e8080483d0094a480bcc5ff9c002e,
  0x8001370124b481540803263060774807a7395500040080211302c0d0804a07e584011428034c01f687d908002001fa0800281589280084084f1e30000308006405c54002c08015c119a8f48004080015d00c9fc800e0474e8001608001a3146094804a0812d8000c080014b2a49f080ee0802e5b07716c802a0475e000267d5cc40048028dd4008a0471b0030c08054190144e8800a77bca4000e10ac68004e0dadf400162b2ae00006075ffc000208047fb0075d08016080041900753c8032080026b19520080522fc60400800b218c00100f009c00420803c1f0014b880321bf914006a080000d08001a54ef481002a17f064017a9e905800b608ac8c500001c808e080078b00255080600d269000481153e001880800a670600d080100810d1b000a50800e085d45500004c80100800e950183e4802008131e70011748016,
  0x80713301334c801e0a6a431000008800a08000ad44199c801a1900100010080038f00d890803e084588d00003480120806d7b0013108018106ca000dc080022302e1b8814012d34801b6080030500b4ac80d007d2bc013408008515d295c82dc01b97c0030132e74000405eddc0078080ca5b0011dc80060801c8b05de8880360801e2f004b24807a8579180010080358100d188801408008db00edd0801c19afb8000203b90c000a08011c3001fe0801e080020905cf1c8018084a429000054804408012b50059e480be100002f369c90803e033c7c009002aa8400280800de700824482660dfd38002a0a5724002808007ed016bcc80500273f4008808002cf00a80c8050187fcc0136080204d00241880020ec44c001608024af00a0088054c42240004a08000ad02363c8028a00b3c003c085fda30000cc8098080d4f5003d24800603a1d8000409b6a001ca,
  0x1e6280240064d48010e9b9c2c002a080568d01e968801e080335b03f484801c06999c001204f620000608000c10dacac802408033cb040efc803c04392c00480802e570005ac801e01ed380006019f2c005c130c04000a080009d022dd0800e08d014001c081cab70004448012019758003608047c3047e44806008000fb0b7a5c80120819e7d000d3880cc9df3b0002a091f2c0078080a2d1006d5c8012080a76b000198803e0815a5b0000ac80048cfa6c0042080e6090004e080080600b0001e86475400067f125800520800685003444821208081c7015e0083f60800a610031ac811e080a2290019c8800208002b300739c801c2d8bec001211e818000208003a1004a9c8034082939f00006c8032086232f00023880340800481504fc0801a494a94005e0800209626eb08042340314002c0804e1d00118c803a0802047024c00800c04ddd8004a,
  0x807a590004dc801e01bfb0005a080b1050003a480100802cdb00e8bc80362c3bb0001e080906d00147c804e09a1b800ec08001c1151000804608001cf0800329024bf5002a08000d303fde0803605f5d40024193674001e5f91f0000808148630017e0807c075228006008049ab005c2881220815493000fbc82c80800a6f03701480ea080452b00c0c08008080686b018a308058058200000203e09c00780bc4f400a885cfb4008e08003050062a0806014f2e0001a7ef29c0006081aad30000a0800a0800b93015054801408001f30a2b0c804638eed800360f94a400360800a991c2c0080860805803005b34804608000350701b8807a08005fb0f655c8040146424000e08002ef593318803c0800c89006be0802a08096ef00034c80a80800511296384801c022a4c000e080245f06323880220806bef002934805a26c790001a03266c003c7722dc00c60d82d80228,
  0x8079cf000358807c0236a0001452e5f8001c080094305460080680de41000604127b0000409857b50000188312bc4684027617b6c8000e05b5dc000601bad000540382b80054097b27100002080240803e0f000a88800a080152501824c80421e870000080800fef003050803c0297b800c0080014b080017f147239000c01a920000a080183b0862448006080187100abc0807ea482e400740800527003c8c806408000b3080016f07335d0032080074f002d5080a2080023386317c8046080001d9134a080140812271000838802a029aac003002869400480804c33000f34803a080015da5a200802054d9c0002808000f101e0908080080999100653080dc1ae54800b00805e13005c3883c00802ab9008f78806a08004090181bc803c086569f000084808063d52c003008031610183948018087755d000034801c080029573b7a4804203dd40001e705e4c007e08023350023e8806e,
  0x1575d0005832fb800044081680d0000c8804608052e50003fc824c080771b0130bc8002150310001e0e482c00b8080070904b4bc8014080098921610c818402d3e40102021ed0001e081f00d000b7c80bc080010f1a04ac800a0801ecb00dc08804ab6e31c00420801de10787f080cc8d0038001e08003b90714dc803a08005ad042a6880980801d35025e08801608019c708bd4c809608039bb0264c080440800e0900e188805208099bf00b97c80744c322c00546369a4009085d27c0024080026b031c24809081cbd40112035f5801560806fcb0002048284409fe4000a080025108004d50163b10002081fd77000dfc801808019b1000f1c8012080722f000328815a57179400060801073026f2880420800175046a6480680803ad501d914800403891c002c08001a504d5dc80060801b2f002fd88006080f547000d4c802e0800199488550804805e5c000028a3064006c0800125080015100d9c50006,
  0x6c8588000a0632dc00a808092bf00036c80080222a4000a4c3a10004e08017c902301c801e08023b1000768801a1d188c007608031a9000df882ee269b7400fc03759c01700804229028e0480a208041bf0040a08078080055705aad08012080025708006f100647d00104c38cc0074c1223c0010072e3400540800e3500ea3c800e3443e00034080032b0058988018035b9800c81553c80010080085355c5a88098087e269000038808e081c0370005f4805608093190119e0804608061870003fc8098878d1c013608001af01429881ac0801da70267a0801c08002f50fc4f8810a082a79d0003f48154080095535529c80740808eb1000c1c805a0801a230241d080a2019de4002e080005902f37080380807883003c40802e0800481008b748044186fbc00400c5f040006080cb09004ef08020082e2c7000550800c142b2800a604629c00a228000038fb7b880cc08001330953708050,
  0x2607c001208007dbdbe700800c0800c77002268801a0802ba3015cf4805208023f3030cf0803c0802429069e88806208005bf06ba4c807e0800a7f3e808880cc0800b57576440827a50e13400420802e0d0559c880380806f4d0004a8800627b56400460802e7f015cc0802a0570b4006012489c003c080042d0063b480b61d7fb8002a0690ac020408028c1008d4c8070400164003208007eb00b4c88022086a3cf000024801873e0cc001806986400840858c09000144806e08018e50ec3208054080016f5867a88060080e70d0005d880d608032ed0077ac8056299020006a080009509702c808c297c8c022e15e288008808051df014718806c08003b900df50805033de10003c081230b000368805808005fb00f9d880300806ae701c0c881280806f9b001228813e080a5c10031f4808e08020a101d160800e330d7c002451df0400061a5630005808004fd02898080203f23c00054,
  0x81fa6b00021c82b20261600072080685900062480ae08005ab0c30608002080157d0450c4809408003550800425006535000e2911280016080cd1f000e1c801408047dd00098c8006080048b040b288090080035f0116c8801c082bfc100072080aa083f240276081138100086080340802ba501c6c8801e0800ce322b3cc804412b1ec0006080016708f12880041a9e20007e08062e900084c800208465b50000a0810c080028d07e5e880380800c4102a6c880362ad984029e0800199024b7080060ce51400600800bb9003624800e080156b1544088018b60798002e08006110718d4806e5fad6000762679e4000208013bb108b90804c080dee30002588174466e900138080134936db00801808008db001cb080366bf7fc002608190f300057880481d60f80012376e14002a04ddd00340080033d997170805667413400300800aa902eeec805a0800de75a10708022021f3c003e08012c107cc308076,
  0xa5920001c0bb488000201d78c001c080016f01cd6480b60805dfd00058080120800665002f5481b60800233006d108180080020900d4b08022080065506ed9c800e8845700028081b77b0009c0804808054110005708036080183700f84c803203ffa0005e019e840030080045551a20c800c0803d6f0003cc803c46f74c001a536f0000240807dbf0011d8802408000e908001751272d1001c08199630000a880360824b6b0009548056076820002e0877e2100009c805a0891705000030802c0808e1500216882a0080035b2854d8817e08031d5002fdc807a02ce58005a02d9140006080856d0001b8800408000351d58c08030723ae00024080326b02bc388074057e3001260800fe9001f94821c24bf5400100800259006804803603de60001e0803e5705165480029d4ea00036080015b0deca4800408030d7003324800c08013d52f484c801e06dd5800260807b17013cdc80ea095dc8003a,
  0x11c6d80060080428900903880120800709013c6c8072053060001008003d108004b1007141002c0be6e800ac09c750001e0800373010c74800620d43800360256bc000e08108af000340800c080b5ed000c0880182252380030081047b001208808208003cb012f548078080033d00e8a480261268a8001e080097100553c804e0800ffd0d7c0080180916d00114027958016c70d1f0003ca97b9800661f4db400c808837dd000094803c0803067000674807c0313ec003e08002c513f5b080840802b3f0097e882ce080279d021bc480f216f31800100495a8004a01a5b4000a28efc0001208007272011ec800e08003c771dc8080409828000038026c90004208911e100008c8030080470500031c80a608168970008a0803602b08c004a080036d0d22608124080051b32bea880a808174a9000df8800c0800989006b708056056edc005e28d02801f4,
  0x1de20002a5bb3e4009808b06e70000c4802205bcc800900800107032358804208047bf042ad4801408073c900028c802e0800269b7f5108072080867d0001ec81a00e1e14008247a8e80006080010f080025903b485000210a31800580801b37000ca880a40800f670041c0800408005ad019338805488395001320800f4d00656480f2080014b02db68804e0847bc70000ac802a0800a21036178804643fddc0008082c9f50000a4808202245801ec2954a0003c0853e09000078802664abac000c0583f400c6082e5250003c88072080421903641c809c1774b40142654f7800260207ac001e03bdb00004080325d060a98801a080045506c8848024267844008853b3bc00c017769c000208003ad640388801c08058a3025e00800801a81000580801db30027c0800c08006ad074b08808a11efd401be080010f08002570277a900dc1c086000cc08000a71a40a88290,
  0x928a7f00001080168ab25c0006080095903a548801478703000342450e8002008182510000b8801c08000c501f530800833b08000b808003fd1717b0803853f2a0000a7d3304004a3d2848006a08001a32d74f4802c22ea1c001c6e918400440505b4000a07ec48002008dbc8010c35d720007a21b2e4014a08001af08001cd05ca690058080e33b0008e88012af49640006080052700706881ee080112700ac348156023e1001747bfbc8000608fb5c10000348114166b1c001e080a89700018880b80807f6300d8a88024822660001e080229d00543c804e08037df003ee8802001bab800040800a13026b8080060823f0900009c807ed713d8003c08000350519008048193fb0003c08017b9001f08807407d65000608631b000a8037700003a498edc00140802c5701ac0c8028080021d0215ac80300334bc002a,
  0x80279b004780808808004eb01d1f08002082d91d00007480160867ee50000c0803cd33ba8001a0823cf9000f648046080ab710064c88012087747d0000cc8054094fbc00da080015d08001b701c8b9417202790c00c648241801220800af300b30c800a080184d0321c08018084eded000030800808001af0750808046080017f09180c80660800edb03dc3880c00abbb80060235fc8000c080127925563080200808285002450801808073df000e208042080d96f0007f4801258d4f8001c08169b1000780802c69ab38003c08002f50746f0803c53028800cc0807eb9000ee08072041c5c000a0846bfd0000d883a40800f4d01c6a0800a0817ff90020dc804208000ef0800107110b9900120800d3f01a9ac804a1e4f70004608005e71b8b5c801a09d0f0000a04d94c002c2c5e4c006c08050c00c60800eef6c6e80815a0800c950015e481ee81fcb00028080080f7d60a080320813bd1001904800c08002a136293c802a,
  0x801ec7003f84800e0801c45007708816808018350389d88360080264b004028807e08011d72b70a4804073557c006842fb2400f60834c6d00016080480800d4f5fbe50800c08249a10001a88030680b78000adac424000c25e78c000608000e508002d7034b610068080cfd10008f08012082423500058c802208000c1012828804e3f8664002a1bee980054a05150003e64b3740030080a17d0011cc801053060400122fd330005a0abdbc002608028610131f08076080202d030474807886276400062b5a68006e0802a730005bc804e080235100431080880800b031db2c08054122358000c057000001808020690d293084fa0805b01001d6c80700803d750165fc805005a6bc00180802bfd01ecc4804c0863bb100009c802433e3ac003e091764f000010802808632fb000180803208046450003448010044ea40074081191b00275c806c08007c90b620480b20800a670061f8802c,
  0x8bf2c0024ad163c004a080285d00e17080400888a47000030801a080072709ffdc80420801e6d00363880360801087121964800408022f70006e480420803aeb000c00803801af9000160cfa8c0078080099b00aca480d2bfc010007e0fdb0c007808024410019bc80b05bc1440030093494005a0459d0004e022ed400ca0803a870006c0800c081016b0002e88026525ca40012086ec09000028802223abac01f89612cc024608035bd00151880625e69e4001807b65c000c08002e31113ec8022212d1800509849380018082bc450001788042c84a64007e9c1da8010c080031320034081682dc2d00020091a90007e08007e1142d3c80040b0ba4000ec4637000489b4880003c080002f082208806c081f58f00017080161abe5400a808009058f92448006705f780060080004f0e797880c617964c000c,
  0x8089fb0002e880423aed8c003c62a3cc005a01b648008408157870016b080080809a1b000280809008005812f7fe080040535c8000c080006b107ac0800284665c000607241000240800be1003a788036080229f0cb54c809c0bf2309000004833a0803b9b00087080260800b6500affc800c01e8fc01ba2c8b1801dc0809283000f40800603432400060803cbf0285288022991a1c002c080091d11e6848004118464006c08053e9012ad4808a08008270032b8805a10338c002408014991faea4800808b784001e080017b05b99080060945841000034802e0809037002628801a10642c00b201ff50005408003cb05d1f88014081a6e7000580800a12ceac0038080254f024bfc80de08003550413c08336080013d080024b00d4d504423746d000263eec34000422775400088fb2bc001608013f90057c0801a080107301da4c800c20258c002a0f22a0000a,
  0x8055070082bc803248fbf8030c087e50031008070ab000d50800c0800b6500484880180829813000498803801f52800a6070c740014c14fe400480474ec001c2120dc00360802aeb00d95080320801bd1036ea48028080402101b87c80500800b570d2f4480300b8dc53000004802a0d1f080010080048b2ed268806c08004810073b0801e08002419ac86c809c080b07d00381c802608001010407f080709fc0f0011494996800263bf8f40010080618b01740c803019022400080800ef93085f4800a08001f7384e8880800e29d800602f65d800ea080386501f11480640a6a10900000c80241857b40026080f68900113883b2602f0400200800d013e72cc800c2c7b9c0024080046301045c802801ba74005a02016000200803d9d001ea0806caf9f280088080122302725881646913100016031af4007e252dc800380803cd10026a88028,
  0x2ccb800080800565003218800602e91c0102080bbed000158800608093f700022c800a080030501a20880480800871293e9880f807bcf800ba0801e9500092c80580f1c1400b639d478020e081023b0004ec8044080b0050001ac802a08000c70f7850800c60fde8021008011c31cbad8801230db64015a080800f000cc0804e04314c001208006c5007800806c019cc8006e1d650c004808d78400220620280042a044fc001208009ad00e37080d8080346d000ae0802c241e5800601dcc68002809c70800800813d1d001d7880a00d48f80006080006b0778d4801e08016b5029a30805a08004eb011ab480240800191080028d07802500060800059042108800e7b0af40006080008309a600c0400ad280008a0803a2b00447c80020cb00800100e2ab8002a0494dc00301a9dfc0062081f909000350804003b190003c070c680006,
  0x51c38018c080017508002a103ac710226080218500a64480b6435d7800ea080413f00bdf4807847e70c001208049550012508070080085d3415508032241b04001c0800773010c44801406bb240034080e18900039c80060dc578003c08000e369c8a0801e06c69c001e0800047080017508860900840802309133320802a082d96d0007ec801809480c003c08003ad1a72f4802a080036d29f310802a0822dc50000e4809208ec48009a0810e17000a5c815608f418001ec22e84002408001af4300bc8014041adc002a438a580066080013990688c82b0262f74010e05973000d40847c8700006880240800b3f0caa8080780aef10000c0bd488001e3aa02400a20800bdd012da8801e08001af043c7c801e0800971002480801008017bf00d3e0808a0869edb000024805002792c001e03dbb0002408007793093388040080013320b4e880320801511008b64801003060c0006,
  0x8008830411008050a974e000100802e8507efc080f8019fd0005ac4ca5400661a0c30005e080cf3700036c800c1ca73c002c678b74002808006d3006b4c80146391e4004c080040f45789c802c0a529c011e01fe00001808001b1a01850801a08002a1006bbc809608031190113f0803c080774b0014c8805a2b3a2c0084481d9c00fc3b6f9c03b2080009d110760804a053c5c00060802a8300424080b2815094000602e0b00032080064155502c8082080055d003438804e6d076400120801e2b006c48800e0918ba100001c8030080ca3700034c800a2927e80020b1af78001c081f7d5000420800815635000640801ee30ac4b880800800fad003e18804c08008cb002070805408000bf080015104528900f20800469021764804808005d10067e4800a0801fa5132600806e302aa4001e0800c6d02a898800c08023dd033490804624a7940032d0b220015c,
  0x28d9e80086080d6e1001214802e0800137034e6080060803bc3017cdc804a0808f1d0028c08006080198100e36c800403feac00860800305887aa0805a0803e1100814481da0317a8004627b5a4008a0802923000ac8803e423fa4004c0800a75002e5c805a08c970d00003082a8080298f00068081aa08028070031f480100804a41018f248014602584005a08229c1000190807c90ff78002601ad94004c0800f0b0710dc801a055420002ebf62740098c17624000a49fc8000240802e330426d880b408019ab021db08006359f3400260802be7016f88801c0486c0001419d7280064080005908caf080625516cc000c08005bf54833c80e80800df3001e9c80120800581084a808018080008b08000c10c10b10024080001d6e8cc880840806e2900030080de11f8ec047a0802c1700177080080800167057740804c241d880036080011b08db04800240f538000a0813d0500012c8012,
  0x80154900a3c880080801de1002ff8801e080010d02b3cc80042be6e400300e21340062080006108002331c00c1007608001d3007af4801a0800d2b00a8e0807c0801433127428801a0817e570000a480220526b000180800e2f051300800cbb4da80006a956b4002c0807859000bbc801c080307d010cec80325d20d8001c080260b002fd0800c086d30f000108804809b26f3000018801e0800281148ecc80382687fc0028084afb100029480320800503c733788028080035b1ec378803008000a731cdb8800e08bfc7700007480100947e0b000024800608045d9002cd08150080015b0105908030080b91b00057080240806d93019968803608035e70104ac806e0fffe0014e0db7bc002468f2ec00ec112c6400280813e8b00048c804a08021950029808042078ac4004e583c600058080177b011a3080aa0dae1c00ea0800ae70017a883b208072fd000fb4800e0800a1f006848800632693c0052080060d0024788048,
  0x1c1ea00064c6dff800082afb3800060800df300523c813c08025e10065c4804e080010d3ff108820008008c30093b880724ea0640028080060d06a56c8024082a8450001d4803608001f30450c0800e080587b025f3c80463039a8006202e70c009402bd1c000e08484250000b080ba19d50400160815b0b0000f0802c080446f01ea58831c2648a00110080b4b5001e40806008007790081808082399a1400020804d8d01f92880340801a0500213080201755d000eaa181cc000adc0cc8007e08004b10ea834803002acb4007e080a1ab005f10800269006400160814e43001ce0801e0800ae70062dc806208002a508002b3007c61002a08e3971000074804e027470003c080833f000c08800a08010790050dc809e09250e900003880540811507000700800a01b2640014ca8784000a0800751002e5080da3bb8ac02820806079009d888438081002d000908801c0825b85000e10800c,
  0x6b9d00108b2b96000503c8f80002246ee7c0012080067f051798800c0805aa3001500800c039bb80056381ddc00121f65c8000a2e0944000c0cab0c009e109030002e72dc2c003001d3340038086a159000034803650e868000a08008e100234c802608010af027f388048081856900021880d8d360e800d6024da400140803c65000ac482280800db747928482524ffeb000100800b5d03c1b0800808000493c9b80802e080610900395480560801ba70158c8800408072b30008d0802a080326f001fa48008080ecd70009348016050be0003c08000f10225d8804e2a996c001808125cb0000cc80e4b9ae4c001811739c000e08046a903552880fa09629ad00000c801402d97c002a03eeb800f4099810017c0616a8007608001cd009f0c803203ab6800be080110b004c44817c07406c001c1000017cdda84800e,
  0x1dcd9400065d1100002a08010a3045dac80060800dff0d5b2080280800d550057f0812814020002760806e9f002e24833a08008230b23e08018081827b000390803c080da090003d880363847a4004208176d70002e8800e0c0f945000004804016473c000208009eb46f5e8805a1249dc00220800f290044d08002080170f07d83480120aab78000a10be3400241bbeec00380800833024acc8096045f10001e1a20ac003c08b857f00001480126f40a80052881ae4003221f070007c0806b5700e0288012080092f1b90fc803c0800e9505ce5c80020801a4d1102b880040c2c1000480800443003fc080080800d7902c7b080a036d77000480802b310aeba08002080cb9900542c803c2de1f4002a0801421000d108012080019103e48c804cd64fdc00d408041350015a4805a08005d168b078853202664c002c085a4bb000074801008001250800409028e9d001208000df01b4388024,
  0x2e6e400280802197000ce480120800397314d3080060801a87065fac805651420800120800f4d00155c8048080083f00e09c802a588b90008a080ac57004d6c804e0ec6e00022081049900153c801e08042850008a0800c0aa148002408440d50003c08032101abc000a080387106f978801e08000b303f00c805c0800517548c1481b0080137b000bd4806c0803b9f00a02480660d565000060a936c000a1fd970002c13ba48004609b43c0060033c0c00680eccec001008560ff00003c805408012710013d482302e34b40114766894002808003350d9e54802a08004e1278568800608001cd041fc4812e234a60003a0718140060a0fa34001e0800161171930803c080743f001038805a080581500240c80ae080010100f3a8814a08065ff0039fc800e0805093007d38803a0800065080008302e3ed0014d46804002227de78002c08ed80007c901008003e,
  0x83d05c001008022ed000654801e083fdb5000348808c08006a3238c0080b20800175455e2c801803b96400de0949b00032ce15140006082b2a9000140804608010bb0057e4804e2b10e8003608000fb02946c801202a0a800500815967000208805a08001c102b8a4807c05c43c001444756c005a080088377b760809a13ac1c0006080e9950016e080080841f3500017080ca022c44018001a28c02ca23c8f800421d0c64000e6e8e380124080146f01a70080c6025e84003801f51c002409a90ab00001c805e72de00001468411800ac3b268000141b5ff8003603c2ec001022d88c005c080202d050cd4807e047d58000c0f3200002a08004ff0de6dc800a080064102ecc8802a080048b00d1ac8038881f6c00661a1e38002a0800cf70024c4805a0815065000100818a0801ef70036b48284081849f0002ec8030,
  0x80320900c3548042080001d129d50804e6d1f94001e08078e500358880d2076a64000c17172c0012302418007e08a7bfd00006c802c08ee8c00066cb1f8002e081dd2300012c80320465c800160865a400960800bc3004980801a0327a400480800161080018d0182a5003408029a10083c4803802d0bc001621766800cc08004c7007920808a080143315fffc867e26739000180800905046ce0802009fa600034373158006e08055c9023d74800c0c965c0010080789700290480200849c570002a4801e08483a3000088802a0800abd03260c80280e2c740024272ff400200b0b9c001e08b514d00004080240535780004083de290001b080380802d4301c7808034062598005411127000ba0420cc004e0334e00020081340900046080720805d7900169c81bc08011ab04b2ec815651461801da1bc61c001232f7400066,
  0x840361000098801e08014b1003934805e05f7f000420800841098214800e83e1f0010216f8dc0016085f36500006080bc080c997003688804802df38005a02ca7c0174082f53700047c80460800ed54bd290804208000c7069c6c801808184fd001cec804e0800f0714d8a0800c080214f01522880123e20a4000c080ba610006e4801208001d31babd8801e080754d00ba6c802008010af00133482708132d40354124a4400180804327009fdc806a063f600036765c840014200f24001c081d7bf00009c800608256ab0009188018278f88005a152c1c00060801e4901f99880960801ee3184d3480360804603005700800601be340002080f8ab00145080520800ef90028bc8020d527f4001c069a2c00e634ce08025874fbe801f60800125080068501152d006008002ef1e9d44805a69ee9800300803413000558801a15457c003c02c2ac008a0251180052,
  0xad80f4005a4027e80210080325d015008806a02baf400060800edb0db1c880447e7df000a00808aa3001fb080ce215734016c279054013808001df00a71c80080800e75101eac805e0800a97005ac08044080230b0074688016b315ac003c0800af3008514808a151f8000b60325c4008a0816bcb00140080cc022048007808000f10310a8c03a08024a108e16480123e59e0003e0865cbd00003480c60801433072808803a080031317d3e480d4081ec3d000104800a08008dd005f2880021a44cc014a1ada300010614250005608004810507ac80580852b9700015c809c080f529000894809008405a70001d4803c4487dc007a0d3b50012008006110934f0822c0807a11000dc880180ea3480008519a28002206f8dc002c0801e71033ddc804c03fd44024808144350029e48066322fa800340801faf0111008044096c08008e0800f293f12b4801a,
  0x15228c000208065ad021080800c08011f5000fb881082c5988004816bd1800900374180114081190b00028080128e0c1c0016127d70006c080157d22ba98806e6add6400100807fc9012d148086080013301fb1081601b90900018c1482000600801ddb0d00208012bf73b400c0080031d074e148014092aa0b000014801e8e1cc8001c0f80a00036080445100942c8002080071fa51af0803007795000be08140110001d480fc021abc045e080177b1ddf20800a0801fbb0059ac803e030d3000100d5ed000680a1de000300801693028180801602228400060800029080016f0fc829000c080c81d000450802008095b9005dd080220d0d3400b60440c0000c0805903000a18803c45feb0000a0803f410205a480b0080025f0e872c8022171a0800b608014bd10d2848004080130d112f2c802c09021d5000044806a1952e8001e0800b518f8a4c8098,
  0x36cf000500800bc356123080a6070224044c02434c001e0815aa5000230801c0534d800420804e910003b48012080ec7b000150803808169490001c0804c0800f43000ee881040800a75005a2080181279f0002215b58c001204e318006e0800af302d8d4809abdc288009c1485c0003c080055d0227b880080805e450019b880240819d2100079080a823eb2000640801393004a2881e80889bdf000028804825f04800ac13bae000260801349007ad48048080d405001c3c801c7280040032080bb4b000478802a43df2c001e0800f0701fc78804c0800f6b025f808300080005306498080660eee6c00e60c83480036080021d01708c804608008290054f080181a0940003c0800d03098448802408059b3004500801a08000e906386c8018081b00b00063480a60f1ef000e4080011b0498a880ba081972f0000e480fe080570b00333880420863b290001e4806c6c4edc001c,
  0x45ab80001608011830218dc8062080142f002390813605543400120800049080008305cd0101d0da3aa0005a1e11740004080019908002bd011c7d000e2000007b8b2788042080048b00325c8004080029300b8bc8030c40a04000c0801387022b9c803205026000a80502d000b4084e1800c67f5eec019e080004f18bba080fc0800c7305ab0880b4050ec0006c1134f8002e6a4fc400ea08005650069a8800c1150e0002404846800120a84a40018053844004e08001a501f608806e09d22e500001481ba2301d800440ec9f0002897464000440901efd000038802809e378d00001880020800dd56e9a7480641ac8a4000c213804003008064db002184806811ee04010c080159b01317c803014472c001208e38f1000048802a08008ad59ffc480a4081205b0049e4807e08001af0505a0809608f0c4d000014805808909af0000cc804a2222500070,
  0x110d50002aa0c5ac0016080154902ba108030080019102f3d080c02b9c5001260811abb00150c802008044bf00175c808208157c700186080620800ef900c694803658dc3000485d1ea0000a0687840038086bbaf00015480361926b00012ab6e6c00c0b06fd40018083ecc00ae17ccc0001c0800529055b18807a033484003c08171610003dc801e087e1f7000020805a082c84300007c800608e16430000208028080010105b230801ac2e07c00100800c910894cc80727a08f800c8100cb8003c0348b0001008008a517f2508108027960001808001370154b0801422c4a8000c0800727022790802a0ceac4006408212290003cc8008a8c5140246080015d08001eb0c0ec902f801ebe801d408003f50853e0804e08004630032ac800c0815079000384801275d8d800146e18e00054080181d036fe8800c1818e0001e0800be15c6d948012,
  0x843e67000094803007f59401d40207d400161b3870002608030a3003ba4806a080018d0d9a10828408551e3000038800c080229d01d290803a080079f03acbc8018096066300000c803e31fe5000280801b9d001ce0801205aa5c001a0800335006ae880721891b4004c0a3caf100000c8006080217d002dc0801a02164c00460ceb80003c07267800080800dcd00e8e88048080002508002574e02c900580800cf7004bd880360803d1900233480120801241000d98803c1bbd9000121d7f24000c080011b5c709c80620800ec3001250800c08062dd002788804007b28800f017d16801ac0801d21047260803a15b45402c6080018d00fbe0808e0812b6b0000fc81d4080005308001196710c5005a01a1a8003e2e4174000c046f9c001cc7065c000c08016090395c480a40824e3300059c8042082748001c087e313000180800c080591b00d6c880a41bf2e0001e12cacc002a,
  0x484fe0000208003f1018014800c08077ad0029ec8010204a2c005a080a5850098d0803e08000e50373f4805208000f10188708050085a6fb000110801e1078e4001e0830480018019f88002a0631dc0018022354005e09150c3000018800e030d6c001e08006c5a931508048028ae000c40d3e7804b0080093502299880440802fc30463f08018080021d01e200803c1e8cf8009c8133d000526171b4001208005150b9b3881446c0f0000c070cc80001a080206911bffc803c7d80340016080402103fa688080081dcf30001188018c55cb8000653f3cc003a080161509d188801a1d1a24006076415c002a783470001e0800a85002cd4801e0808ecf0055a880485c5678004096571800380800e5900b7f8808209f3e9500000c800808009770041fc80300826cef0003ac80780fc56c0160080319f00cc6c80aa08021490010c0801e,
  0x2aaf200018081067300015080125f76fc0030080f941004c14801821f8dc00380800bb92ea4f48006bfeb80003613df1400460ea6480050080ac61000548803608005db106e34806c23f014056e08aa98002c08f57b500001080300a9db0002806a8c000ba0800eb712ec1c8002a330b800180819f510000e8802405e3d000040af5180008081d3cf000128803408005d1002b5080060801fd30033cc806c238a7c003801fd54002e0804f63006ae0800e0800acf0053cc802208020510249c0806e080150b035be4804608011d10021d880540391b00002415094001e0801b83008ff080600801e8f03205080cc23b4980018294038006a0807e550004a480180800a7f1af73c80d808000d31a9c7c819e080a309006c78847a080063d003c9c8036222588007a02c164000c08032e9001744801c6690cc000808000b344068c804008128cf0034748012,
  0x80055708bdd480820803be30046b08056086c87b0000ec809a08005e70076b081b03d09b001d42a2a18004204f0d4007e08008f50077b880380800b510ba33880120806155006df480b80805ced0002ac81c21261e0002608006490049ac801209d9d0000aa29624001e0c822000140499e8003c10aa80000a095961900000c8014080017f26d9c4803601ce38000c1681c0001eb54c840030752d7c00460804229001ff88074080db3b000c70808202c1cc00420800d1f0013c880688421e8005408000fb08003b3022b11000cc5b628001208001e72e8914800c176aa4004e0807b010007c0808ed246ec004a0802b27018cb080660815d6300088484aa08add000b80800f5901cf80800c0800e4b053b38802004983800280807e2f00a30880485c30b80074080004f080014b6677e10016080157d005acc801e3f5c8800aa0c1d8d500000480d0950f4c0012,
  0xe1f5c004215aad8005810afe80104576f80054c7fdc480006bc5a6c00120804e2b004ca88070080010d0e0c888060d2df98001ea71624002a08017a5002118804e08006410eb53c80203d78340006357da000162be0e4006e080085f3fcd4880c612fc74000608013af022000801008029e9091aa08048024d50001438bf1800240800355021da08088080dbad004c50802451b7d80030132948005a0800047082164c002039cb0001608d7d3d000084807e037728004808000d31036c8804a0bbb72900000483a808006834c00cc808a080146b0a0ac0805208005d119dc6480b4a8d8240072080198101ef908008019e400078100004f0ca97080100802395000750801a0802e25000fa4800a7c381800d21f3ddc001e0800199080026b03d579002c0648b000360800b8901858c80160803cdd0099d8800608028c1011db4801e08000490d7550803e,
  0x64398006208074a70003dc809670328800b80800f3100d038812802f0180042103ad4002817f274001e08000970e527880a802a9d8003808006f125bed8813802807800c008000b54cde1880a60de63c000c0800097076494800e02a9380082081520300039c802608091d9000d28811408084f70017b080340801bbf0047b880020802ecd000ed480240801c2d042fec8016160e90001851fa200090553500003c0800065080008997b109007e03fa8c018c08000ad01539c816a080b08700a760810c08048a1003138801208002cf04227c806e3ab9b8002808012af1226e8800625fe3c0062027e68004c053e50003e02fc2400460809d2d002508800c080a31f0019b0801e0f7f74002408003fb1a95448032042868001808003800280805071000c78804808eb517000018801a16d7bc000c0803ffd0005ec804c098db3d00000c802a5bd8800062,
  0x3a3e40024026cfc001208000f1135110806413f488006c080715f002670801e080006508001bb0614f501105d941c0246029af8010e7afa740036080164f05f0e0801008578ad0000c080060801633078b7c80aab94920002204742400300801aff18b13c80a208005a7005fe880600800abd016008801208057a902019c80185342dc00c80800e2100227c80060815835000178803614a5bc001608005ad003e1080600800623011df0803c1bab480012093d2c015018afa400e601c168025e08135c500051480b410d2cc000a042090005a0800029080006d413fad008a0801c81028ff88018080095522399880140968bb7000010808203dac4000647250000361898640030080007f01da9c818808054e9000784803408007e180ddbc805410cfa4001a56ea60000a081e17b0001ec8014080359907797481a2080abb9004c2080960801241002784802408073bd003fb4802a,
  0x6720e40048087a7850000e480240814f8f002f9480f222e26002a00800c9d019160801814d910000a082088d0008f4804a77ef18003a0852dbd00003c8062aa6a700034080097101966880360232a4009e0572c00028039b100008086b58d0000a0800c070978001609c0e4000608178f10000f0801e08000b501a70c803c08001671eed6c802a07bcd80038081c34300015880b80bd97800302bedc8028e0800f59249b94803008007ed04c08c808c0a9874007e0805aa10007e8803c0809af3003a40805a080856f00159480640b820c00d8080050327aa04830201dd100006080357d0008fc801e085b535000208802ad80ddc003003eb34003408498bf00017480141526bc0058085dee100003c802a080064db81700804e08032ad000a8c800e080092f003ff88010ae0b28005a0801c99040ca480aa080090503502082bc59a76800121766c40014,
  0x458780102087f63d000064800c035bdc0046080035b06a4d080660899c6500002480060800cfb0043088084080024b50d510806e07bacc002a0803d750006a0800a08178cd0003e4808a048858002416455000a4107be8019808001b708004450094490072087800b00004480a808019cf1060f480b2080067f22b5a080904b31800006080022d080023b052a950018080241900c174800e2bd54800a00801ec5002208803631b54c027e8da180001e080033d02056c8022024000000608058df0005dc80540801da70179dc806008025cd0262148002080023b0d84a8802869dc080056030dfc00429aaa6800120bfa5530000048016086c0d3000198804a08018fd0061dc806a080041b00ac50808c9142880054bc9c3001600800053080038f031471013a0809feb00463480604a6a8c005e080224b003ae0801e080105101b9fc8018035c4c002a08000efbecda080140802a890137188004080040f02c9d0808a,
  0x44cbd00012034e2c00be0802077000e1080a8080366d0016e0812c0806ebf000948804a080036d00dcc48246300e480234080016f01dd40803408001eb641dd8804849b468003c08020a100747080080800059224840808a08052ff0259b4804c12de840032adf810002246893c007a43c858001e0800923038e64805e024a800080080485500038080d008012df207060808625040c002408000a308000c704f665001c080d159003f54804208000df2a1590805a020244004a0809095005c98804c0e71b0001a0800e17006eb480c6770390004601b98401ec080036db1bebc831e080022d0131d0803c0807bfd00022880060a80e400080889ab900004c801c080006b0c7bb4800e08003290e8a48802421f8e00030080080f07a00080060801a2f2142948022080b327000210800226fb2400160904800038080060d72e1508024061ce8003006c5c8001e02f294032a,
  0x80251300153c801a11093002a60800fef0de584800a24ee50000c7aaf48003c0812599001260804aafbf64000c080012503113c800402013c007e08008ad0914108012080178d088ddc801e086c943000030800e4e79f400160800bb9042318803001a2380092075e24002a0699b0004608005db34146c800c08000c7080017b20ddbd0062080058f023ed8800a08510830000b4800c080250101470c811ab3dfd800360819afb000f2480060806e7b00027080a808007c30058e080384a46d0001e08044a5019fc482c89d6c14011a0800e6b008af0818603a89c000cb4dd640026291680006c080045500c1e8801816c6e8005808004eb002ce880240800115014580805008011a11f50a08088080c3a7006750800e2844dc0142080009d08000ada5b8b100320800e7104eb748058c5ec7400380c524c700000480060800b9b021f20800a0800b1b005c1c800808005777769fc800a039258002c,
  0x806a930056b88030050688007a1e9f4c00fc0bdf133000004833a0803c85001008809c08004cf2cfe808012080062301323c8008082d4d5000bcc803c0800b7b67c99c800a080011b08001fd03bc4100300800209080079f00846100320813405000704802e0890487000120805608016b52afbfc801e0813099000938800c0808ba3001760803a0800dd508a71480180881e3b00015c801808000c108004eb02e26d00021e05c80012081a69f00041c8016084115b00007880a212efdc007a105940005401e0f8033408009eb02f430802013a0b001fe08000a31a4884803c131b7c005e08964000420818721000474801e73b900000266f19c000a08bec61000048801e08010b131638c8006080124702046080060795b4004e0800a8bc114a8804e08002dd102444800cbf90f4004e0d6038000e03eb9400400801297008b44803605fe2000740801613000a588042080025f01457c804e0819f3f0023088408080009d040f788022,
  0x80475102cbe8800c08024d70b7f7080163eba4c010a03299003240a4af8003008006fd0098f880465943cc00261668700028030b400018080b5000420382ec000e08260b9000130803c72740800300926a19000028802215c1a40036aaf92800420801f0f01e66c806208017230752e080342c2c0801ac0877d1100002080ba0bcb84001006801c008a08002cf1fe85880660a5a74002408000f12231ac80c6076d280002080087113108c800a29b80000440a3b0800e2080ad3f00afbc8044527354008e300c900054029028000c36c270005002bf70001c080332f0024a8800c084392b0001e0808c1f74580048307688003408062ff012990801e0935f400060802441006f18802608011a504f23481500801c7301e46480ae5f864000a6080085900345c80561893b8001640f41c0012,
  0x80ff5b00026880289dfba8001e080184d01b414800c664c5c00149ef0fc005e08021490042f0804a0800c0b0bb6c48078047b34011208061b5006bb880440f6d60001808052c30376d080121f0bc4006a0818ce300031880140801d1b0183b081f62e2ad400b4080014b080030100c9cd00620923cef0000388006526f7c00041208dc00027455e0003c0a17e8003a0a0c30500000c8114080025f00aa4c8018080025102a45c800208009c718567880780801093065f68800a0804b6d00111c808c080434f008674800c0805b2b0008a4808216842000320800f590012bc803012904400ae0803bd7014a8081aa02c3e400be0806b0501c6b080020846a1d000314800c0815be1000c7c8018907a0c004608008710030788020af7878025c080236300c72080aa2221dc00d04a1eac005c08003b300b83c805808096fd00096c80300800a6301d13c807282aac0000608007cf06a5cc8026,
  0x810dff001794804209526800180822e13000468809c08002832473e08026a1a59c000404c83c0030080016f09467480ea2174e800080800c070340e880480805cc9002408807205bf34002208033c10016b0802610bd3c003a08161b3001cb080ce0801fd3000914807208032f900899080ba038e2400180800e2110ada4803c080144d2f688481320800f47056350811e15e67c006c080d235001f74805408001b184ba6c801408018a70587848160080042700d59c806802621c003c080022d008f6c80645257a4005a08073e50003d8801808001a308001f7074c59000c2615a000b4080c4bb002538802c03206000d8080026945d810802809c120003c08004a3129b5880141000053058900802e081e8d5000294803c022fec009e08021b5000df0802a08050930049ac8072080045d04c4a8809c08000b5c186808126528a0c017208001150888f082a8080ff8b000e008004080263b007638803685e81c001a,
  0xcaab040010080003b0995ac8012201d2000060800925002e8c80360801c330270a8800208003c742881c80127bbc80007c08390770001f88038a2dbc800a636024c02de08260f5000f70836608a734002406493c00300344bc002404d1a40034080157d01944c80300806db1007e3c802406512400120803661002220803008000e3032640801808003ad029a30802491c9680012080556f003abc803e438a78007808018770021e8806601f6ac000a08061910005e8806e97be14000c0807e7d00524c809008016eb00812c802a08001d3d9d5f08022060ef400183d038c001e70f2c000060800335b6c4b48030084bc590002ac802a734d0000b425f518003c7322a0003279dd7c00a808297670003f4801c01f20c000c11154c009e080016703322080580800119011eb0805a08091610001ec82220800071037098805a0ededc003c,
  0x85a78b00008c802808004c103a674806e6e1a18000ab13b040032080097100181080460800cb50691a48116087a5cd0000b8808208000a708001b7017b45000e0803f8b000838805807d7a8004a1a3cfc00f40801e17026b14821608032ed000ea080bc087d6f50000c88046279b4c00f0080071f13d01c802c080089f013304806c08013ff1517448012aba108002208005810155dc806c2c10cc001a0909b800341c7910004808087c5000ae0803c0200e8006208003710274ac80120904000036080340f002614804e1e705800360331b4001c01c6a402780804a6b0004e482a6080b4f7004eb8810c2fee000020115840000a0981e170000248014034a5c005209a020004244d324016a0800a7500d528801008efc80014080230b008bc0801e088ccb100001c80060fce780082796c5c0014c82d8400360601600034080108504bf78804a,
  0x800377027e58803c023a6000060fe1b4001e156af80048080094309a90880500801ecb00e068829e0809509003ec4829a08000c723a798802a187f2c01764632f800a008fb78f000018801a08033cb0516bc805a0a0910001c02b758004a01d74c00300800d79305354805208002931875c0808a20d3fc0008034e94000608008ad080090500215100181d8be00004453d38002402d1b000384778600064b3b788003c08010731cede0808008002ab4a3f2080e207230c01a055fdb40054081c8c10003ec80160287580366080095f5b647c80de40cc800048034e3000740800fb300ba6880484b285800480ae165300000880180f66e8004008016e5001a58803c0801fff000fc0801a026a0400161973a00026a4e184000408002235bf8fc80e60dfdc00006aa365400780248540004080b3e300a3448044,
  0x211b84001e1e92e800980817233000de8800a089a06d0000b4801208000ad0cf000807a080346d006f2c804e08a8fb30000b0805e27690c00427de1100014080014b1054b880060801cb505c11c803aa4329800246689400014527db8002408dbb00022084ad9d0002dc801e081a9f900015080c208766ed00002c807601f860000c0800bcf032238806c0814ca70000f08048047b2000d44edaf803fc08043eb001dc082e8080e6f30001308052690ec4001e080011b02607080180800d0f19c560808608007f70907ac8004026d9c0002b692d8000603b86c001c080da7d0008c4803e0807f61003458802a7ccc240016080024b031d88801a083b1ad0001cc8036081411f002258802e38906400320805c0f00048880220804111003d74802408018e5001e3c80720809373002028801e027ffc00420803923019cf88014033950000a080004f0c876c802a0c49680048,
  0x800d033310e0801a0800be100b56c800c08026ef049ffc800a01dc4000260802a5f00310480181f5dcc001e431dc8000c08edce50000108054048c580016101d3c002a421ae800021401ac007caaaef400540800955020fc4805c05331404ce08483c1000130809408001cf01234880080802c69003778800a0801cb7001be4801808000ad08003f102190d003c03894c00540801db3002e44801808003594a394c8002080015b054d0080401a7d8000140e5318002208010910377c480621116b0004007c35000da0561040030894f2c004e0d98e000220814d8500018c801208005db01d178803208064f90003ac801c0806cfd001704802ca78c4c003c0800305080038b00a1ed001e081cc330009d08046080052900363c800608165130000d8807e097864b00002480500807fcd00aaa4806a02dbb80144940380043407a288001c08004eb26b0208002080032b006af4801c,
  0x8000df42ef04802c080102b036194800c0800b1b007f6c8022080006d3d3980800808002e70a949080705bc470008a0811eed0022448006c33db000380802f57024700802808037f101c1708036080006b08002c510c4dd00501b5ad400486faff401c608000a30800493038089020c080040f1a837082dc0803dab050de8801208010c101a864801008012d100c714801a080187f134d40801651f63c00480802089001a94802c081f5cd00031480165ad200007808000a712c2d08014087c873000028801e08048e5002bac8052261528003c080007f2e47f0803008018670323708018080125f09bd00802c429ad8003410b6c0000208056ad006424802467efac00ae3f42f8001c08001b702dd20806603372c014a080055129eb0084b60deffc016e080285d001908800e08009fd00185c8034080003b08001670491c5008c080305b00094c800c4d24b4001e080038f37ef98805227d4c40008081eff70003a480660807ead0009288094,
  0x8016132567ac81380801a03010a048156262f08004e08052c301aacc817a0847fcb00004880f0080134304ad1881680803c97010128802c01b980001e08021a106f074800c01a8ac00183e412400342edfc400540800305010524802c080194512d71480282777640048080002b08000614c6315000e082835d000068803c080055d014860801e03a9dc001e0800fad002b28802408006ad0038e080b4080039700ee48800408012530f5970801a0800a390cfb5c800a08002e70059888014080891b0066808078040e700030080d2c700049080ac1b3348000c063fc0003008003a128c620800e080246b002f8c80100801f1b005dfc804401b9ec003408000a702d92480a472b314013c0800f0b00263480aa24fd6002d00800049080021d0561810028080147507bcf0801e08465170003848030ad9f04002a08008dd023dc080c851c43000361514d400e202418000c208054eb000b3c8012080817f0031b88052,
  0x802b13009e7c80440a3b64002e08e4ea5000030800c080015b05e218802c08054610345a08058023610004e08169df0001a4802a080002f08001671236010050498be000241a67f800d80800e950d1098803c0801dd70140b08012080092b009034800a388d880020139aa8001008009ad00dcc8805a3104ac000c27bd54007a11e6b8002e0800049432aec8090080b0cb0008dc8054082f1d1000444805a01c2c000200806f2f000c8080660800c8903cd1c85580820c4b000794805e08b1e8003c08004e1006210801e2a6eac0068389b3c002282698000a8895530002c083438d00027880120834b6500019c8064087ef890001148038080125f000ee4804208002ab04ebc88018081551100086880044035c0008a084949b00003c8014095ed05000014803a0800f5b01f2908018080008b277e6080967ed73400120762f0000e080058f05e1a4813208043bd02dcd0809608219eb00044c8058,
  0x80069d0564ac80e2be6f68005402bfb0002c08008bd4dc57880046e6cd001b6080002f0821f480de080052f0f00a880d208034d30069e4802a1f2b7000140810a2d0019b8803008041150090e8804e0801f9900b8248022080045501e6a8801403b500021008001850592a0808a03d9dc009403bd0c000c080571f0010a480260800b8d0020c08016080e63900012c805c0806be101ff1c80d238d008027408aed0004e396834007408199cf001294800a08047050007688074081122700019080180803d850329e0800602d9c4003608005e7064fb8808227abcc003008002d7007af4801a080432500a03080a00801499035550803c28ea68003608002a10e6a84808a0800dc900151880207f1288002808000df0800269024ee900060802e3f02bb6c8042080a1c500742880140f9c50001208d71fb00002c809c4d69a4002ea4e7b8025414a19003ba1acf4400549cb50c0010,
  0x801ca516f4ac80502edaf4001c04365c000c100b84003004167c0044234c74009a080029501294880060801237020c948038557cfc003031076c0006080c8a1000b50801084e190004a1f31fc00d801f30402a40800fb31c12a480660806a7b0002b880260e04d400ac02ea1c010a080b3c500308080420807973005c84802208001910b1408800c1ab9e00020080134505072080580800905008f70805c0aafd800300810ed90001b8821608040b703b2c48024af4e3400224708200054078c7800420801c8b005f94800e01c5c8000a7dfbec00ae0802ba50005b8802a28c8fc00bc06334c00a008000e90ee0ec801a080049307f928805202702400e40a67940104748994005408b294001c080008b08000b501bb350002084074d0001d08012084d9e100015480280805117008ebc803e080004708000530695210124a11078006e,
  0x23c800002267bce4001e080020901938080300801871001020800c08001f31b79c880240800de5017340804808013d501f650807808012d10078c0809e42becc000a0d4df0005a080082336bf64800808016bd001b74800a0803f6501162880ba080030108005fb004c7500e00809a8b00032c809a080005907ee70806003ea90003e08029a1004bdc82ac05e8d4002e0800139010a40806c08002f9024468803c24ea90012e05512c016203ce90002408005ab01b9688016083d97500050480600804bdd01d03480322f6a28003c0800287080029503f2c100160becbc00080801855008fb48028080099b003aa4801a08007570d078080aec41e3c017e35db5800141fd6000078157b100016085dc59000204801e55f308002408078790191a08006080006d83d534805408004c10075fc8024080020b01c7c4809208000890367408030080010d0137608028080055700c330805a0800469a6ed44827808cb9690000148124,
  0x9ae4800200bc558005a879044004e04814801120805fb30011648060080007109f63c801e4c60f800360814b7b00036c81d608093f700058080600800f5900104082d0080085d002c60805e577c44004408009d908f324808e0de540000601c05c005a081ab79000f00803024f8a0001e0800db70358ec808608001c100dd48804e080619d0002bc800a080032b0055c8800208037ab000764801e087878004c08033d303ba9080a208006b901bfe480a408024f507e0ac8018081ef7700007480361e78f8004208001d3ace04c80a0080009d0f0f84802401ef2400c608069df000750807e1ceaec001801a0dc005a0808c3b003bd080fc080006108000971dc7190024081047b003750801e08018b90570e480800800d8d036a84833608141370002088004080d06f0002408008a6c0d0006408023c5013a2880020c3f74000a58eed00056080160f01cd54808202a120004a08002ab0074748006,
  0x802849094548802c0801741001880800a0629c400121f054800140230600016304824000e080006b09a738803408052930161708032100004784f04480b40800dd302ec0c805e08001cf062a78800e08037450008548022080111524982880380d49f8005e08000a7217d94803001dc04008602c45000180b0ec000640849480006087114019482cc0c0024080e35f00308c809c465c1c005230ee2001b608000130f945c80b42baa8404aa0800eef007b78809602945400081219f4005a118e28000c0801ab10206f080040800e17003bb88020080bb43007af88018a40c480042080259302c86c800a2f652000082fb3f0005e07988400509376f4002e080010704ddd8804208364ab000504800e08008f90251388024085d2e900007080a8080015d1701a0801c03ce880044080ca09004be0805a20765c001808004c112b294803a,
  0x5b1bbc003208077050001e88016080020900fa5c80260804087024550801e080147108e2bc801ea570d8009c065960000408b6dbb00001880300800cf109d2d880120800b51168b34805c0800907a7bbec803a1de4b8000239eeb4009a08004a90235b080c2080043f3038b48598159564009008116f3000aec8008080118d014a34801e7b163000ba42bc540040080246b00063c803c08000b3542a2480560803ebf0025788018049cd80016080440902b434800ebcb90000660802aeb00fc1c8022081230b002e50801a0802773005654800c8ca25400105dbdfc001401eefc000ad30ff8001808016131c9848801e080018d06933c806208002ab0230c8805e08003c70043ec802c331f54001808073bd000a24804c080686300077480b0087da6d000034803008005950897048076080031d080091d005cd100cc080099b0467b884700355480012080a1530002d4803453e29c00140cea040046,
  0x83c80500024480dc08001a3aef89480de08018b31e912080ba64fe6c00360801b3b00660080384f47d00010288c30001a080568f01228c8048081437d001034801608421e5000180800e8b18dc01440800c2f70094c8084080031301471480be0802a250a348881a408000df0c4f50835a08005e700423c801a080d43b004388802a08006530243c48004ab0b640054080cb990077dc802008d49ff000014803c03ec9c003c02b17400460800035044d18802c08020690cad30800408002090ab8e8806632085c001e080079f0465008080080a5a7000800801e0807295000f44805a08003775d619080700f64500014d14d18001e08010a301787c80b453247400307bc3bc000408013f300d10480660801ead0008d080bc08002e704088880660800851041b34805e0803a1f00f9f08380080079d0111b082769bdc7c005e080065303b7d880140892a0004c0800b29092718800e07658c002805415c0018,
  0x80009d1cf968805608006ad00e9fc802820d30c005008009a30017fc8090267ca4007608010792246708012080047f545574803c238ee4008010dfbc019636136800f6080099b3c53ac82960800c3103c3108268080728f0071408006081298300018c801802705400920806401001d20801809be30005a0801e010c5b4c8016019d700012080f773000bac807a08001c11d9cc8803008003051192b8800c08004a909b8c0801e0800373030d548052198d20000208002e309f6a4800608482810001908078080035f00c9e08028080199301239080320caf94001679e180006c0cd2a8007858bee8000e08d355300002c809c1d513c027a087b1f300009080420210fc002c0fa48c002e919a88000811dae800540800dab0308808024d92bd800b44a8f100028080328d00c180804808001b76742b08054c5fa7800441a2dc001660434f40050,
  0x34520011a08350f500019c8010080035fa184ac801e0808f8d000a50802c0801e13001c888238b32e4800bc0d921002200fd41000800b4310004e0803d4300058c80360811813000638801c081c4890017d0806202321c004e03cc100046c13c1400025424a000821c122c006608003296f2850809808009350241608010080001708000a711f1c1001e08003a9150edc80080bd23c007e1abc280018039b680016080004308008530384b500483c7c5c000c080001f080079f07997500440803571001a74806a0403c8000c310b0000262fde0c007008009f594616480680802d9d002a7480ba08073ab00073085460804c4b0254cc805e2de6880012081213f00042c801294d40000080801b050011f080100800025080028d0774910036080022d4666ec807e0801d630015a8802c0c47f0000a0800fb5440c348072080004f08001b70488e90002020e84001e080c10900128880940295b0000c,
  0xa97c580042080144506390c8026128eb800060667640012026468004601a97c00080800b3f3e0f4480120804cf100315880249783a000220800137040194807e08446210001208038080800f0004108016080010d05583c800808006b90298c4803c0ca4a4005a01af18008e5f2974015e4b1ab0007808003f5003f8080587dc85000260800517052514809c5be2840076080275f0359a080a208539450000548162080012508001332e9b79003e08049e10009c48030080668900059c80700800a99037e9c80c00800101b43e4c805607181000661d0dbc00280802b27000744801208002e3080060d0082b10032080aaef00127c805a11fbb8007c0802a5500a620816808a630016a080a387000374801e08003351dcfc0800608082b100c4f4800c91f70c000a028a58006616895400546a02cc0024060564000e0824db100043080ae0800679014cec801eb71388003c,
  0x8003e5094f0c80543fb83400580803d7302fa3c80b408004fd5b4484813208008055ae9d0803e08016c3001f0480a2074a10003c176918008e0801f9100071482c42cde4c01ec080016708005b30110650008080078d002cd4801608091d90002a08036080175d04011c800e0801acf143b78800c05b880002e0800b0300954c802008008690022dc800c08254cf00007c801e08193b50024b08024aa6c48001e1bddfc001808340d900022c80101b597c0084a04bec0026554858000408000a30b7d208008081d563001390801e080010f080029502ffed00060638980060080069d267f3880242a530000301b4c600006080006b07ce7c80ba0780a0000c0b8e58003ad47aec010208226250005d0802a0800ce3003bc4803c050514024c08a6d8900002480b63dd9c00030080058f0283a08088086823700003081620800989027c9c821807d39c004e2bcc400064080c7a5000d088048,
  0xf54b4002a0800223080061100cf610036080038b09981cc00c30a3a40020ac42cc000c08f614004633a998004a0bd194000a083c18700009080f00800089080048103051100924b6a0c002208024fb0031f8800c18e7f000261a2f040042028e2000c40800b159d5dc8804408529f7000310800c08023290025a8802208005171a86a48104020f24003c0803191009494801e08053ef000ba88072080033db0f5dc80c4081443b0008f4835a0800f4d00a2788030795c48000208791400600800377265b14805e0b2518006e0802fdd0024d480127eb55800344a8a100026080276d0232e4801c080013308004ff0243b500ae080d01f005bb0816a1185ac0136081c79f000270800626e74c005a5ca9900018428ac000060800f5900b7fc801408e2c31000014801e574f90005a066b84000c08088610103ac804207a500000603d2f4002808009490455ac8038,
  0x800029080003d0732c103e60800b23038b6c8034bcc34c00480800e59008a9c80807f576401020802501001a68805e08002e71a7ec4800808039cd008e8480341a5e5400304c86540060159e7c007e0800251016d888018080510d001de8805a030bac000e2f5018007e080a0d9002834800a08016a91d04a8802cc31e40011a08003c71f7dd4803c0804f4900985480280806e81007f14804408006230202048016081ed00008335c0000160401ac0056080146f01821880040800c31037ce080085369b00028048b40003e0c4bdc0028025e0c0060080543502727c801202451000661fb7ec00360800ceb402c78810a0a03840208196eb4043a08018d100224080300802e010b4e60801608007bb074f34805c073f0400065b0f90001208000c150ff6c801e052c70001e080e8af00065c800a08088f3000540807e080155f045e948068080154904bafc8040,
  0x3af4400c6080009708000ad1996b1002a080059500381c8080020e4c001c0801a7d0ada84802c3c955c000604eb60003c08001fd05ed0880489ed8c800340800e950689d08086039d4c00ac8f23d40110081caff0006ec80ac080032b00ef948032842f50005e0800647069e04803e080276b005ca8830c0800527003f2080e408047dd039938808208074e10004a4803e2e484800460800805001c5c802c0803cf10016dc80306cf62c001208000ad253550800a0800a7b7dec2c800e09ff40002e7cc2fc00120812b3f0039c08060080045590450080060f6aa400300800a670ed84c802a080026b01194080ae08019490050c4803c28e32400600d62cc004e08002a505ab1080020801945032474805e062670001208007cd2b004480c6080035b3683a0806e13ac2c0004059a6c00240800c910a35fc801e0809da50031388050021db8004e098eb400180fe0440046,
  0x8c37c300005c814408009550022e4803c34471400760800abd0764d080140b4938000a080044f2b6ac4802a0801e2b0072c0801e0803f67005e2c807e08020ab001308803610cf2c00120b920800189fb2c80044080981500034080300ecae000343f259800142b8850001c08004c10052f8808a0392ac0002080008901b800823808091f900d23081c4038068013008000df08000f10fe2f900140802a8b012080801808004e101b970800a080151f0034a4803208013270e7628800a08286f1000e1c803c0831cd500006c8122032f48020205b0ec0006661de8005c10d74000121c0754002a021f9800220b0ae400b00803ae501f694800a080035f26c3708002080008308001f30aa0d5000c0813d5100056c802267959000028ad9b4001c080115f017754800c08001cd179bd48026c955d0007ca2328800800800b1b016c8880be0803c2902d1a4809e080082124142080e2,
  0x806607000f30808c080300d0599c880341c42b000120800581068694803e080064d0063b0801203448c006001d9b4001209d8b80186080029300c34c843e0888963000100806608061790031c4801c08002f900530480500845d5b00011c80040c46740012080029301f3b0803e01d8fc00a88ca58c0070080928700090c802a0c1fb00012080153d00545480741a816c000a790ad00060cfb1300060081b4f70000f0802063dab0000c08c4e800820800c9d013adc80367531c8001802ad980042080826f00060c80200248ec0018182654000646d36800be08001153447fc803e08012c101b860806a18a98c00060800a75005f408012bda6bc00965269b000808c299000b8080024b4242008056082577d00067c819c080259f009654805008c65c01681a021c00100801aff002964809c01a76c0032080491f00031081da,
  0x803a1500069080180804799011ac080140802185001e088060080095f0bc548800408cb591000030805a08158350008c480248893d4001e08012b9074fb880680800e27003c0881d4043a20006c080052912f728800408068450006c0804e0822f9100036c804e1dc388005008003f101c0e8804008432310002e880ba080013d21f8f480301f45bc000e080001f0ba4a880162c168401d0767bdc00fa07d77800d401b85000460801df90290048062080002b09c74080360803a51046d3c803c8a3bcc001e29b8e0001213f13c0016945ab0008008003550988f080703784b000260809f0500062c808e101ec801fe08002e70a1f1c80f20800b150038388010a2d668005008024bb005708800408002874687e080862f8cb4001008003710419648038080215b0b2d2c807608c46ab000018800c01fa4000de080050b0c26f480c0080047f00c4748006080006d3b0268804a85bd24009a,
  0x1e5d88000c0800a9f0576b0802212fccc004a05445800160800209012894807e0804c7300ef1080a816854000184d6c10006c080009508000a38087e9002a08125ad00033c809e08006a100eb2880ee48398400c00803983012444803e0343700028080007f14c100806008036af0365408032080903b00920c8004468054002008a4c400220801979004a708032634094002a1b4e280028080009d03cd9881080c14280180210018002c08015430094608120080566b006c20822804eb50002a0809413001e74801028c47c000e9006400018095c6050000108036089c70300001c81a4019f8400c008001eb0077a4801204d9d8001261e9dc00340ba3b400142454ac00280a28d0100000c8002127210000408090c500ffd8805401b78000d20811731003474804808004077164cc802c0d1aa400520800c2500357080a87326000048,
  0x13d6e800200af778004212603400900958ac015a0818c350009008002080be9f0065cc801e02ddc0008408321b50000b8840e5c59f4001c0802be700174c800228c76000400353a000122ef62c003809569c007e222af001f0080101f0112b0802ad33cec000c12324c002608072d9017258803a08003d1287e2c80481e1fbc002a08025cd0006608086080041b0050a4801608000a7020148800c01a490001a28e784001e096d9e900002080220805707013f2c801208010510016f8805a01f4dc002031435c00100cd4ac002a08000e308000f1023731003071ec50007208096cb00032480380803c8500d3c482d0d04bf4001008000b322d034800e080222500d3c08084023fc8005408384310001d08210061610008e143cac004e080162502dc188012080526d000a8c805ca2093400121cd5b8003a05a684000e,
  0x40be9c008eab9fc000244330f80098080013d0c9fb880300a62a95000008819c0be5f0003cc21e88001807198801dc0811cb3000190801812a5a0003c080514700d108804c08000972f78d08036085ed270000fc8012080010fa9bc00800c7904b8001a09d42c001e43ce980016080535d00045c8008457bbc001e061300008408014333585c8802806289800422cae7c005c08096fd010c8480ae0800ce3007610800a06185401e0080184d020ebc81861bfff0001e080518900144c80860ae7780004d321e00008220e70007615477c002a0800c9d039990801e080035f13680c800840eeb4001e0806a8d01e8c88016080048b00eb148014066f1c003402d36c003c022c740042081737d0005d0800c758a780198a84098001a091a5ef00002c8078081f5850005bc801008006530034bc800e774f880088,
  0x5ee4d006a8082c3d1000080807208088eb0005cc80060800d0f004ed08012083226f000614801c080792b009d44802cdba6cc0076057e70000c04d928001e39bc4c0054058a1c0002080056500311080045386c800069190ec000c08002bd07a49c803c08004431ef2ac806c08377290004ec80181f6c140006080738d000bb88012051f3c002408047dd00708c80445fda94009c06c3bc024a08086e90001c880cc08001c103fea0802a0800a63086a9c800e1a48b0003621146c005e08004c102008880021082b4006a080457f009c90807a0800dfd1102e481cc081e3b90000cc80a208000890d9fe0808c08213290008c88004080077357f48081740805e2100223880120801dd7012b94803604cf3800d40801ddb0400a080220800df303cef4808670eaf0008402f3180024026d40001e080175d12864482020803631000480806e080f5290033c480060801d630034a8801e,
  0x8004fd0dfa9c80425b79f800404926a8003c6c957000962e515c0032080580300392080466a1b14001a08102fd000e60807c078378003c0800175013230802c08086c5001418802205c754010e0800a31008b68801208004c14bddf4c02a4b06000012778a1c000808012532442d4802208064ab0215b88002c2902400a60898c93000078803208cbcc005208001af0ff21081ce399024003808005fb0d514c80041fb6b400061923f0000208000e3033664805208024f50aa35882e8107088026408000610627f08014080010d158218805ed28bd4005a08013430010c880a8080102520a4c8800201e19c0018090c94005406775c001e0800823007cf08024080793900b0a880400800abd001d2880320800b2d561df48048c3e2b400580904d4f000024802a0800e6b0f83708014080016f080017f042aa9002405ae6000222387ac009e08003d10063a080a8,
  0x17e2a0028604ca34009c3bf48400a8081a5af000114810440eecc00c00803cdd001dec802808003772600ac80143c4e34002a0800b570445b8805808001b7a06248800e083c0970005cc800a08e99800120807bfd004e6c8006112c980020081665500200880340800ed106a440800c0801f99000a6880ae08005bf01c254801408002dd0130fc8162080313904e86080c40235380110080ced70001b8826a0812e8700075480ea080043f09de50801008043330009f08024080024b2e1f8880080807c69000508807608007b503582c807808086d70001a4805408014cb0043ec8014,
]

theorem S0 : RSFrame.seg 52065384000000 52065384996596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104501141410004445500450000450404401555550051051510414455400550110554410415155450451051451550011441550450554450414015451155551451454455405510454450455454411441455415515511544515415455550441550415515551555504455555555554545554554555555555555555555555555555555555555554555555555555555555555555555555555515515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065383991808 0x0 D0 9341 = true := by decide +kernel

theorem F : RSFrame.finOK 52065384000000 52065385000000 52065384996596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104501141410004445500450000450404401555550051051510414455400550110554410415155450451051451550011441550450554450414015451155551451454455405510454450455454411441455415515511544515415455550441550415515551555504455555555554545554554555555555555555555555555555555555555554555555555555555555555555555555555515515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065384 * 1000000 ≤ n → n < 52065385 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065384000000 52065383991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065384 <= b) (hhi : b < 52065385) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065384 52065385 RSData.cov b hb hlo hhi
