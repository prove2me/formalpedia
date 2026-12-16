-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999989
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:40.905465+00:00
-- url     : https://prove2.me/submissions/b69542ce-0314-4651-97d2-057f9f219e51

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999989. Every even n in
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
  0x37ef800a61643dc000208012df00a1688270080416b01f468824008001a52f681881423368ac02b44f8c8c004008164e700018c801e0800dd30efc70800e42e1ac001c080003b080055703fad50030080005908000df04a335003c0800305080044f01905d005001f2c40006c73e380004080a2130049b08054080568d0005b8808a100001f22932c800c03c684008008001c1058c3c800abcb3080068080077302e34880180800dbd0d76c880661c87fc00280805d470291e48012080963b00154884e8081dae90006588210080095f00c178803c082880d0000e081d4080051700ae38800c08009c70f1960801c08005a7b78388807802a19800087e78c8004014d5580038082c8910006c8800408070a50063f0800610272c003e08023270010188004028560003808001a308004630179310040173d9000360800151046fd480149253e400ca080aa8100679880140800a8b00a960801620c7fc002a0800bfb00a7a09614,
  0xda0ab400200802f05039944812a080c0290057d8812e1054cc0060080032b5c632c80120800833003448801001b8e8000803a26800c608029c30042a48028080107b016b84805a084699d00016880c2080022d080052700716d00100801e0b018984816208010510025e08044080166d000ad8804605b8e4000208014b1116df880040800151020400801e08003cb01a724805c08635590001f4807c05021400680279dc015014decc027608139bd0001e8842c08007bb0756a080302c8d0000280838b000321c3edc003c048bd4000a080fd7b0003c08014080011508001b70167390028943ab8000c080010d00db3080ba0a9b42f00000c80020637180082080157d00594c805041f83400160802d3b05bc08811607772c00225f7e88003624720c002a08025190208c8804a04120c0018086ead10001248034076ee4008678548000060f512c000408ac240062,
  0x4da6540024080035b4457dc805a0804e53013998801e0800a6f001a7c805a217cf8004808005e7014a48803002f508006e1e242c002a080224f002308800c08965470000708012076cf400520927a8008c08366f70001f0808a08007cd03610c8226081653d001290802408002092478a88306080005308001bb35946d004e080064788eb40802605621c00c008008cb06089c804e08019512524a88150081091b002a9881c28568a4005416fdec007014a294001e377fd0002ca94348002e080010708001df02ac9d00620a5b98002e08c37c001e08005d527b9a0801e08082fd0145d4806208004b178cb60801c0801e010044e8800c122f1000660c438c00620804b3b022400802a133e1c008808002816a31dc80ae02a3c000da080037700601482e008097d300027c830608000ef06f0c080080801231038810803608055f3000c748054b1fdac00280caadc000273aa280016,
  0x80245f0013a8800a080010d03f774802043b50c001ea86c6800480308380016ac9ee4008c0801849000d04805405aecc014e08001f706b6d0808c080202700d118803a080568301f464804a08006ad004df0815a080013d01faf48012080089b09b1788032080068300c734800412498c006208003050dfd18803a356c1c028a0dad20040208003d72ef9ac801023e59c0012080661d000d68801808003fd40e7f8800808014e70060688046086835900003c8012d1bf08000cb202f0000e16a41400ba0801337072ec0805801deb000600903c1b000030807e080004f0d6164805a039c6000622891cc016c0800f0b2bcf44807a023e300132080038b00f604803a08378f100004880840dcd70001408073c9000b688040080031d0079c880b0081e9cb000de882c4d3c7e000820800b7b816624800c080189b00945c80cc0800bdd0e9ab480188c0cdc00ec2d9a0c0028,
  0x10000290f07988006080205f055fbc801a080130d1ee648802808000ad09bad88026080a0f100af7c803a080002f0800259074479401261c404007a080d9f1003020800a01c23c00140822ccf00051481366ef118020008045e3009c888204080b66f0020b081d208210f1000f6c800608000ad01680080a8080150b0084f0802044e99000fc0d604800247c11b0008e08001b796c1d4803611bba800ae0bd954005a70aa4800ec228ac00064077d18003214f94400120c121000760444e4002a080395b002910803e08002230267bc8012080a0b5002050802e082e87300072c80861a46580100080041b00397880fe0758cc005a14510800e408c5f0000a0800653035214822829a5ac017c08000890e6944c118080118120bbcc80a20803a6d002ca0828e080034700537c800608004c11951f8800e0365540016047e500086950a8c002206fa200014,
  0x8003b30126008012080141b002724800e08016d30757c0805a4f790c001c080014b01d304811a0806ef90031208060b4d0200008124930004808007b5008840803008d85b70000208142080220f004b3c811008100c100131c847e0fa7400030080a9370001e08002080fe05003af48066080606b0031d0804208003a104f664800c6c8c44002e1567c8002a03260400e0080154300377c801c080946900bf348066037e000024346f9800264aeba4000609522d300002080123b9c24004e080968f000460800c0af408002a0c0fd400be08a678021c0802ec10424808038b8de90006c08009ef031c4880062982ac0024080001f0800883095d45000a08038c500b8b0801808008ef00f8a0809c0800301284088808a7be31c01b208024dd000a9084060805d1302b8b480626289a000222400fc001a08012fd01c5e880121047ac0006051e0800060277040052,
  0x801d99003a1c803c01adac00182e8314000c080055d0164a480a20836a0f000248806c299690012a03378c00360804f8500e9d0809e10417c0040115dc400e404c41c010208000e501bcd886a20964d4003e080195b038f688052a2daf400140800d8b001f0c802473abc4002408078bf0031cc803c85a254006c08004e100653c8006080273708be5080466397ec00540802b55003024802a090fa93000018802c1a73d000160801db7008b7480020801e6d04960080160c1a4c00240803109002ea4802a080013d4812d8806c080003b0800283078961008c08001150274e880040815127000240805608012af011b0c803c0802441001bbc802a08004630188d8803408b3e0005a098b1c100000c8008ae3efc0052101a78006e0b248c006c05a3f4050a08006853725b080a00800883008c108012080013300efc48012084feef0001f8802052b098002208000fb02202c8012,
  0x8002a1051354801a08001a308a5c080280807b19002850809008012af01e75080260802ecd00133c800c082a20900043c803c0805db900a2a4802824d3d4005a080179f0f5f1080500ac750011805b6200164032348004608002570bbb848050473894000404e0e4003208002e30800469006ac100d607530c0072080031d0dcd1080500801d41013eb0806404561800305d95580050156c88008401afc000760802fd100146480360800a97026b0882160802f090a86548150081c5ad00027c80240340bc001e080006b02a738800e13520c006c08073bd0113cc8034064a7c0008088cf6b00001c802e343ad0002a080aee300021c812e05da6000160264fc00a411cf4400f002bccc023e0940dbf000030808c51e8a8003acaa724011c080fe5f0026ec80048810c4000608edb3f00001880141aa0d0006008035d5021890801e0809aff0002e48054,
  0x85980f00012c80080800ab55189a4806003a66c00300801951006e6c8012080ae2b000280804608035dd00729c801208019ab0026d0805c080e1710011f880640800377009150801210284c003e080e005000370801608196d500183c805617d1e8003c039e20000c046e3800460d0df40026080022d038390804208014e70975648054080452b000544800c132acc001e0a68b0001201bc3400460801d3510aac080200804801002300800a1a3b8c004a51b278003043c7d800520802dc5025284801a04d9e00018082c7970000d080a683afcc0030080101f057e1c81a4253dc4006e0800133a37360802a0800097026b9c80362bf6a0013c034e18011c1990f0001c0804bcb000b58803e02056400d00800d8706cabc80e60800679033550810608007bb0026f4827e02ea38000a08006c5024a8c80382a9344000c0800b570023b48028087d5c0054,
  0x9472400e46adcec00160801fbb01ad7880060930e4004408000ef1f1ccc8018081c0910000a4804826cccc002e08000ad044d18806e0806601001784800408004cd00ae0c80180802861000594803608060d9017a188014096f28b000020806a2112b40006059dc0001408072a300035880040b72d0004a1824f40106085230001208013d50b0364801e0800ac1001bf0801208004ff8c571c802608030850242e0808808020650048f080240cfeb80014085ca0008e080314b001704838a46413002be08003f500927c80863d0358013608022910d2a74802c082f501000214800c080006171e24c80400801c4b0008048008b6a11c00301b1da4017a1e9a7800969d65740004096caed00000c811010905400040802e7f0a69d480201a2bec001808f573d000034802e0f5a000066083283d000174810e080123700184885dc02eda000ba0800bfb00b274800c,
  0x80121f3167fc804c169554002002bc7c002e080ba290009f0804a78182c0070080047f060dd48090080038f31e05480c20805c2f023b4880061d4904000a1097e8000e9db69400c0080082300854c80f0c8cd0405b0081415b00387c815caac2140090b8665c000c080008308009c701c6bd00122f3928000c08005fb00c0f0805661e0a40004035724004a08007270195888004357c0000480c6d50001a0803eff015e8c802a056f0800660802911000b24806c02ae8c007e01a90800ae067004000a04360800380be508006a0b3e2c00260801d1b001ac8804201cc540010022a1c010a080160700a550801e0ab3c400404b1b2400a408049df00d5f4831208293ef000088845a8b4f640018034a6400120800907001fe08008080317f00bf3080640804d65002388801e081d12b00008480ae0800a3143ec908002,
  0x8002cf0800373007b21006c0806b9f01c378803601e494002e0800bdd163b00801a080035b080062f00901d001c0317ac001a08000891b01a08046080013d071814801e543e2800e6080044304997c800c08005d189e6e48028080022d019884802608053e900170880181ead78005803b8f80096080023b04a754802a04cd58005c0805e49013400804220ef54001802df7c004e080009508e61080480a37e00060080001d0ef42080040802113009a688068082cd83000088804808005574b9bc8803632ff24003c163f7c00d60802e19000ee88408084ad0500034881e09954a8007a0800b030024dc80480238cc000a030000001402f1f801262dd27c00880dcb9c00ae0801cf3169e60805c0eec7800040802d890592208014cdbdb800423e12b4005a33b30000840805ba30002c8804e039cec005a081acef000988803008024af00deb8800a03f7bc0038,
  0x206f34000208009f7001a30801c080008307f4b880360800419004a7c801405744c00820728a00042081460f000474804e080136912948080180857a9d000030803008006490fda70801804974000563ca76c00483043e40064153edc014c080125300d75c800a3656d0007403a2c8021408010c100150080bc0894b800360817b8700113c8028080b4430001bc8536b26460005201eb7c0014080138b09a4fc802a04144000101867e0004808000b30da9d0803008a09f700009080320800edb00affc804208115b10001488058677c2800660851bc900018c806e0800d0100f6d0802e080676f0005dc800e0807f43003848804c080044fab3f60802a080bb6d000414801208006df384708806e9997c4000c01ce5c003c26a83c01660800119176f10873e080a331000fe4801a0802b6f04088080180c4ed000180804f3f03172080220482f4006e0800269dd93008030,
  0xc5c60000a07f3140012080029300da5880320801021004624804c959dfc04c408354fb00011c813c08015970705e480bc08483c10002a480160873927000078808c0eb3700036022cdc00420802bbd038cc0809a0f33fc00060807d63012480806608134270005ac8008083acfd000064814403ed1c00400801b2f0110c48006080042d4ffb90801a0296bc001608055b1015a508048655da00030084eb630000c080800801387003d40801c080044300ee38800e08f266300001c8076080001d0ce40080083352900048080002f092c20800408128a5001488801232a3cc004e0800611023898805408000d325329080080520a0040201ea0403e403ab14007e080006b0800119065f1900463dd1b4000c08007c322a49c80ce08041210013488006aded2c00d02470bc00380329d4003c0295240016080ea11000348803001d3b80020205cd8003a029c1c0048,
  0xbc1e0001246c88c031808046130028cc825608030e5034da08062080215900244c80100811bfd002d84803c08009f50301a4801e0851bb90001c880e00ae668001601c50c000e4594c00060080b875000280806c111478006632c60c0012791f98003423d390000204d114004c081af5300113480cc080ab0d00c8948006441bd000a408173710013e88006bbeba4002e08018670115e0809c1a96b8040a1fcd840018344b54006a0558f0002c09a8b800040d1130001ac7650400280800fd3003dec816a325e3800040f9b70002608010af00572c80104a4ccc0024082af1900018c806808003a9d1f8dc803c0904aa7000034809604bf680064080033d18e0a081f8080003d08000a715e8b1006c08003fb3a2d9880260803b3900c70c802408010c111a3ac804c088c33500003c8062081201d001fe88006080127d06307c802e080157f0056408050,
  0x8003ad00447c8036103548008c1f5820000a081c217000cb4803e247390001c5771e80024020d90001e082825b0000fc803008086630001bc80322b3e10003c062bb8000c02a10000282d9570006075b250002008017e1269630803a1a9c9400360477900026cd2c04001008003b90259748018080051b0d71fc83200809b6300028c81ba08351e5000180830029ad800132080035f314094802a1fd718001216e18c005a08059db0007b0800c0fef880012086cc4002037a71c003a0800511144000801403f51800161f44240050080cc43000154801c080ec5d00042c801a080094f7534a0803c01bfe8007e19cb5c00781035c4000c825af40006142c28001e0805c4700e42c801654e7f00014663f28005408023950350e0807e0e59fc0034250f14007e3a878001d0,
  0x840b2f000498801e02ddec001a0809e5300aad880300800a21002ab8801244609c0030478a4401b008003c701d5c4800404e99c00080800c0b01e91c82f4080e8e10005a4801611f05805160800c5b05dc54806064950c001a08002f9123488807c08007273ef2e080142bc32800160fdc8c001405c24c00762a9ac8002c04fae000820807eeb000d8c800601f830008408003a9073938806c03d230000c080a6ab0091c880e646418c003a080497300139880020801b410dca3c802208017f500c1b080241d0f88005c08038a700491080fc08894df0000388028080b4e3000558803620c0340086080155f01177081cec2cecc039c0214dc00f6d78690001008004ff04ffb0806c7d46a80048c7abc800200802c41001778802808000ad0168488012080c2e300594c803608007d3006df8803814dea800cc08cdf0700002080a8080070900d3308016,
  0x78791400600801d7d0230ac813a080a91b003fb8852038da38004a080b4b50006dc8010080018d01fd4c805a081d9450000f0800e0800737009d24806c08001f7073934803a048378002c0800e7d008dd080a87aaec000468554a400240800d0f00126c801a08041330058a8806c0345a0001602ab7c003008001cf13e84c807804e90c010e02e12800440807db70017c08046080048100b7fc806e3c570800480806d0d001048814a0ca214004c0f3504001e06f4e0004208001d3247434815e463720001c080018d9adb688458080a1c3000388804c08001cf1d0a6080083c4c7000245fc15800040801e010f50408018082cd1300015080380da260002807821001621bdefc0140081df9900040c815c0b548c0016052998000c080684d007d10800e0800aab001844808e0886f8004e08007c302133c802005fb04008408074b1006c94802e,
  0x8024d700ab788018062088001208797c30000b48018080159100e1e4809e08002c504c118801c08097f7006450802a080015b010b0c802008006bb04e35c80a60348f000e003c2b000040d19b8000c080008b080010740c77100620bef9c009a080045d00d00880ce025e34002e08132f10002a08486cafca40020080526d000524800a24ccc0002c3f57e80072b80d5400640ecba401140483e4007410889c015c0d1dec00520802333007fb0805a0b24dc0038080c0d7004b64801605c280007808011d10026d0803252168c0084329834009039f76c00d8083d64b00022c81b4080359901584c80da3394280016082f453000744805a74a108004e080016f08003d103738d001408009070b61f48090080034721537480ac080944500a7f480a8080b3a500717c8050910e8c0012080015d08002a500b9c90022294a2c001405dddc007c08022bd09279c803c,
  0x80020b00c81880de08002bd104974805e227d30001ea9b1bc001208032ed032070800c0239e800ec12f1600018c046f000104a36700030080138704c8f0800c0808ad1007008808c0801a4d0d8680807c083b6800420800a1301073480bc0800233011bc4806a0801a3f01b168812072c048046a083d7b70001fc806c0800779006a7c8036080a4cb0078e08072080708d00f4b484c6c034b0005468d0d8003826b0d8000c02cbc0001008002e701f32080a204bec4001e0800137080038b02706100320800425007ae480821fa298002a080800f00324c800208002d7013760801e74b25c0004080008b0ba81c800c081d7fd001734804a0820309001250800a08011e7009b7c80240801a6904ba8c803c078474000e04e880002809b7f0028a02ad6c008a0ac078008e548c34002c0800a9701c3ac802e0715f800624d64a4017a026980001c,
  0x800af325aec8805603472c00424654d8001ec5a2ec002a0805d6500ff98801601ba2c000e0806023000ad080b80800f67018c60801a53c78c000c0c59540084080a38700054481244d15c4038a11cd3000e40803c430078188108dd3988009c41052000fe0a4ce4001c0dd87400440801d3501261c807008115f1002c4c819a081b6dd000190801c0814dcb000138802ca74740000c594058005a066cd4004208036310106308016080094f4f439480140803feb0073f480160800ae5008f10800e049544001808012cd000ee480161369f80050062ff800a805dc6800480d8f8800e2080c6b3003f84821e080036d75de2883ca08531cd000084803e0800269007e0880180808d710004e8802208020330040448024080abd70005c4804a0a527800240859b5d0002b080280803c29003000801808121af002f70803e06dc3401a40800d8b1205248072,
  0x315a8c002a08109750008e8805a2e14cc0036019e18007408016b5006ef080dc08020c500dbd8801808cb19b0000188042063eac000e4e43580018081039f000b488004080e22b003b70807e08056230033b480060806a910091f8806e03effc0018080101f002f148054080a37b000f4c80780808e69002b6c8076178ab803ae03711c0420080183704098c803608078d30124b080141031480006081e2290001ac808477980400301dbafc00900801537005ca4800a04ecc000080511d000462d3f8400cc0982ffb000024800e97fcf0002a0807a23000884801c0ca77c000eb7872800300d4198000a0800751027e34800c0d8f6c00123f7a280008977168027a71f1fc00140800373006e5480120800053cd935880b8080285b000d688024080014b01365080bc08015f70059a88010080006103f0a8801408014a105c5f0802ea3de14004e,
  0xa308000c047ee0000e0080264b032840804c1e54a802fc0a4321700001082ac0546e800b40802203000a708258080035b016340800c0b21f8000418cba000360ec3ac003e5df928001cd8390000066733bc00560fc3b8001208051970007dc801c5b6e54002aaafe6800420801bd7001c8c807e2d75480054080064d0074d08014873a1800220807d3f00147c803c46641c00d218b568000c03c2100026080041b08004bd008e0500346cde240060bdfccc000e121dc000240801f0d0011a8808e08649a3000054801e080248503f12080f00800b29002dc08006081ad4f0003b480060cfe580024080033704e6608008315890002215b2bc002a042c1802cc08001e700f820826a15b7dc005208035bf00052880780811fed000168804e09099c0060b289e400081892a400e401ae3c001c,
  0x1d0cac0002080020b4f36d8807c01d6d000740808f4b00c608833a0801a6b095394823c6d6cfc0166080033d00c7b0808c0800fbb00cf588030080377f004598800c0806fb500d8e080ac037f08006209680c000c026c74003408001393ec88c806c080467f0013bc804e080139d05d57080300f64b00006080472303b094801208182c500048080504548a0000a04c7dc009208024dd009ef880d87582e800400802e6f000a9881f43174d000040805597006558807a03dcdc007607687800920800af134459c85d40800e8f02a954803e41aa60002a11debc0004dca394002c05266c002a1504480028080045d00a6c880743a1560001666528c008452aa3c0078081ae9900024c800e0801f0f001b2080063be60400300509bc00300469c4000c50f60c000a080a56d0054488014080025f14a2c0804601a394005a,
  0xb187e400080800ce300154c802202d9780024080a5d9002790801a0800949009c7480941cb6e401dc90f97c00d8bd1d2c001202b52800160800593006c9c804a08055b700047880480801e4900386880160286bc001e0864615000030808c4a28f80016180001fab452481ac0afc9c0078083464b00005c80780855f450002cc80be32f448008a03780c001408029e9009fc480160bca90001408121570005f8825808098a7000728802408351710000b080060801a11003484802802e9d4006c4037ac00200800ec340150c801e501d00005e08029bf00cc5480320803ee7038c60806a4f8294007e0803c4f000690801201f80c001e135750002a080535d004ac481620802e01000fd880080827cad000088800a08091c100564c80480800be1032f94804202922000300803bad006f0081280810ab9000250802808001b11569608018080144d004d70801a01aec40058,
  0xa0eac007e01e7b800ac0801a21000960800c494cb8002a0874a2b0000e4804e0a2108000c080011500f48080740d1a8800d208000a308b7cc80463027a8009608000a708c06480720810a8005406a170000e080195b01c1fc80061286d80010080224f00292880060805cc30009248054c4662c00240800f5b0f549c800e795e30003621d97c005e0800d2104363880140800257037d008016080008b0333fc805a082e0a3000a20809e08ddcef0000348070054fb40024080113907911c80780800167025b0c802a0a6188003297d32401ba08324710002a08042a6d8bc00540803d0300678c80420973b0003008005db22c350804816260000260800de50023d481061b46f8032431dbe00038080097700aa5080a8080008308002e30568a10010b95980004485de58002e081424300014480ce0815a91000100818a08006a30036cc80b60800aab091780800a,
  0x1f581000e6080218500c6d4807208000595000c0801068646000b402749800aa08189010004c482d408001bb05b3bc802c0800bcb05cfec80163b3c88002c080016f080020901c46100b80d191002cc02d338001c0831a350004e0805a080017f02387480aa1c1638001c08004e1013920803008002a5006c0080320803e65006074802e02a84000541e2bf8002008020e70097b880ae1a83dc00ae652be000e208001b101ead4800e08000d30800265024ec100061b4db40054144ee4007e08053950123b0807c0812dcf000198805408061c900d4108012080042502f10c803e194d500258080398b00cce080a008cd95700006081280800599009130814a04b61c0006080022d0120108006151f1c0028080574701197c802aaa82c000120802a73082dac806211b498002e08103db00237c801e0804897000cc0804a0800b156fa29480161000013300c00801e065cac015803e84c0210,
  0x93276400a2020350006c080035b0e3d68802a021c6400120800f5301eda080160800191010eb480181951bc001808000e5015c3c810e03f2e80024080166d01b4b08008049960002a0946705000034804e392030001c948e280036041b44001805befc001a0bdf5800040800eef4252e0804803c2d0001e08009353952ec8018051b0401321000007100002f93f301007208003c709885c80260ddcb000e41c4ff8011287b8bc00081d62dc01aa080011b0800281039981013801c070001808002dd06b0e0800432e9c8002c080a2c5000f8082f8080e71700081080c808006df00440080d208502e500013c80160802905000c9080140800e1d001f78801c08002a11eb85080320800d1f0b46ac800a0e6cb800629d24ac0012080047f00d5d08040034e30009c080005308000d3047bc9002008000a7080092f0196b9005e0800649003e0480b427cf840078080397d001b8480ba,
  0x12b6dc000c082a9eb00006c80260c00d0007608048e501bc6c82e40806ddb00b31481c25cb7f8004c080b28b0042608030124e0000920813cdf002e34808e08047350003c0801e080b26900030c8008080481d01abc480040800209010b9c801e0800aab04f2f0802406f708002a01dd6c00b60841b3d000038811e08010690697ec8104d09d84000608003010093b8806c0802abb054800803a081239d0038f4800e08023f9005cb0814a08029210006bc816c658a34006e08c9d5700005880400eccb8000c083370003841e06000160703ec00a20801931021db0801e0a860c006234fcd0003c69e708004e0802e01002684803a080015b08003f50294a9000c080f2db0000f082603c6eb00250080040f0096f080500800c9103b290800492f0e800f80806ae100fe98801008016ed053988800e08001fd025784802819419c0066080007101fd4080382b7c3000340888c6900010881fa,
  0x82da9300022480de08012af005398828e23e15c0036082187b0001708004087b51d0000a8801e080035b035ed4806003fd74006008003d1020fc4800608006bb12e940803ed52c9c00102545ec0036829c08001e02139c001e380c400038080febd0019d080065770ac007cc9a134003608000a313bf60802408037a90285a8801808012530876a8811005ea08030034362803e808a42370000d8805608379450002548010989244000608145b70010e0800cd7b5a8003c080142112bfd08056080259f077324800c910a14009a04aef8016208001e702c10c801a0813a8f0001a08004080026902ee4880321891640072080cf19000950802e0353c40018080103f003e7c8008046f640022038cd0000e8f13140036080052f28cf4881d47b1240005808028d9012ff0807a492c94013e08ca20009c04c0580028da0c580042,
  0x800b650019208012080f13d000354802a080083f07da48802c3fe05000f60ce6a4005e0803ab70561d880ea0c147c004e08444b30002588012064644021808001cd68891c801208018670b4bc081cc01a32800080801a2d02a1e88004080029302e2f080c27ee3cc001608008f90050a08050080008b0800445093bc1004e080025900e1d4801e104a9800282a583800ba24000c030c0805a3b0005f481b8081124f0008bc801e1541600030bc2b80001c08006237c72988020080139f02ac08800a18f174003c09c7ec01be08004b1014300802a0803833005bf4803a080010f85aad8819a080bf6b00061c80880800c2f0561cc8030080011b08001cd0283a5002405631c005a08004d57dbcc8803c080468d0004e0806808003a16d5770800c036c88002808010030345488074080060d53fc00804008001010100808018a4cd9000ec01aff80150081a0b900101881ce081476500128c821aba05b800da,
  0x821745000114800232b5100058063ae0008a63c5f402a2a58848017a32420c01aa079280015008000bf03152080180808e7f000fb0804244dbec001c0803139073fbc801201c2f0003008016750092708024080c7bb00919880184215d8006008edb8006c080092394ef60808408006adb5b078801a080007f08000b53378f5006c080c18b00230c80e808028c1022bb4813a021b9801fe4a265401f808d9c1900002c802808004c1ac1664805a0815ad5000408805403c3f0002408007f70222a8803c0800a9f00def0806e1f8e740016137658002a08001dfdde6ec802a1bc00000780816897000810806e080106900344c802808006cd3457a4805a1ea290003c11e5d800540809a4b000b1080740800d3d002728802e0f9dbc00540800397a4fe74809c0804255014dfc80127e3d9800862adfc40006080015d08001cf015eb10010117db00056080326b00f58c8022,
  0x93096f00003c80200808ab50087c4804e317f18003408000c50b415085583a7460001212f38403d803ee5c002a983cb8005a08011050c9f3c80260804a410003f88010094f6800680805f3b016d98804c080031d024b108018210300005c080139300a5f8800a338f64000e08023bf109838800c080025f03d400801e32db9c000cb9cdc40084082570f0002fc800605ebc8000c0d4c80009c082c48b000278801608004e1d337f480c20240f8001808022bd0f1138806608e3db5000014801c01e39c0032080037300d60081c80802593021b5083d81a99c001aa2fc0440046030ea000740800cb9003cc8803001fb68000c5ca5800022080b21f00435c803617d33000ba080006103423c807e03d0e0001e0800175041b2c804e08044c900088880840802225000780803c06d3f80012a6085400d8080095f009bac80260815aab0019d8800a,
  0x226300358183d800042080109302853c80262344d0004608456c5000084800e0dae4800b4055520011a0806817007a3c800412bab4002024142c0028080027700927c812c08000c7018d44801e7353c0002a0800029080065b09813d00300864e3b00003c80480800095025eb4800c0800b23027384805608006110042b8802208049550009fc84100c604ed00000480100ee85400a8081823300114c800e833788009c59f210002e08018430837e4804e02707801dc080044902bba0802a080033d236464801e585430003aa03d94003c0d6194003c080064900ab3c8068080036d0130e4801c080018dbe68248098080074f17a3648058080d259001dc4801408005291222e48022080a39f00ae7880080805cdd007178804c319b90000c100001f2f0058800e4fc514001e0836de1000100809a924c540036080163d00fea08026080011b01f414801801a3840054071a8c0034,
  0x5a48c00240800ed103d1048048080130701d9ac802005de9c000a32c7900026ccb5dc008e0800eef0012a8802a080576d02aa7480ec01d59c000a463728003e0800a970050e48024a1cc0c001626059800ae080048b005484820608001753d13b08030080058f05627081c21a9e4c00d0111aa40216080004f0e868081e0072fc000800a76c000040802813006a388024080e8ed0031b0800808000d30ca360800608722c011e0804a7d00250880200d32f8002a02ddb4002e0815c7300070880bc0801a210ee5d0804606a77c01c40813d1d0000dc80460800259006090806c08023f9002358802c7876a0006c08001fd042ec8816208545ff0001ac804e33d50802b008008591fccc8803607815c00060800257010ef0800e0401a400180804c4b00679480600802531001154826208000d30800281021901000608150b90000b48008d085bc0022057a200038,
  0x11cb8c01080800a6100b60481f403b3d400060804eb30006e0812608003130502cc8078b25694000a09d050004408086210002d8806c4675300030b62ff0006a2aa08c0024084c1c500003c804e46fea8002a380ff400ae08000b3018cd8807204c14c00740813f0700013c81620804ce700d5b8804608078ad00449480060ba3c0001408012534900d8802e080d17700012c807a495518004c01f3500086081412f0039d4815c3a224402be080035908007510071b1022e08f0ca9000014808401af74000a080ae6100a878809c080063d182340803661d754001e08000a708001e71f0699005607c15c001608001cf880a40802a0803c290096cc8006bdb9a000a208005a7006b94801808002b310373480061186e0008408204e9000288806206082400529c9210001208001fd65bf44807a1f19f8001008018e5015c18800c0800295009f60809808001df00cd30800a,
  0x33479400320801a7d0088908090080a9430034f080460802b6f000594808008066b501505c801070b3fc02840800c5b20620c80b2080467b001d8881761144fc0162408838000408000a7080030108a1e1000208531ad000044800a080028d0a9fc88042080010155b7d48044080041b0dcf4c80787c69b4000a080364d068f58801e08000e30800595031375004a04199801a2080227500972c822a08014d519673080041223b800b42ef92000020801dd70565cc8052080010114c83881100800b1b001528822e08002f900a2d4804c080266f008c348054d76a9c001e0804b1f0312c0802a1afb2c000e074b900082080014b23d5c4817c36201400ca3b48400026c2443400060804043037558803a0801faf002afc80068f4c4800140804393028f40800c080065504dfa880587b9138009c08009d97686c08078080159b042570806203272c00e80800eb900741c801a0800755134f9881860801b370529cc81cc,
  0xacb200010e05b3c4003a08002092beff0800278e434005208001f77ee6e88048080cb350001f880ae7f872c005406914400062169d800ba080031d035694804e576af8007a0800a3945d804808208019db00d560808005fc60004c9f7308002c0801f0d001910804e080193301a02c809008006f100ebe4809a897cc00266121cb4020e16501802727be3540150116fd40016080b69b008bc880420a3b86d00000c8002ba6da0002808001330800137033db10020080006108000ef25c61100060806d2700b08c806aac18b000120e75ac001e040ad000600804e790015f0803608000e50ac77c801a080109d0c9550802a0dbac4003a024948016a2e2a84018a0805147001d40801e1e9534004204b780000e08043c70017bc802e080c9bf0006188032099156900001480040847b310000cc810a080004904a1288190dcb4c80012080048b05c4e48048,
  0x80059301789081f21298fc004c085f42f0000e480444c1d2c003a4669c8004e080430f028f44801e1e6de0003602133c001e0df038002008006b90021c880d631ab5c00180701640006081ff00084902658008a0b0a84004844fb74002a08002cf021f9080265fdf34003c0800a85004a9c80940800da3004c8c80b60800e4b0bad88806408895001e80421a0011e080059301032c802401d6640012080263f047d78800c0800c73030660804a083922d00005c8102080010d00d8f88030080b7c10003e880cc080175d0110b0800a08004d508004eb00b215002408051f700cd14802a0800017080079f0d90e1007a0810dcb0032ec8012084901300003880b2080bc0300099c808601b47800225b473c0048080fa2100038480fe08016db01f98880c408000110800061189c01018608a00c00205feeec00940800347009aec800e080df0900115080b8805e00018808099af0090b08078,
  0x9207ab000030803208009fd00203c804e0460f002160800e8f0027048112080007118f000800e08024bb0008a480120ccec0002801ea50003c02d9d8003c326b800090080160f1272608074080007103dc48800a10000258c445c806e087f631000028801c08030d7006ff0805a0801e4d00b9c480720810631005178834808033a106d51880380826f0f000d1880240d3ff0005e3326ac00c8080103f00219480b43fd5ec0250b934e4008608007cd3753b08058ac176000b60803cc70076048022080080f007ef080660801e0101ad24807ada1b30000a08687a30001748044113744000408004ff00321c806208001670b7568808403298000464f04f40120698c7c00260800fa302a2d8803a080759d00042c80360802ac5007188807438326002400800373032020816808003f5010750805810632000500802543046300815c3fb94800a008002f9682158805c08004ff2a58d08030,
  0x1a960016024daa0001a0800b1100e4d4800a080ba53000618803008002e7035dd880ce0803b71000524801808043a900056c803408274a500021c808a0f9b10001e080bac1000954800c08003d1041f64805c13462c00c4080006b080008b2c8d1d0054084d74001408019ed00209c80a8034db4002a080146b000e7881140801ec7007700805e08003fb0160d480c81e60ac002e080010f00f0a880186b6d78007a05ab9c002208023270007b0803c76a8f801f808003b9c5f868838615c77c00463035d001860280ec0006080417700043880720a3ed2300000c805001d4740042084d65d0000508054080017b88db8880180944380006080914f0004cc802e08013bb004dd080180890d370000608068081fbb30001708042080592101ce8c80300807d8f0002fc8034ba966c0008046cdc002a0801ab101aba0800a080007f08002dd0821650024062bec0018080016f02b62c8086052c28007c,
  0x8009a90c2a8480780239040014080021d0800557010d0d002e080050b006f18807a08161050001ac80faa27680001ab210bc000c0801223000e248082080a8c70013b0805a8b3b84000e08024dd001760804c030c7800541cc920003c083e9f3000318829008000c1451078849c080042501db508008b3ef40001e080ed1f0036948018080239505f77c800a163a40003008002ef120de0800202068c004c07a82c004a02fab0002a08001d305767c801808007c902a6a4826eb2971000120818ba7000b4c801e081a47f0000908018080065b0d2fc080389f6df00028080215b003780800e7f00dc002e0800f4d00175880600feaa800500802a2f015d788054076d00004608111170045fc804a89afa0000608e061b00004c80e805d00c004801e72c00200802fa500758c803608039e5000728800c08007e15555f080a8b6fa2000240a31cb300000883d8033db80144,
  0x91d80b00002480440800da30030ac807008783eb0000fc8152c107f000be080019108008ef00bb45005404a6f4003c08002e701823480ce136b680012100008b29a0bc800408010bb42bb8c802608010fd007ee080c6080358f00860c823a06ffa0002e0805fd501bd74807ea095d80002140c9c00520818d5b00036081500814e610030c0832c08000fb04772880285096880038080817f000508804c0807a0f0141f08030080317f01557082060800ac1001a54801c0bc27400860923371000020801c200000b4798988018133f98003247848c004e127198006c200260003a03f45c003209f70b9000008802e05a6b4008a080002b24cd08801e080035503ab6c80260800d0f01121080660dbd6406780800cb5015b74802410185400040800c2f4a7f3c806018132c001402b54c0046080091d0e7c90804a43cdcc00640562bc000c0c77f4008419316400fc,
  0x872d750000f0801408002a502d2a880940800f29294cc0801a0276a400c608000b508001df197381016008084050069c08038a5659000120834ab90001e4808e080beb7007350800808005fb099800807808006a3422b90803c0800d3d013d4880ca20036401040800c6101fd9c803a080013908003ad017b09001a023c9c00244419ac00460817edb000780809e08034d3000bd481ea02a330022a14cfec00460800067116a3080385344a00016080008b25d604802c0933a1b00002c8178082a3530003848008100a140004080157d008814808a25f0800014a54bc800049f2cd00056100004f08b894805a0800c0b718810808e18da34006208001cd058ed083188f9420000a0814440020080370301ae9c803a1bf40800d208000c5080026b0c174d0062080ce8f0045108318d07f8000420800949369fbc8034047694000c080049339cb7c8048080050b2db67c800e080156702165080109a1d90008a,
  0x8025b1002e04801e0bb9900028080010f037500802008001b1009f4080340800821006048806827e4b800d60862dcd000264802008004e1145b1c800402a444001e37dbf8002c08181a900010081de087216100003c80de08389f300031880480800d87036d38858a0801b8302e5ec80660802c93000ea8807e143944000c0804c5500cba480244827bc002402eea4000a05436000183dba50001408005d1069e6880a20801ff3031f4c8022075d8000382c6230002808000113de3c08084707a78002408080a500411080900410d000c608006d3a4a6b4822e0800905026d78801808006ad004578800802861800180802665000ce8801e08048cd000d5480f00800e5d002024808a046a6800340803fad003d208150acbfc0022808083b90054908002087bfeb0000ac804e0800e3b0767b0800c0801633131ae88046d0059c02940800641002d9c80060a1928000ebca19400a6,
  0xdeef40032087984d000118800c84e2f000464fde4400080925f33000014805a328840002a08947a100007480240825c2b0000d48052080e257001e00801448e10800700801115003768805c09a7c0009c28d318033408000c1080012505cb210018080064705b7d0809208046df0009c48036080010f01d2608018082bac90001d0801608040f70013ec806809f8fc01840803173008f1c8186081706300042080480801d5d022b9081c808000a308002331d53810020080036d04bd40800c0fede8003608018df02a5cc801e08009e300388080460800329005c4c801acc35c0010c478908005008047510004788016080004f03e19c804a0383c800240646000150c120a0035408010392c937880340800607002af0800629cfac001e03f7c8009e0801f0d0007f480460802a8907df4080240805b670165d8801e6fbdcc000808000ef043f84810c080075716a9048044080006d0395fc80b4c34e04000c,
  0x2b5f34012c08032ad00655481fc0801c8100d88480ce194020002408012b9000e38800c727880004808009850367f0802e08006795b21ec800280bf30007604482c00842a2c1c022849013400180800761002244809876582c001e08003554dbd90819c1957380174080276d04f110815c08003d70041b8800808003fb008ea8801202f23c0018080015b1652e48012080683b0065908004167928004408004094e4cc0800a08004e13a74cc808408011a71d2c2c804a27e9b0000601bc94002808009713cafbc80aa243260005e081960f00009c8002080006771bba08046082fd350001a4822809ca5c036c080051120a8f483c60800043080044f06e1610014031c2800420801fa511600c800c0801d1b1cea9c800c080018d080030501dc4500060b5bf8002ab36f84000a08001af08002b300db31001206d7f4003e0800e7d010570801602c3640014094c04006c4f52bc001c,
  0x8000df0aadc0800808d53000be0d0d64000c30339c002a01a08800424998fc00a218240000663a854c002408001d300cccc801a080ded7000128802e0817041000294802a080cac3000648803e080120d10166c80640800125014a6c84400fd84c002e0801ecb027168832c0843aff00023080460804e950128f4805a1aa09000620a28ec000c0800d01005dac800a080003527bbe0800c023628005608a1edf00001c80040323f400d20805c6f0017d080264add3c001e0324380168089828003a10202400020811cc50003208040196020000e34924c002203e4c0000808040bd00bf9080040800b470527b880120809bcb001c2c8002080037101a000805e02e7c400900800529074cc48012080032b3a02008018052d100044050828000a08022a3000a2c80060f77b80018345f480012cb4e7c007808000ad04185c808c,
  0x1e3f9c00d81781040042080229f01cdb8863e03fa6400066793d00006145424003a080154914f6d080180800ddb5d9d808020080c8530001c08006051d9c00181255dc00460804513000a388008081aa8f0007188034080004304260080b40802231055f0881e6103efc022805d72c00149e0fec002a0804fdb000400801001b120001203b55c00060801e3d089af0804a5d5f24003408012c103339c8002564250002e080069d184f14804a08000e508004b1026441000c3fd448008a6414ac002e0801f0f00bf88809821b998032a08001bb08003df00a0b500c62417a800060808351004004800a0856a170001c881ac0447100222080052908005510080bd018c0801ec700136c8046d839d800540802a2f00252080180f21300030080007108002bd04cd11000e1391bc0046080327700fc7880540836400032080860900e674800c08001c18c3494805808384fd000174802a,
  0x8061c9006b7c82a83d83d4011233ed18008c0801381025250801608098fb0001a4802c604934005802465400442371ac00164f17780008386fa800820804e19001c5c81928885d0007808000430377408030080071f02ac6080bc9ccd58002a649cf4000c080061100909480820800b2900646880740213d000c408006b9005178808a087f54001e0514f800081f39e800520e8b24017a080153d00b4f0802008036bb037f9080760801835193fd4801408003cb319a848028513ccc00080395ec0096087145b00007080340802bbd000f788008080682d00ba0883c006297800cc08022bd00472081e00982777000020810e4fb0f4005208011450a8ba080140870efd000058801e08032ed011bcc806a08046e500f6188066080016f080026b0202bd000208002cf0058788040080cad900367880180801c3d000a0880201c0dc800220818b590018cc801a01d7100022,
  0x682d040020080072700d994801608002a50a3698802a080007f08004090526ed009208558dd000050803aa2810c001a029fd8000a080143b2db49c806e10f0d8001e019ea40022080085d009dc880200805d3d005618801201c83400c401efcc00120800071084b58806c080000d166e3080020800f4700378480820d2a38006008f7fbb000018805c0815e21000b90802a080067f0065b4805a081b9e300015880100800133a729f8808608024dd00f0bc8046080033702a930807408007bb01847881f00800035080023b3458b902608bd818035e0403740026180ee0003008097d9000dc0803007a3e0002a78058c004605dc00002623f51c002802dedc000615ed780008080356f0035d8801e0800e2f118f6c80420803ff10065988006080285100770c80b8051f6c00140802af1005194802208065c50004e080960800cc704e5dc807848c96c0012080002b35bce080c602e0d4027c,
  0x1f958402f6153610006a6a5ad404380a6b3c00180806a8d00048c804e08000a708001fd04c0e100080803509021ef0802e084f540038080026b17573c80160800fd900283880142f1ef00034080010f080015b00da8900380bbc88005a01b9f4002a0a09f000600809d3d00eef0800c09e9f8004009b8c80078081b5570002e880260801c8b0044cc800a080062b006c188020084c1870001888162080048b011f3c80be0802c17000a9884700b5af8002e0801391110ae48032b55e78003606592c00460820d2b001530804208003df00d2b48008080efc300021480960345b0011408000ef06054880064372f40250080022d006ccc80023a6018001803a3a8000a08006b908445c805a171a80003ca5f5e80042096aa4001a0800ffd2b9f30803c10ae7800640800199013830824238ac7403760800223507660803008067850006c080b0080128f1301e08046,
  0x8b198300003c803008005179afd64802c02471c00060801ab1000e68802e080091d00249c803c0888beb000024800608034af0019c8800e98115400720801b3103a568808e2727fc00f2026828000a5abde4002409c86d100000c800e026120001c301c68005c0800fa71502f0805286fe14003c0808bbb01416c803208002f90599b0808808020110745e084ec0800cb91513c88104456dc0001c0802d9d0049f8805c0802f4500f7d0801208003d7008aec800c0809a0f002d6481da2652e0001c4b8fb8003c08002950119d0804420172800b80800d3d5f0d78801a213f04002a38a6b000ac0802653006558800e0800af300ac848006b94c50010c0803ba700b77880121eb61c001e085e25500016880680800565003148802e0dcc44002a033b88014c312aa00072080428903c6148016149d30002a0800d4f839d9c804208009896dc218802c098d6730000208142,
  0x8006533313ec802acd55580030092a48000208093a7007bec802808e765b00006c804e2173f800080c41f8001e080d8d7004024803c08438070002e480126fd9900072080139d000e3c804638b3e00024081b13d000c18800c08002b3080038b0099c1023008272350000a08168034a30009a0800fad003d5c8042080002f080040905fb69022408044fb0091d082ac08006cd0a127880b202e20c004a4e5b40002208008bf045f6c806008997c1000054803c3ca644005a082c4310000908014169b38001c0800175527d90800204d57c0094080574d000894809832089c003c1a1734000408002ef080042d01214500020800329b94f108070085325d000030805069c230008e38f01c000e09c3f8007208182c90024ac84260805083017b48805e080062b15c684842e08238330002b080048b6d8800060807f190011dc806610003b9005910800808013450033a08022080080f001d1c8020c5cb9c0010,
  0x4137c002c080033d06922c8048537a3c0322080ac570025c88002082a0110000948012a602e0003a080b2ff00279c80440b65540072357c4000600801633005a80800a0804fdb00f9fc803e0815df70005f080161f655405a608016d3010de88002080036d02e66c80040ad39400321d81780076086e8cd000204804408006ad0033f4800c0802ba9000cac800634cb70006a080019900b4fc80080803b59006b5c803c05a84400641079f400480800de503132c806ecf6da00010143340001e080048b138c24809e01f1c801060809bf90014dc81da9d49880068234748002a26591c0034099b7eb00000c8020080bce10050e48090022dfc0006080186700223085c827840000a8ac7d90000263c40c00123757d8004209e0a40034023ba400680801de10010e48036080061100c160800c0803cc7008bd8801208725630000d48004,
  0x3b10401bc08038710022e4848c149edc00ee147a800026085e4f900005c80220a5e70006c080015d76b3a8800c080003b03d800802008b3035000040804e080ba53002aa4800a080164f0036f0800c7a2a28001e080ac450001bc808a0805347000be88002021a6c006c39dd2c00284936d40042036a08011a08278a500065480aa0800101045dd0808e08020c300861c802608001f705949880540808be10001a0806473b288003c0804c330003608018080b6b1004d70825a089d79500008c836608057ef00e33080d6100006747247c803214f660006424ffd8005403a1d0000c0800cb501a0b8803008007510b8938804248192c004a0813e000284b3990000e2bea4c007608010f309e3b8801209039e50000548042416ee000540800e7500f588803c080002908000ad09dd41000c082e6a9000168801401bd000046080003508001b71949ad00086e35b40064867e7c0114,
  0x8026ef0e8a308054247fa800a606857400c60800337952530803ea9f13c001608d9027000048801a023c74000408056710260f480200806c590008ec801c629ff4004e14f5c800e001f7f80028080018d042a388024101580003c5c24e8003002bd2800140800ec3003080800610e74c004208026811042d0808e08ccf4001a080316d0723e082fe0800f312c1234801224ca8003e008005cb03524080762239d400a201a910008a07da240032d1bee800100852531000048801808023f3000eb880087e0e78005a080296501465480280801ddb04bfb480c60845b1100004880aa08a40c0006a2035800180806811008d5880220825d8100033c803c1d2e9c000806520c004e457e70004008002e70372f0802a080018508002e3009da5007404b94c003c08e113f0000148016080002f8a4a108020a1f5f0001e08019450044e480b4,
  0x362d80090080266f0007e88118c9dc08008408005e70240f0808608524c300025c80660800b1b02d2f8804608003f5008b7480300ced54001a08a27250000588024080e351000730808a2ad4e40016081db7f0000f0804e08082b1012b048480081519700012c817a0cb28000366aa6f4001e080529701a68880083a3798005a9e323400048a72fc00320800e8f00209880180803ebf01d0f8805408005170041b0804e11024c006c08085cd00047c800660a01000280805999017d00809c01e70800141299e0003008cc72500004080180800e9b0566f0807608000df14823c800c080bf4d00255c8044041104000c08035c300086c805a09fc931000008806c0800f43071020805808000bf07c23081740fe8080332080509f002504800c08000b512e9cc841a083e1b50000c88054032e90005a08000ef13a88480540800133080078b011205002e080006d080009d04ca890006080060d00de6c800c0807ebb005e5c8062,
  0x8000c708001cd0b390100a012c9c0002c12ec78010e0254d400c0080045d1f1864800a080259d004f3880660bbc2c00300865ec001e9710d0006e08003550ec39c8144081c8910000c4847434f9c400820800593ac3b008006080040905858480da20a5c00138b61e30001e106fe4000408025f9008ed4801a08016f70205a8804006e628001408003e502a950803a08009f5024024807e0801d710180c0800e0801edd1881f480160800b650015a8809608112eb000324807408001af2793f4817e08000bf080014b07de99000c2ecd10001808019cf008ee0803e082ea4700049c801608003b90e2a588060090288003e083b3e30006a480720810a7100060880b20800883016fd480c00807dfb00c5c480ae080036d208548810408004ff01ff10825c0800bb708e03880149de370003a082f67700012c800e091ea4b00002080be69f3cc01da0800125336f9080740b01280012080543b000db4804e75dd480030,
  0x578f002b603882c009c0816f370022ec806602034003180800095080011b169a71013e0d3f5c001a1353a0009608017270035448010081610b000204800e0811ecd0000e88090080528000c081b18d000a40800a080122900e8a48014080034749d35c801c25fd3400da08008e11f86c8800a080044f3093b48020080044302761c80e40819c2d000154801c312684003e36a4980022080010d08005a701670502f408dfcc007208006c56c28f88018080008301f7588056894d94003c1ad8d4002407786c00a840826c000c0800cb30018c480120800fd3003350800c051b0800120512a400180805705002f5c805a07429000ac0cd3c8024004de6800f2080033b017af48136143748005008080ad00f308805204524c003001b93c00140219ac00480800dc70045d480d24240b800be0800e3b0163ec80189f73d400500806bdb0004fc807e,
  0x37234802120800ddb0358dc808e0801b9d136b188048080017f081d98803210862c000a236d000014080b5df000f088006080107b0021dc805208000ef06e3e880c8021fe800580955a8300001880480801ef70226c8808c2be940001c929cb8004844a9a80030550608001aa4c0840094080283f007e24801a080c34f0015888142081da670008ac826a05be900014080127912726880180801541013b3880b2080015bb34174818808a83c036c6560a4000c1124fc001808011d115cac480401d916c0092080b5bb0003e0806a081a869001b6c8066d7d900005a081f625000204801208037490092b8801230f30c0002080113903e800801c080141b01c3c8800608082bd0012cc80363cb73000360f67bc0026039238003c080006d08002ef0245e100280826b7f0000f080780800bf507cce080e6080883d000244804e080035b0d2958804c5e2120011c0800bdd9d0e3880fc,
  0xd49e8003208002cf0581448016024978004e087c1450000cc800c0800067082014805a0c93600018080148d094d708006b6dec400260808ef70003b8800a04a25c003c039a5c000c080077300bacc80780801ec5001dc4819e803b98041608031730099d480120864a5d000038809608000e51bde648006096580006c0800f5b038bb880580241f801040482b000b8aced80002408002510107e880de9c1434001e08034c90009c080060cd3bc002c080c65500040c8006358d9000040800db70a37e8801212bed4002c4a0f6c009a24151800a4081c415000e508006080646700043c80180806305012344803a080085f303ae080020c011eb00000480240813163003244800608b354f00006880720809103000f948066080109d007418801208001a300a93482d4080010f1af514814c05059c0006080025f03b308801c11c610007e01ddfc018c080002f08000830e883d008a,
  0x8083d7000cf08012100004f6151d48096252f600014180ad800760c549c007a0803ec9018da8802208005ad008f1c801a080059f02a76080e4080179b0010d88034089850002c080b4e500116880a0082b3d500055882404c2408031e08008ad004eb48108083e9710003cc801a1b8eb8006408006d301c050806008004cd006f3080440800fad009028800c0801a050015d08112080015b01392c80d2084eb9b0003d880381e612800280cde48000608009fd004efc80141c1dbc00642ef2840032080abc5006068805408020650011e0804c08002390129a880260337b4000c6552ac000408002ab00c9b4805601a3b00072080f2ff0015d4802e080012500f8708026dce314006a080143300111080c808007450b66008366080f22700205c82a65024a80366082b0db0000c4801008001af127bfc80020279e800220800925001f74804208000b5080011b03e851004a1c1bfc001208003c7004c588010,
  0x808dc50002b88068080006d046d7880900203480034b4114000bc0803059007e588016178d04006e6229400006414efc00cc01ff0c000408011f500d1ac80aa161240000a0fefac001a086fc0b00005880186e9fc800420811e2b00093480280e1714059a080add10023408174838b7800e408049370007b0801808129fb0007e080300d8180001808ec500032082d20b00076480060800c5b06c520804e080294700056c80785af4fc005a080068500a12080063f7e04005e0800a8b00dd88802008b02a9000028800c08001c11fad80813608003f50129848062084a701000050800c0801bc5002db88042089f93100002c8006311ab80024080085106176080960e61a400940801edd021c6c82c004d26c006c065464018ad7c46002a879cab000ae080727101b8cc80d23e27300070225150000e0a694c008208017c9134f108030,
  0x61548004403d0a0006407a598004402413000fa08004c7006a2c80e6080018500a730827408008711bbbf88162080021d08003b300978d004ecc4ae801560800313299c4c805008025d9017eb4803c07b71c001e0800b8d026c48802a201a3c002208042cb00ac5080741c78a80036097034018a2cd9d8007408010c9001f60803408019310034088072051e4c0036163158002c7977d0004e27651400120800eb15e4a10800a6240fc001e0900c0003832a1d000584b73e0000608007610bfc64802c08868c900007c80a80803bf5025d8c81cc080dfb70050dc80260800823002858801808031ed003fb88078080b2c7004d18807e08045490008b4816e0800d8101b01080a8336a4001240802fc3001c6880623f440c0142056790024c026dd8001e08ba940006086b4a3000090800608012b50079748018080afa3000bdc804a08004fd0087808034,
  0x800239029afc801a0803079015c68802408013eb005540806c3a51b80042cfbb94048c94c37c007696df2000868687bc017808003c708005570075e5000e080015d0118d880360800cb9004ab4804809446c00340d6554000608062a50287e880060f34ec00680c3c8c00b80a45d4013e0801145073410806e08a4bd300006480ca0801d3517472080020802acd0220fc8022068fe8002a082b540002080001108000e5158181004c080e1bb001a888038080480b016d68801c08016d30240c08026080201110d77c82b008018df25224c84d008045bb00251c80a808110c300259c806a444750003c05fce8004a91275400060801c99003f58809a081f83b0000cc80020800049354080808208006116c3aa48018117564002c0b8594003c082c7c000a0806caf006168800e9c139c000a439bd8000c08000bf05346080080802ecd0015d080160d87440012484d40000c,
  0x4a0f400102080026528ea2c8038aa095400061b00400046080a5110005048032039cd0006a0800cfb00a10480a40bd809500000482f221e2500002080035500de44800a080085d0070f88062c2218c00280f23f4001808171310000e4804e080079d623ec880480e59f8001a031b7c0136080049d01da188476080060d01f39c80180811e910031e4801802a41c00540821f71000ac4803a0fd5c00032720efc00540803b45002d4480580390cc00242627640264080894d0130748228080035500b364803c0800925002b748032080017502529880488706e8006a304314002008006b916a2848030ba550400280800b475940fc801e0809eb300151880260801ca30010ac80a0080fa130002ac802c08551c900014c80520c8b50000e08c9fc0042085980100007080120801a930008bc800608175f9001a6080420801741002b9c803c63e77400720d6a000022,
  0x84c73f0001048034080027705f2d4816e2f47800032b11d5c001e174860002802a3900014124a68006008056ff0099c8803c0548b0009c95940800160800dc70951cc80140393bc004e1425080058088745d000048802c07d300000608107e7001a3c801008013af08b6ec80b408000e5039a2c81167fb4400046023f94005c0801f971014d4805e2b6a4001100204e003460815b0b00033c80329e87b000f402248803b408000590800191515d61000c8d8b3800060807c7300192c802c0f6f4c004608357df000138806e08433ab000464801c05b464000c0861e430000e48024931194002a0803d9100087080502bacf00084180968001e080031d08007bb006db500580802b130148d4800e035860000609904ad000014805a0801a7b0056e080528de2740002080dd7d000cb8805409b2df100001081ec0c2a380252129eb4000a,
  0x800329005c8880187b0af80032080d1770005e4802208c58bb000090807a0800ae500823480240804ffd000dac806608004a36685a880466b8c2c00380874fc008e0bc07001ac08029a700081881a8035f580080085d68002a0bb102f000004803cb650f4002e08000d34d94c080ae0f3bdc0272122980006008010390efa408006020c9c001c04b4440020080024b026c8c8022081a501000eb8804a08008f5012e8480280571ec00a40317fc016e08004631e907080a20775c4021a080042d2cd4f8801a08000a708000bf3b7255001c08004a901b9fc803c08005bf8d2a9c8006080158f21ba78801e08040df01cf2c802489a0cc004e48d4b800300800c731105088572374194001208003d70c7c00802a05bdbc001e0805a5b0009d0804203ffd400160800d4f2604c0801292f52c0044081a55b00031c801606fa6801ce0e52b4000c04308c0038,
  0x800f0d01100480120800cfb735e4080309250e00002082f0e700014c807608010fd02da50800e092daf500004480420807163001c70803c08000bf0782a8807002d858000205606c06c00540340012080015b027790802a0804f3f013c1c80100f2b14002c0b21d4004c0e0994001423e91c00a0083f9d90000848020351e0c000a2c6550002008004810633b0804208a38e30000348006080ef4d0004a080280807fed011f70801208002f9037734801a0362380016084776700003c80620800337085f588072080ce7d0001c4804e03b128001201ad1c006403f42c00cc2633ac004e08027d10044e8815c080046900bcd082f40800709007488832a080085346c85481ca08075bb0009e080241914f8000a6a9074001e0802e25000af8805a086ca2b000024800ebb7378006409b430003205c714001e2fe43000b4023888000c08734c50001d08064,
  0x80cf9b0024c080120804a23022af4808c04db1c003a08004bd2cc310808c58f77802dc08003c70699408114083acf100017880d20651dc014a0803acd0009a080720800305be570c806c1ecd3c0012667780008808b093900003080060805f2702961c80840800b57019524800804fc54007002007c000c0263c400560802be700507880701e39180152080215b00076c805808003fd01dbbc802a0aef60001e1218e4001e0423d800360801ddb0015e4860c0801d8700bd84802605dbd800460800bcb001644802c080082309b174800601f018006408011d1001c2080022f980c001008012b30ef7e48056d0a21000181125e0004c08095210002e8815808001cd0879c8800c403e4000662ae38c001008046270023f4802ab524800008d7ac70000608076df0131d4806a082e11d0000f080140800295017bd8805e080285b0094a4818c0fce7c0018,
  0x8001f700b57c802809075e500003c809e080007108003a9028dd900c083358800e4089a2a1000070821608001eb080025f00ed35009463621c00ae3ca2c0006c07a268003008bc2b5000078805a0800a21003f84802a0800acf00288080920495bc002e2a8d0003800813747000a00800a03726c004a080023903a2f880060801e07000dfc803608022e100c82080180801ae3001f708096067fc400341ab8b4006608018d900bf708026080008914ee348004081052f0009fc80420800059a31448c02a08028bb02acfc802a040530001a08422c30003348276174170020290093c000e080586d00557080181dbde000e20dd2440050a9e0ec0006d4e870005e0864189000024802c1d07bc00162cc910000e1e4604007009068bf00003c80900937b9d00000c806020000059175ec80c00805beb00275480b60800b7b16d2b88058044208008a04b384004408023350234bc802e,
  0x8011fb02ac10801c08051890058088020c461980078b9f578015408005ab02ce2081ac08029c3078e7881b41127a000680813ccd00017080241b18c800183d2248009609a2dc00d6080ce15008d0080201e70c0003a08014a1044ff480b03ccb7400240807f130073fc822008402f1000234801807959c0008080038f04d68480401a1504003021c39c0146bf75a800be0800269080063d00672d002c6cd4d4003c1e3cac00760d63800032965b54004e08002651dde8080de069c44012a080094f2dfcf080544ab0f80186080253d03228c80b6080fde5000f708010080013702eef080680830cfd000220807e28283c002208e2b8900006080080ab070003a0806661010b6c800c080032b077fac80800800abd0c1f8483fa08013370059d080ce0290fc0040158e14000e080946d00375880060804dc9006a3c8046080103f339240803608042830090548008,
  0x800dcd001a8c803a080004725e2e880fc85c6b0021c08000710938888240080008b08000e301bb89033839f2f800a80339c8005208a384012e0354b8000a0800b29002dfc803215bea000240802ff9020968800c080037100b78080340a53180006080017b0aa94c8008088139b0000ec804656823000321a957c00c07c9cb4002860d434000c2114c401380811da700095480320bb5b00006321e8c008208004e1063240804a08070ed000394806a0809127004d58802c1a308001f2080143b000e5480dc114bf400ba0eb2f00038081088b000700802e28c134002c4d088400220809e3300265880020800c9106cee4820208001b1009c00805608060790033a480522a36f0000608009e300e514800c08001fd009f248054063084005a03b130002407fc38001e7eaa04002c32f0a4001cbc9cdc00a208007371489688074,
  0x803cf70033f0800c04fd5800140ce3b00018080049d218c60801820c53000241b7f78001c0771900020080005308000adcded71000ab8065c003204df68006c0899e510000e0802e0cef34000ed2bd2800460801f510016ec8024adca84001a062ea000780802b97000670805407308803240801607035080801e080078d00650c80781575c40012080045d0043308004bb7838009e080398302668c800c04085c00a64312c804e2080021d13f63c81060a42f8001a080caed00041c802208023270b6640804208000bf068f04800e0a30600034080a9df0045a88012ccc63c0012080009708001a5244b910014081b4cd0000c8806c0800cfb26c650800a0de054002c05f0fc001e08016930177f8804268ea2c0004080035f00ad6480144f742c000c080e0f9006b2480940555e4000655177800384f0dd800300800ffd002368801e,
  0x84b89b0001d4802caf9edc002e2ca9a8012628fcec000208029d5005c68801e0801541035ca48058098ae95000024806611ec800030c2bf20004e08277f3000834804a080024bc419f0805e8e2174000c45002400f011a15c01ec185c6400260ea538000c082b105000100802a08552d30002cc8058080413302de04801e056340024e080010f033e2c803a0800af1002fd08392080218501d3b4809008001af01e1248004020d8400240a75a4005693a79000300801a351dcfb0800608040a3000b3c80780439ac000c080025f008df4806c08704400180802e93006c44801c08001df08003b900b34d0054434a9c001208001f31343108038080010d04b080800673502c00060f7dc8003c9844f001180805aa1003fc081621f092c00360fccf0009c614a48004a084db8b00019480480800595119c5c80be08019db036858855803e9e8003c,
  0x313600028021ab000300801d231685108020025b500004c7d718001a080d4ab0034b4801ec431680064080017b0cb49080ae042804009c080004917fb8c803602a810002460ecb800080a857800760c40a4006674a7e000660b819400422b02f005ea0bf832f0000048132080069d0e04e8803402259000987d81c000409498c0001a08000890a11148042080062f072f388012080f35b0061cc80c4037614002608002590d87d080340802303000948803212fefc0022922680003241786c00040444fc00620801d2100dcf08118080000d2b52a0809e082f5bb00037c81560800c25044e58818001d4680060080032912d888803a099244900000c804802a33c00b69981b8006a0801733003e64805c2c4c64001c565944012e220c1801980811a550001588046080059f002f4c80720801c8d003d388006,
  0x8129d30026cc800a0801b23120cc0800835935000580800e5d0126008038ab15b000280818b29000240800602b9bc00300800923001dac801e08007e1002d1880200802cb301c6888016048984000808002dd00bcfc8022116aa8000ecdb6040040080775f00a1348048084e1030000cc801a0bc368000a08005db01881c803c0819e9100012c80a21302d8002410272000d80803c6b00d59080ba08004a3302244805c0807b5500112480a25824c0000abb845c00309d497c004e0800f594357b0802a08020c500285c806e0c1f0000e408a2c802e2080aed1005d0485643900dc0016080009709a380800c090a91d000018803008052610020588096d2a5b400360de510005a3693b4003808006fb007774801c080078d0301a4807e3a80d80026080232f001394801c080003d08000f129195500140800ffb0011e48052a1d52800300800779b066e880960813297000dd4800e,
  0x8031270071d0804a06a394002e08010870054c080540800b574137d8802a089148f00003c800219ae40002aa55da400303373dc0052080685d003ac8800e080138b002f14801006eafc00860801e07014fe08114036608003cd98b00001851af700046080976f00018c80720b1ea0000c0803071013758802408000670b6d00806c052fc80054080123100cd8081f4080013906d4d886900800955b9d84880d00a85e80018057e28002c08098e30048108010080006d08000832934910080256c70000a0985dc500000c801e080059903c360806e0a28bc002a0bcc30001c18ded8001a6016b400226f3f000098082ec490005b0801008000350a8ed0804e080463301a8148024080007f08003ad0c566500060802983048e40810e0810cb70001a48014c2679400340803109010c44804804f5e400e608029a10288c8803c080004704c3c08348082d55d00007085d008001bb080034703a5d1001e,
  0x8017b300f9d4815a1e025801a494fa70008c08191ad000ed880180803c1f004618801208008410033d4806a080d37b000e70803c1d8908000e0800f5b00377c80100803bcb017e7480509205e400e8057864017a1bb47800240801c450009f08044c082280064080008308000ad0458a100383f5db000b80801f9d001800830e08c37250000348006080208903e4b8801c4be520005a080c7bb001ee480024a940800302bb7a8002a0800a9900233c81120823bcd00009081dc08011450048f8825204d9b4005a02750000d0022f20003c080ca010002e88056084eb69000314802408097930008a4800a08004930037e08006080074b00dc1480080289dc002a0800bf50a95b0801c07eeb800241451d0008002573000060bfa56d00000480520800a3114d840813808003710139b080ba08186403fe0800bb90019a0823202a87c003c08000bf080010f26a0250020922a2c000a,
  0x8033cb0019b082121bda44005a9938f800580800f5b00ddb8814408f3e1d00006080c808092f3000df080286cc60000360805f95000da4800e0de7e8000c080018508002510829a101d29d8b7c013808002a100ed0c808a0800f0d07f78881348f2e70004808000970251c08070084c98b00006082ae30a7fc00460252780032274a2c000c0b255c002a080dbad000608804e1c7e2400a00475a4003c0803f910004ec802017ee740010080811d003fe4804205259002d8877cc0016002dc00003208177890004cc8028080079f00e37c80380971d91000014802a08030850490288034080002b2131e080302a57c0003e0821f73000404825208016c30935e08342151b9400b201cea800120802a55017c1c800c03d98c00200802ec3000b8c802e6fb6a000420a0b6c000e080364d00c7c08042080417b00796c8004080c37f003bf4802408027e3003abc8050,
  0x80010702934c83c0080109101e7bc80545009dc000e0800b7b02f7c8805a0812cdf00151480ca19cad000300810f69000cf0805608141d90003c48004080021d42e2a4800e08020270824808012623824003001fb340006232bb000f60803afd03ed14830a2f4ed000363feff400020828e71000880801808003010752f0808e08009890042cc802a77efe0006e080018d00a5f4801204c9a00054089f6250000e8804e02c23c0030086d3d900017c801c09f8f403544d0cc400ae0801feb001800803c080166d000dc88014080298f0196a08060a71ca00048080782b000290811e4427f400742847640028279a140056083dc790000508382457f14002408019fd0b289c802c080276d02386c80601080bc007209b6f8001e08d154001e048830001812280000108942a0002a0806d250003fc81160802ea30a9ea0803408016d902a4688084,
  0x2611c0018080143303527c80ae0639b0002e0803c53000fcc801408009eba91bfc80240804a1d00199c80360f3488000c08004fd01fcc080340800b8d00b448800c200c40004a0800e4b0170ec813628f74001c80810363000f90822208001cd02e20c80860846e0000640f13c0004080285d09fbc480300432fc0024080060d0b82e48014080068305212c800616a590006032e1f0004e0bbb7403a6080038b02f0b8800c0801ab101f2f0800608013ed0b8e8480782d92f4000e083b1e30000b8824a2291c40002054680002a080134300ca0c8060025ae400840812240100080378d0018fc80180804b3100852c80080802ccb006784804e082361500009880dc33d17000b6082426900008c80f480af54005001f28c001e08008a5afbbe0801e1298440076d9d17800300896e800a20b8b0c002408087b300c63c805c0802e1900071c81cc,
  0x80e40b0005a88018080a41d0004288070081ac990003488054080154100b3d0802682b434004e06236800360801b8300316c810c1a055c008008024430efa4c817e0800c315b186880321a27fc001e0809815000518800a08fd0d300002480440800665008944802a0443c80060062c98000408058f9006750808008002b3075ad08016080669700600c803008007b5047bbc81080983f40090937a1c011408008bd05b314806e080678500da508324080529700554880ae0800af35ce7cc8016270fc000080800773cc07d0813e28157c0022082d5950009f0800808805f9000020803c0c5618001c08005cf3b655080e40802bf300edd881aa080b821000b648062080078d135190803a08056170005648030080017b0558e480320d34f8000c08058a3019a008004100001f08000fb17b1b9001a1f39fc003a01c77001ce08000491593fc80300801369250f8c8252080003d1e6f30831e08042b5000474800c1aa4740020,
  0x808a85000b348006033540003009d0e0002a080022302a51c80723eefc800ba0802a010653c480b60287c8000a08030b905e05c8012081e4e50000f0803e084fc4001205eb500022080ac1b0002348024b49bdc00120804a8101f440802c1d0048018608012b520f5b480a209ef5e90000088010087bb8006803f6b8004e080850d00029c8082080a5dd0004c880060801d3f0049a48036080005313d610804408662570000288004b96700002401d26800480923e8006008010e70052c880666722940444080006d08001b7035575004201ddf000246efbc80014080a3db007ba0800ac0f54c0062080089b01eb4880fa1b7b84003e03ec08001008005db15b148800e080187f0807bc8012052d18004208000fb0800281027515003639b79800120804ab1022e5c800c0805cbd00041c803a07ad7800620814d850004b484f608039b3050268802a0800db70485948086,
  0x873e850000d883b60800b2908880480163c8bb0002a08068bd0064a48008030f5c00287d4eac0012095ec8005a4e06cc017c9ccd6402e608005cb20b5c080e608002d7025bd4807c4a42f4001e08012b904d64080141afc3800100800ab500ef88800203872c0016084633100004880560802b330008d4802a882898001c72a290000c080ba0d007a28810408125a10010708246080c4f700099480a8083c3cb000164801008655a500024c806617bc6800020f1724004602c238003c083592900006080240802615000be8800608000e908003a1011c1d000e033830008808001193b4ba0804a0800ffd0034ac80161f626000362d5274003601a4a8001eddafe4007a08002f50495e882500852a800b408008ad1edbf0811001f49002b808000fb08001330332c1018605003c009a080002b0d7400800608000e92fb8cc800c95e20c003894c8940010,
  0x80179b0954848072408450018c064c08027e080086902259481180823201000114800c08002ef01bd148050536f74001c0809af700a34481940800755051ee480d808006fb37142c80540810e890002cc801e08003354da5008046033a4400560caf280004356ac0001204392c0044080049d005a1c802a0802b8d02a44080fa08023bf00111c8026b6528000400800c837b60008042098694000613c89000120800ce56477cc804211dcd8000c08000fb046f50802c081dee70019e8804e0803701004cb485268a01b003b008011c301cab08028730bc0003c082157d0002e8800601e1a400142c329c001c08007ed01e06c800201fe28003c489fe000fc080157d2115b8800a081595b001efc801429c1440030080080f4d8a8c806c080091d01b28c800a10d5e0001e058ca400242599d4000812ef9c0010cb13840078049c74014a,
  0x8002ef02cec0801e0a8dcc007008003350e1f84807407831400e80800c5b05f51482ee08014e70031b0817a08254b100009c800608017ff1a1f90809e43d524005a7ccfa00042086ad400100dbbf4005a05cec8000808249d3000ae880520800329006114801e10273800260812f170011d4801208007eb9a12a8801e1b0bd400300d670c003608122e7000da0807e080151f0011b4811808003014cdf3482a2170e7000d030705000020800a3d0908a4807046efcc0032080b9ad0003088018052988000c08125f5003d40800a0807ed30167c4806801d804001c12aa040026080316700048880461edd0400f2080068300fe4881f6088dc170000548018094988d00000c81c42ed98400ae0802a6d0079a8807608009e3030a1480140bd94400060805d9501de18800408019db1ebdc080620827a9900008c8018164594001808012c10052ac8082080123107207880a2,
  0x801d090008e4801604d718000609412a500003c8036174420010a0864ef500008c810c0802c57012aa4801e4fa0b800025b8344003c080ffa900175c80be0808d85004380805c6d78a800060831cab00012480600836bef0000a480605883c400340801c09076d1c8078080e6cb0013a4804806c56401083a377c007a08fb10000c081d365000148801c080020b199b00805c08004a900abc8804c069f300002080285100b3ec8004080edfb0004a4800e15ea8800fc0800755013b5080dc2fa468014ca6fac000640800989377fe8848e042ae401900802ce9004c5c8014081a1e30000a480040800b65010674800808026dd0d136c80222a7398001a080042700d64c8016080658003241f284004e080e5a500011880121f0574000a081f8a90017a081924b74040012080a6c1000888803e08007e1054c7c808a081e955000448800c08003e50800617005411003c080236b001ec8803c,
  0x1fdd300014165878005259be0c0092cf0b60002a0802e37009a2480a02e6d640072080a021005e6880800f3f3800600807b3b007a68800a08068ff003b64802a0802479022740803e040f54001c0814ae9001194802010ad9400480b3af4024c08006a3066d2480941daccc033608000e5014850825eb21c1c002a825000002005f5c0002e10887c0018080153701c80c803c087e64f000054800c02cebc003208aa83300004080220a7394002011489c000c1c55a4004c08036530219fc808408019ab0017ac80780800107080011b04787500620807669009d90805a08055b100073c80a238349801a20801cc905d27c808c0822f09000164800c08000ef080028d0156bd00720800e0902db00805a6d88e406ee28d5b0000c080007108000fba93789005465cfd0006c484ed800020b6d7c001224cb500006ccec2c00520800d1f09f600803e,
  0x814d55000f248066113eb000a80805db901bcc0801e0807621005b74800e080690d000a58801e10ec04022848f32c02d6276550002239558c004245fb28005a08000b301692c807208002ab02ead0817c08c9480178080051bc780a8806298f264005408c966b00001c80280926761000024803c020acc011a0802f41001b0080329e612c000408004430a8b94807a13d26000a8afd630002201a2ec00bc0ddf540040080002f61c374800808065c50002b480100373a4002a06f270003e2f62cc00b4080091d01e47c81e6080070904ade080a014826000740809ef50008d8805e0802ba300471c80500239a400280e108400c208050ef0038c8811843c78800f0080010d01780882dc0800b2d062f40814408044a10164888038356be8002e068f4c002608d35650000208034b327e80054080094f004e3080440800abd0cda38801c,
  0x81e64d0002108068051880001c08005c9ca48388050080249b00d31880522a08f40006c515b8000c0db42000c81eaff0000a16793402ca0808eab000c18809c048b700018080035901c8c0800e08003a17588f4809a0800167514470801208268670005dc8002080165500ac48812a22c914005004f63c0172aa9010002a08028f7002f7c8030081073f0007bc801e0801ecb000f008018b76870001a4481bc00660e5370002a08004e125d89c8042080169f19179880529fc3b4001a08007cd2b2e208018094665f000010806c08001bb0800611016fa901f219897c0516140258007208002930ea91c8012080191b008600800a2edd9c000608016bd058fe0805c08001fd058a4880040245a000120801a2d178014801408047bf000d6c801008007b50f8004806006045c000808019a30fc124800c192be400461116c000320846d3b00010c803a080011908002b3016ed90006,
  0x8018d9267c44803a02a13800ce080b92f0048d480881b82bc02fa08036bb0021d88056088284f00002c85e208144ad0001888006080058100295480821000185016878803e68f0b400660a414000280996300006080808d00812480020a48600024065f0800280810dc5005568800e0449840016080004908000c506918100aa214ccc001e0f08f0001c080a59d0001c88008080011900d4088016080003d23159480500802a5f00866c80466de030003e08010c9042a6c801c68f5bc006e080032969854080160cde54000e0af7ab700000880840800eb100109080a808003370793a0855e08003b900cd2480ba0a17a21000010804215d1d402d003b24c008a0800e9b00a5f88012080025f028fb4801ccaaebc0014158e6c0040083e1a100024c803069ffb400120800623005610803c79cc68001e0840f1300041480020e1578000ab3a7a400664f75080024,
  0x80d95700045c840225dbe001746d14a80048080057705d558800e85e164000608010030077c0802808012fd0029108044080f341000188808e0800745abcbf48026d40b00009408005adb00ce8800e08791c0024080166d02bda4806c0d79140216151a50019808237c50008c080ca0814f450002dc803c080b46b000f84800808170e1001dec80280801b9d040d94800c080a057001e8480020800125075d4880e20d9c74029406ce1c028838952c0038af54b4001208163f9001f488012082db530003ac80463531a80026080050900406c80420ba038000608000531f08ec805e080279d000de08036080169f1510a48420080017f0bf1b4804230f750000e0336dc00060851d8000c0809e5300283080122fd6f40030080095f55b37c800c838d44002a0804eaf003580806608000c7080015b018ced001208040f902065080b208012c10e0de48044082ca8f00083c806a080a6490044d0801a,
  0x1c1c400e610f5b8013e08157a500028c80063148c0001008138eb0023a080120e8fec00420801b830578588006084e46300003c806808004ff00b5b4800a436968001e080548f00948c8012080011b369e88806c08003a1c8a690801e080b27b0080ac80180801505000f6c800e970f48002a080018d00966480f404278c0012080055d011868804201b54c00780801337000c2481460800edb0020688118054d980030c1a65800269ad3b405680803cb50005f480501ac4040082058968001a08004d50256348040080c205003bdc806219e0e0001e08b12a70000bc8064080c92f003234800220b888001805f338000408003d108004cd00552100b407a8380012084c96f00030c802caf1d4402f8cea99c003008a66c002408838fd000024804a08000b308002a1072d11004c08001df238ff88020a4f998005e080101f10eabc80448d82ac00b20801bc501c4d08036,
  0x808b1300038c8030abd3940052ce08680026082dee90006a482a60802acd003f1080105c2d7001f4027758004046bdc800481c4aa800080a5868001e08b36bf00002c80400723240084a7f69400c2080790100038080481789f000fc1c2ea800fa01d97c01880218ec009c082fdc100017c800a3b1ca8002c080115f007070802e08491170000b4800c0809025001254809e080306700226080280801f01000c308072080958900018c8092080158f00c0f881020bb5ebf0000048034080121f00506480d408065a5003fbc80280800241034a4c808a080f35b000e108014065ab8004808067df0015588076080092b07fc74801e6f3ab000260f66040400127824001e7c9ba80030080344501060880500806a4b0002a8802a219de400421e5650002a081fc270005b4812a073ae802fc0801edd1349f080d8080120d3a0e4080100eb4a00006,
  0x80109300753c81a4027444015c08153fd0000b48018024564001808026ef048e64800202f78801204fc8b8000c080137b001b80801e07a51c003609b12800300809af300aef8800a0806f11000684806208002092702e0805408001670108b8807607758c001a08043570024388082080155f0045fc8104080ade70063dc8048073c1c002a0800d131c8c888066080090505614c827409ffcc025a08338f300008080100800fd14772a080b4180000d14fc588008080112d024f98808208e114b00006c8032080a295006280802e08002590efacc8302080d8ad003e20807c239b98000c0801db30039308084080013d08001910c8f8900800800e6b003098800c082a5230001f0801c081794d00250880c203b8540022719af0001475a208001e080079d00613c8022040968000808001a50369e8802204fa340030080385f0068dc800202b1f000ba080111500b9b4800a08000591f0158801208054710004bc802c,
  0x800011080013d5afa5100980a97000052080350900057c8224080024b0656b4804e0801a6b03f098805e0800d21003b3480082b4f2c00121e2d2800ae080556f00121c801803d8dc01180800a993c0b4c80361a6ca000561cd2cc00100801583000d44801808007f7b89adc814411f7b401e8bed2b402dc66718400163a02d8000e3ddd14005a08003f5023338804808006850a016880220ac62c00120800e590e2620802408dbe80024081a2c9000210800e2ff584000a0800cb501f020806801c45000d80801b91196f6080ba01e754000404233c00780e3154000202ef90000a0800aab0014dc805c01f3b4004c080089b039aa4800601fbc0004208093dd00ac4480f808bd5c0042080025101b6b8806a080035902fe2c813405e9dc00fa0800e870020b8810808014a1003648808408008bf13b300800808001e70420b0806a08550a300027c8270,
  0x119afc0006081c7c9000f788104445390009a04ce9c0080080010701d74c801c999594007208003b9012c60801a15890c0022050958001408001e7080022d01984101fe0852cf300009480b4955034005e08008e90061e0820a06c53400a245a4b80174080002982f560801482a22800122c737c001023870400b408001510148748096080564d016b6080200800305011c60805203dd7c00440801a7b03596c808208013c311337080e64ab4ec0106116448000c080017f2eb780802607fa2c00060820755000cc8802ed95cb4007407aa94003a521c10001e080e2870017f4803808008150196fc800602f558002a0803577000e4480e429d93400e40800175012c04821408004d50459fc8072078dc800440bc740000c082de45000308801c0800049080014b07047100300474f000b41a7d68011a08018fd072abc804e08396970000788294,
  0x800dcd06c97c801008131990004d4806e50a9a0009c04238802160808d23000f9482ce08f60bf00006080260822f0700053c801c080116333b67c804a080037300ae9880760bb40400a4d2458c00101052ac009e0a6a98037e08107630003ec803403a734001e080044302605880060800493a91fdc8012085045300019880142405800070080003d080010d04e2a100200800fad003460809455462800fc080064701d340803008023830c13e080080800617097c90806408007bb00451880200800f9527fbc8800a0800df30038048020524fe4003c080470f000d9c803c080006b035edc802a0802275005710808808002870108608180085367d0000608126083e02f000504815803ac1c00e208026270008a080cc0802c57006528818215946c002808190a3001fbc8002626510003c0803dc100048881080828f3100015880180800ab500203880e8ab745801ac0800859004210805a0810963002d0480220800209007638802a,
  0x8321830000ac8028c3dc740026023050001c0872785000048805008253670000b88090071a68003008011391447b88048080017f01d6d8804c0808609000390804a0fedd4002add8aa8000a0801247006fb4848e08008270067e8805808003a9131fb8801408005fb053720800408059f3017d48806c080009d0201c0804ea5d65c003258e7c000ac0533b8006203d67c00480805f3b00bf54805408004a9173a7480360800607003d00801608150610005dc800e12e728003c2944c0019802c81000de080d5670005cc812a080017b01a700803e08098cf007234801208029030054e0805208005b308007d30032c502b215946802ee50d7ec0158028f9c001e09f039f000010801625f8b40002080014b210b2080100841a0b000240805408000490bb248801eae56c4009e095420001e2133c4001c080086903c6b4803802504c001208025ab0088a880421be354003c,
  0x806b05000fa0800c1ed6e80048d3e0b8006008000a707e6588048108c28008a078f64008408001330415c4801c080a03300cabc803611de58006808038dd00dbe880a0c2356800389ca61800124317bc003c0f7a3c001e0cb450004e08043c7001504800c08624c00064a65700004080959f00a9f8801e08000e302ed04800291be6800181000233007b28800c0800b2351a400804608000fb013ac4805c0825a0f0001248006080240b0be51080480800509004a6080ca021a2c00e4086326b00003c80fe08cc980040103488003e08000c713a54c805a33fce8004e084748300010c802e0802e5b00b460822a08005ad0393c4828e022570002e1e809400ae0801c990012d8819a080041b068044800a03f9f0006c0335b80002047fd4000a08010af3d1c4080c00804801001140806008004cf4693808120754140001e074814002c,
  0x34cc800260800aed00254c801c080023b6e256c805a2c6280002a08016eb0148448050049e14008a08002a101358880040313b0003608a30850000cc800202080000363119d4003a080005915cd2080300800e3b658740806808008dd05d77080106766500002050f2c00a60807fb500cd80804208051a70023c481b203e1c8052208031030225dc823208028d5058ad0801a080976f000424807207fca8004c083dfd50003c0808404c188000209a6c8900001c800a3e08e0002408001bb0270d8803e0800599003f74802a3804e8002e0802fdb08532c801208007270aff98807a08001070506cc8012030d1000363e93540024486724007008019510057e4808c08011ab0084bc807601c6080048080006b069258804e0d09a400541eb034002a08225d700027081080c47a002a00803cc7019e608366057c240156c7e648003e0800cb9012acc8006,
  0x80010f080040f02020100160441e40006024798009e676004001e091f0ff000010828c0801e8f002d788158642ed800363ecef4002208010510148f880a2080025f06a3a48036069b880264080013d080045502ac610366080125f0b84348018422c7c0012836f400038234670001805fce000c00801b59005720802412cb68001809e9680024024fe0003608147a100028c803a10ed800080080016102738080dc080a7e3001c9880500801b83071e58803a0800da332a14480b60800a39001928807c080028d00a4d080300800e9b00123080420804cf1005cdc802c066b14003a0df3e000cc0f0378006e11ffcc001ebcc8100094080e6e90006a8806e01d794000608024190d4f2080ac0723a80014492820007c0e5938042802c1880040080d559004728806e4007e4049812317c003c39b1ac002808033070067a48006,
  0x800b1101afd08014080079f9c54e8801610000295a81e48054088627f000054802008000a308001990298c5001807b4cc000608001c9391d68800a08006170086c480e4080004308001510c792d000608002dd032fd0803c0801e17000a988018080e0b90014888014b0c4200016dc8354000c080150501f47c801208021fb026c2880660804bdf02a9fc80240e5734002a08250b10002d0812602b86c012c0805c05015ffc802408003f53505d4800808013d9001c6c8042076b5000420800e1d024004800c08a35c0078b89e7c0580031344005a0800191022830817c0800f4d00fc5880040854100086161734005a08002b32002f08004197bc800260818b570000dc80120800ffd001538801825c318004608002c50121a480240824c1f0000e480380300f4002277aea0005c08005ab0171888054080229d003dc080723aebec004c081362700080480304e6dd40008080087101d0ec800404cf440026,
  0x102be00024080011908001990ce03900280901a7f00001880c2a191c401360800ab50067f880b4080074506021083021d6b1c0046459ae000120800c2f001b6c804408015b5006f8c80100803611005c7c803601b76800142978000046080850d001d7c800e476078004204c30400a00846cc002c01ea5403a8081306900122c80e840eb4c001409b829d0000148028080079f037e9c804806fd8c003e08044a500d9e8802208036ad01b84c804a0800d1f07bec0803a02772c000c1e5f9400380801445003f1c80043e2b9c003e3635c0002e0800095261984804a09d97cb000010807e45e6ec0072022b1002bc4ae8a80006080033d010be4800e3b03b0005a09d424043e149060028231fc24005802c31c000e01fa30007e6f787c002208077e10006f0800e0801525094bf480881c4f040036316bd80054,
  0x41144005208002f9082998800e024bfc00163a2b4000300800db70082e080140cc388005e01a394000604a6d0003e0808a8500161c80ac0801db7006f3c814072dc94007889864c00ac1b273c001208017f307a4f080ec083ece1000068807c0a66e0005008002e7080055700a8410120080015100c0808216ad3f1400880800dc9268644800808009eb004a8c807c08006df0090fc801e12b70000380800515795f70800a093254d00000c80542b2e64012840915c00c00800185035e6c80a808009230036948034085283500003c8002080160f06618880a008041150005b8800c8b9710004a467bdc0016081116d000690802a4898ac017a080009706db7882163c042c00960321300012093fcc011608025270094c0804804f5d00016081e7c001274c2e0001a080069d0038e4802891751400860810f190024b08030080438d0004108048,
  0x81ee1d001118804608001a344d174802ad822380006221c1c00260803d030010c080b80800a310050108294d9c1b8001a08005fb072a1c801e08003ad0045b8805408036f7029b708052082f425000054806e1f9bb0019e08000c108001a302abe5005a0800a7b003a60800c0802285002e188004a76d00001408006bb0a1de8801c0733e0006c08000713233b8807a0cbd5410000048550080037100510c8030040bb400620811fdd0002508118080018d03342080b4372ca801400201f800826b84ac00200e7f2c007808010e70030d4803008501470000948010039aec00148ac6bc005a08005270048c8803014c498008805b1e80014081a981000dd0801008005b3101430801a08001f307934c80221c1c280006085e45300021c802a080fe4b001398809865532800f0276e7802bc0836ea10001b0823075b650029202a81c001208000f1027ee8802a4652640014,
  0xdcbf88000cd8b38000240803eef01448880720800977006094803c04c01c00300800119019ebc801e0800a9f047b4080240803d4300e2888018bb7e18001208346670001048018129344008a15cbe000c4080003d0800593052f99000e0800c11072c4c801c080009d027114800264c28000940af1b800320811b2d00026c802a080dfd5000a60805a0814f15000c7c801608030e502c7c0800608163070000b480cc061b240024080a4ff00056480de080164f00172881fe5b7ea4054e0800049115580800c33b8b800120343dc00300806b9500025480160d27f80062080279500658c8028080048149209c807a0803d1f02aa308004080195101831880b015d58800cc08005d10105708024080fe9b000f28802208451250002048006238ea8003208021e50152d4800a08007c3017ca0800e468014001208026290024a0800608051c10026b480182b551400ac082457b0000848054553c5c0356,
  0xfd8a00004033738001a0800d3d0c3f1c8046080637d00529880383bd058000a080006527e4e480120800923007470812e08000830659148046a735c8003cb02a70000c0802485010f0880d869d848013808000251f18c8803e10091c00244ba16c004261a7d0008810ab800104080015100d3b886041da330002008514df000070800c080978001e080141b2c34448004d17aec000c081456f000294800e7b27a000c60849b070001ac804c0801b0500b634804a305fa8002808057d301468880127aad1400323af430001208000b56286dc806658c0a000307beec00046080618700077480060800ffd58dcb8805408005db008b8080aa080184900dff4809a1f2ac8006c08011ab0b3a608090080002905b200815c03f8e8011a083021b0001d485940a119c001a080794b001d988004ab4530006c0800f29074748801e0e0b8c0002,
  0x336d400d6021090000e08011d106a7ec80101b237c00064b31f8006808003fb017308804c0800241007a4080180814bf1000510806008057ef00207080c255169c00e2081ad49000198817a080499700066c84c208000a70800737015631006c080020901cff8808c03a5a0001e08001a50214cc802a055cd00036175cf4007c0800c4100d1f480142212040010068b4400080824cf10007c48012d54d500022c7a364005a2a25c80008089e78006408ffa00038722ad00004080043f02626880ce42f44c001e080269b06ce90802a08094a50024a480220800e9b038688804457e6500048080157f038ce08060137ea0023a0800d2b001acc81f8a8b30c04783b97540014080107903526c800c0801a3f0ed09480040807685000bc4800608030d1007b48806c0800679002d6080ba5afabc004a4308b8002e0800f5906531c80380816bf10006f48036,
  0x19f2b0005808003130800377022e0100020801993012dac8036080481900263080108c00d00056080a4d1009ac480040809ce300018c818640acd0036e0871cab00005c80be080539900376883540829803000210800e088369b0000f4806408045af004a048036080044f005e20805c0801e490f2bd8806008000a3179e1880d2080f42b00026c800a0800a39008bb0800eb4730c00220805e450066f0804808002e3022740801208091d900eea4801a29483800180342e8003608030df001fdc802e08013810018f0802a6dbfb4002c08135f500010c80d003ff6c00740e730401aa066298009c080013961d87086360804d81005a14801201a8a00016061b0c001e0806989001158802a3169a40114499a64009802213c00181d7154001008002931c302c801e08003df26f700800c08017d5002598805a200d240006080409100e9888002080835700053c801201f600006408001997305d880ce,
  0x8001e7094218801e080370306d314800601bfc0009c1dbcf8001408000350d7d2080a8080e4c70047b0820807ed80016a0801e8900364c80225e96c8002497a22000aac3fa3c00d00a86cc0096080003d580500808c11d4a80070080d261001068801e0ba75c002c080e761000194801c52c224002a02f478007e080006b08006ad0218f50086039160006a0806f4d00099c803c08001c908001cd04520502d201c8100024040a98005408001856a060080760800c6100387c805c17630c0030080213500f85c8046b586f0000c31cbd8001a08453a100032c804c080260b000e6481a008f4b6b0000148372081762d00012880580800089080034702d2590008080050b057448802e08002b303e43c8056081df5f0019a0806c6b9218001e0825dc90004fc801077d35400440800bcf4d8db480460e3b68004808004fd242a1880080800d031f118880100e83f8002a080217d010a7c804a,
  0x803871004488801a08013ed00f244801e1397780142080017500b88c84fe72b5c800260a62ec000c6d4df400588914d4000e080040976d348804e0802897017674803c7fa29c001e03699800480800f290047d8806a08011e70b7c548050080632f0004348054080356f001d448024080b6ed0016ac8018083d14001e5cf9d800168cc7b4000e2932f00066d82d04001209507330000208036080003b076eac805201c230009c03d42800204e2fa8001208001eb014e4c802a186e20001008013870261c080020ece64002a0aeb68001c08000130d2690808447a55802d85a336800fc8a310001c00801c2703a98080f80801069001f308088080101f35508080da0dd5dc01d4272eb401da08000e932a43080180804d5102fd408040080004908001bb1e00c1003008001a50baae080120c111c00240805045017b448008a96c24002e,
  0x80152500129482140800fa308f184801e08000c747b128803201fa44003c085d9fb00002c801801dc3c0040081273f00039c801a080025102abd8806423c40000380800e71542ed0805a67a01400180897537000034804601aca0001e03d43400980803ec3000a3c80180d0b5c001c0800dd503e3c4804e080006708001c904e1b1005408068ff001c6880e46339c0003c4748580098226d18042009f8f80208080028d30e7d8805408005090049e0808c08010a3001168815a0800581009dbc800c08097a5004a7c808a05fb680020080156700ddd880240498a000407972200026080007f08001af0af2bd008a0884c0007c2796480038082da430007788006a2c56c0060b4dafc0034080041b021744810e0800269017aa88084ddfe800090080002f055da0801808001d30c89d0808a08425ab00021c804401a45c00880801a2f00147c802c1caf54003c3ef9bc00a6,
  0x3e00d4001e0802b6d04d548809608034190029fc801008113bd0000fc802668f480002e13e57c00020801aad08eb208058280e3000140f0268002e784fbc005420670c001e082a24b00010880020803e6500283c801802e3dc003608012312b5ab880b408116a10002008024080da5900437880222965a400d40800f670cd0b4816c08122f90002f48026080193300839881ba05a864002c44585c006608009770147d080c608002e76a04ec81720800653025b6080b6a12c64007808018a70369d482160800751002098804c0800b1112b8808026080070900444480ba08008ad004540801c08003014b2028805ad44bc400560926980034080004392acc0800e0837aad0000d4801c080602f010f8c8080083307d00015482440800a490044ac8018b7f4d400541ba20c01400800065080009702fbdd020e08ae9a30000308108abd4a00024080ddc500028880ae0803c350139ec802aadbe48003e,
  0x1fab4002e05502000141e65d80010028b18001813c458007e0800cc75b962c801e0800e75008f70804408005bf4239c88004097f20004287ed540006080bb2d001dd0805408cbb3f0000188066081278b00030c804e0b01c0007eca983c00420801e4f001a408020068480004603f84c0398093dac022c08004d5072f8480480800599004ca4805a080191508e788802c08044450053b0801c059e08002014811800401e04680050325dc80022af244401322e51b001500803b030095d0800e07bc1c00061a3f78005a024604001203c1700030993ef0003a0801e95000c2481080808ed30017c4801257f378006216faa4020408035a100ec5c83be0806601002160800808007e105f05080e45d7178008824c0a80072080bd61000a7480cc04290c000608082090037b080243c0d68004a,
  0x8000117dbc6880ec1a753001c20eb7a400060804135018e0080541e7178004c02d240001e080229d0087848012083c419000060803008000651b3000803c01fc98000e08022f7006a3480220803c8901a3b880360805deb0026c4807a1e0cc8002e080074f00c77480c6080038f004320820c08103f9001e08819c0e361000182a3c600042080230300066c818c0b8ac4004a654490001ebc01f4004e080011b238a08805a0435dc01901068540042969900003c080ef950015a8804a121ffc000a12f060001a0297f4006626e760007008000df2ef80080b003ec2003180cb2f0019c081412b0009a880f80800443011be8800a080035f03d4dc806e16c498008e08013df390d748008080044502b73c819003c5dc00620817d2b00035880182620d8001c080000b1d11e0803c08002dd03649880da08006f10045d481c808629f50000348054,
  0x82a2770009a4800c08011a508b93c80060823c110001b8807608156050005f48038cc6844001208f128005a02b414000c04373c00220800137080015100ba790072080d0bd0023ac80080808b210005b480845fbf8400344c6a7c004a3e992000160e0664001208000a34f82d0810add90440060104e4c010c759f24002025d5dc072608023a700c0f8800a0803d19002094803c0800f4720e734803208062ff000848803a0c3f9c00480809c11008b74800c04da0c002402e0ec0014092ba250000448072080bdef000188803402b17000e6080810d0073348010111264003e0638d800f608120e9002b64802808004cd003fe4809805e4d4000a1c66c800260800b8964a114804c081c35b000d14800609b98800080800871041a58800c08039fb00e650800403229800ae0802d1f00cf84803808047cb0043cc81f245eba80102080033d01106c8016,
  0xe6f04009808008db009fc480040803fad001104821601f8c0016e177cfc00320ac280001c08002870118388020030758006a04644c009e0800d85057488800408002e3007b30808c3b25f8000a08203d100009c80020800dab00f4c080280814a950005d080720800a9fab7ac4800204cdd8002aaadca400a00819d870017948008426b8400e4d73ce4004841650401180802acd00e04c827e226c60013207b224017808001df04c89c802a08d387f0000188032080006d20ffb4801008005b30027e4805a036a8000a2080183b025404800e0801b650ae5e0801e080715901682c806c424274001e10d030007e08071db01371480a608017952c0028808c0546d000242a6598000a044994002605a748006a08002a5049ecc80380802e9302419481480800b2d24c6548312027c3002a60a03ad900000c811a0ed870002408008bd5de9b8803e,
  0xaf6bf400a6080fbb7001fe0804e08462d900045c80140801e8f000eb480ae1878800280192480004408001c108001f703d929001204af2c00540831dc005802c8bc0012082e68d000138800208007cf01df7480221c6050004202745c003008018c100411c80361dcdc0003208077ef0036bc802805f9dc00629357880022080036d007614802c080243d0019f483900b5c0c02b6080006d08000b305c0a101a40800647003bb8802649c2ac00160800dd3004aa080ae080035fcdc08c802a19299000200800a5700deb0805208000ef080028101140d005402dbc400320800251080094900694100060c4ba4001c08030e503d1dc801e0801951014ac0800207e424005e01db8000380a4bdcb000010802408010c9000de88076083244004a0324f80034085860006e677e1c00cc0800f6b65350480160800c2f00c6c0802a61f4ac007e080075701299081104d43b00256,
  0x80155f002da8800607503c001408007090043dc80040800119055554808408463f300003c803208000b3092b3080340800af10035b880920802ba501522480425a2c2000e2080c71900083481b01731b4000208456c50000388042080148d0010048094080059935b44c800208233b70000c882a60800dc9007b9482940c3bbc00d80825e0100025480127fc3c0003c07bf68003408001cd009120809c025c380054080179f130f808030321a20002a04674c0024080011992b0bc81d016e27400e4070124003a46b978002a0805123004014802608040b1000758803a0803095001d04801a05402000107425c0008a0824ecf0004bc80ccbc7fe4001208011c500d89080120800b3f11b1ac807a08000ef03b8a8800a8b66a40078bac69c00260800139080013d2e2de9005e09e9e8f00000c85f608035710007a080069ef5dc001c08006550682d4801257127800366fc1bc0050,
  0x8035090013ec800208011a51ba4f0805808041ef00078080180587d0001209462a9000024802408000fb344d0c800c05c9f400200800e95000fc4803c2dc71c001603d78800320277b400ae8120a800d804b69803880df488039e08028070033d4802e080040702fdf0801808018eb2188e08012080015d01e084804e7ee820001e130efc001408021dd01771480480800d550023fc811a08054d1011b78820e080026b13c5cc800804546400360802c0f0063a0801c08020b9008598800203283c000a0ada9000140d94a8006a46dbbc000c08008a558c62c801408d3537000014800a1000007d30680802a1e339c00129c9bb800aa23bcfc00be08004a913297880ae040ecc00a809b0ac000608004a300fa80806008009850026408080aa75c003ac273d3800440a97e0005834b4b0026608262c90008a4809c0800313d17a4c800a,
  0x8005090eee00803c035148002408006d900f840803c08002e302629880320b3ec400a2039da000220806cfd01f4ac8024173e1400020805a9500f89080ba08000fb43c3c4800408039ef0058ec8050723c04001ca756d401b6256e90040208008ef00af2c80060809e6f000b40801e080006d2262e480140800b1b9b7bfc802208006c5773658800682431c004e080076d060c30800e4fde2401fc1d75f400ea17fcb80008db5888001e0bf6059000004806caced2400364c575801025b885c00120804d9b00c49080580229e000140801eef009ae880600831e8005a0814999001904804608322c30000d880080813c5d00060880060803f7d00569c803c7aec9c008e1e80e8000201cf1c01145b01a402586cca1c00b409da0c002a09087d50000508034020b68000c0806f11002730806c796758000c0a32c00006,
  0x82e3490001988060a4c478000e080016700cf7c80300803bc00060816b83000fb080701ce2100012084576f00006c800c7c4f34000e083306500026880300d95c800a60806a2b0003b481320803bc30530b886984037980010080075164d8c8803801fd480006158524005e1e42600054080040712ebc8804a109c4c000a3f3b10015c0801327004e4880e63fa3cc0034cbe08c003c6387cc003005d084000e08004ff022d9080304e77b000240809ce300681880420c36f3700000480900805e730035e4807095676c0020311f2c00120e8ee000dc081fa1100106880904be7a8002c080553d0004f08112085a74f0000fc829c0801f91001b4480c6643d38028209111fd00001481620800185029c8080282eba500062a02c14005204fa280014081be5d0001a0806a08005fb15d4348008080ab0d000cd48034037104002a,
  0x801cb5002da8801a79ca8c0022033e400042035a54000c080c7570001a4800e084fc01000038800408002b302e380801808000fb080016f08bb31000208008ad194adc801067d61c0026080440903766080340a7aa8001208008db6c69cc800c08088a50029f48002235b38001020da980024080102b0017d080240814a4f0018d8806c0806ca90009308018082b337000180803c6b0718002a080062f28011c805a032700000606903c0048080033b08c8a4803e0392f8000406c8a0000208009fd00170c806408013070049d4803c08005bf005e74801863d2b400360270000078080f077001f5080420830d3f00006c8012083495d000048807e397464003e0840793000050801c12553805fc1b01c001bc085c58100003880d84459a8000408003d7004f5080060664a40032d6d9e0004054ebe000380801e3d04b050801c036be8001e01ad540042,
  0x82956100098480aa08016d30376e8802a080232f0067fc80c0080098f019c34803a08004a35a0e108002064cac004629da80009c0800301004ae880320800b47006c74802a0837ceb000410804022ec9000b00cd370007c08017b306ba1880380817c75002af880043f93c0000e08003370308d480ac0800ed153ecec807a08068d100a0b882ee08000b302ae5c82ee2d63a0037c029e08001401be00000a0442d40012080a7fb00ba7880240801181083e8080200800a850015408030080c133000920802a20c344001608403ab000120800c095e95d0000188018080038b0c21d88090575a780038080051b03ff5880160807e7300acbc805008030bf01c8f480120826f330003f8804208007131352d48006064b68003c225f10000401ea6800380800047080011505a84900840800257080028d008f3100280808ec70018c08524080062334e058854001f6d80012080107908b6b4803a0800bdd00c2a080201b9d600034,
  0x80276d03599880360800065068dec80ca04d868003608013570027fc80e6080094300466080ac08003474f189881f408003590190a080340800397026a18801a09ac6c007ca9998c000208037a3040168801808002830072688088080b7910013f8803008003df59b8a880320793cc003a08077a7000ff08048080658f010140821808073f30008f0800a06029400a408136e50009d4804c083990700036c8086047830037c0628c800420f137400020933b1d00001080a803a340001e09ac54002a06af30002808078850008a0800c1e5cb80054080f865000120800e028b4400a2233bc0003c0802ce900161880540817eb50010a0800420bd880084080767300b970821008002337013d08150b9be30001a1a522c004ea0f300000c080011b01a5a880d208046430015d482760208a8003a0801c730029dc8002bf76e00010080109d0099c080540804ce10062888036,
  0xc5678800160803059057f3c801a201278000401d730001808004e1023b8080e023d4c000e206188400b60bfdb000460800c25849cfc8278080df2b000754802e08641800a208002810e552480a20510f000c8080020b00b7a080480801e1709e450801c0b0448000c080008b0258c0803c08000c108002c50c9d69004208002ef016a1c804a0801517042790807e36ff4c003008154fd0004e48082102db0002a0800b11007bfc80aa7c1c0802080800a13a3063881f4054b5000180800d8102b10080540908980034086c1d50000f0801e080033d54f72c800c087e64006c08039dd075e04804e08049970003a881260800f5b001764806208042dd03bc18813008001010471d8802c08059450003a0800c080051519d9f8806408003f500bb80806808279050004908004c63348000e2877ac0048080a3a9005044809a083b6bf00010880c2080cac30097b4819824352402bc080017f02e5cc8062,
  0x1bff000260801b3b001bbc800c080032b00bbfc802a04dcc80088087880b000078806e10052c002a08018d70088e8801608032ed08d7ec8006080042d4b3fc080320704a40052080156503886880085572d8001e0805777003b7480040ee59c0018080004708a9b4803c08019330028d480207f4dec001215930800460802dd301668c803614f8e0000c08000e90187c880303b79d8001279476c009045e1b4001a042b3000760cc30c0060a54a7c001a080055d003f7080343f68b8000608177b300015c81440801127048d7480c60800287119388814a08002938ae88c81a4080011923ff6483f20366c8004670155c000c08001510151a4800627bfb8000e08095810080b4800c37e50c00063463b80090045e780046bd43ec008001b344000a098838005c0d432001d408006ad004e5880d80810df500195881f8,
  0x80033b0b22c0800c0b2cc800b69600d4004c651b9400c0080064701c674808008000b3080013301edcd0024080023b080031300764d00b80800c911004c4810a08001fd016888810c0801c8b00444080c067ddc0005a6f49bc004402474c001208000672f06208414ad69180046080002508006a10b553d003608001f70f95408056080b2bd00987480f4080058f7db854808658c2a0003c080026b29d1a8800a080014b080017b00da7d0024080468b036e1c801a080560f01352880720800e59029cec81860801993009a788072080008908001cd03a4fd00605d8bb400f64797680004080123104b27080240c2a180006d32e940026080004f10a8708046353994009c0ab42c001808005db0152c48018173334000c080338300f174804e0800ed10083288012082065d000ce4804808033d300c4ec812208017e1026fe0867e348ddc00f0105634004c083941f00056480141c0624001608006230033a8804e2a07ec0066,
  0x4aace801140c4540005e1c6bcc00c80812e4700262c802255a5b00066080024b5cdf3c810403b434001c0802e9d07f43481640bb5f07000004802e08001cd99cf00801208028bd049cd4800c0398dc0072080037701452080420802a65000b7c800208008f9476c0880ac0800dcd0576008038057850003002509000161371e4016a40c39000600c49d0020a08003fd27c194822e080020904b70080a608117ad000534801a9f7b80002a0b13c402bc02bd3400141dba5400ca08013d9000e58801e08000e50cbe8c8060089384d0000b480660800ab5136e908044034fa8002209f1c1100000c80360a8648000e6cc5a400ee0807000014080029500f0c880d608833ff0000548026195ee001f217c6a403ba4533680078085028b00003880040804e67000510800608934b70000e4804208008c368c40080140812ccb00165880b40802a130005f08058,
  0x807fb500a26c817002c944016c04bd8c002a08208c9000ab0804208008dd0ce9dc800205e2e8002a0801ab9000944806a080001d08000292916c1000e05cfcc009a01c0b000020800d2d02f65c801ea446b00066080f5f900011c800c02d224011408016cf008d7c855e0800d8500b55880220800dc901bb1c802a0803925052ad08018080019102b32080181000025d3ffb080140800a7bb6bc48801e6db98c004001a4fc006c08004d5005f6480a2160e3000aa0801c13066214807608001eb08002c5013651008a0800a7f041ff480021ff2e800462a0684001e3fb3d00012080eb810011c48002121da8000a08661ff00003c800c0810c5b0000fc80c83607b401840742d400b60814b87000428800c531020009c048418002808019510045d880140800445027b508028b728200066057ce40008091294020a080431f00f2f0835e080038b07ec6c80d8c6807c000e,
  0x8002510b657c80cc08822c008a0800493237d008180080008910c400804e71d814005a081698700017080585cb200000cd8f738001e08058bd0023c480de08307c10000908006184e6c00360800bf56a56d880b008008230053488070089b1fd00001880120f945c005a08002ab00852080a82a3c900038080137b007820841408026f5085e3880100681a8003c08002690061e08026035a940052080024b011cd0807ea3391400203b34c4001c080221b050604806c1de77c000e080235900e18880460801273003eac81a06077ec00160801583131af080080800e95016b808010080b2630002a0805408001eb213af8806808049e1006328801c1d76300030080008301b630802035c690001e8030a4000a080010153fac080020820e0d000b24807009b90d700000c80540ef94c0090080049d252b1c845c08002ab00bd6c804a0b77051000008804c0962361000030803c489bb800de,
  0x806f7d00222c803c0a97d8d00000c8024080867d00c06c8030080683f0005c480487799940134080037301145c83ea0802b5503ac0080c602eaec000c1097e40012083b89f0000e8800c080007f01f720803a8f2914006608000c59688e08008080319101efb0805a080824f0005ec8018b89784002808000ad0ab38480065928f000c808518e1000200804808070570007d0807c39a0980054080020900c330801e063564003e0800d8105741880280505c8000cc55230031405fb1801020800bcf8144b4819608013ed001b1881ac1fb400000c07d878002e080015b01a16c805a56b968000c080013d2c34c0806c080116919c5a88036080a76f005db48086080026901ebf0807c08a141d000018802008007db001d18800a59fd0c003c080595700044480260802c570021e0803409bcc43000018806c08006a300336080f2051a3c006a0800ddb1a290881d00800d210474e88190098fbfb00001880fe,
  0x825ea30000d8809008001372fef38c00e0800b5117d3f480589e181c007a0800059033488800a23ad2c001e05563801320965c5300000c812c0802a8b00539480240801945000ffc801e080004f08000590f3289003c022d40015208290c001021d7c400de08000f103e1c080b4020238004e51d65c00020800373007e6880484f4b58001c0d8f90005408004e107e9d8802c092370d00001080780826c29000080801e06f364003c08018f5239c6c80f61da9e0021c080083f004dd88088080085114e7b88026771ea40394081c4270000cc80424edc2001a40802527000618803210b224000409c21c005601c84000300802b4f0012e0800a0800ad90144848084c969cc000862786c002e0803143002088801a080262900dcdc801208000b508003350b2401009a5f7984002a99850800cc03456001321db8b4006e05c2a0028e08007370103cc804c,
  0xa22bc00cc03163400e80b3f4c003c08000ef02010c802a0805c8003e3ddc9c004c0c17640054080009705ed7c826a053bf8001408023030008f0803a080040705132480c6074bb001c20836eff00036c8126080c4a50030608078101f700002080017f01f664803c3a300c003c9b4c4400063241f00124036b88007e02b5b40122080086900341880a208004c745e764800c02297c000c02663c0012099c10001c0800c4100f618802016e3f8001608cbcd5000024807408005f30029548456a432d801da0d6d3c001c4073640026046d20001c0875c890000a8800c08006ad2de1f080840800649023e68803008044090504d8804836d8a800140804f25003850808a1650bc00121beb7800401a8398000c082f6830000608032080387105059483060800a8501dcb08024095c48001003b8080090,
  0x133ad800600aa678007858f0d802b0024918022e0800a992b3c5c81740808e91000c0c800c0811b81001bfc80440800301c5405c804808000e9018e54800a08012730ed36080680807db70006b08022080159700abb480800236cc0046080002b6507c0808a0802beb00420c8020080020b51feb4800c01da6400100801073027edc8002055910008a0802fe7003464801e08c4b61000020800c0e34b8003608004e100cbbc80640802029000984806c080368f002c7c80c8af8b3c003c0803085038474802a080082301fbe080300800551175100809c088593100008880481eeb78000a1c02b40008098c5400420fcaf000600695500028080d157001680820002588003e8080467b00225080240802a730272e8803808188950004b8808a08324170000ac802408169e70002548156571cf0001608018670059dc800202e4c0005a080021d0567c4800a0208680026080188f00124c8048,
  0x1c7d50004c0801381026e0880080846fe7000098804c0800359dab7d081080d4b800510daaba0006202e33400340800d8d00381c800e08003d701557880420803b590007ac817208728ed000090802c0801127005288801e0da5dc003c08000f101ba3c802e080003b0800511054c790054080189b055ce0804a5f9e1c0030083cd8d00017c801e07d9b00036080b5af002e6c806a08001af29f4f080b4080264b07d988816801ed98003e76931c011a084edb70002c8809408000a30da5e081b808005d500499080340c84a800da0d4d7c02380251ac0032080094d035d4080400801a11001bc0821006d32000260810dd1000e9c803008005958084bc800a080a2a90002a08074058f5800222a0f9c005c08dd7bf000014813e1a4e00000408f928003009bc58001e62be0c00120800dcd0017588038080025703fa7880ee080457700162c81b07484dc000e08002330c20f0803c,
  0x3271c00e403ad6c004c37b714005608097f7000c08803408028f7014880807e0800071080060d0450e5009008208250006e480061016280078ba93d8000617fd2400080801357000d3c80120802c3900782880300804fbb00068880060734a40042364958003c032b40002a1f29740178082d81d000ad48006035190003668484c0042029580003c082719f00013880260817e25000d048028080009d028a348024080b9ef006dbc814a08003ad01179081260805a77006fe480301f24bc003e0802353002f18801630315c010e082c32f00006084647f542800d81b0b1800066c5c8c0022080181d042d6880680e9fd800702b9d2800b6083337d00009480300a229c00127a71a8006a08002e73e96ac801e0805a5b01762881040801d350126208010080018507a580805a081d6f90000b4802a0800f311e3b588056080f8590015bc807c08049730359f48002,
  0x8093ef00542882e6c143f4004e08001c1021cc0807e54882c0072080059f2436608062080a2f700b11c815c01f154000c080074f3a07b4808202faa8000e059ec400603cd214002808036530039e48044091a6c0064080dcbd00069c806008038e1010a64800e02e070002a08cbc2f00001484600daf34012e056f00003412c318003008000a717a168805a0804325016e9c801208005cb004920808625b7cc000431ed74000c0f3e1c00120801a8901dcd08020086f65b0000508022080011532a6e48038774674004608042050019508020083386b000490817e080c93d00018c813e30ab48009608018eb208d94801a08010b10f1f4880661dee4400227f7f58004401a420002a0805d19000cdc81500d39dc008e0801ee300255081f40798c8003c080340f00a31080880805419005ee080206276e00040033060000e08006c5003af48048,
  0x8005e705a52c809c139e0400f06efbe40034087026d0001a4805408002dd025f5c8018085fb4b00015c80740801f0100bb2480a808169030001dc8010080050308a6fc80cc0737dc000808010af026c8c809a25b8d000300d2450005a08e9ec001a0801fe100153880420c931c00720801727000e20802a0800347032a6480540801b550130e48612080835100368080842b4b480016480e4c00120800f431c7c58801208283370007d4803c382f2c00180808cb10028ec804272868800b46fb370013a0633c40028080811d000714810a35a988013c080060d006de0800808013ff04591080060301840004080035b11a72c800808020110011bc8016472bc00048080c09100081080447ee768020eabbf7c005c07867c02387a0b140038080410b0007fc8060a8ec9c0070081b9bb00066c812007c164003626ec98002608129e3000e54805a,
  0x80046907d0c080100802ff500d92080384716d001f216069c0034080023b14a4a4801214c64000120800c891012ec8032aa84f800540a70595000010803c079708000a080346306225c8012be962000aa080277305095c803408000676dd7548036032d78001e08035330006e48018083600d0002048008080a23100382c801e2bc780000a0800493008a8480de08011a7091470823008412930000708118274860039e080d9730006c48220080019106ab3c8006080098900c018802a12429c0012087de000742d7318003c32edc0001c080552b0014b8801a2ec3940016080026b0070f8800e0800c5b016c8480720803e0900dac880ba33e684009019930c000a99ac80005608001fd00b4ac8018080568900032c802e0800b6f00f5888042080b1dd001f2c803008022e501c95c807e364c98033012d9c8019a08010f300178480120f9250004018819000aa,
  0x71744002a088f1800580808bd5000978800e02fb6c001608e54ad000030807e15462c000e0800cbb4ec3c880d8080078d0094e8801c04f170001808019491732e080f0bae340003808010c9009a708124080044300877880c20800b29086e9485104ad5e400c0593414000aa02f9000123870fc003606e7c0006808000c501d0f0806408009d9018a98806808040a901de18803c0b116000100800047080013d0aa041005a080612d0014f480a2080275f0066a8800208400070001948028022a6400440800137041d5c802808007510211ec815e1800007827da080c0080062f0b6a2080d2088252900005c803a046a2800982fe76800702263f800065ec6440048080da0f001b0c800c0e8e6c00240800755002f1c802c0804c2d00092c801c08008f50075b4803007b69c042808022ed004864827008871f700007c80041ac844002a0802653024b40805408183b9000378802c,
  0x801021001c3c804820fda4003c2028ac0018192b540040080153d26f16c8026097ba5f000028801208eebc500001c8010080095505a66c801a0f4ba000280800017080004f0aa551001e0802da900120c80480800fbb0020ac80f0361854001a9aeb30002808000fb077ee080140801b7f0054988016080576101b60c800e085e96d0000708046080094f06a16480740800a6704fa24819e0800265080052f006881031e08f86d700004c822e080010f08004930385b901543af5c000a80807beb018090807e08016090518f4801e9173b8000825368800425371340046052188006e080a4750008e4801098ce4400ce08067df0019008036840a04000601cd1800400800e093173b8800e0829b8100016c8052080022d0798d880660802a01002fc480960821cc100009080f20bbd4a300000480e2068da80350045d48001008211c10001f8803008001f329374880240800209014040801e458ba4019a0850405000170805a,
  0xaed1c400060817161001ba88002321d5400060823bf1000448800605a31c00820438a800360800313080acc8032577838009c084cd9b0001c0806c08000e909c20880062a4fb400ac084ba8b00003c803c0806c7d00021c802a08000832cf1d881f41255d006be09393c00ae0b08c80044b33ad0000a08bad190000b4800808022e1006ba48046084166f0000c0801a198c2c0012035d9800700809557000948803204678c0046080003505cbc880689ccd78003605d25c006008c0bc001e080058f20d6a0800c08001c101bff8800a080037707c434803c442adc000c0800fd900231c803e0803aa502bf18807c0802c09000cf0805411f718017408028d902aa208708709d700008080048b004d00801051cae00020080025f3c2da0800408e8cc3000018800e037ffc000643165000125ae93c004608001f700b340820408007550ddb38800e,
  0x8dfb80004080328d000c60800e0801675000fc48010037704004421373c0010080038f01080c800e080609d001a60801c08156d7000bb88108446c5802a80d7098001c08006df0a48b0808003601000120b6f2c0022080384b00121883781fc458013e0801181017454801ac02938002408005650521c080301132a000100817ae900084080aa08000c5772afc80e20208c800e408011fb0347a0800e080275f06c244805a0808ce300b8d08024209cf8002a08000bf08001bb184a0d001c07f6ec0038535f0400540802a55001e5c804008004b10133748030089f1c00261833f80028085ca3b0000a8800246d08400520800e71003f008074082b67f00005880b4055e70021608098fb000ecc80840bca9a9000004841e080006b0ba0c08090080410b00306080602197e0004a32cf14004c080063d02f4e4800c0486fc004a821db8000602051c0004,
  0x17cee0005008063410008008004da4a6800129b5f140014069e24001e08002f5090790801808001f33b62408042080088364baf48130a31ff4000e040b4000340800b99b0b3c8800e28460c0054081cde70007dc818601aac8005a065cbc00400800035ba57cc82c608015370051e880dc031710020003e270001c29a6180020080033d4909b8802205cc7c00f07a6e7400560804b070013e8805408028bd002060802e082ea330007ec8014082515f0000a48004080009503b9dc80b4189c6c003608012fd0d1f40803046e0600032164824000408117ef00024c80bc0c653f500000482220800d0f035fa8817e1e3c3c005a08018ad01d8f8814c08011f515311080240801a69000d28829a62f864009a12114000a40802333000f9880c4081330100045080724bdbe4000c080370103723c80120814e13000150804208006fb017814800645864000ec,
  0x3a808001c080006b058830800c161208001208002a106eff4800c08006f705ce14815c080006725c89c8024082247700006c8054081ded30008648050591284002a0800517071440808a05302400a6099420001e08098f9004fbc805a8af09000a42b58c8003c0807aa100bbf080280a4ca0004e080033705157c80360817429000798802605ee2c0034084531300033c803c43f41c0012090904500001880124ee5bc006e0dfa480076080ae2300060c800208ceed9000028804e089306d00001c800a0a55b800240800d7901182080440b135800b4080025120f1b08160bab7300104131f980010033d380048080a7ed000c78802a28abbc010e8743c8054c03edf00048080cec90035a080800802ce9000e608054c584f800a8080470500c5988012281a0400340800aa9038ab4800805210c004802f3ec00280f11c40006,
  0x22c3800ba08005290482f48060080129702eb54801a08000fb1059a080a80800409006d7080ba080205f00631c8030080079f00bcec803a0800d4f661db88018c7b73800780803f0b00eb3880240800f59041fa080140800125080032b06b829001621884400062136c0000c08b1677000078805008047e1000d48800c039bf002c40238e8026a739834003408006bb002cc48020080afd50007cc8052091045b00001880240bce8000a2176bec00300800d3d0021fc800e02d040006004060000a00800199014dc0800c080004313108880960435cc001405020c000a1c8e400080148ac0000a080011b26415c802a081dba3000318802008005d10074988036159ea4021c30fd1c027c0800b57017be4836608006490426b0803c0b4d25b00000880100800b5d018768803e080aceb001c9c801008020e7003a14802c08030bf00142c803408005d507d9948024089d71100003c80120804ab10260d08074,
  0x8b9c0003c08000bf1c6628801c08000970210f080840800565099a9880540800ed10013e080a413758801120804c8d0049ec81ce08005930952088180080028704f75882ac08001854dd900828808002cf09cbd080022c698400120802ff502a148805a080159b003b748018081564f001d84802408009ef007db480120801777026a2880464cc044003213b5f80024080413b0070c0807e0aa8fc0016ba6138004e0803853026dcc801e0891c0002c0828fed00029882d008021c103f08880180314c80016080008b025d64800c2111040006863bf800ce08059f300040c829419f6e40312089f32f0000a080a87a4110005218018c004e0800f4d01a0d0802a20e644005408003a978c56480240800ef93549548036080003d45ba60800e08014711893448010b0039400961f3f080060099f4800a2313644002a0801b2f019920803c054be800060800f3106c00c802a,
  0x80f403000f7880660d1d0c008401ca04033009062d900003c8008080014b080022d04724d000c1cc8ac00122c4ab800240808365003100801209a42c006c08000ad01d164802211c040010808007ed0092d082cc0466a8006a4f520400d408003770d58248064080015d02b6d480420800f25001650808c08040a3003ec8802e0b43cc006008611e700003c800e080014b0b8000801008044f90319208026080be9300223c80ae7c68b800be080003508002dd19e86502360800293080061f009cd101080640c0001008009050e4c60804a055c0400b2080026508003970119b9000c8b39b000300805399013fb080861bd78400600802a2f00751c804808032b7000a54804c056ed4003e08001c9080028100e9c1001e0451dc00dc1ddbac00ea0808329000948807808041110006d8801e0234cc000608205570003c0801e04ccd4000e0813db30024f880040800e091894e0806e0829a970002d480886204fc001a,
  0x8125cb001d34800208000890483a0800c080009d10151880280804e5300e568806008008212b4748803801bd4800060800503014e4c803c09ff58900001480520800419065fa080320842efb000094801021c9b400e60801b4110a990823e0576e400840722dc00e6081b00500184080a80803419057910847a0804d6b000df4804808075bb01be54801c081959d0007a4801411189c0006080010711e780801208111fd001ab4807008010e7001f5c8006193e30000c083044f0000d880a80801ec70462a8805a0800dc771424c800808045c70275bc8126a81828010202acc401f81e425c00040289bc002a31a178006609f16d100000c802403306c005a08002a501926080ea0aa5bcd00000c807a1510180010a61f580048082d60d00037882a669201c00cc08012cd03dd34801a998db00054ad1958002408000613ec1a080122c576c001e08154b5000100816c2ac0180030,
  0x80082700546c80027770680064080465d000b4080180804fff01d0d080120817ffb00048c80c808553090001c481f20800f2507aff8806c8a0aa000044256880026080155f00701c82c80800b51454734801208000b50390a8808a0998ac001403ee9c002e0800071659d008024080af9f0075a8800c79686000560bcc8400840805b7901087483526739c801b209e894007c0881f3b0000cc80020800709024bf880300a7ae80004083898f000180801260bdb4004e26e740003c0805afb000288801e08005cf0052ec806e0847717000170800a08014d50fc98480b414c16c002a14f46000020b158400a00800cf704aafc8006080033d0335d0802c05bdc8004c06426000e0030220024a938d54001808002954a5adc80020800371042b388018080229d0007e884e42d1c20008008001c10aa86080047b3468002a0813c6900011480560801d3511d988803a,
  0x8335680038148d78001e087d5e50000ec80420803fad009f8880521338e4003c082701d00066c80247a33f40014080058106c5bc800c0803925004394800a080a22f00582080082ba330000a0c29c4007408165c7000464804c080158f0422ac85c67a119000240800827043d38801c06b8b00042029a0c00ba0800397193f68803c0804fa5006000801a1b2bdc003c0a71340070169f8c003c34794c002a1e60d8003c08016190314d080c808001c9080021d014361000654bc44004e64100800488b62f800fa0800b1104aa9c80aa08009d91a5360803421340800500807bf100d438813208000b50c3ed48252161290017808070c70002a08344706d080058080059f4297688080d72f580034080028d03378080080806e7b00edd080220803631012ef4801208009a900c70880121b6a5c00122964c0000e0803f590495dc802e080287501ecd8801e,
  0x8e5028002e037d3400360d1b80004ac7567c002e1fc53000ae13959c0048167d6c000e080052700564880100801d71002d7880320805a85002a1c8034160a4c00d8080b28b00060c80500301f40108080025f00a09481a40816ceb000d9c813e08000531faf18822e2e1024002208000fb486588804e208d340096080166d0020d0801e01fbe4003c64538400260dd6f0000a0806d39003684803c080026b080038f0081e5000208001f3024b80803a0806d73000fe48050037f4c001601c5c002dc080019107ac2881280564b800822ce014005a0800517005580802c081367900018880c00811813000128809a0805093000abc8042080016704e990806e02f524002208358330002108018101a60004408025f70a28c8809a08073bd0148ec803846729c03040800c6d00857480da0800167080026505bf19001808093c7001e888040,
]

theorem S0 : RSFrame.seg 52999989000000 52999989998120 0x410400000111541114000555541450414451454411555555451044555455511455554411554515411515555555511455455551505510555550455541555451555551551155555554555555555551555555555555555454555455555555555455515555455555555455555555554555555551455555455555555454555551555555555555455555555555555551551555555555555555555455555555555551555554551555555555555555555551555555515555555555555555555551555554555555555555555555555555555555555555455555554555555555515555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555555551555555555555555555555555515555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999988991808 0x0 D0 7642 = true := by decide +kernel

theorem F : RSFrame.finOK 52999989000000 52999990000000 52999989998120 0x410400000111541114000555541450414451454411555555451044555455511455554411554515411515555555511455455551505510555550455541555451555551551155555554555555555551555555555555555454555455555555555455515555455555555455555555554555555551455555455555555454555551555555555555455555555555555551551555555555555555555455555555555551555554551555555555555555555551555555515555555555555555555551555554555555555555555555555555555555555555455555554555555555515555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555555551555555555555555555555555515555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999989 * 1000000 ≤ n → n < 52999990 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999989000000 52999988991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999989 <= b) (hhi : b < 52999990) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999989 52999990 RSData.cov b hb hlo hhi
