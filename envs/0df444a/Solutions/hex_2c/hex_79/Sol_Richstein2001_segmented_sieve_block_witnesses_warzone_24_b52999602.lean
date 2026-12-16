-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999602
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:19.092126+00:00
-- url     : https://prove2.me/submissions/2a6400f3-f291-4dea-810b-4cdc987d1a0f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999602. Every even n in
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
  0x58830c00060800a49003bd08024080028d00ccd8801e0801025001734800e08017f300ff70802209cd14002a0805171004218805480b4d0004408002c5050d88808411b82000180800293080042d009671002a080151f1c339c801208006a30149788016081a35700012c80b6088bb110000208006080490d019dcc8016d16118004a1b0b8c001e080166f002ab8806a080015b06d1dc82a8309b5c04cc0cb364023c0661fc003c05dfd4000c448a4400060802b130022e88006080ff7f00013c80220800551121548804212e82c00140802b6d007eec8058d055dc0008565aa40040658e9c001208000e90f11e8803c0800b9b141b1080084c7a2000820808d910092f4800e08000df04354080283166b0000802a2e0001612686400301defbc002013a8040004081d14001a0aae4d900000880122dfaf4004c638ba4005a08006fdb2fe189638,
  0x80015b01484083de08014330166dc804208015c50086808004080003d2057e880660808447000b0480960814e1300348080900802fdd0035a080180800139080085d00e071006607ab5c00a4b07434003c08114dd0022cc80881ca73c003e080099b061688805214046c003808001c10a6694814e1abf3800860801d3f05e7bc809a6ed49800081a5018003002832800ac0800bc3016260804801fad001a60a428404b4bbf59c00ec0808ac1001304801e040c28006a08015cd007f448032162790001c2520a8001a080365300a55c800a08019a30d01d0806008005290973b080d2080bcd1000294803208007270213b880040804e0b0358808008054410000a04911c00c608031d50004b080362a8cc400560e7568005207716c00020803f6701fb708024080157f029f68804804bd7801200817317000c5881067c9bb4037a0800883068e2881ea08000b308001a30cf7bd0024,
  0x800359056cd08014080156b003cb88028080a7ed0009a8808c08005bf0063a0808e0538a400a40805f402220f0b18023e20409c001823c07c005470f1dc0074527e04000a0808fe100ed78802027bcf80022049bb400120ed180003c080083f022e788122080150b00cd24812008016d900240480a2080008908001a52b9cc1002e08023c5063654809c080033d063c0c810ab8b6b80070038b68006ca6ad6000e40801391083aa880321be7a4001608002d7066cd88012080db91001aac80fecd6aa8017e0f4b9c0266080a7d10045208022080134f00b79c80200814a4f001294800601b850007201a44c015a5de9b800485e3278008008007610028288084d8c5e0030c6e159800dcd6815000202dd87000220444cc0002d61b1800280808207000ac88030088a28000e080113901193c8070080019108003cb02d8dd000e,
  0x22d6c00ea0800b6f003ec88108113a08021c04c03003fc08005c9002d88800a03411c002a080328d007cb0801e0a026c0002027a30001002b9500006080c72d0003e4803c8e49ac001a0800469005cf8800410413000242ae3880020314338002e464724002a0b74f800360a58dc00c208002e3016588817808015d720626880ae02652c00381e05840028080110b001a4c80260805e130057108042ac183c0016223620001404c1f800580800175029b6882b41cc1e0005808f55a300003080028ef06c006608d4455000020804602a7140048080049d039aa480ec080159b00490c800452545c003c0654cc0032071d28003a19e0cc0038024d0c013001ee64003c57879c00380802e9d00668c804608003c701e330801a042d1c0060c2770c005408060850008148202,
  0x80094900c420808c7b2db800545bf3a000940800fa1002508801208056ad010f5c80c81e00ac003623178800b208001df0259a4814008008f900265c805a100004719c1c080403dd6400024080181d12d5188014080095904ebb0804e819d2401720802363031170827808001014096608040022fe000120391bc00200ab704002e08000e5014fa0801e0802ba30c18cc808608004e100ae5881fc09156001ce01a55c0080019ed40034088a6bb0000848032080be5d001d08803c080864d009a00804c0800e1d0ab798804e0804c0d0324e4804208000bf1853b88018129c48005c5640a0007c08040310003d8801408150e90004c0801c078a38002a0498240014030e9c001008000e90148d480325c6318005a080041b00800c80302fcfcc0018493f940060834ac4003c0803143027544801e08000bf0573b0800c05b3d801d80a1898018e,
  0x8000ad080015111cb8d001e089cc1f0000788008085eb0d000098800c080b629000e60806625d624000c081a305001204806a0defa800120813d57002a9c814608049970041d88036021b1401780800ce3387a1481040ec1c4004202fb7000340801147039528801e0801c1303303c801a12f658006a29184c00262082c8002e0800089080038b01b3fd0002080089b0ee4a8808a8128b4016c080169f0027fc80b0dd17f402f80800115349e6c80c00800287080032b03177d000808516cd000034800c09c20e90000148040db588c00740affb4035a3aa2a8002a08002692178d480123b53c000040800137015348809632cb2c006208073bd0194d8800a080376100594c802008059bd0077a48010080079d19f494801e47c508002a0f873c001808225c500006c80f608060370018d8808408006cd00e8e0802ace77ec0074059ca4003002f3fc020426adb4013001fee4001e,
  0x6bf400192b8b30c01c4ace04c022671ec980026072434000408003a975ea6c800603d24800020ba52bf0000048052c714c00012a274dc003c084feef000084801a399c100028080202d11ef20806e03206c004c02b3ec0032080098f025ce88024080023b50690080820817a13001a7c814c60239c00840818a5d0002d4825801ae9400a808008ef059a5c82106aaa7c000a086c25d00007880cc0800a670226b0801208001919c8304805a145ab8003eac771c0010163b5400fe080043f0639a0811808065e300075080a408001a30ec3f8802a0801475003e6c800c080ca3900031c8064074eec001408000e301a23c811e080115929b6b08038080099b00c6e0806a080e43b002454804eb92a70002c2000007c0f748803c0800a39ac0360804c0581e802d008abcbf00004882fc0983d1f000010800a032fc4001a082bd5d000a588024080097731e2e0802e,
  0x205c400060ab388004008011c300e0b8800e083faa500005c802e080006d10a4c080080828d8f000110801639a824000e080058f3b504880780809da90004488294080022d03ce50808e082143700102c80206b3e7c012c0f2c2c004c1733ac012803a01c002e080008b0800115028c09001208001c137470c800608038c504c728801a19d71400220802149000b1080420373d40186080051110e1e083360805ea500063c809808000f108005e701091d004001c44c000602c6e8002c02cae0003c08140210000b88048080708d0002a8800c080ef2f006d00801608006a31cb0cc807e77e45801ce080065b005bd4801e080000b0800029a800010030080018d018ba0805ca4ecb80010695e080042047bec001408007cd416d648006161930004e0f9cec005a092ae43000040809c07c8b8001e01a80c0102036b98035e08006f704c83c8072db6df8002c02f4d00088,
  0x802cb7013fbc80380803659018c64851c73e06400340bc4cc00780910a4f00002480120da208007e13326c0002080028d08003770257390066080101f001fb48042711968001024748800540804285000bd0800c083478000c947e200080080333500bfe0800408075d9003b288096143604005608000c776e08080d626838c000612874800322ad99c003408120b300231c805a08054c5007a88801a0800949cdc25c800a630300000c080009d080015b023209004808005d102476880d40c703001901229d002f4975108002008b3b070000388052080102500596480240856d3b00003c8062080085d0a7e88803608007c30114948046084993100024080260800a930baa7c81181000017080002531923d00360802ba5000588827002da3800c81b2bd8000a080100300f48c80683245b40006080064d011668800c0800cf7107b60800a6556440086080136d010640811208021b50010bc80ec,
  0xc06c00030080210d035460812cd5eb0800f202eaa4015611ef78001008051230014588014bfcef0002207bd7400a80804e4f02097c809812e624001c08000fb17271c8050097b1c012c1ee63c000410b5f4004e188748006c080003b22ca408090613920005008065c5000400809008f41b7000020809c09c1fd700000881c074b1b803200802c23034c288006141dcc00a00803745001d648002080411101128880340dec90003e135f8c000a080016700cde0804a172204002808022390154ec801e02f88000e002c3c00012080058f00bfcc8046080039766c8d080b4080013908001d300b929000241413401cc08002f904973480440800db70036ec80360800fd1627658809a080486d0005948014080006b03deac80344e69fc00120801ba715c210805c0d838801b0092638003a109e24002a0802f7d01d49080061243bc003c,
  0x80009702a27080120800c9d203b2c800e08181430005908006082a68b0004c4808e08044a1025c6880740800c890061008024155c3800b40a49900010080012509f330801e080017506c96c805a080003d173f40808c0801c4f001a68802a080e1590026bc800c31eac4001007713c00140800061da3e3c8004080fe09002034807208005950047e8811a08000c1023334811c080c9d900464c8012aa063800280403680024083b2b500036080e05614a0008482a51801c8080326f008728818608207e9000ab480f00800cc70038cc81b00934e40024040d14007c08003b33ec43c8038029aec000408001f3007dac8006bbb918000c1ac520000e4aa24400180802c1703dbc4801e05b68800820807a69016074802a08006ad00f000809e0803ebd004bac81000e5df4001e89ede8006e08028df09837480ee08005d500387081a03ebc10006a0803a87007344802c08031ed005c2c8052,
  0x80077317fbec80141a6d8c003412920400240800a3d1072d48096282e880014080071f8e0660802aa0ba04007c0800515027504810a40000027d8660c38e02952c022805c0c4012c36b52c000c05bb54005a059070008c0801597006c88810e02791400300800653059644803008000e901aa7c80ee08008ad0038a0800e080283105b86480060801eef0031e8802a080253d012a8480220f40e00086080bb69002e6480160807ced00679880260801d750007fc802808001cf00ce94801408dc7c00180800607008cfc80120800815006ef0801808a06a50000e0802808002f9006930801ab8c7fc001888edc4003002002c00125be028030008002c5a2908886be0805f63002a9c801ecdef900036080625101ca1c801a0859ff900011080cc081f4bd000088800437bc30000c080763301bbb880060802b69002634805c516424000c742f0400220801bf703ffa88054,
  0x730a80094080009d08002830644110030080279b0007508068080013908003fd015881006a08013373bc04c80f008031d500096c837e0a581001fa080be0700050c806603f6b0001e02c524004804998401240ab20ad00000c80140800ae700e144805808016eb003b6480209ddfd4004e1ba7f8013808108d9000b488012489e6c0016081bb2d0001f8809c08000f115eeb0c078444c6000a40800db704781880ae0ae53c00520a58e80050080092500fde880047f7e500018080058f07d1c080fc0892cfb0000788116069cec001e23b0600028080006b08001b108b9b10098080001f080044907d6e1016808b739700005083d80b14a001205d3320005a080e98f0001b4800a080cfef005e9880120d9a1c0008080b9e7000ff480880806727001314800601c638006602df840026081881b0018b0800c0800de5071258809408566ab0000f080c04a72d0000618b3dc000601ed080006,
  0x800b29011bd4803e0808077004ac0808408029bf0c344880060957a4008a080042700abc8802808009d9008e68802c2f3b7000240a96b80004081f2710002a0800c080085910543880144fca6000246e0f78003c080dd3500032080a8064c70002408b8771000058803008004ff004e68804601e90c00c60800949019f50823a08005116aaf7c80fed65aa0007c0205c8013801e61800260843993000284804c09c60c00e64bb2880396081b4f10017e4804601e51000665b79dc005601a9c800520824a49000114802608054b301dd08802a02c33c00160800329072cd88014080630d0002c0816813a570007e080090700d08480ee0644e8023a0804b8503ff54800616567800183e59f800980800a21112fd8800c081b5f90002e080660800cf1477d64804c0802383005424801403378400309a74c4001e080020b0c5578807c08016b5053d008014,
  0x80c28900049880d20802d9d022adc800c53b29c004a11e7c80016080033d25317c800201e4e8002e08000fb3f16ec80240800e4b003474802608012b9001198800c28b920001808002b3005b70807e0a9da400220ea2d004740800c5f147f18811c293b30005808001eba9ea20803c080184d001ba8805008022e5010d38812003689800fa08005091c4acc80b60808ebd000a78804008002091f771880180be3c8000e081fdd1000094800c080020b01107480c40805029007b0c801409390690000148028080046309e19c80080800c25004bc4800c08016c30ae86c802a6a1588000608005770732ac803c08001e7039ca4802a080013308006fd017391005e08007cf043164803201a2f0004e08016cf002b1c800a08005270df9e083540781c80330283908011a083b6e700006c80f6080016700c70880de0800209080031300e8bd00082bc814006034b7f40090080096b1f6d0c80ae08004d500af9080240803437018bf88016,
  0x8098f900077c80fa080841101245080747fe3c8000a08004cd01ffec806604d148001208003b902d06c80020308e000360802e0d0008bc8006190988004808000e902a2c8801c2a08a0006808004bd1439908046081b97f0011f4881e08001a3080021d0302690024117340001608028130005dc8008080135d00193480160422e8000815e42800102d97f8004e080349d0011ac80d85660c4001808001b7080032902b0a500620800281036b78801e4cf52c001c0800b6500174c8020080370301de348070080599f0045cc810a080038b9ff2c0802a174a6c001608000c508002091c4ac1000c080721900c79880680845a670000e880040e61f0003008003710374108014049688016008007574371a88006080183b0852cc807e0825b2900018083da37445c046e29ee5000100802f45001950800c0c0438000601e78c004a0800599005278803c081aa110004a08024bb3c280078a292a80040,
  0xa2156d00000c801e080005333042081c208000c501b21c80120802333003e288044080038f057fd0800c080fb1700018880fa084fce10000e48032080060d007040800a0b1bf4009e0be91004f0758c70002c03363800c45555d00074080cc9b004ee880944b8820000208017e1000c1c802a01cc1800106a0b18002c4369f0003c085b41700012880160837c750000fc80384d40a4001c08028f70b92a4801a03f8f0012647ee8c000402795400320d02f8003cb7c62000c402ac780018084bcbb000048805666ff7c007208000a306cc9880d00803e2301e348801201b624004a08018ad1d40808016175044003c1398fc0080100e4c00ca080a63d0010f883c04bf0d8004e597cb4019a08000b508001b703258900c0051e18021608001f300791c805e137af00006082b96300026480ae0800a8b200388800808b7479000028802a,
  0x80348b03d470800c080003d0ae2b8800c0dd2e000200800251032260800a0801f67001c7480620c10a800240800f250d198080de01dd4400f09447c4014e08002570800305013f09002408015291d6a00834a3ac9dc011a081b911000ce881d41ad850010226e01c001c08a12c0006080315d010308801e1581240024104244000217b040008259f60400b40f32f400020801ea1014ed0802e0803af302088c80540e0eec008ca1b7e4000a0242a0000e081d591000184804c024c9c00c208aa0b100008880c0378cc8005408005cb00acc0806c08100801b008004c70030588004064f800078080098f006f30803c0fa8a8003215862c00100800f07004b5480c808033cb01067c806a08000e5012b108018080051104e3008024069348003608031b106e664802408022210292d4803008001df01c11c805408302b3000354809e0801e8f1363c08112,
  0xd7dfc00036080b791008a54809205915000ac0802b3d0021788030b75688015608034bb0022a4828a0801c3d0007e88016084a45900018c8008243f64001608493cf000150804a08011a70202e4801608000b588437080320803cbf00535c807808004550155cc806c0802f45003d0c80700a9ca4003202d6e0000a0800107094944802a157ff80056080048100c5d48078549014010617e710012c080014b0314e8800e3b89dc001208028970062f8802a06ffbc00120801051002480804e339adc001c0800a8b008cc4806803bef4011e02136000720337ec005a036b88008c0b17f000062bdbf4004ca6ad3c06800801db30020a4801809db14000c4ac4a4002208001e708002a10615c100420f06e4000808013c30029b4808824bbec00a2080045d02aaf8807a17d04400120802bbd00064080182fc7b0003c0813b250004788004,
  0xf0980003408002ef0733c880621683ec00240284540036080014b01a9608006040c94002a08000b304eac08030048aa00142063984007208004e10061688008cfcf08006642a0ac0004022a34000c0801e2500263480fe080024b24148080120800f47013744801c056d24008c01c304036008000e3080010f0f87ad000a08013c30042d88006080729500891c801e046410005c1e9ce8008201c89c018608386db0000a8806e08006834dc9e4804c186624000e08f6a800480818467001a98827c0800e090ab31081f208000ef01727c803c08009eb001f848024029d6400460800e8f02f0a0801a09fde4001608002939b7780804e08001a30800239090895003608001674307e8806e06d814003694a9900070080026524c75080360801a4d11edac80420801b7301f4a08030080021d2ca900806001d64000500800a613c502080d2085327900003482f8080373f0198b481e6,
  0x2fa64c001c0e7da4002a082a7ff0006c080360800f1701152c80180bde0400a208088370022208014d1a72800220800713010b248066080080faee2c88012992e4400240898d310000fc8054080004303b154814001a7bc0154078a2c00c003e2ec003e0806f9d002650831203cd040246080188f003d40805824ed90001e2c139c0036081553f000a688048080a4ef000678801a275b640034081d4ef00039c803c62574c00b4dc46ac00c80800d13061c3c80120800985065978802a079dfc001c080018501476c801e081f60000c0801e2b013368805a08001f72401d4806e1635f800580800049080006125e2e9002c0800cf70013f0803008021c705a710803a04af4c006c057da4002a1ecd50002c19c0d80022080039704386c80383a2a8400e208001a5015ea081380800059080033d07d671051608009fd001e0c801208016e11c69e0803808043a9025b508018,
  0x800683049c08804e08a7ad10000b480180e23bc001a030598005e0805e0d00636c8050384dcc005e0801ab908d870822208121d90017c4800608018d914ffa0802c08005510158f8803008005ab0036b880a8080071f058d68805e31b66c008c0238c4006a080f48b0000f0851c1428d8010808004fda0e0488080589aa8002a32b12c001208000adcc0790801208002330108f480240819b730000a4801e080144d0150588004080d8fb00030080484a9430006642e0ac00086b5db400a20807d3f0006d080160800a3d0201cc80065912580026084c64002a08000c70881a88084080023b0eef30813c08001c98466a8801808007cd0e24588272d59ff4029a08bef07000070811e085d28100003c804404c99400a20801e71002828804810262800c00414c8016e08002ab010f5480d2080eec10040d8800c01d30000160808cc50008f4801e080092f2a0ca8805a034554008c,
  0x652d5000ac080009d05ed5880960801a3f00120c801808087710006248012080af7f002028809c1c36e000200803161077ba0801606ca14035a08013df13dd0080320800c61086bb4803c08005db0800827002f6d001e08001330528c8805408005c90cebc0802208003595a0c2480b00800e270025ac80402c2ddc00f22f6188012a080023b0de30c81920800b8d079a408020080052f006080802a0803d0d00ea948004085470d00015c803c53e17c001402e844005a0c5d1000109d1850002656c06c00160800ef90013f8802609a932300001c801214da4800be03546c0078080119b0d2b048188324764012c0800191069a34840c056b14002001ed84003a01fae8000228760c005a0807beb007fd08048080022d0800301006f210042080050b01de2480c4a962fc010a080e9ef000140804eb9788400c0080074500580c801e198188003401b600000c080102b0b86088030,
  0x41c98003a08010e7023514824808018b902acdc83420800107080017b15f5210144b529b8001217c794005809182a90000248050080fae7000dcc801008026c300a04480147b702400180808945004dec80540803b5f01db9480284a454c003008021b50891fc807808002570c5f948014080164f21e7c480ee3bdd20000294c924003003446c00880e0364003801bdb40004254a0c00082696ec002e083566300004880cc0869bdd00003080143e9d6805caa54994002e080222b003048802a0800d03003bf48006080013753713880f608010bb1ad1a480560801f0f00a0a0821019ea0000e808044a50004b0809008000c50800257116a910030062df000445d21b8001608001df022cec807408043bd00079c801802c6ec003a3ddb500054234e88009e750a7c00a2b89898010838946802980820cff000228800c02e83000381fa68000a8,
  0x800281027510824e03d32401ea08005db03e1c082820eb614006208001750a71988030d8e3f8002225d0340026080357104a678800c0a4a700076080416503ddc48018080260f0b05bc80c62c9a18000201b8ec00b40b946400e2080001f0f340880720800a971189a4800803452c001e08000719f0ec88064080492b0028e080500cb600000665a17c000c080a6f70004c4801c0b90f4000c9d18a4002c0835a4f00007c807c22d8bc066208003711150788078080141b1c27d88046082c5a3000084803e080025f08004eb010e81005e080020908003fd00e58d005c080202d00c79c803c08494f50000dc816606a758001e118efc000c6085ec004808087c7001e84809e08055ed002a58801608000e33de45c803e79a6000010080008b01cf20803c6c26b800080800685369998805408115cf000130800609aa14002a08e5d00076164cf4007a2418500084,
  0x800e59001194805c0366ec00160800d6908c94080540835851000048805408020b105c070801e080100f0025148006080df1f0001c88032080003d056c148004080def1000b34800c141a8c00240636b400960800a67635b50801408001cd020288801c0801297002f7080b4737a4801b27d704c013e082068f0000c880220801ca5007e248036080079f03b89881620c02dc01a60846f8033c243d10001008001c902f910803e08062ad0098e48076081ed1900190880560801a7b003484801c486bf400846d05cc00386a2bec000c081827b0003a480585f67fc002a08002a108c5b0800c0e8fc800cc01ab20001408005990740a8809008004191ce568802e081f3b10000e4800608001f70126f0801e080177707fd3480360800eb738cd48805408003fd5de5e080120dcd34004a080014b0bca0880242f0c60000a081c5a300056480e60800cc75dc640804ea8fb440040080028349557c817a,
  0x960fb400de080bfad00028880f209431c006a080401b00069080aa0567340082546438000808036e3035d3880184588d80010080026500acc8800608099ad0012248006080002f057a80801e2f2254004808000e50b2d9482220801ce100261085900238f0002a03a1b4001208008330c2668801e68e2f400820c3a38006c08004e10279c0801802eb90000e080083f01457c800437b7bc0048080121d1a640c801a0866c670000288012041fe40034065964010e080219713380080a208b5fff00005480aa08008dd002f18802808000fb01fde8809e08002cf0288d4804808022730a83ac80304aa9340040098d6db000024800641a5a000c808863000a80802c93006980884c086729d00006880460807f3300597c800608006bb0298508006080448f00035480080800dd31c9ccc808a08104a10029e080186becd00022083d8eb00009c800c9d191c006e08008057b8108800a,
  0x80644f0024008020328fc0003c0a55c8005a080cfef002774800a0801faf03048082660381a400b20800f5b006ab081a0c4d530002408007270060e8803a02082c002a35a000001808418db000570800e080a10f002ccc80780827109000494811408009c700737c841416e68c003c0801f67002e0c802801e4bc0048080008305a024801a32bbf800120a7c8400040805a290191dc800c080abd70012cc80c608016af00c1f880242fd6f0004208018d90009b48008080023319762c80a6082a81500027080b00804c9300b1b080224533e40042080002b0fb5088038083e0ff00039880be0800923b9efec80a2080a65d000b2880c00a579800740811d4f00023080480da1a0015a0803b3900053483d408008e106bcd4813608008e90d39988074527b7000300741500042080a7400062ca800001c08020e701f008800604e984001a01c52800ba080fc650021d48028,
  0x8397af000084802c4887d4002e0804c57003198804207827c0044080801d005f7480522098c8001208a93310000548050080070904a23c801208067450036b0803008004eb0f25108022080013308002a50539f5000265ac6800c6072334008ad19ea800300a1eabf000008807c08004d50800595008911025a082e6b10000ac80280ae1d4000e0800515015d308004090f48f000018804e080010f17109c80540801541007284825821281403622999b000580800053080017b1317c1009861b6b0001203b75c000c0800da30d573c801208051f70035f0807e08020b100757c80420808dcb000f5080280806737000960805c080bfd50001488006080789500370c80220808a5b000678804411c15000b20a4347b00000c80320a34dcf0000088112ad18f400c608068c500025880b6043ccc0058080009747e3d480620826d29000068802ada571400a208005b3008420801c0e08f8019802bb48000c03f2a00030,
  0x151a200042080071f01976c80123cc1180010080101f007f9880303515b8000208003ad0209d4815c0808d71003ac4803a087258008a0800d4f003654802001f054000c0e3ffc012406e394015c080137b000f24816e357840008c0800641186508802408003a1004ee083520e9ff401280800577014f8c806408000e3b403fc803e07c298001c08055e70039308012080d51f000f84802a1a9d48007a1125d4003c0803e090344ec803a3264780014295e50003408006c5008f58802008019c70b96d880240800d8127b50080182853b000b40727580178175548000e0800e3b001724804e080016705f9c08042089fde500001c82a40803ffd0005f480180800dff0041f48036080669500a2488038080062f0080a8800c08008e10093d0801602f784001a07b01000044c00c80078080002f20f568803e0b752c03b21322e8021208020ab00413c801c,
  0x48bf4003c08000a308000d35387c500080ae75400d214bd3801740801a0500c05081ea080050901758c81b065279400e60800dcd002390803c4d19c8000a081e58300033c806e0800425415568804c08041210004b0803e0db2d4001010ff44000e963aa8001c080003d08000b305b0e1001e08001cf0094d4806c0800b4700171c800c91f014004e08034af00d51880a2094df4021606faf8004a080c59f000ff4802208001019f7c5080020801ae301bd9c804c0800107221c9481580801c4f001b6480060801e0101a79880780800b650304a88028069618000e08059e30013648006080074500d750804e14752c0040081741d001fec8320279d8400b22737b0004e047c940066080034701d538821008165c7000108801808000df0b374880ec0806c67020d80800c08008152a37a8801e0801ec0016080443b00ae0080b608004eb002e3c8036080e377000a58800a0246cc0014033b540006,
  0xdcdbc00a0d66c2c00140805d3d00172481a24a09700066d7433c02b404ab4c056208002d70fdc0880141077b0001e03b674001e11ce1800280801cc90e8d588012080e183001eb48036019e18001e1c6c1400240800ad902a68480503ca21c0078053e94012a080b6b300039080021a60bc004e08001c108002f900ff11001808cdee90000408042080330700de648016080061f006f90801e1a8a4c009003df8c007e08183770004388084035cd0000c135018007809f55800da061eec01b408f69401640c02ae100000480120800fd900ce60804ea500dc0166080166d29fe3880920805c3900ab948360080044f06252480f01a4b6c00820800f0b003bd080421e465c0026082aa150004a0801c080eabb002e68801208007d30030cc801a080020b07b050800a0803a4b00474c8008352844001c055bcc0014080038b01741c8034,
  0x2fba4001e0c12c0000c0829a2b0004388020080139f005d38801c080009508000df20b11100543d8378047c071470006a0801e0100492c81c49c2cb400340800281005ae4809c080277f0512c4801e050e08001a1c0ed4001e080348102bcb88006081507f00049c80120800883002a3880c408526c7000150800e1535b4001802d5bc001e0802cef001178806008a6f2b0000b880700802b270a7328801e03d89c0066910080001e22d394003077cb44004820d9e4010207ac1004c80800e35073ec081a408001995e0518802639bf2c000a038fe8003808034c9018ce880b808024fb001908801a28ba4c002a14c530001804598000b8080326301f6b0800208022090875b480120834c6d0000888022080141b29a09c80020802e1f000620802e08019930ca47c800809dcdc004608002e7017a78800e082d66700011c8064080020b00843c800218fdc00012,
  0x802813016824806208049e701e5c880a26a62640102080015193d37080d60ff1bc002608044c903f6b88094136f5001040718b800ac0617d000388e94e0003608606f1000044817e0256f8020c7612a002680800d81167c7080ae10fb8400ce080d09f000f888004519990001e2a3dbc000e025658004c0878757000060801a04196c0012080040f0393e880060872247000034802208000c10482b880480817983000738800e08057a100047c808ea53930000e10781c000408010a300543c804208011ab000d0880ec083ea410002308084029ca800be084b94f00005481ca85d79804e6085774b00004480420877f09000118800408011810642c080380883179000050800a0800161080045d02817d0026628390003c01c7a80006044e3c002e1ab8f000840801c991ae158802408078610006c0809c01c1e802a20801003105e44806008004e109d3ac8004,
  0x800133669cf8804674150400620911d15000028800a080008b01e8ac805a080160701ef00801805e6b0006e088f3f5000044806008fefe90000148090080d28300013480120800d8b01ce50800c080024138d2c88012081eb7d000b748052086c84700009080d208264400a8082d00d00026480b483138402821f8930003c0cade8005008009c700344880ee08003350661bc81880bf584001c0eced4004808005ab0ba7ec802c1cd3cc0060d262240010080139100f5dc80260630a0008408081590004d880300800abd1315b8805a082535700029c80dc080013d30722484200800a81067d648008080360702fc6c80121058d8003a09525ab00000c801a7f1b90007e098f6c0036080276b0007b88010146748002601f154001e0de7a000e2519f9c0060203d8400080801c4b001abc8006080055150c5c0802808000613fb67080500c58900030080008b024230800a,
  0x2c960000a0800dc900504c804e080472300285080125832cc00140800c838a9d24803408003292d873c803e080049d1b1f0080a6080eee100033c81d692112800480398780562080481d001524802c4d582c00120804bcb0204b8812c08016eb08a3e0808a0802e03000b0c802e8590b0004208075a7001554800208002951bce18801c080023301bd508066087b41500006c8084023f7c00140296d4004c03d3ec00021251f8003c08012fd001760804808000a708002dd0f10f1016c280ae8000c0800115010860808c3388a800dc191a9000020c2534000608011e72cf0c080400800065080043f0771c100c6080050b17c6f4802a45cba0008a87a3d402a60804f75026280805c0802635077d5880482c1d5800460801c27000a748080080060d0d7654803408b55a10000548092080025108003fd00efe100b408448f1000128830c8ed02000220800be984fc0c80200802383000cc48046039cf000bc,
  0x69b1c014062f18c01a40800abd009cc4812602828804560800301004b9480341ce3b4001e0252d80014023410000c08185ff000128803408847000720802a9d0006e4800602ade000960303fc0012080642101863080247c04b800680807d8d0173c880a80ffe380004080028708002cf0188a1005609d4cc0066080204d000c38800a14d4a400841fd3dc00062b6ec000780800581019b90800c086c77f000048801208000710ab9b48012082cfd10001b08018056dc0003c088d49f0001388092080a2b3002dc4824a01a010002c09c3fc10000088070b347c804882f92e8001c08002390081f080b40b26f80006080130d0018fc80140661b4006a5c8320017a7808c4000c0804d950038f480268bdde8000ca9e25000461516d40066080003d080011913a7790098b03f68001e08aef4d00001c805a080043f04b238806c,
  0x8d382c00a82c0ad400060800727012dc080162b8d740002dcb190000a97d85c00480804639001a3480500814f210029e480820802c3500274880420802ce1045d44800c08085db0005048030080002f0dfdf48018080555100786c80540800e090015fc805479347c00b48799b400306fc35402debcadd8001208090850009f4832208003131967a0839e06a57c00940800bfb0021cc801a08001af08001c9011ba900100a6ba800200800c91143c18800c2088d0005808058df0024608008080050b176330803608c804001c08017bf000abc801e024ab0004208affed00009c8024049e0c001a08003f5049ed0804e5be3ec000a08016cf024d808018169c50009e081fae9000154808a08000fb080018d0662010016080a699001a048030dba65c000208004c70de67080340800b292f4a9880f03d7a78000208064c701832c80460886ba900004880680800dcd003658802a3589b4016c,
  0x8000950522008074080107b01d7688018080280d055f588012058dfc004c0803b7103f18c800e079870000c08080c900ae9882440881b51000030814a909e34026a1eb8680008080033d9ab5c8832218c68400080800d131f46a4814803c09c000e3573f8001008257b10003d8800e08020c502f0a480120ff5c8001c080a72900c9608014350918002846db68007208008bd0050f4806c050eec0002664b38001ecd4aac000a08001df05e338800602253c0018084a21f00005480201cde4c001e08006d90d7720803008050d500034080840801079006a5880ee080217301a85c80c6080025f0101d0806c08006df027d68803224cb5c0144086053500004c8064080031303f984801406e96c000a2be3d8007a02389c002e0cbb38004e08015371e72b481ee0801dd7078a4082d60801619050f44820808003df1997ac800eaeb798001e69cee40048,
  0x801e0117e0988096129fb4001a080ea430055d8804619a7540020080064902696c803a100002b140f58803608089cf002e448026080067f64cc1080640d9788012e1ee474006a272c2800f2080103f54db3480402a7be4005608002650a32c880ac08bb77d00003080a85346c00348161bb00360083b845000150806208285bf00028480340801d530029348006346db800080800f4d000f588006080b9150035548054556bf4000408044a50011dc805a08016eb018cd8801a02a79400ba0801d410eacd080542cf4380006d9d54c000a8ca5b80054080017f0da760804a04da340006023980005406f3b80048080283f0076588114080011b06bda08058080195b04ae50800e080065500a3f48070036bc40014080184d0495a4800608007792b87c080280801d870a0230804a0801a5100e08c805a0801e2b00077880dc08006c5008eb0803222e1ac00400824d630003b48006,
  0xdac14001c08334db0000e48072080004704d7c080060801b5902a45c801e51967800605e06f800384c1eb8002808007db00ccd8802a09757f900002481b802fe9401ae0807eb90021d880560267ac009c08135e900064c801e080ca5b0007d880421cd2fc000a0801979000960801e7fad3c023c083e2eb00004c801001d85c003805845400220802a1d050fb88032275d640052084cb950000f080202ff050000c080177b0235b8800608000b52ed7f4800a0801d3f02a0a88018080652f00b44881620801069004e6c815065d87c018c022704004e080148d072630800608d26f500006c80082fd9d4007e08004bd0137c8801608000df018f9c80080f62ec00480804c4b02a92c80ea0c05d800b408036b904ad1080d2082465f000a7c82a60800ab500e14080604ca500007201a174008e0800017080006526130100322178140094080846100126c803008005a70d5d2c8066,
  0x8c94c000e080071f0a317880180787b80022080096b0295ec801e08111e90004f8804e08019310034bc804e08014b7032520809005328000327efcdc009401c1c40356173ed8004c08002652319f0800c050298000c0825cf9000a808012081ab4b000234801a0807dad0001d88088080b2bd006a3881e80802bf90c81888024080033b96a400802a0802911053b24800a08038650423d8801820d978007e080b31d0021848014080055d18b88480467bc348000e3cc3ec00600810f7300204480340801727001ac48012080524302f2b08066135dec03f20801f97004b2080e808008275c61f080560ed45400780806cf501912c80040800e875dc00c8014af204c001c08031c700a3ec82ea089fb8f000058804c04842001be03ff34003602dae800720808d9b0002148034080c4bb0097a480300812d2d0026f4807809b88c00ba080e7df0005e88044080799100052080c4045648003e,
  0x8022db00b028802c0305f000101443f00036083bbbd0000fc8002080eb310006a0803a08001b12e047c8060d25934006008013c3010ac480aa08006d3080074f004239007c080065506e6a080b6080002908000e52afddd008a98d5e000285f1e70000e99c6d400760802afb001ba88176080286700217c80d016bfb4003208001cf00dfd8813e0b2a84014e02c9400104787928012603463c02502ef7ac003005c214000c08001a302987480129309f000360801afb000f54804e0800647009d088014080025f0800371020801009ab06e5c000e080051700c97080483c0e60004e1065640072090fa0004608015cd001404800c08001af080024b0540cd025401bcc4013e08280800340822ced0004b08030035010002a0801bd907dc94809805bcc400880e44a4000608051df003d50809262c4740072080033d0243f880583b3628003208a72bb0000348058,
  0xffab0003e314ec4003c08264e5000074802408021730a9f24809608025cd0040d8803c01a3b000040801da50af42880180800bb954c168803e0d172c00580800e6b000f9c82a808028d50005cc820a0801709005f78800c0909ff30000108016080110b00ab0c8026080733d0004b88006a3bc44002a08ce7b90000288064080005308000c51c8811008a08058d300465c80540801aa70d3a4c8134080591b000424800c223ab4000a23130000060911e29000024800e0800359020e2880280800b1178ba48805a03ca7400b4080005949aba4803c0e7744010a05a0200022082106700053480302318c4000eaa34e0002e5ee00c00cc081143d00039c802c0801ae3035d44803608185cb0002d881cc9918f0001e080dea10002f4883408002b300ff9c800208012b30026f880040811d530039608074aa7448003028b0f8000c05d14000060800bb909ba8c800a0804a810009608020021460004c,
  0x80015d080017f0466d9004e01f66c005808000b50800257020a85000e74b6000028d699500026138ecc001ed6c2e80028080062b08006f70038b9002642991c00be2ef290001408026c90044f8801608036cd005064806c081eb290002dc8018086d0c1000024806c04769402ee1800005c89d00801e080013d0745a48002100b40001eabb23c0052082930f0002a0808c0b0f48003a080021d4befac81fa080064900986081300805b2b002a00800609d62c0020080187d07d974804e41952800a008022ed00811882cc0800565004040803008004090798a0800c309548003666055400420cf68800c40fe79000201cd0b0001208136790002e48028080064100a884803201d218004801b02800e801c2a80042080063d088cd480080651d4006608003f101ed4880760212ac006649a340023a080139f00d23c815c1ccd0400487ef144002a,
  0x800b030d2a788016020214002a080afab000b888042081f5230001a480c015012c000608023bf02a408801e19992c00fe10f87000fa360744014c091e2ef00001c800a7f14900042076df400661eb94000260221140028082a64005a0801b6b04f470800e08010850276bc802e0817e25002aa8800c5abe2000d40801a69002f78800a08072ef000b9480bc0876c2100011c800c02386c00b8080da0b0068648038b0576c007e0629f8001c08028df04320080f202c11400181f6e9400a60ab720038607831c000618d3a8040c13467000361615a400b608368510002a8801c082edd100036080206938e0001c29a768003c04a31000600810f3700051080868693e4000a08044ad009bd0805c0805a7f0067e880180349d8000416c0e0004214f9640014889f24005401e0340072,
  0x628e60001a08000bf033eb48076075900008411dd98002c0800035080025f4c0f61003a0800a130e5d348008080013304b76c8334021174004464894c00600814719000284805e08002d703b6d0802408001cf02b338800e084003100007c807c5ac7d400ce080259f0118b8836c047d20006008004930db2e0800a0806f2f000ec48018082a0b9000084800e05054001384e96700154080010108004a30235c9002a0c522c00140634cc003411895c003c0800049617f648072651b88002c0325700006080022d048c04800a0859291000030801a0835a010001dc8010080433701b8dc830208013f900354880160818a9100018c80240e77ec0054b1495c000604c4100086080903b000f74816ea0032800880842dff0004688054080659300117080fe08d28e900002c811a094b09300002080e4080d04f00045880a808004e104f498806c0801843001f30804c08001a308001e702599900620ec594022e,
  0x2340380018b9fdc80022021234005a09201d9000030802008001b705bf908058080033d03d620802a08043eb0022ec80080816fa50004b4807c0275f4006608008e12dedd880e4080205111bad0800c080359b0371e8801e094379d00000c800808008f5001da48028080015d6027fc8012080031d013f38803208042d30168148016034038001a45670401b080ca8c05761fdff8007c080392f016d10801e028b9c0066031908003644fc04001a0801181011bd8800601bb5c0016080109110b8d080480801ab913ec60805408000710800293197689001e0afbfc0038599a7c0040080082700521480720800c83001de880c80800a63cfd138801c080bb5b002b2080201829e000302af800001e08016970017848052080021d084f60801a88087c00223dd9b800120806db10003fc8212081213f002da0803a01e6b4000e0800bdd029b90802e0a398c000608034450005b881a4,
  0x8001af13998c80e609756ed000010800408003730248e88044080006147c2a0803c0854a80036d52aac00460293700024080076101dda8803c2094f0001e08040bd0006cc80360800565013ba8801826d378001e388b54003608168d1001f508012109104000e08002e3006970804c2811a80026080ec51002ee480280803d3f000984800c0801c8b028f8c80540a221c01c20800e2f1e99a883da02065c0130083be870001ec802c0800ac1022634800c080b173005e4c801c3779c40002081eb0b0001b8803a05bd94001808038350362ac80ec0800eb901069c802a0269f8002804111800140804451001bd08046082d323000744816826a35401520800b8d0117d0800a025e3c000ccafa1c00200879a7d00016c80a8080004907824480181a30bc003a2496f0000208032d1004a44830c0805c6f00040483ba080160900c280804c11d3d80014046ac00024,
  0x8004932762d4802e081397b0003f081140800a9f00ec288024080001708000e32dd201000c080010f080011b03709900ec0282b0015a0804ac301dc64811408e555f00003c837a0800815003d408118250ad00062089def100001c8006080128f456f408102080136d00bcbc805a080227500baf8801602445c00129f88080048080872b00031880560245a40018080032903b0cc808a08006f701511880c408113dd00015080720815cb9000264806608000a708000c1b92c8100360d6af400141fa0bc0040100e24003e8055b000420800209072844802a04f208000a0a536c008c1dc3e403aed4e0f0034808003f509bb00802208012290040d4802a080098f005a788090237528005002e3e8002408003970060e0800408850d300004880f00fc858001a0800c250073b480160800869079188801e080022d038514800608009490453908060024c900056080003b080007116d1f5003a0b5890000c0800b992b85b8804e,
  0x3ae48007e08231530000cc801a1bfcc8001c0fbbb00066219dbc00e623f6d8013c080009d3e7f6081b2045a34000a3bc118003808023c50066f8801c08000890800359027f010066082825b0001a4802a0532e001283756d0000c46cc880018081a5f70008d880180ea928004608006551a4aa48078021dbc010816749c01160801229021ca081840723480074077db000041b02e800fe08010f1045f34806008002a104624c8004081a6e7000e048008080004f06034c800401c26c00c20800233033f0880c00800053045b7881d401baa002f40801cb7004978800a2c286c004a036610000a0a998c008603293000168b7b8c006c080015b08001df02fdcd003c08085d5002afc8030080097700b7fc803214ce90001c080102105a46880660800c0b0b9c948018023a9c001808033fd00aa94802c0805dd701f1b4807e01aa080036,
  0x80217d0bd69080900802e9303c45080140377c8004e27199c00460806571001c208120bba2200024081898b001b48812201c9b40058080020902c91c803201c000002e0800ddb017574801e080658d002f8880207785f8001808a248001207e2ec006a081006f003600802c0803923001dc8802e08005ad04abbc804a080195111f348801001d3b8003c0800833025aa0800e080f60d00077c809408107630025bc800c08006a301fe5481d40802cb70007bc8104080013790a93480b80800d8d0362948062080154302752080100800aed002ac08114649248036c0b34c0004408007610058b8802808021d707c818804a080b6d7000e44802e080020901c668800e629794002e0800611383b8080200814c110035c0800c0803db5000868802408338d100026080421344ac0004090c0c009236b750006a0cde9c00500803e57031fc4806c0801b5500b60c80ea79675001fecdfaa400be,
  0xa68640040080068503414c802c092ba73000044801e08011d10106f0806008009d90062508024080281f075da88060080004708002e7088889007008019db003ca88014059e400078046750001016b150002008023ad09b41080120294f400ba01cee8013c111de0002004d1a0009c0800b9951cf38820e08095f9002874804e080175d2194b08044080079f030f9886ac08005cb07fbf0802a080038f00891c80140814c5f00049c80220800ffb02b590803c0911a8500001880060805683011ae480900d58640018080018501a334801a038fc8000408025b10c24008014d06528002a08001a501bb0c800a0800e4b2d5eb08026328e64001e65a1e8000431da6000080800c7303a930803a0810cb7000594801e081725b0019e08060085b64f0002a08026077af4002e0807c730001f8802c0804897000ca0803405dee8000e08027af00093480a2366a28054a08021fb0968f481d60802d1d000f088004,
  0x80030100602480060800e8f44e5488162d8fa5c03023c68e001560802b4b0005b4809a080075701134083ce033b2c00ba0800175c7fbd08058080013300e580801463e498000641fc84000c08020b9049a84801e080b9b70002a880048c99d0000602ed4c004802355c00060ba048009008013d500e20880383dd04801724be2d4000c080028708006f7007b0d001e08000838cd480800203f334001c08011630048e4800e08078bf00f0f880b2081a14031e08000ad05101885520a586400426499e0000c08a063f00007880540800dcd003060808008055b7004fa080120811e1b000794800a08005ad1601e8804408008234cdb608024096818000a08014331634348044080060d06c5b4802e08c9aed000060801e080dcb700057c80b60277b800305ecf480016081098b000bf48008086a77100016c805208000a707ac88800e084dc0300011c801283bee8000c08000711a6e60801e,
  0xfc9a800ce0805d470110848106080018501f0e08002080166d03871c803057531400a208000ad443fc8802a08000b3080014b0e5c35007242470000240803ab700b938807e08861c00047c031400420800dd5021b10820c0800923002188800408006ad2748f080b408000899301c8806e0fca4c0046080f3590018c0804a46647400bad9e688008e080041902718c803695487000300590d0036608005ad0065dc823a080146b02f01080140802627001088803ca62c70002402c70800060819e2f0017ec809a08d13f90000188032906fc40048080028108002a100a99d00040802f4100086480082176c4001e0800aa90021e0806006802001264da76c012c37a8cc001008fcf40056080e1290017308058089da0f0000c0804208000e501f314801483ae0c007008000c50a31c4803e0807ead0001e8802a562d24006408001fd339e94801a0b5f18000408005bf468f608036,
  0x1b5f801121356fc017a30e0400174080108753b45880ea0885e4002c71737c0024080178d0123d48022082be2500036080920352c400540800f4f01dcbc807e0742a800ac0800511016f80815e08002837db3c480a832498c00d801db7c001805ab0c00360801025013828815a08002ef0c48fc8074082f5d30000c48058081b8db000144801a0801279178498808e083298700012c80fc839814014c08260330001dc814e0804fdb00e760818207534c00180803a1f028f348070080517900111c806e080003b1ef9b0800a080b047004e0c805a18e95800860800f952bb02c801e08004a9003460804c08031c30305e88018135228005408022a300093082640820e79000528806809c8b050000088024080d42f000190800a6e2d64008a081152d001578800ec598fc001e08110bd0001d0807008045af0065d0813e0805e3901412482d808012b92951bc804608017c902e7e8812e080848b002ccc800a,
  0x28537801dc52f28000900806f650004a0821c468c680036656e9400820803dcf01f9f882061714fc000a080305b0007f88096084219100003c80b601d200001c5aac0800540d87e00014067b6800ee032574021201f1d8012a06a55400300d8da4006008105850004bc803802ea5400720816a15000a90808808006cd0a0e6081880276d000c005737001d2ace2ac006e08021f50078508034a49ce80008080035908003df00831900be080142103eea480120801b250009a88038102c6800580a32a800320801127032e84838a84ae2000480228d00028080006b08000bf54768100a2080008b0d293c80300911d0700003c809612aa70003c0a64280008080078d3162b882040827a930009e0833a080016f08003c701110d000c08000e301e93c80020fd870000a080119b0044648038080080f00305c801c0800ffb0a8aec80240d935c001a,
  0x801d530081bc8094034a1c0030080a80500b4fc8386080af8b0025d0820809948000e0d02340007602e074001a096729d00002081f6080137b004d1c802a080010708b9e0807a0803cdd03a33c800a0804bb3003fd8804415ba50000c0801fff000bf88046080122b0c51b4802c0803c4300179c809a0c20a0001e24cfb400620800b650046a08018358f30001208024f502608c806a9c2a180020080143b1bc99880b2080004f080047f06294d00062d58380030080010d010128818202a874049c0804b490008f48018aba7f40066084c2eb00003080324983bc001808004bd01222c802e08015910a224080141136a800be081a4c100090c80085bd6e4001e1ad530000c082d63d0009b880d60e0dcc00901538ac004e080085900a410806609129c0032088be0001e01f42c005201d040003808004cf4a06f0808e080476f004c7480620800dcd077150801c,
  0x80006b0800419047fb9022e7ac784003e080312d014320806c080552701ebf8803608021dd001fdc801608027c1025230802604b1fc01000800b934880ac812e080003b05d958800a080dd7d0004748090080521f011fc48072084ffcd000030803c0279a800203a0a4800460803703000ce4800e1c76b000a80806c0003a08000ef4e2a3c80f2087529f0001788052039a5c000e04e29800227dfe4400bc0297ac0276080158308ea80801203081404d40800805583ba4805e080110510ec188024049830000679b06c006c1043dc009c080d96f00266480260803833002188808201e9e4002a1152f00068d745e0000a3f26ac001a0800713060f28805408006d900413080a6082cac50000e48024139944002a0810d2d0001088014997c6000103fe70000200800be1035fc0803a0800f291e3dbc80b008006b9c7d534801cbc59a4008a01a9a0003e,
  0x6a6fb4004208466e100005080483ecf80000a032ebc000c71ecd400620ed47001ea08243e9000b1c808cba928c01500800139080021d0b1e9d0066083e6a50000c88108081246d0018b8804c082d8170002d0800c0801ab9023d188002082f0e1000a1c800a78b3a000b0080477102e90080ac08001150800233071bc904ec08003e5080052900ae910020080de61000350802808005d5003240800805f170003a08c85c001206d968000c0800025144d80804a0800a1300496c80108b266c0194080232901ec7c81eaa1e83000380808c7b0026208030024800001e01b3c4006002ec6400720773e000840422980036080013900f1e4801c08006550221f4803808009ad00398c80520f05a0000e08001d300a004804208000df69014080ee3b157c010a08007ed035f50812608033a302d4f4802209d5c0002a083df250001148024080037706b1fc8026080ff49000178809a0888e40396,
  0x261934012016391c025c06c054002a08003717554f08012891f3c000808003df19d1ec807008007611431548006059c10001e080642700b844802c57ce1400ca08077f3000228804408001330872c0801208059ff003854826a0d09d8000c08000c508001f3016491041862a90000060808f71000aec8008080399500049480100803c650016a480060807b170019388042080009714dda4802603bac800240800ab528afe080940da92800560819f4f0019ac801808037d500a59480160806a7b002d308024103d580020263ed8005a0ba992d00000480761051f8001e080036d04581c804807a334006c0825e1f000a1480e4080028d01c1f4800c0801bef0ac38c809644a9a800b408005ab00ad70803206e6cc004636f9c0005429df1800420877d6100003c800c080032941187c8012ab6a08012c08005a708ef80812c0801f4b049f98803246dc3c000a0e2590000e,
  0x8d358000c08021130c2380802a083e3dd00004c804e080036d006310800408023c50058c880ec081bfa9000230803a0809de70004a48032073568004657f56400060806745017c408008515ab0009606b12c000a94e570008a055d34000c050ff4004467df5400300a53640036102dd00058080004357ef40802ad86bf4012808012c100c44c813c0800d2d00915c80620836f770000e08060c933e0000c16118803420804291022d5480b20802e030056a0831408016a91736a880a208013f302406480520800cf7008010803c080215f01b1c8801e7ece34001209f1f800060801ce1000bc480729e91a800380800557020408801e45d9240016080025f0483f0801204869c00180812f4f00081c802a06dc380030101f88002406f5a0003e08001e70077ec803c0800c8916ac9c80342f0b8c009c2b4a2400840800abd002db48014,
  0x80183b013c48804008089570001c88080080011b15b788801c08005511051b080380802ce1005f60805e080a49300020480742259a400d80a4c5400fc08118e5000694843e080005328713880042d6990002a21caec0036080064d006870800245cff4000a080199301fc98800c0d5f600062080010108c0b480760803dbb011e508002084e39100017c804631c4a000d2080016f08001e70182f500a40811cbd000a0c801804cdbc02c8c66dbc00ae0471d8001e086ec69000024803860f07c001e080064903b150802a9e0edc00d008f3040050817414012c081869500010480d04e17c401560835ecf000078806214b72c00220800665004ef0819808000b508004bd01e00100182970f000723f8de4006001dcc400ae01b2d0004208026830a425c800e0557b00018a70c00000c2377780006080025f60f644803614675002f20801c4f0299ac837a,
  0x3534ec021628c628003c0800617546c40800a08010690088bc801208034e1002f58801e08004b100fb7c804e0800985989bb0803c0e5f080038373da80004080692f00a2c0800c0a4cb80012080d9ff00018c807803ec94018802d58c00ee081b8ed001d288374066a40015608059990174ec801cc14f04000608e85910000308006080172720937c809007967400de1b58c8000803a118000c1c6c4000402dccc00056072754000a0828fed000780801e08029d7079c5c8002052fc000160792e400260800e950018588016083b41900009c80e0080080f0021f48160080048b013f74800e08001c1020200809408004d50adc8880305c8488044408001f308002e3007591018602e67400600800829ab2e8c804a08008e10a33308012080008b01a64480220800e7d0881b8801a08016eb22fd44801e25d938003a038afc0060094999f00000c80500812f2b0004fc80ae,
  0xc800800587aa738004e681a44000601b15000a4699e1801500249f800dc0800101018cf08518080081502c860808e08164030013ec803c08046cf006a2c80483b01cc003e921e800006848c6c00400801fe7002d84801e380ad8001a08023dd001e648124080443f000d8c805c0997fc004e07e788002a081be5d0000f4806a080082701a7c0800c8fff2800920800c5b14e34c81740805a3b00867482f8694d1c0048080071313f794800808008bf021d048012080421903d198801008002813594a880560800a8588c7b4800a08000c701a0b88012080049d00422480a4081cfe5001a24826a0800eed061738806607b22400a6042c300098024b800012080769f00bb7c804c1474d400aa080013d370a90800a127614006c0800c2500ac74805a080003514079080de080017b08001c103fded000608009e3036a38800c080031302d090800c7ff518004e080013708003a1015c9d00ec,
  0x80233502c55c80cc01db5c002008201790016ac803a080eb8100706880486166f8000e8fb16c00360800ac1018ca080c608036e300053c8598080229102067c80920802f4b000b8080101126e00054091ce69000018801e08000fb08001df010a9500b604b230002808003013bd6c0803008001610462608050080023b008cc080460800283017e2c80960805f8003208aad91000094806403e5ec0048080001f080040909603d01523a7e2800480848e87000208801808004fd07a7c8801c080002b5a2d9080305415f000bc5bb098003604754c03a204fef800460800bc324ff6c800261716801486f09a8003c08663fd000150807e080195113c94481560c1bd800e4d53a2000f208000171db9c4800a37e1c8003e0ba8dc1000004800c0898d8f00001c8060a11ecc00ae22d848006c2d9b20008e5933ac00560801cf302f648800a082ab03000834801e0b98980020,
  0x8187f7001b4080420801d75022c7c800a32a168000c08021d7001a10800808047e100050080a27b982c0058080085d00a974807a08c858001005bff8000611d324001802f70c005c0af7e400ac08001fd080048100a65d00560812d87000100801006c420002c08016e1000b0880be6d39d400b6047ea00138067ff000a6441ffc0398080100f143ccc825c73beac01100811eed000aac80d0093ff4900000c805a080f65b000588802a4ee9340026080092b16ad0880300a589800660fd9fc004601bdb0000c08000354528f8810208183070003548026020648000a2b30a4003e0808c5d000958809677977c003c646d0c001c080032905d174800203537800122280bc006caa821c0018030a94002e08005030086d0800c0acd28000e05078c002805ef4400da0801bbf00cb78803a37be640030,
  0x2b35b0001608001510b29bc8050080017501480c807c08036af03315c8006080001d09240080a4713788007208005cb0cd2dc80520801a7d231f90805008000c50491b0800c0801777099518806a0804c990013d482c60800cbb002098805e0800ad9074ed4800802123c000a0801529259e78800e0281ec03e41f69f401e087cf440054054dfc003608047bf042e80804624f36c000c203eec000206fc280028082494f000828802a034f2c00120506d000080801e3d06b300804608000bf08000e304af4d010e0807fb50022388002ce73ac024c0315740004c0366c001e08009894ac718801e08d12c001e0800c9d0cab0080e00dc7c0000471c14800060a7da1100000c800e18793000600935a25000010805424fd58004e0801e25140a14801608022090841e08024b217780078080405d00e508802a0803cdd0004ec829c08312410000f48304080025103348c822a,
  0xaca3c001608000b307eb58802a0ab21c00f6096237d000018801e024684001a022988018083b388002e040d340036029700001a0f320c0072150f28002e08002e7033cb4801a080f763000118803c1064e0002808015110e23b0804408059bd000a488028080dc7b0055388054080092f3aeab080300800419080048b0098d1006c022e780042141c6c008c08006c5003bcc806c08b49c100007c82a009b96c0432084b697000440800c01bd28003408001a30095408006024294001a12e500000a249354002c61331c002e080e507000c48800e0316cc000a02cce8002025afa800161ca964001e840de0001e0819a4d0021cc801208092ad004b0080480800071080007f37e09100f608000c101b21c8188057cec00040804bbb000f0c80420804fff000348809e080111500317c80fa038da801bc08004270069c0800208019fd096cec8036,
  0x14b45c000cb5705c00160800b51002c5880980803be1007078804c072f60002656c20c00ae50d56800ca080571300f63c8030080514900329482e4b790dc01380800481008bcc804e3575b000946e8908002a03efdc006c059c7c002c080490d00271c8024080358f000514829e0801b470447008008080096b029570809a08000fb020694803020745c005a080010d051888808c226eb000280804bd900834080c00d2cc0003c081da67000b288002050bac0058028ecc00200baa3c001c086ceab0000e4803c14a51c00385e331c001e080dc9d0005f8800c08002a5059f608036080474b00cd1c806408124450008dc8080080095f001e1c80a808004a99392d4807204aff800181c9bf800107e697800325f3b6c0064081c0c90000e4804408007bb00e51c87120802a730321f0801a4258b400220807d3300b05880020ba4ed50000048018,
  0x800515076364806608039830146188018080534501e928804208017090a8994826e0f23e8011408019cf0658e0800e04505c010e03944800240800d010305e08048080002b08000670601d10012080981500881c807c08036cd00045c808c0726940114080103f0211e481000800dc70139ec804404831c00100907e8d00002480ea0674e8001a8c24ec00ae0fc47800de0801549062e54801e7272b000580800043040200812008053f5004ec0802a08000e301de14801a72d928004c03852000140b3e19d000008801008009350028c88044080013701fab080661d914c00180801511004d748046027f18009e0800c5b006d0c811a0f92c802260827b51000114803208a22870000388018b8c868001e08003ad01f264800408048550004d4821e0816c0f00182882bc08029d5025e00818c08068ef010e78800808104ad000328802e0802e3f0073d480060803a79001ef0803008104ed000b108024080025905e818800e,
  0x3753402fa0805dd7000bc8822e080045501100c8138080013300d6548226080eaeb00021080088145a00076cd0adc0014080002f1504dcc00a01a928003e08003970d877c804e04eb60001e0803b81003a84802a081acdd000310802a0698a400120881779000178800a084f4350000fc8048081a4ad000c84809c37727400a20809af300ee08800602bf8c00786523ec003c027ffc03180800e95111e94817c23e4fc034c080c81100161480360a0d280002080045d00599c801e0801d2101f928808a0ede0c000c0b3d1c002808a079300003c8036080033b07ff5080780813027001200807e123c0c00180934ec00443da3b4000c0bb0b40012080033d10e83080520ccb7c009e0839a87000170817808004fd0246c0800c08011270213188008080628d000b488016157d0400360801b73001c808126133ac400025f81b0006439e9280062,
  0x80094d01b2c48020080398b00050c800a082d1f7000150806c0851281000258802c0b56000006081239d00044c803a846d80005c1cbb7800ac0806efb0010b080380f4300000a0800a6700285c800e2987b000460250ec002a09b4900012080109d02b44c801435dc2c003a191c70002a318cb4000c080089f329d84805a080467f0009f0801e080218508dcb48338182b8402b8102ba400100801edd000b7c802c1489ac00880803aa9000f3c801202fb68002a0acf440026039b18002231251c008408000651988ac80386c571400040609240060088dd7500003c805a5d4530008c08001e700fde8806cb1b1800136b2c0d40158802934004e02438800220803eff003984801e08013f3179ad8801208019fd0021b480f05049540044080010101e1548028080035b03fad4802a0800241016308806c080002b0800035129e410002,
  0x50334000c2b3ca4001208000b303ac50801808000a704ad00801e0800239080038f007465004e0809fb3002f88804e130e0c00260d36c000220330fc0114082754500008480320803379008c30806608005811b470c805403c4cc000435178c000c20bee4000854ff14002e080016f4482f0804420f13800169e8a64007e9a95c000cc0800049360e588044080114701e520803a080025727eebc811c0802ce900d89486360802263007ca8807208001190752cc80060802b3d00d92880061dff7400281e12fc002a08018b30011e8802408007f716b420802c0800371017de881b631301c00ae0801e010029808004080007f3c9708802a08b50ab00003c8012080004f080010fa32c0100240801faf002e38804226d48c000c10df9400600e7dbc00505837cc005208079a3000258837a52cdbc040e080024b012478803408009850925e0803c1f8b28003e4a629c0094,
  0x800edb2f1a9880140803a03000a0080220800115b3a59480300800859003a74808a30784800cc93a110007e02826c002c1c54040024080080f08715480a0080341903078c8102080489700231083c00800dbd00789081b2080033b10cedc803a166ae80002080d3c90064cc808218b5b0001a0fa0c400100800ec30015b4804a08004697916f8800408001396c288080d20800443006fe4819a0800d8101587880480803c11000538800a0d038c000e5717f800040800a7f00642080c0080fff1001b6080560800ae7002e548018d2556c00764e69780014080451102809080de080f02f003b8c804c080004708000830605f5001e08005291af220801808000c5016e3080300800301273bd080326e9d4c001208f9a805640800aa90aff0080dec5e7a40010080280d031884804813fd1c006808a915700002c8042080032b0777408112672354000608005cb027150800c0804eb300fdf88098080201b09d588802e,
  0x683b7c001c080026b0800757008ff5001a080142f008a5080f40800bb710d95880846b62e0011c14eaf8007c50b110018607a1b4035408000d303f1a4817a0817a4f000c7881ce1be3ac0006080108520ec20801414cf08001208009550032bc800a08004a906f84080200800a3d0028008034c96bb80014740690001e02ab2c0006582c680036080125f00a13c802a08006df005468809a01b00c0002303a900090080832900329081da16d404002a08014e307ab48800c0a184e9000010801c341b38005a1c9b84001808031210006e4809c0800e5735ca3c800e27aa8005220811a3d000b0c80180dd56c000618730000700e7360004e22f4c4000233ec8000b8081c4470003f08170080135d000df080280813873001da08002080dac009a0839a150005b8800208005bf0068ec800a0807bb300573080720826d25000c5480089ddfcc003a,
  0x11e1a800463130bc004e02e9e00270080856f001380800208003013efd448058071e74008a0873bb500007880e0c10c88002801f9f8016408012b90d08e080960800a754447248142080056500beb0803812c2c0019e083966d000044804c022f5c000e0305900082c4c79400743e5cac00460f0678003e0800e1d2c4674801e080015d27d4e0803604e08c003cc1397c004c0800443003f84807808023a700146480960811d0d0008e88012082154700008480c8046cfc00e8080a5cb00030c818009fcda700000c820c08008ad00772c80400806c310170f48014083187d0000d4804608031270348488048080011505d58880fe08021410042bc81ba5fb51801760805a1f00d1bc800407923c0014080f115000f1c800c58334c000c14f9e4003a0634980030085b9a90002b8802087c1e800309417880040080266f000b28803808010910013788006,
  0xd24d0046e0801cf9008cfc805204cef000b60800e2101d914825e080094f06a778806a071ff4010a05c12000540c86d8001e08032b700725c803a1838e8008408044d70393c080441591280006034a54004c02304c001806be5c003208021d701e8808052080008b08613c804803d6d400065b17c0001e076adc0050452bac00649f42fc001e0c6ae0001e11141400740476cc007c3178bc001e08007d314842880b0080074f0191d8800a0800115080012501ac650224102fc402f408046a9004a5c805a0814a95000170800c0806b75006dd88048082b981000b08837c08653db000150801208060df00417c80480b28e40036080283d06ff3080140c8b58002434c4800010091aa00018027870009c074bf8002a8a362400b608423410000688018678788000608a5bc005e0832c63000840805c,
  0xcaaf58006c080033734ab80803207174c0054085718d000134804812e36c00ea081c40f0001f084a80800c116e0640802abb31ac002a08007b5006078803c081fb310006608042950f4c00020201b8000c080309501420080220800bb70271d4801404442c009008018d9000fc4802808000ad07f6a48074080110b01351c800c128644001c20d9b4002008071c300305c80d008001d300e7e481260805c51024e40807a08009f5052304810e0836eb30002908312080016f08001750139ad0328080dfab000eac802408062e900042c80421e08700062080016102336c804c03c90c001a0be460002a3ef8340006087880000c0801a6b0105688028080005315d03880300a2b2800aa0801d21002aec8016080cf37005208801e080276d00bd248008083f9c00465b5c6000a2080531d001284801808087bb002d9c8060080121d01296c80080814c9b00178c80060800fbb002ff0806a090377d00003c8086,
  0x80121f3ad340814408001d308003cb015769011a082155900024c81b6080007108000df0375a900080800ce3002008802202e794002c0817ae90004cc80340801615002bd4805c0bec8400665f8d800036080970f000634807801ff94004c58be7c0014d36afc002408002cf0800517011955002a08200b10000e881860288a4012a789fd8008c1a30b0021a085cba30000e4805a162348002a08003a10ae114802a090540001e08002ab04f2e4806233b6c00036081f7d7000314829a0805deb00c620805a0fae740022b849e8002408b1a000e008009071e0ca0807608010a50090e4802a080010f0800137129d2100180800cb9286fb0801406bc1800160800503101ae480023f591800b2080025707fcec803208001df21fa7080f40231480194080071f2dab80802e080a5f700231c80180802225004ee4802a0802c2f01cf2080120801c2b0030e4815e0b9d40000424a36800240804429001a70800c,
  0x80227300423c804e082df250001e0802002a820002a2f76ec004e0213d0003008050ed007990801c0d30f8000c080015d63c54080300800115245a6080b030350000d2d9900c005403418c00104c8b0400360c9438000c024630002a0800f7f001794801e080023954c780807eb10b94001e080049d057d38807a75d99c012025843c052e1f1258005808004931241888074080179b02f5a0802a0cefcc000402a44400540800be91c76ac80202ff594005408029e901249c80540801e01047dac802802abdc0078080004708000970e324500720800223699978807e08035bd027d2c800e0807207000d3080160800c31026a9c80240800f59458094800c080040f593ed48146085017f000098809c6d1b0000e2080a9df00297c805c08000df01a72c800a0355b000121100940018076fec00260814629000110807675015c0180513e040252,
  0x80058f029094804207710000140401c8001c3ec52000480800295030ed08050080004f040ab080760f6ec4001408024b500429480a265f8d800280803f41000618807a0800fbb00254c813608363f50002e8805c0802bcd0040d080be0803e1100066c850408450f5000054823a08000ef01e0d8802a2d585c0048aa0004002a276480002c0204e800220800b03062904807a3177d000540b02fa70000088066082b28900079480121eb82800fc0d7d20005802cdf00056064c040012ac4020002408103630025d8800c665f8000a008000710800175024541000c08f6d4500001880024a3e8400428c41a00004080c3a70023e88050220208007608002f505262c80389f86bc0018036944000a0801d09009a0880120811fc9001c5c816a3d7c6001d40807673018538835413a450001e22e734000a08000f113d640812e08002391076e48094,
  0x80c54100193c824495c964052208003350078c080143bda78006c08015d70059c08028059550018e78d78c000c080044500692c804e6960e0003c01cf4800280811093002aa8800208010730e14cc802406c07c000408109570000fc806e10a39800100804223012168800c08520150000f0803c08001eb11d61880021fcae4000a080676f01b660808446b858009e08006074575ec8006148090000a098394001a0578f8004c02dff0000e0677bc000a06d8000056080c109000a6482140800a9f6abd4485d801bab40036038cf00034080dc930057788050080c72d006728802408000c703ebc0801c020e380014656aa0000407183800500224f800881c9f980006242fdc005408001f300aca4805408408c700006c80060801393020f4080a4044b5800a808026c300188880040b84a00074081a975000118809a,
  0x8021410174f881540830bb30000f081580875200030080022d1b8600830408caa8020c0800df301e3a08052100000d3219b480a20817d730005588098dd2a380046080161901ef0c80380408bc000a14494800022f0234003a0803497003fc080a208061550014c48056080610f00fa7080be04a69400180b256c00502dab5c00708034cc001e5deb0800140803509008e4080540d1638002808004c7005b08805a088daa30000cc800208007c300aeb0804e32005407b40803565009c54808a153348002c2c42e0000c2f47b8017808001a37964b880180802e03044fb88014080013708001d3012bc1002408df68001607df7c00060800fbb00774080540d63c8002a08fe2c000808003b300b86c800608006fb00e6688070097428001408015b501c160808e1770e4001401cb9400060371b0003c08001fd009ba88018076828004e,
  0x8865250000488156080acf900102c81200ac194014a1299a8005608000d301cde4801208013f3010c888088080298703007880921ccaa401180605940074143bc4001673ee10006208025b100139c8018c8162c001c0800139081774802608086f5003d188004100006102d5d0804a039b2400429deb68004c08003f1012c0080a20802a6b00098480620800b650033688054bbc730006c080002b0591888580080570b002e688116150f44000a7d0f88005a02124c000252cd8000040800469038aa8800e21975400483345dc0136ddd7e000480a67d0005608008c3002284800c73e68c004e08000610e93f0c006080060d00443c807206f2800022081fb6d0000e4808429cc9400386b984c007810f0540016333048001a0901cc0040080b2bd00060c80062145d8005408005290033c08002080235304f12c8042,
  0x80062f081be880480825bdd001008803008009230172988038338b88014a0808c9f002444820eb303e80036083911f0000cc802c137b9c008e051738011402d000005a0808159004e0c80620400480040163e7800a26d88c400320801af30072a0801008000610558c0806608032b70802d48008086b4a700008c805408026590074b480100fd8cc007a065ac8009c080044500f8f08042080099b003ab4806a080065301aec881200822dc500103882669107b401d4080606500cf9480160801fe1044b98810e2ac5dc007408007c300674c813257ae10001008001f31001d080540800cb9089a18812c2b1130008c6ce3a8001008001c1d4e338800e05f95c000663731000a80805461007100807e07b33400063aba88003408008ad0137d0803c063af800420803ae500d6d4803e2582f8001623f70c0012452b0800500800e9b0037288418,
  0x80097100207080385f278000280a449000d808005ab02058080f202773401de08000830367e0802c050d380114081906700046082a608049e700e75c812408000670534e480366fb5e0002605941400120801d9f047f9080122cb33c00040801a7d0abfe4801e096d38001e0ea8c4006e03ca700052080052f32b1dc80560800871001d60809a2b4f3400c60f6420001e23c8bc0008080463d00076c805e042b88002408019b5176790805a047e8c0098261964021a0c95b800b608003df91103c83ac0800503097b3c80d808126190000cc8038052424004617cfb8002c08015650152f080460244bc0020080b52d000154805a1687d000182c1380014a08079f7001774808276c4e800085051c8001008009a30cbc58801808008cb015be880560800d017bd93482440436bc0158080715900b704803a0801da50a9bf0800c,
  0x1d370002a08a73390000848006080ada1000c30803c02b818003c0800745002b20802a18ae540020128f6c02eea7e490000a080267b074c048054417f84001e87f2b80020080076d0addb88040c12288001208045770025a4805c0aaeac00f608014b70018b0802821cd20000c10001a301fb18802419fb00003e01d09c011a08001eb079fd081bac3069c01260806c190076b080240480d8002424ea00005a0808cc5002ae4806e875230004ea03aec00400803929000e3480260858ffd0001b88094080378d003ea0802c0b2fd802e607bfcc017c080072700be34802e030228002a0801a35001df480260807219017098801e08012cd0010cc802813176c00260801343057d70802e02fd84010e7ce2e8000e0802923052f0480340802fc3026a84806e08006790052a8801601dc64001408155b100167c80240802b330005748046,
  0x83648b0006548086097d0001a8c90570000e0801e3d04e52c80ca0dfe00001e0807cdb00647481d411535c0032080acf7000218801e08032ed001cc480300808d0d01075c80340829daf0000e480080800a1f03dedc801e05f8e800660815e40066080065502cf308030934610007608037490006cc8072080042dc7caa0807e278184009e080085100b82880700b59c8001208015370030e484fa089431b000070807608000fb6321e4803c4d673c002a28cf380038102c58007e0801b5908bb4480a8241b4401f208060110023c8807808dcd4b000028805496d5800004032d780038a94b280064081daf7000240805008009f7009220800a080028308002a101310500303eb344000808098f9001bbc80340800cb90d6644806208001d3014ff08004080026505455880241b08a000ae0a0fbc000608006110ca2d8805408000b501a25080c20800065042f8c84b62649200058,
  0xc93b400600800fd10c131480180423fc0066080044f003de0806e08002f547516c808a080159b008b30800c06858800b201f14c00840852a9300003c816a082e357000148804c82f08004be96130c0166080079d07ab98804e084414001e3b6e20002c16f8e8007008008e103d3988042080152b171a74800e08002950a8428801008024f508ca7880a84370e8000c080002f080007107cb0100202bb2c0000a3db6e40038060994003c17245c000a5e1310000c08000bf026fe880c2080096b001db48082080098f053c1081400805ea50004f080ba080f709000334801e0801609026de080940a1cb8001a0800e59002f9c80240e027c0046063c90003008001d316cef0801e1c0014001e080591700d93880ba60bacc00d2c5a9c0005008002a1009e6080420811b2d000104805808bcd4002a0800a7f017fe8805408000df0b925080fe19db3c03f4,
  0x8000b3080014b02012500420800ad9624498805005f6980018060938003c08ed60002408000f10105f8803c080009708002f90226610010034bc0000c0832e4b00049880260800a8101c19c8012080003b08000430502890004080102b3e4150800c4e385800da0892fbf00003480241a5fb4002a717cf8001c0328b000982bbe20000a03dfa401380800bcf002394801a080038b5bc8988084081e94d0000a0808a76207c00ca080007108003f50808690234080006503177080e608104ed001c3c802208008e9004080801e08078dd000f6c803c01c16400860807b8b000440801e08091c1008a94802e175ff800fe1844a4026408000c501e67482bc08006cd0070d4801808001eb00b01c800208000df9eea0880124074ac001e7f8aa8007c0b66a0003e5a0ff400ba080010d0b6cb0800a080181d000a14802a08001c1035fb8806208000c129e604800a080120d0764d08018080fcb5000600806c08366770001988006,
  0x806f17002dd880380801813007718800a0804a410004448056080fb93000b188028080006515ee38803e0802ea5000f7480ba0800a5757b468803c1795f00018261ac0000a081d37d0007ec800608001612866208014a0ea280078772918002808021f10013f880cc853e60014a0800955070df4806e0800a8504ebf081c8080015b1407a080a20472ac00be08002695b806080360800b3f02a21c8006080002b0fcaf8804808008270f9cd880aa0800dd30659a48082043500014c08092ad000b98809c08000970185b080d65bb1ec004215810000120802e07007b3c801402d82400280805b4b000324800e0b04b800240801543002c00800a08004a302ef148072080289f000d088020080adf3002068807c0804d8304101081b00806e750002d080480e30a0005c080b7910005f8801c080014b08002390755710006d849d4003806d7fc001c1acdb400480801c1900432c81644b3b9c0244080549d00981c8378,
  0x9345400220800e876ef9588036080085f001e84801a2f7a780024080015b00ded0801c0802dc5003fd883ae0802c590062348476080b0530003d080340802ff5002fe88056238534000c1610e40034148284002608092d50067d0801608310c001e08027af0157f880600801855278418808c080387d013d30805208004e100bf948048083c48b000054800e9aec400004054cd8000c1f746000260804283012d6c80ca080006ba56840801408001cd0255e8805402bd30005a080063d1d05ac802e08000a7019f20804a0804e2b01197480344d6f340032080028101c70080309189e00004143f5800120ce004005408001510162b4833c05223c003c05862c006e0831e4f000200808408015cd0017a8802243884c002c2b8f4c004208227dd000428807208000e308001d3066f5d0012080009d04d710800412fc180032030c5c001e0804c610003c8802408001a308006490159a10544,
  0x6d5240001e081155700030c802045b8c400880a3004500000c807846e834002a02be30005a09d4f400206002b4001c080607300837c801404018c00280870b790001a4801e080fdc90002d08080080b5870061f080180d45a000eedb045c0012080028d080038b00d0e100480800cf100375080080800035080007104c3c1001e08037a90008e480480800139080019106aaa5001e080044f361898802a9772f400d247ad4001d84f3650049a080a65d0001c4824a08005cb13aec880425ef97400320418a000422b9bac00340800067209124803010a3c4003e076be8004208065fb0012bc802a080b38700244080820800c1101e8ac803202f378002a08001251ef814806007f03c002a0299f0001e860d4400280800b291a39ac80264c398800100803cc7010c68801208015910ea78c8008288dcc0012080045d003ee0802aa49bc4006c08007d346d6e4800c,
  0x47311400220947b8000e0803bff02da04801e08028210005c0800a91a2ec003205a2780022247dac00aaa73a10000c02948800720d0b6400400791dc0012034cb0001e9570cc00540803659006c6c800e11711002b818782002581bcef003c003619000400800209017b5080b6035b240022080279d05cc408018080033707b270804808001f703f48080a8080044faa54d08006716a540012080003b080013d1bba01000c08007c9004d888008080033d008e4880ba1abcfc00400888c690000e480060804c0d001128801e04ba44002c0d3a5c002e0884e8002a0801619002f1c806c128ba4007a11e838005e13cc44001a08004c7041e88815c077e6001cc0800955214c08838608ed5810000148174080079f00476c800c27145c003a08000e503c2b88066080047f0232748030085c4d700027c8024c3e184002a,
  0x8dfcc0012048ea000e608013ed123484801608031390036d8802a080a5df0067448026080006d08001cf028e3900e80800337016c68801e3f8d54003816602400643f396c002a080003b080033b2087d1000e08003c700fa9480e20815401000c3080260894dc00fa0800b2901a91082ea037fe400c6cd2ef0009608000b3141f4480c408005fb005a6c82ae080760f0102a0807c0801ce103ef28804808000890e521880202a78e80028080092b002568805a0800377005e1480b009e53c00220fa3b0001ab58dfc005a5e718800400b3d180008086566f000028803c08000710714808028080001708004c12852d1008408007cd00349880080807a1b0007a880dcbe51e00360795ba000180800d85068a90802c17b11800340992700068022d20006608009050060a48048083ed770000bc81360f63780044c17a5002f205c8bc007208019c7001488803e080022d3bffec8078,
  0x2d0c40016080037100f5a08062483c74003408004431f737c800808746d70000c4803408848e700003c805a099408001808130190006d8806202e204006413d5140048081ec0b00009c8026065d70003003d090002a0801e8f071f6c804c0502ec0042080c101000ae0800e175abc00d60823225000a98821e06148c009a080045d005ec880060802479125b2c801e080006b117120807e1cdbbc00f25f48000042081127f00016c8046080566b002b50801a08008db24e764803a080006d460038803808028db00440880d250d4fc0046080788b000c7880c254f14c005a0d9cf002eecd2f64006415b42400120801025019fc8801e50f49c00300803cdd00249c803c065c04001e54c7f8000c0800ad97542c080023c92e400340db2ac0122092a49f0000108118080032b03876082f6118fac00120502d0000a0800f53024aa4803c,
  0x7394c000a658a10004a31885c000a02a34800560801cc907178c800c0800f07003c7c800a0c63f0001208f0ac001408000c7013aec805a08009f7007c10802a08660a100014c802a080acab0011388040046c6800243a9c800012080391d00066c804208161270005e8803e0803b11042d9c809013cd4404f6281a3003f80d35e0001c08004cf0054a880c812e7e8000a0984fc001a62c3b00090034c3000163d22640002ca1500002804545000788ee3c000380816f37000e9080160800fa100c8dc8020604cc400340800d2b063dd4801e080003d080006123de4100260531bc000a0227a0001a089940900004c80481c57dc00c0080416500a8bc80820800aab005928802003c5d8001c080694f00042080c0080055d00402083440800cb5161d68821645637403460800b514a1360809808001cd25c4508058080042d2be480801a,
  0x81399f000cd8808c0802d710b2ab080060800e17017ee480a8a9280c000c07d26c004e033d00006a0813f990006b4803208004ff02ec1880540800527002ea08004081a91b001a588044986ed0006408036350053e880c878854800a23ad18c0574080467b00aeb48042080490d000828801a080149901794480cc0806ae7000f0480781f4224002e14edd00018080028d017dc0803008000df126660812c08120a9000198800c080040703b5508008080cbe90003e0801256b51c00b436dc9c003a080019902ad20806603a14c001e080017f2f3898800825b068009c51307000460803e0900264c803c080019108004c700c715000e7ed45000041f5b880074081b8170007008052080022d0229d480e66c5a70003408bd2800120805cd7002724803208181250000a08040080134f001620835aa2cd14005c0802e1904675c83acc3eacc00a474117c002e086ad1d000228801a,
  0x8007c901ad24808a0800047144438803608011f540ed74801a0923331000038802804591800a208033d3007fbc8044080134f0089748018021e9c00420800e7d044f1880420800577006c1c802408095f90030ac802208002652676d880143f37d000042ea808008c0d865000600800425006eb0802e08000711e01a480300801183000cb480181ed01400444e776c002a02fa3800d8080077904bb4880069035d4004208009fd007be8801e080024b0958948030080496304714c80820800071080026b03cdc9005a08020e3028404811c080047f263d14804226e6b80154080c551000750802a0801a7d0d34dc82ca362f880102080a3c7001a348132032b8003c008009230231008014866ab8003c080127900142080540435c800840805189000e908028d47960000804c0f00048080020b01864080225c1a8c002008012b900229c800408007790079bc809e1cbe7800a22e6a740046,
  0x8002d70f9f88800a70b5ac00901a6e8c0050082cdd100016c802e08abc0b0000788120082ddc30001c8817c03c44000fa04f794011a7792c8003e09661c001608008dd0f1e90813a104cec00fc6b08b400180c10101000004805e32f4a80056030db401f80e9c84011a0803b7b04c0b88070080014b080018d01e0d9003c069b70003c84dd28001e08291d900089480240801a93060b048146150b48027616334c00b20365e8006e0804f6d00138480a6080cdf1008370800c08006c5021d688054085f74f0001508006bd0b64000e08002c5005698800408096c1000900801e21c87c00920813a8f0003a0801008032d100bb8080500829a070000a0800c080163d0015388034080446503696080ba0800053450a7480120816b0d0004c880d41af4a000dc23dd6800024690fc06ba0800fb5002150802218134400420800d13009bb8802408017a52459a0805a,
  0x8005fb08006bb0041b5004809aaab100001c8052083d7b900009081580325c0005e3891e401c208000ad09c00081a07fe140003c0a326690000088024178c000136080039700fcfc83ec01a44c0048080009d08001e701e065007808ea325000014800c0805deb000e44800a6c8d90006653af54004e081e64d00046880060811a4f00045c800c13c644006208008bd053bc0800c08006df0091788028081c8350001688014074950000a080004f031524804a08012c133390880a80800397365a28801e080006108001c90b64350250732ccc01f46f60ac0028080076d2ce08c804e080003b7003f880480800095080023b1433e9004a0831bfb00009480540802a8902c50c80ee07b66001c22911d4039608000675169308020080050300ff508028080772d0005a0800e0800cbb0011ec8028081e3350010bc800e08021b50a2fb880180801a2f00a658803c04f99000100250b0000c0800469219198806c0262e000560804bdd016d448006,
  0x800409004d4080020d2c44009a080032906e8c8803208002772901f480b4bbc3ac000408021c7005f7c804a080bb610012a08042083ad8d00047c8064081e3ef000d44801a080083f003e20802206c3fc00a2080005308002e319d3b9004a080290300281c825608003a10105d880840ef370000806d0c000300cb7a001a808006bb45b1f082c40fe5980002080432501ef2c801811f2b4002415a0fc001c080006b080015d04adcd00480800265016c44800e0214e80036465b9c009c35eb14009a03f9f001e0055bf00240047c1000329fad24001e08198670014908048080024b00b0e080545a0c28005819e828002a08052730073a4801a08013450212008028084f73f0002d08050067070001c08006b9dd9a18800e0807a15000b1480b403caf400a84759dc0012937d200042080480b005804800a1b0c4800081eee1800120fb5cc0078,
  0xe3f9c001802ac94000a8ce020000e0d9dbc00841d8dd4003a080138b01e6a880fc08c43000c259665c007c08005fb01a06482f608003a1739948819e08023f900868c803c081278b0000c4801008152a1001a7c800c584064002a09b7d800141b39800004080249b0078d8801e08013370e244c808443c524004e08006df83e7b8802a08001af01b24c808a080008910a730814c023d9800ac08511a900024080320800ab50091c4801c236a5401ac4c193c005408023ef00781c803a080280703c4b0810e2bfc8c002c0885bc0058261edc00bc08bb6401060800043048d08805c03f650000a1216a4001e04ea80013203b22c009808023e302f144802a08017ff004e888060c2b6b802940a6a900208080099b0dd9a0800c080ca730011b8806007f4e800240802ee7031f808134080041902009881b617be340076,
  0x69fd800ec022ac0008208e478500006c81980a7754900000c8212082ee5b00095880303da79800180800c730080388024643d900004122ce8003808673df0000288076080090510131c80a40800c0b2279ec84ea080002b44ead08036048024000e02417800280802d1f0005e8802008001612cefe88016080c51b005c64802008077e10013fc803c3c21dc000408040eb01e1bc808451bbd40032080fa6d00032080a0080042da759e080120800fa1048c548014080035900b4c4802e212d78002c07dce000b4080017b0227a8800a0800e0962b284805a080959b00117080060803611007a048072080eab3000e4081040c891800840801999041d7083b808003d700abc08030080a2830005a080ae0c40d4005004d01400a6080009d08000e90cca390018080457700e7a8808008026ef002888800c080062b0a29d0803c1b5c48005ec8e6a401ee0801d0901a9c0811a0bed8c007608001cf08004490082e1003e,
  0xb89680132080683f020ab480180a7b7400480c70ec000c0805dc7008fdc803e317d5000180214600052084553900012c800e2abda0003c08016cf01319880b408011c306a60080280800125080014b141e11000802d2e000061d989400040800d3f15e16c809ed2fd700282086fdcf0000bc80240836bc50006bc811203a9e0016a0f30ec0288033c64002e02cee0002a09702c00120800e710675188014080fa7b000400802a080b1650008fc81a215b268002cadadf000280800eb1006840808063d1c000660806811009314801608006116befc8800e08848bf0000bc80100a9a65b00000c803608b39a100006080c0080007f0826e0806e6e8f0c003c08001018d935c801602b6e0001e01f014010e08029ab07855880de02412c0170020194007607314000da080213515e59c80a6080077333c6c0800808000ef080061f01ca91003a27a3bc0012,
  0x1fdf400020800493050600805a0884e6f00005c802e0803059042090806208005150129d4809a080007f0e4168809208f28bb00003480ea023c00006a13dab400ae08000b55e3e3080ec08001f700fd88802a080050300b734805206b700000208000b5080015114c3bd004201be18000a37b0cc006e08b411f000028808475e780007e06f7540054a99fdc004c0b088c0036080085f0d07b8800614f34c01b80cdb8e900000483180a6d9c00400802ea507d52c8012929f58006c0e6190001408005b3002828808208030e5003f84817c0801ca300125c820a131f98000c0800e59023b60801c0801a17021eb88002258db4003c0a53a40046080002508bda080ccc63dc8000208000a708000e501d45d000a15c930003e4451e40070181ecc00ae080402501ada8803808002d724a2c8803a18db3c02b20802f1100213082a0080a4cb0049508038080071f004240801c,
  0x8001cd080023902faf10008436ee0005808105050000f0800e3a55e4000a08005bf9f1980802c080cc41009698802a02fd8c000403a1f4010a133918008a0815f850000d4806a89ebf00008082fa31000340802a0655dc001205edc8009c080017f00d4b081b00800e710136f08298080010d080044302628100f00851a00036080497300575480aa080067fc5002080d8525d70002e08001cd00a26c800e08007510311188004056070001803bb80005a08016c30425ac801a0800a390183b880c00800d871a6f0881ec0800a7f01514080ee0869ac00120801a890411c08020033400000a08007e100369c805c080285d000d3c807643627800120800d81004e9c803e0800eb9077fd8802a081a123001484809401ded40096031b0001e845e210016c0800a75001a8882220801ca5001104801808003a9010e0c803c0f3abc000608024f500132080060842ad300015c806e0ce0c8003a,
  0x8b2af5000024805c08018130018ec806608072ef0008d88024bdcf800010080059303c120802401e8e8000208033f1000b6c804e08005bf0f09888012080aceb004b5c803cc94abc0018048d9c001e02ddf000fc42b498006003d0b80064080835701671080620802e2d0093dc806a0800fd10f85f88056080810500026c80f40807525000e348140080f5950004cc815a121830003c0808f69000bb882a008008ef06f2888032080092f00aebc803c4ed12c0042c7ca080024080317301f730801e088f6c00060804297007fa8803c0c1610002a72fc5c001208094a5008cc88058070b18000e08006fd0c733c801e1600f000640800061080050904b2e9015e0814f81000de481420821df300145880bc080795d0100f0821a08007eb08d2ac81200800943c115a4805008000c5082b3480cc08969530000ac80463a4c58016805a738004e08067cd0029048044081930f000094803c08099d7001994802e,
  0x7ea4a00008080130d007c90811a026b240016080007108002b303bf710026506b6c000408010f31669ec80360800b0300bb50802408008f90035b880360885e29000024801808001910b5254808408001af00d914807832c754006e080ad3f002a28803c08001390800427031e4100785331b0001801b8600082080628d0281ac8344080020903f4f480d80826ecd00049c80ee0804a8f0273488218037b28021c080006bb350a0801015a6800008080078d01b950800455e3d800308dd4e8005052cc18007041afd8005a031854005008001a506ac1c8082050d30006c08000c108000df067f99003c8b39e000320801a6b02be44800ca5520c006a1c1a900050092dd000ca08003c70800511009aed02e2080046900dc98800c0800a990bb080803e0800e9b01271c80300a9bdc00840cd650d0000048172d763e801e0080489700b868810e0808f150030b480c00802ce9079cbc800e083a93d0001c080fa,
  0x80dd7d001290807808017f5011fa08038080042d012430803a0800b6f0288b480d808066070220148068115354002201f278001a6d9c4c00d639e23800a210cac4000e4fa8880052080a301000c6c802008266f3000574802e1373b80086080003508000e5565dd50286232fe00060080009508001cf03cde1014003a3a0003a08001af6cdf4480020800bc301e508801008850c300007883c810000436ae268803c08007090d0f40800a08005d50acdf480180803ca700a164808082634c007608338f30000908006332f1c006e080149f00597880e408043330004a08096081bb5d0004b4800c0800191009f7c804c0811d5300012c807808902e70000b4802a0800ed1006b40802408007ed003618803608089450003e48044079f540082080399506e280803c08606d700007880a8080373f080cb882840800d2d037d3081de0d26cc02243ff0bc00340806c830086c4804e080546d00ed1880020800833014d5c80764244e8000c,
  0x69570007408115eb0028e880ac080058f55ff50801e0800d3f00adac802608001eb09b3a8800a1881e4003c032bd40086983e700012080000d080047f13e73d0018080052701e0048024046744001c0800e6b004cd4803e0800d5500154080f408008057f2198804208001e70cb9948002511450006c01f01803dc080146b0258c083720800dab00a3d480982c02ac000c22a8640018782e0c0022080052701f3208026080010712bbdc8004080006b03c0fc804a96d3d8000c0800de70217a08028044250006e08005ab00cae48046237738008c01aef0000c0804ce7027bf88052918b7c00260a75ff300000880240806641000380800a08002e3005fac8078080021d119f1c80c008000e3026a8480200800cb3001aec84bc08ee1d100002c832a080102b00b530802e32c01c001e614fb8003c072ba00020099220000a01e264006208003df006c9880280800239080024b03cac90054,
  0x801cb702b3f8802008000a70212c8803608383f300007c80360803a2b000950811250cc9400a208247c1000a088144052500028203762c002608003df016570802e0800eef0043a48038027d94008a074c300034155298000c0800c11006e7080389303e0009608c0bc0024082e20b000754803a0802be70b242881c21fa03401aa0878467000060803803bc300012080050b011af4800c067a14005a055fc0006008000436c520080120be534002e0833fa7000180803c08987850000a8801a08004cd004de4802a08009ef01cd80800608035410043cc800c080d74d004c7c807c0801307073074807e05fc58002607175c00a0080296500d5b4802c05d01c00fc13ef740028459eac002608007eb0047b0804e04207c033424165c005008000fb0b4424801c88635c00060801a4d1f210880602a5c8800ea1ee5440482090064f0000108040,
  0x8382300006612c9c0024080007108000970435fd004e63714000624ac75c013608001eb0dfa7081740527e8025a0fde74030a253020001e08004c700351c802a08000df08001611529110044080022300bd6880340800cc70f2fa0801408001eb0181e8804c08000c70d0020803c08001b724c9a881c408029210216e080300808189004240805819b1b00018080040f0515a0801a08b5625000034800603446000720ce19e1000004801e0800065056000805208001c9080025902ca2501d60bfb3000220743ac003208002ab0162e881d208000f1031e0c804a2ec0f00018090fa99000020801608024790024cc8032a9a6f00118075c60011a61ad0c030207059800165488d4000e08009070738e080180800053080015b13585100102dd830009c063f48001410237000580800af1197100812008008712ddd40806c1365d8003e08156a90009c48046081d11d0001e0804446e4a80028,
  0x8951df00004880326797cc000608bdd9300002880040810d1b00315080149274e800120b342c00640800517006d8c805608002ab74515080340801655004308802052d188000608069010010e4804c043f2c000e08015c5002a28800a0808fc9000a2c802c0833b400160800233078e70801e087755d00009c801a0800c91095ce0803032bc40000a080026900ef9481320247c8000685140c005c081b22700018480303efc74005402350402f808004fd05fb7481ca08018130c6788825e697d440234086aac001004c13400381983340004080157f000f0c8072080008b2d9cd8801454631000163a82dc0008080a03f00f0d4803c080e42b0031ac80243ec89c002208005ad00c930801a0801d9509053c80340847e1f00003c80180803d91016794806c080098f0f42b48002865058001c0801367011970802a17670c0024080099b00486c80782fca9c002a,
  0x7153ec01a602c7e804aa081707b00025c80a20b9b40002808084cd000e1080120800ac101bb648066198480000808079b10002f0801804edc0003431921800140800f430087b0809a14b7f4001a086a77b000038802e080653f001fa48048080026b0c672c803e080e7550017608076086c88d000024804e43b31800444947d0048008000b301c07081d409d6b800340800347007bc0806c08061130008b8805a08000ef071fc480c2080013d08001b1017651000a08002a1029b7480440801d4100355c800a08000b509150080e00801d23001e40808a5b48cc00d00347c4000e0a5e73100001080240801da703f458804608301fd0006548030dbf444003205c438006408052b1001a7080c2143ac4002e081c735000150800c0aac58003008009f52c881880600849b070000d8807867d7d800864b259c00e81b2ed4019e0e97900314080303b000568833408d9f91000060800c,
  0x70a440001608004eb0ce85c804802d0e40060080151f0a85ac801e0821ab7000348800c08015d7103ef08008080492b00b7208028080c4f10002d0806e1dfbdc000a080076d00bd60802a083074500026480440e801c003a080006d05df90800608006d90cf324806ca90974002608002230800257008b61005e86a1d4001a3b2db0000a074cac001808000ef08b47c803208007d3036ff8803a78399c001ac91960001808027b90b2330807008000c101959081da0775bc0002080067f00de0881cc77b50000b44729f802701bf4380272081b34f0002bc804821588400421a9bc00060083180500020080101d0a60002c0801999000f888004535f80003602016c000c08ad1400180876751000024804a0b3a28003408679510001b08050080015d04de308024a4fd580012080dbc70003948042080082100214081080800025091e50800c071db801ba,
  0x8155b9000708802006108800160800b3f159aec805448d2fc001e0801087000eb88036080088302a21c8006121fe0002c080025703d59880a60802ae3010a4c800c08007c904e7148030080139100e334800e0826fb30001a8804e0810805000a64801e080013902f7b0803669923c005e2b63c8002a0800463014154803c3da52c000c080080f021b948080264bd4002202fac000b0127960009a08001c102b74c801a08000ef012688853e139adc01f221adb800cc080028100d50080900801343001f20807e0810a2d000a5c80082ba8dc00120802291001c70805408921d90000388012458bcc00060801073007618802eacce24000e145e2000060801af309e5c480780804d330006ac804c074e14003e9b3510000c080144d0198b8806c028c6000b213347c00660574b0008c083ee7900005880d83c362806d80ef3080036084d240006,
  0x801b0500112880080a35f80010080bacb001ae88020088d38005e02dc0c00380800ddb091294801c080017f00f7148014080079d0a1cb480403e3acc00fc8f183400060812e47002e68805c080055d00ef50802a080422300151c800608039290004108036080254f04141c80060800529087a78823808ac2f5000018820401f62002f60805d67000314801c080022dbc08a480020800c6d01d638801c1dad80003c080011b0cefb88032080507700206c80642800005357954803c080243d00201c800205d82000764c5c8400261cd468000c080315d0021708012078b84001616f4400018080085f939cf080cc1e0fd8006e0800a6f97460c809c08001df0ec53480580800b2d0224c4804408004491af2ac8058080ee63001bcc802a01a388012e778da400420800acf1b2a98808208005ad04b72c800c963ad4022a080011b018d1884e60834c1b00016c801005351400363eac00000c,
  0x1b8e40010019e2400120805cd7001ea8801a0affc4006c080757700021480280800fd10025ec800202d4b8004c09bbe0000808003b900c550802808015650485408132080041b00483c806c082585900093c805c91b6ac005a0ed1a8020e08003351cc80c82a608093b300b730803634a25c004282e6c0004a0801f91004ad4800c08636a700002c80b40803145001ef4804208f41fb0000288030080028d0b6ee8801e080d53100061c802a08000d3026a988022081d66f0002048072080dc270006f0800e080004f080006d191f0d005ab263c0006a2f5f8c0048441aec000e080095921224080060804bf700049c805a08000c14c13008090080553d01bfa083340808c1700094880140801253178d90805e07aed40020bc28ac007c1dae6402ba0803d910111f881740802063101f0080ee080c1150001ec806208040f901a4a0802208002957a34b4802408451610000b4801208009430549f0800e438b9c0016,
  0x2ba344002a080109d03c2308118075120002008ed041000020805a080abaf001fb480460800aa9008e208120080003d1492e08342270864052eb0d2400020892b800006080260500524c804208020ff0093b080b80803805065280801411dd88001008b85250000188060080044f62bd58803208003ad3a898c801e783098002a4a8c7c00243a880c0066082880d0005f080220800b2300d92c8030080eadf000dec8050946d3c00122dda9800368bc81c000a0800683023e98802413d1c000301aa5a00054084c33900010880264a8ae4004e1d2670008208000656f6b1c81b8138664028e0811e1b00464081fc080005916c7b88242083210d0000c480660801c2d009538802208002f9012d74801e37762800060fbb440008082ba5d00019c80520824acf000078802c0800305008060805a08000ad015014805a080d0c100015880940800f31006c30800808000e53ebfc08072,
  0x1e5e0005e0806faf000a44802008005ad00ef74801c34764c000c7916ac000c08000df02b794805c1f280c00060304a800580800b2900abd8801401e2e000060801bef0079ac806008015c100dcdc81e408016130025a482ea0800167084698801c080427300d740801a52e6ec001c0457bc0006084a59d00028880600e6688001865836800b6080229f00feec81620a36177000008835a85d5ac002453f0cc00060801795046ea080120305140016080e791005c10800808001f301a6c080460800c2502850c805c0800101016124801c95142c000608009fd0088f8801e080014b018ffc800c080016107dc9480320804a8f00938080221d99dc01440803b1b0012b483da0800fd11382008024080008308001910c11d9403408013bb13f8f080244257780050a3104800520447b4003608ebb83000018804e080094905844c80260a9ab0002208000df5fba4c809e08047dd01d7708006,
  0x8379400280283ec000e080042d065fc0805808004fd016710800c38de28004208000595a795c80981689ec00d208025ab0033e0848a08c4e4004e7a391000624c22fc00602a4bec0046080044f0d45e0803208001a3396ea4801e7954c0004c01f9c800da08035bd00628c800608012df00143880220800e710012cc80243c87240024719814000c07374c007808000c7034c2c803e0814c75000110803c080de590007488004080a6c1008d30807808006c50d4ca0800c38e93800aa08007d300b3ec800c0841a0d00025c803c6c7b7400128fa700001c0810993000be8803c0841ab300033083da08000c712b57c8072aa47580010080023b017b0880120800337080064900a47d000208001b70645108060067bb0000408007f71ba458800ec81cf40034020a6c03860805cbd001b88810c04bf0000cc080122b0025c880860800b890ee3948042080b0e9000148803c,
  0x818c7d0008ac8036b73060002c08023dd0006f880b40228a0006008015d7000b60831c080faab000ac8802a2db9c4003051dd1c001e0850980044232bd0007e06c43c004208000e30800371017a71001e054b140040971a24005a08149cf000240803601b9fc032008084610002b4800c114694000a138af8004e0800aa9002a0c8038039ca4004e0800337080049d0079c1001e45e17c0084089d14b00007c802201d1a80006310a1c001e085dd0004208001af012f0c817c2c8f1c007c0800851d62ef483d80802be70c6dbc819ad57dc800a208006237a3b048018080442302dd94804608000a31d41c8800608000d304f524804e08007cf0045908006080154301143c80140637dc00060241d0000c08042b5033868803c0579a0006a68cb2c006622c6800018080079f02b8f0813481ddd80232688c8c001a04c2700012,
  0x800cc71ab2ac81ec080c2bd007ccc80760802659007e308014299648002e08010f11f6fd4801a0cbd5800280297d800e40801bc5004e008066168024000824077c000a080028d37167080f00f36900038080637100ac40807c08006bb0477a880302afbe80044132be00066220f9c044a080fc950009808034cbfb3800366e05740044080091d011b0480167477f8000608001c108007db00d5fd008032104c0078286bec00240821c0700131c8022085790d000030803e09964c0126024fc801980802dc70009e881d808c0c430000488012080013701310480120421800012098c3400062193300014082283b0010a8803c08008bf01e1f080580800da300840083da081131d000cac80f408012df001f14800608047bf00169880140806d0f00e5f0801802020000a6b0238c0042080059502af90802608011390030648016504c48009e8095640058,
  0x8dd2c3000014800a080015d0c3a5080020836e7100046c8066083c187000040800a220e24001208001cd01d2f880300800281022b7880c2080314b000c748078020b4c001003843c004441a04400780ca1b40004338cac001208005170cdd708068995e6000040862cdb00004880380b8e58011403f20000a23e468c0226086edaf00009081b821ad000034329688001254ae6c0042100001d0ae690807e08006a10f090c80600309e400860858dab0001d88010049db800122b4a9c0002080413b00082080540243c8002e080015b1bf51c804e080002b466bc08092af997c002e0800199017340800e08024dd00385c80ba0699b001fe02939c0190080319f000e4c8008080015b02cbac804208000c11ba180802808004eb01c710809c08035b70423d8825a092fe400fa035d30000602b53c003202f0200036080521900030480f0,
  0x1de1400fc36432c02ca0808e750001f88068080008904ac98800a08002a1080063d00903d001a897dc0003008010e70e23a080340800b1502e0c8800e872f14005e293220006e04c7540064082af6b00006c801208000fb08001f31510f902c0080055d09fc28803608576c00060724a0012c167d38003608006f100f04c801005403c00260800cb300f8508030728cb0001e080024b9b233c802208089d1005f70802408003cb0170e880840806ac100228080140800e9b034e88800c0800593a6e740808aa1d98c002e02f8b0000e080099b01c8c4806002bb44001816a6cc006a102db0002408005f302ab28803808077f9000578825008003c70d15f88222081af5f00042c815643b7c80054153c00001e05d90c003808002cf0ad2b480d0331c44002c2c297c00160808d29001cb081160801de10023448060757bec0018082ed9f000644836c10eed4000c,
  0xfa710001e08002c50f0d4480420827deb000210803628e654000e0802c2f02b9d8805a0bbd6c00a60805c0b000498801a08175f9001774801e083f233000508800a0bea7c00f808008e98b642c803c082814d00041c800602c8f000660800bcb02dbcc823e083a9bb0006d880060800dc9004ac4802a0802d4d037f38807408003a90a56a0803c251dc800340802c230679808116343d9c00360d8db8006427b16000ec05eac8018c0804771008f3082560801e2b003b7c80060d32d8001408016c3001d908018438c20002e93bed4003887353c003a9ffae0001208002b3008afc800c08211a900024c8062080007f0245e080de042bec001045534c003602b8a8007e07bbdc00b0083fb4d00043480060814e730004108022080002b08002f935c8bd00a855a6340060020a5400200808a4900067c80660a54cf300001081000807c190035d08066086017300021c8210,
  0xd3635c003608002590a0800802c0801d9f006628806022dfc8002279caf400140804c3300353c80700344ac00920800469067e08800a08001c12a18cc80142d3764000c080024b00859c81540800829bdd0a4805078085402b826bb74019e080fabb000110812c5436c801984d23a801620c577c00f608054a90040d88048085f64700018880100801fff00ab78801e0806fa30002ac803808d23c000a0848f430000a88054080030108003290214e1000c0800be93db468802c01b6d0001c07486800420801ae30038dc802002e504000a080001f86d8a080181462b0008a305c3400480801223009bac8092080022d04062880709f037800060800e7d64c7f4809208001fd415e688004080166923ca9080180800685008be0801e08000c704e0e480ba0801c9900cbd0807a0c146c01c208009f505ab68814e080823f00023480c601b27000b609170b900001c80220802fa5003f608078,
  0x808fad002d30801e08084230005f4803cdcbc3c002a0809991002298802438a540006e01b0bc02200812d2500063c812608004a3b58318813a13d86c01e6080122306e608839c082504f0009e0801ec3833c0006055198001008002f50425e8805a56f33400060807ded0008e88050086f51100002880340801df9001050807e47505c000208258a3000cd0801c058e78003608005cf0347dc804408000ad04a9d4805a04a0b000ac9667f8009c08003f1011ac08002080025f36bec480041215cc001e0800a674b8d7880c208002ef02fcb480961657a8002a03175400d001b32400c808031db00077c800408130c05fc080686900db94803a080d4f9000150806201f8c400363a3fa0001c6e53c800b60239a400e40800ab526fa4c80160806a91000c48801e08001999ab60c80300a61a1300000c800816e284003a08007eb012fd8806801e9280016,
  0x1a30fc0034042edc002003fca4002a08449ed0000408004065c88005a09339ff00000c80020800cf718f38080520801aab1e1794804808097b70010bc801a0365d8001c0800a8b0a8ae08036082a99b0001d48104080004f2a58fc805208002aba16fb880080806949000308803a0802eb701dfc480440e48fc00663075500018080028d00afc080043a43e8003c39aa40003e3b3e54001e0800c0b00f578801c73149000aa080134900104c800c3b5d6c07b60a6df80006080032b0932ec804804b85400165960d0001248783c0006711a80003c0800469081a6880c014881801e0080007f4addc880440d1a4000040800151060858805c084d4dd00008080120edcd40030081aebd00026c80041ed0ec0032080018d50df50804608001f70e6694802608085f900d5b8803008006fd12c3e8800a080819d003a5c80981b8fe4000a0800043080004922c5010078,
  0x54e778002c020780007208023d50d3f9c801008033c10143c480181213ec001e5832f00050030a10004c0801c13007398801a08012cd007d3c8072080759700044080be2e0ee4001208027ef014d6080260af03c00b208127390007b0801a08072fd00faac803a4619b800506c70d8004e4e1ed40096080003d080037704c5e100a0080010711a4e0824c0658080284080060d006880821a08006dfba79bc8072080015108001fd00f1390026336b6c0048082ce45000bfc806a08788b3000078804e080090725b9248174080197900d6ec80540808dd9000c248014bf4674000a0800a1f03e8b080560815b290009748052080076d00330080380801f97000bf080183c1460008a08114df0018748054099a1c009008007e1018bd480820800d87077e8080480801d5d00429080200808675001430804605e284001408009a3021c948066d38530004240e0d4023ed1283002d6081a6ab001f2c8224,
  0x805125002e50801a065fb4005a0802a55051968801e080095573f3048024ca92d4006c03eb54001603b6a00018080025f006c3081204f8390004808200f90008a0808a080185500f90c80020802add000a1883ee0204cc021205ac0800461cb984009e080024bb77c408082080085f02a8ac819a08019ed000d2881ae08075eb01704c805a0803307001cf8800e055364001e03e660001e0806cfd004da4802a0281300064080049311ce38804e029de4008008004a306a324800a08001e70c2ad88068080022d00b828800a26bcd4001ea8c82800500804273003878804e15828400d0411d7403c80811f4b003c2c80340800f53000ec485460eaee80014039850003608019b1000ac48022080022301224080024effac003408001f770293c8014082d40f0000bc803c0d9484002e046ff8002a022f740026036bd8000a3995940066,
  0xfba44022060c4ec015801ed94001e131440003a05be3c006e13cc70000c0801e4903bc788066046624000a08380d700004880060808c8f0008ac80180803db50021cc804a0a12381000008800a08065ff000444805608003d10041a8807c08021490a69b0803808003fd01e680802e08001cfc42da4800c080344500a98c808a57c9480012080b16500197480180800c770027b480600c26040020086984005e3d735800720800043080050904c3a500ae0800f2900cb88800c093630008a0a75a400c808016bd00955480ca02d9a800800809787003d78803a080083f00cd8c806e080420500129885e83744f8000c08001671312a0801c0801c73016e78801289a51c004411efac0042224678003a1662fc002409a5e401560546f0001e06c2dc00440800aed15332c800c08000f1080035b03a0fd00340801b9d00eae4800608000df05d6008048080006703ec108030,
  0x1f0c00032e0815eb700174c802a5914b000140593a8003c081297d000370801e0812fc1003e44805207f410004212b58c0068022acc002a08682f300008880300b193800060c1c6c003c080064d0118fc804ca66d7c000e0800ce3878c3080ac0800fa30a7148808401b390001a080061100315480720816add000278810c035700005006946002da075a44002a0805a29008dd880800814cff002fa88046080763f005e7480300800e1d003b7c852808001b109d26c801493f44c000c082201b000154801c08aa5db00008480500809c7f00016c8010080346900a614800801d21c0058080108500d05c80141169e400122964f8002201b1a400ce1189780064080feb30001508002080aa570043e4801642a50000320832c8100059c8210080008302f8b48004316f440014080363700848c804c080103d0010a480f21c95b002c41e200800ae,
  0x800bc301a19480341057ec009c0801cf300dcec802a080588d0043f880260802aeb008bcc805208040870090d8800208009891c427c802808048ef0179648008080074b00afb4801608141410000d880063c4ddc00cc3ee6740066100002b515988800e130b4c000a08003296c1c388006080094f24366c80180814a1300024c803e01b76000f40800463012e28813a0800265010b5c8028296f34001a0812be900188080420de54402980800d3d002b74808c080222106b644837e0800833b46b18815a080118d00654c803002d7140024553ecc0042080083f3d10b880140800dbd2b2110804c080004314dd6880d49f8e7000240800a49610f288004088c5f9000060808c080961f008dc880060262040004100004f2f51648026080063d0488c8801c057ab000240802bbd007518808608034bb002614807008003ada3aebc8084ba35dc004229d21003ec080058108005c900770900820800aab38a2dc80a85e6e9c00c2,
  0x8023ad025fa8800a08000ad08001150507e5001467078c002a08068ff001ef880060f685c001609d440006808012bf003710809ccd502800480800cf72185d8809c0806f790057b080520801f67001464800c0267e4008a08000b3050be0801408001cd08001df01619900160807d3b000aec8008200000b1a2f34800a08002d7388c68805008006496cf1d88118d88f88030e207e24000a069678003805c60800280855f3900004880c2080b5870001e480460804f250116588042363f0c03a2054450000608000478f9afc800628d3b80050ddb14800b8080071302d918805a080007108002dd16e4750068040abc000c0a22b1500001480a808002f50b98cc802444e2ac001e3426380040080cd1f001c3880563dab0c01a40801079054b9c805408000b3475dfc801607d37000a434da080388083523d000498802c080260f015a008010028fe0014a08000e30a1ae480024035f8010e,
  0x3a5a7c00640313ec003853b6dc00700ee17c0200080049d2c70dc828eb2b5f0003408058bd0082c8804e08039cd000594802a03c7f8001e0802543001dc4804a10c7d8002e759f5400683533a4000a080385701b97880080802b550006388028062c58002401bb40003e1a1274000a45e7f00068d18fa001a40806109001f5881840800641002790815208038c50006f48078080565f0100cc801e080006713ed4080041d21e8002c041860000a08414fd00014480b403f6e4010a7a0a50002e08249950002948048080103f023a6c80f601de6800840800329080040900b3110012080083f00c0fc801e0800da3002910800e2d3adc0060081f0f1000cec80340800abd079554802699b9000088080123123d0f0810808009770026a082c001cee000420808d230003a4802e080038f08003e5007381030c08122270000d88026080183500106480300800139908224805a,
  0x80022d11af00804408027c50005c8801c0f6fc00050080afbb000b608034080038b9e69e880260801bd900508484922a4948000608009ef001ce481c80800a9902092c807208001df08001f70a27e901140669e00046407cac001e095e98008a0270fc007808021c1004e9c800c080035f5728bc801e08016930cc60080205dc1c0001041ca60001a60d68400b2080266900bad8800c09c0f000ae0e760c002408005cb0401f480f82caa64001c080cbd70004ec802a0a089000b426b338003c85f23000327521d400580803e0500c684819a1baf5802fa9ea164003408002a1036dd48012392aa8001208091510001a4801808000e9080014b065a6d00060801feb015e28808c0846f3f0003708004584088003608071830002648002080368b0011a88018233ab8002808000c508000ef1f7cb9000e22c7e40082290a7800cc0802e190156008012080457d000384802c,
  0x80013d00cf308258081ed730010e081f40800f250022d880d002ec080014080dcb70001f080642c2218001403044000045c6bc8003c686ac000aa06a42c000c0801349016424801c01e1d4009c0805c8900033c806003e3f4002c322e5c0036242960007608030c7003ad4809608003ad03e148807a3a5614003a0800065437e20802c32211800ba86e37c007808008590689d4801608002d7048f18801423bd90003a10e564004408d150d00002c832a0801993045e0080ccbb6ec8038e0800517036b4c801e0800a9300d41080560820741000e54800c0ec194000423abac00320801147078ee0801008351130003c0805408012290fedd8822ecbe824004208028c1000be8801a080b50d001444806007cde4000a0801e4d000870800e08001eb00a87c80280800c839cc63c8006080085301006880200835333000098807688046400bc0802eeb050bc4818a,
  0x863a8500015082767c33a4000e08004250764688030031ee80096053a5c004e08565f700004080240824ea10000888006022bdc002a4dc40800580651a800143820c00016080050b006fe48060186d74002008002090a247c802a64ea40000c08005cb01ae48804c080016708001f30c8eb1006e08072a300088480be0803701000e8880660368f40026080046300dca0802a08066eb01ffdc823808016af1af1e480320edd2805b208c4dc00a20801d2101081080401f4c7000300800137080014b00ff910014080aba7002938802e0801fbb002c9480241ad3fc000604fa880012d63e3c003883e89400e20800a3da9ac40801408960250000288022080f547002304804e08000c7b3e698800807848800a2083a3d3000044800608e05a3000058802a080041b0e5a248058a15ecc00421f3f5000080840219000040802a0815a570008b4801c080176300987c80f298059002e0,
  0xa51a84004202e120005e088248900006c802a08037a9003cf082ba1e584c001e08003b302a8e0802205d18c000c092b0f900000c804e3bc5980002080147500717480300646fc00883e420400420800dfd0083708014082fe61000088805e080021d080035f022b55000208322d9000118803c0845caf000050806c04340803540800abd2a661082ca0800551008aa4805a0803091012ab8803a080183b0059ac80420801c81031b30804a08001a301f454804201b90800160801c45004fec804808035330472bc805c02de8400420829c2300014080900802f4d009320801816e350006a168d2c0006085ba0f0000f0800c08196e10000a880204b0568005e08000d308001910a9d3500fe080092f060980805808024bb00af5080200800c8905fdb0801619a8ec00320800209009700806436f408005a0291540012080007f080009d01f3e101ce1392fc0222095880003204fb14002808000e503d554822e,
  0x80025100b45080ac08006a1002d18810e0a40040192162f4800080807a0f0044f8804608352ab0003e4801a22b2d80040d687c8007808006df15b028807a01bcd400d811d8fc0174080457700ee1c824057ff8c00cc080307904c06c81f2080202701bdf0800a080007f079824800236b5a8000a0802b8d0018b48002084ff430001c0802e0802ba502ca9c803003015c002408005e71fd70c808a065a480024180001116fc20824e08020ef0f4cb480820324c000240812c6b0001088012080284901b0cc802001c79c0010081ed190002948078080055104fac4802c0800e0931a5e480888de58c00660800e2704b81082060802ba30035d481f6080177700d3f880b60809b630002848064080059308005d10063fd004a022610002e0800641041a248054080013936b7b480500805b49000b5c80cc0800b9b00d67c804832cfb4000408009d90024e4803e08174a1000140802a8312e4001e09c0d00006,
  0x33f538001c6264c00020080050327f8008012c52484002a32547800120dc03c001e080668b0002f881360924b400140800067238f8480047cd70c003608003df00ebe08066080035b0efcf4808c01b454007c08027b301f65c802604112800960802af10044b4800c0801e7100271480223432f0005c44ec880190bece1801d0b3b358025290a9dc00040800c6d01b144800808141d90000dc80300802c090007b4805a0635080004716ca0003208de29300001c805210c218003c085f21b000120807e0288fc00806b13dc000664c408001c2f2620008401eee800500800ce5051e4880580804e95036a08808a05f76c01da0885c1f0000c0812608002a50800463009d5d01f8080166d00141c801a169eb0004644c88c001e420ac8001a2015cc00040250ec0014613b1c002408b437300001c8006,
  0xa0f80001809c1b000500800d810046308006080178d0012f48064080071300668480081c0e2c001e02a770007e04ee84001008001a301ccd4801a08056710008c08076080011b0800233064b2500240402b4002c0802417001b4c800c0877f4b00008c803602c4b0005a0ebcdc041409071c004806f98c0522081da67001280809408000430909a880141a3ad000160abbc4003008011c51697f480b4083e50700051c801408046a90007b4802408020ff007124801e345110000c0806ddb0003988004650190000e8a00740022033750002a080322901c77c80600801279003f84801408c7acf000014802208019cf0068d0803c08f446300001880d20821bad00042c8032043bb000820810817001b9c805008000c108000fb0395fd001c08020e70029ac807a365bc0001c03b68802640800047080007f03f9c100e6080214f00de74825c08646070000fc82720fd168002205ceec000e,
  0x800469041cc4802a1994e800500803e770003e8802a0800c6106264480100a6b54000e0800a6f00176880100804eb5004c988002080cf9d008ee4800a0800025351060800c08003b3015cd8802a05b26c007e08007c90066a88030291e280096080082304ecfc807a08002810d379880542a87b0004002865000547a78b800140800b990352c0807e08002b300b7ec802e0b626800440342a001a208077a7010464824e04bc8000a8081e90d0003508196023ebc026608092870009c880640809b4500147080fc0800edb257628805c08007610115c0808808da4e5000030800c08000a707ba9880020809e0b00028c80a8080056509725c800c5ef0540030080fc29004024801608001eb0142e0801a7d5cf40022552c4800420802b27004fbc8074891a0401660c405001be14503400dc080c88d00048c833e35fa4001a8798e10010e08000df05ea64800642edd80024,
  0x38130006e08039cd0394f4803408067030006e4800c6c18cc004a27a3a0008e08014a10078b4805a0802e9708d450804a082aec014e0ea66000d2507b6400f2085d68004608002651092e480da08002ab7fbc98838808000e945c9a88098083c2e1000058800a080417b007df480120ca860006e21031400120f19a0000c0e2238001c49a4300020d79a50002e080045532eb0c807435bc6c021608095ad0072208018038410001c08dfd7b00007880022027e40034080065509d3d480080388ac0010085a21d0001ec803c02070c00aa3abcd005880804087004280818603f3ec003a4c89000066ac0d7c007808070c300224480300230f4000c08013910014348072080010f1f97e8802c025e700070080107b0cc630803c05e698001208001a565c76c8066080f7870024a8801e0807e9d0002c4800608000430c3f008012,
  0xeba4c02783984bc00b2080006508000891a43010080080003b076c0080180804b0b001ff0806c0a08f800d80807a9f001ee8800c05f4b0000408030670004f8804e080064d012dbc8012080060d0164b8800e08016af005174802e2643f000b602464c02380591b401166aeb3800ca14a1a4014a080283f0c51c08008026bd0006603c7e400ca08004bd01b75081040800599198c58812a100003b4b452480540804bb3006c9c805a080605f0002b880ce08023f300349480040a860c00080c248c009c899b3c001016653c000808006491f1884800c088064005ea9ee88001aade48c001008005a736045c80180805a1f000eac800e0804b77000448810072f168000e0fd6ac00d60800cf74dcf40808008005b301874080540d4de800fa06102c01d63333e80144080416b000ad0801808000c70997c0801604593c00180800599289a1c802a,
  0xbb5c4000dc080015109ceb8803262e2f40034080c18d006744800ebb3b20026e8f468400aa1851500120080903b0044f0800608003477621c480420804723018560803a08023e300e88c806e0804f67023cb0807c0806faf0002b8800204b994016e08006791d42c88216083f2e300022c8018080059f02f1ec802ac826e800d0024e58007221edcc0012066120002a5dce34002608018f500460080187d2f7000040800b9b5361d8806607edec00320802b9906fd88809a0460d4005a08032d1011a9080260800239019a0c802e04d38800500800dd50094188034075300006c080046303ab48801a08007db01c6fc801e8089d80024080141b004c90806408325d300070880540800a85013e0080600800071c491408068087a1001a2080290300cc5482a60811ea30023a080669f600c001a0801edd07cb2080e232e6d4008c08001f30135a48030080ed9500106c8028,
  0x818e1d000bf4802c0eebdc00ee0ede58008408013d901e2a0803608002090c0edc802a786720000c080a72d0005e8800208016f90140e4801c07088400260800125080083f012e81001e08006f10564dc803a150510002a08000950ab2ac8044080ffd9000134804808003b3080044f012c15004e01aa88001664ea7400d20800c0b00151880141c7e10018a0816b410001d481040802a83001d0c850478deec02020803e65001548800808001b717fae8800417ef50003803a16000180800407003d708028436920000e37e52c0016080838f0135d8802a08000c507449c800c02186400120801693051fd8801a08009fd880f848072021fd00070064530009608557ef000264800608034c904e048802a0802b4b00081c807a081647500275080a8b602000160080015b0bea40809c3328680270430b7800320248e4003609da3a1000008808e08058ab0097a4802a080308506d3c88014,
  0x80133700ffa0803c025aa80036080a09900ca2480b401b464007eb4bd38001c080007101fb60830808003f1039770801808038ff000c20804c07e378001a495bec007818c9dc000a08010790118508020041830002408003b300803880480a1a680022477e340014082004036408091bd000fcc800c02a90c001809e669100000c80e02099bc002e313860005c4ba0280106049d1c009608009adc85c50803c0816f930024a88008747ae80030021d78002408013d5023380800a08010a520ee248026062720000c0801583008918801c28d790000c6017e800080802683002de8806c0c82d001d81e3ae006e628ef34001e080003d4863888016080b9890004ec801408d5cc00464dd258002608002ab017efc803620f68000280800139049a1080300467d000140800aa90050c8803c0811f59000230800a,
  0x9efee000020d960400100801ca3001c5c801e180000dbde340804e02cfac00c808060230030a4803c0807c8b00322c811849811401dc07a95c017a080146f0010c080c40802fe708fb98805a06981c001a08044a100b2308058080024b01332081a64bfbb4006407b324001808001a50e2e0c8066245a900008080094944d280801e0808411009a54805a08006f104d2d081d208001c108002e701ec55009e4c07f0001c5ac288001208001255702ac803e29fb58000408005a7010fb0803808008bd00e7e080523a734c001ec25f80003e08005bf01d7dc800408017630040d480200405c400120685e80034286d10023c01bec800ee4102bc0002080026500ffb880a009dede100001881e608024f5030fcc803c081e29b001adc82a008026d5018f9c802a49b0c00030080005909e160803c080031d00c738806e0a6b1c00761424a0000e080023b01294c8012,
  0x8011690058488028040c68000e5aba4c006a08000c72d5a788008047d68001618cedc0090081b14500009c8044080047f1bd90c800a0801fb500ad10803054b370004ea591d4014604736800281af08800fe081c97500110c81907a3dcc011c0817c9500016c80120802ddf001540804e0801ca5005aa480100bf124006008001f703fcb481860801127076728803e27b20c000c08058b501eeb4804c0800a3d1b47ac80360c786003f0027e400042081d65100024c8074080548f000d6c81a2100001f080003d9a23f1002608007eb6fedac803c080678501fcfc8012592618000617e06400240f222401020819e2f0006b081b01fc1b0004801d620005808005f30da250800c0800623021828803864db48001e08445a90000ac800c0803fd3005e9c80840804f2d003b8c8034086cad500017480240f3b4c00f08a37d4003e08004690070c08124b27748006c,
  0x84151f00003c8008dde36c00160806b570044e880300801639005cb8803e0ba4dc0118183954001e08009c7046f5081929f5a3c004858c47c004402d0a4003a08143950030c080a208022f700672c8042d84e180032083952700004c80ba08003350072a0840e19321c01ec0e9eac000a022d28001a33546400b808006d30cbfdc805a06e7c00086035884005a6e210000ae080368f000a1c803008019510008d480f40b6424006c0800a8b0078cc80240206c400060800251c0c570803c081d0030001c8806c379260007824b970003c080099b001b78800c08010f1000f6080129b8a7c003e08000bf10f0c0816e0800755024f2c801c080a279001ddc800c0293c4003c0800b510218048026d9847000640804111001c38825e080060707a1b48062022bf800a22215fc01a2080049d01ec00826c0800137069b98802e095b2b700000c8002,
  0xd1efb8043cb91030000e96b2cc00e40bbd140030080062f100f94804c01b054000e3f224800360809dc300218c801008001eb03b3dc800639ac200014080a49300a358803c08023ad0055c0803008016550148a08066a4c5240010,
]

theorem S0 : RSFrame.seg 52999602000000 52999602997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004055050514111454415404515514504051455515451510414504100511504415514414504554414500114555114551555515511555514554515455554515455555555554555515515555551555555514554515555555514555555515555555554555555555515555555555555555555555555555555555555555555555555555555555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999601991808 0x0 D0 7561 = true := by decide +kernel

theorem F : RSFrame.finOK 52999602000000 52999603000000 52999602997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004055050514111454415404515514504051455515451510414504100511504415514414504554414500114555114551555515511555514554515455554515455555555554555515515555551555555514554515555555514555555515555555554555555555515555555555555555555555555555555555555555555555555555555555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999602 * 1000000 ≤ n → n < 52999603 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999602000000 52999601991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999602 <= b) (hhi : b < 52999603) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999602 52999603 RSData.cov b hb hlo hhi
