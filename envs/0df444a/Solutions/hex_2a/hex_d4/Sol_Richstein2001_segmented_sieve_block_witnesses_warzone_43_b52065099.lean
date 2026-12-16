-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065099
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:32.396996+00:00
-- url     : https://prove2.me/submissions/00288f7d-6f29-4ac9-a65a-7285f2ee047e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065099. Every even n in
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
  0x315630005408000590f97f88072080337f000dbc81160807cdb0007a880de045c8c00ca04135800240801645041fa08068021eb0000a252804001a0803eb9000988804608001eb0606e48012243cd8003802de180058034c68002408000f1071c70803c07c968001a08021c1000734802e04b3480026080095f00265480340a83cc00cc08107ef00219c8060ceb40400620a05c4b000008815605be6405b608000e51def8080565b501c00cc0803af3000f1c803a080031316c03880301ac9b8002010001cd07faa880900800cfb03ad48801e0b7a7c001c203d240024080101f08f964804808000c5080023903e5bd002a267b28001e0803b3902c3c480660810b550008a080080817843000130801608017b900123c8044083307d00038c800c08065a50008b4806038f5540004080808d01734c801a0803f6701ae788028080009d29911880800801bef0d1d388070a79dd815f0,
  0x20bf5400220800e17001e60803606654c0032068110001c0800a6307a8c8806c0800053080006706ee810294189cd801c408023f900c0d08238080170906e160815e080bf93000bec801e080095504d0c8801808013d903c35880060803c1f03ec1480364bddc0001008f473300006080540811b210000d880500800cf70b8f788076075a4400507605d4000c08104bf0006ac800a080018d9c552080a2d891ec0080088e513000034800a328d58009c46431000420802a8900b0dc805411fb440036d0f308005a08005ad3757ec8050606eec018c0800bdd5a58048286170400010a0804faf000e74806601c220005809c45000122cc5ec00360412e000020800515006eec804208655250001188028dc1dd8001202e0bc00181ecce400b011b5a4000608033eb0004b8818c0248b001263d637c003a0800d690123f0806008d0d830000308060,
  0x800b510a0f78800c0c6140005201c26c00d801c41c024c092896300000c80b4080289f07805480020801d75001bf88018049d780036081b03100038c801608006d38fd72080200802e3f033ee080826b75ac003008077210026ac80cc0805ea5017ba48080080013d043d9c803a080024b0066308078080637d000780803201fb94009a0801f1b0068b880ea0805f27002f4c80563d5a4800460801e0b00e8d480e674d370008808132cb000f00815e0ca6340558cbad64005208013430496b0807250a8f400362e1ca000360802e7f0101348024083071b00072c8006080154900f7e0801e08007b500771c802c02a5b4001608000b5015ea0800e080015b08003fb00c88500120801fe1000b60803c0800a7b01c438806c080034702e130802a0800f075a6fbc8088ab18fc00240814bb100075c800808004ff0246c4802a23c480003c0800dd50039b8804e0837e6100011c805a0bc968003408000df0800185155f7101d6,
  0x80065b31ee1c801280e6c800721082dc00de08102f5002268838a08361450004ec83f20801c45012890813e46b0ac000c0c6674000a08019a9007d28803c0b2890002008064f901451080120800eb7512944801608003d700b340801a029a640042080d343001508800a08000c508000c704f495401208004692eb2d0806e7a90ec008408b2037000044800a129438001208001330275948020020bcc00b82e770c0054080139d000f84806e08001a58b7780816e08633af000034801008006110177e48056081052500386880280833a01000168806211eec402202723dc045e08003fb023c08802275bc7c0054a061c4000653faf00056080442900166c80280801625000a14801e0800a8101add8803e08050470013f4804e08044a101b580808a454de400640802db30099e4800694e9d8000608000b5014dfc80320800c11802d4880b4080013d0ac94080a2080019108002a103222500100868e6d0000548002,
  0x84248005be080298f0040ac807008068ff001a04805c08b2f1f00004c802e08009eb200a9080420b04fc0014344584002e080076d07ac88803614edf4006208052c90002d8807e02546c00180bdb2c001c0800ffb30ef1c802a086e0ef000060803008008db7c4ac0802a1000083169efc80200803c0d0029ec811208209a7000498802008001eb03fe088034080cea5006ba0800c0805827005808803608014bd01da54802a0bf65800202913f8015a3957e400564f3318001e0800f433ccc6480963a5080013c0c42480458ba84b802265f49cc0038094510f00001c80660801933184390802a0c92e3b0000048064469cd400420a3770002a033d74001e081e1f3000960800e14e154000a08001bb09c990800625461c005006c19c004608068d700142880860284b4005a2bc8b8003c0800305350000800a04c974001a089be80046,
  0x477e78005a08003fb009a8480789059bc00220455a0005a04eb7c007a0815fd9001228807e0809ebf003b9c81b6086669b0001f0828e08407c900013480f0080017508004bd00a0cd0010090edf1000024800c0800e210771b4803c0800097060054805408028ed00fd14800e4135a004c862419000300897b0001608008ef1e17c48024080f409004b9c805c080baf100724c805201e4e00006080f835002acc805607bcb8005a080801d002e9480280801de105bca480240800be105c79c807208002b3206c588060080205f0c820880302439d80006080538f015dbc801208acb0d000048802a0400a4001204f05000080800fef00ad2080ea080f79f000134807658d8e00008083111d0002308064cd7238006c0800761002a908014096a1801600800dc90166988008057ec8002208000290e6d6c801208772250000f0800e3203cc00100d382400200232fc01000812ccb000144828a,
  0x81dd2500022882300802b6d0043d881b621aad404320800be95256b88004081a0f3001c50806608021f50956dc802a0e7510002ab86eb4001e074a0000080803a79001b50800a23dd14001201bcd80084031890002407c4b800321ce86c003c1c195400100a99a4000e059750007e0802c8100103480360812143003ce8807221601c0046080025123fd78801a08013af00333480840800ac1048814808eabc1e00030080c6410003c08080cf2bc000280816235000390801808041f3000fc08006920b14009070b7ec01380217d404c858cb6c0042024b70003217f39c0030020e8401a208002331208b8801808168430006d8800e090d1fd00002c800401fc44005608000ad0800301027de9002a08003475508d480340801d5300da7c80020800c5f0068c8806c080107b008330804802c4e0003a0800a8514dd8c806212bc180030,
  0x7531ec000e08031ff000ef8800c08002331efc80800a08018372136e4808422ebdc006e078ff8001e17414c00ac080444500501c802c03a2d4007e57aba000060b6bfc0018081c54f000464815a08a57001e80800097025ae080d603093c001a08000290ea70080b801ab500042c9c7bc0074080dac900061c81c808001c104ed7c81180824839000564822402a55c006608587b300005080347bb4a8003e329ec400820800aed001728803c233790005601c64c00fc08303af0002b4801c08018d9016fbc803c76e8dc000c0800e870013d48102082707f000780806c08015410121c8803287cafc001010839c0026080076d00450880169af5cc01020716b8002008004a99ec308800408006d9029520807a13def4000a0817311000438806808001c13b4ff8800a0809cd9000d74800e038ea8002e0800761053c1c800608001cf5273d08084,
  0x1ecc5c00220d8e880078363678002028578801b65854c400300800b5d710fd484e61b079002ec09713770000188012573b7c00125c8a10008408028bd000e88802a0800d1f09bf1c80080800059c812fc800a0804a23000870801208024cd00060c806815def4001c081a0cb0003fc803008009ef0201b4802a34f35000e00802c9f016f708006021ee4009a080130d018f308024080015d039468800860aaa80004019dd0001208041bf01764c801201db68000e1a2f9c00101dd57c002c0801a4d0111c480decdbf880094080006b028bf081d403bda8002a0828b0100090c80e4080770500021c800e0804d8d0111b08024591cf8001808003b308005170097490012025fac00127b3e50004667398c00120801aff0c66c08630080015b010aa080780801e130084908012080142f1213bc801408002cf0b424480180802c35016604806cb3f51c0034,
  0x80007108001994604c50048101e5c004408018850082dc805e080008302197880740800bb708a25081800b213000dc1a24e801700b65977000008826a0800a49027f7480be080020b00f708808a0c61d4007e0600780054085d6ef0000308032089f8fb00002c8052050f28002a0802c4104b24c806210fdb0001e02d60400640d52dc013407f4e400dc066204006808024c5000f2c8048080048b036634815c01a834000a0801afb07ae80802008054fd007240803a08008bf00996c803808026b30038d48046089a6b500009080d8080139300132084400802c2300286081c00884a0001847eef0004a080ed370003bc8024027b24001e080201d126e08801c08007ebad4ea0804208075a700dd6480320804f09000b788016080052f22932c801e0801c3302a2108018080080f1356608056080002b0e331480dc080085f01d1b4800823f59c001644ef80001208efec00360800a677ca430801a,
  0x5eec80070080038b0379388066080025905c754807e0c672000480800b651dee308096d387a4015e173c4800cc08002873a897080240b4118007008008830d5c1881ac08001fd77321080be08001d301a7fc802a0df8c0003ccbb3c80050080cf9d0003f8833408003133efac08050061060017a3248440022ba35e80036080524500f71480384f9c9c000608000d302af808036080157f14e0fc803ad04ca00014249db8001608029030df3bc808a0900bc7000018800c22aee000240800a93007e188014c4a270000c0800fa300168880760828dff00030c819a0672c8005a0800f590058848346be351800d805a0d801080800b510028f881e207c2f40064080011508001b71064f50062080035f1efc9880600814ca70002c880cc20d110007206982c0034080002f0ea30c80365b77a8001a08003710203a4801e080156b0028e88004737460002a,
  0x96e28004a080bb4b0001dc80283035ac000201f4f0003a0813d2f000354801e1a24a0003e11f1d4001cc10c440020080309100445c80360814db5000440803a0801a8904517483020b531800700800a630015a8800e62e6e4001e036b3000520802291000ec4823c65c6140148080017566b28c81940801dc502b2c4810e08058ab00146080180800ed5038110800a0beb9c003608855a30000308038a8bf80005e1cfeb4000c0823f630000cc801807c8b400140903d40016211b7800a839a2780098063628005a08000c708000d30f871500220800f0b2511308092089bcd10000648198080089b10f09481a41a9edc03b20f61b0007ec9e58c001e080018d081d0880201883a8000a02fa3c001402058400a208002231b3bc8803a08000899971dc80b408003a9005ae4808a0254b8000e0813db30024ac801e08009eb074ad08054,
  0x80b37d0030d480ee0422b800560852a83000254811e0801849028c808008704390007ccfb538000c080006106a62080260801d211a707c80760802e1f03cf78800c080316700aad08002080204d000b6c80cc080dbc700050c80be08085d50001c8828acd24ac026e0803ee10017e882300800ad91a957880520803f3d0044dc801a080030501b5f080460286bc0036081d4f10000d8809c0800b9904ba20800edbc2e40064bae46c00200803ab7003334800608003fb1440b0800c08118810032d880ee08006a128c1ac805a88f608005c08003a90a5b50804608000530452948020d0cacc0042080c1db001540802a72d25c002a697c18003a0329f4023c257a1c008208026b3024df88068080235904b8f8808408118a90003708172200184012c08001af008f3480620fe570006401b7c802dc019b90002623cf5c0054080a80b00707c80120800515006518803c0802ff9036ec08004,
  0x8001b7014ba4805083552c001c0803e63006bc48056080138b002330803608944400360b1fe8000a0886b3f0000248096700db80024085ae57000150801a0de97400a60800757022a1081b6080020902f8448444068e5c005408000fb00e7fc800e24a9e8002a080033701237c8022c88e0000740805381004cb8806c53e3c000220800071417ffc806e73bb60010008324170002a080cebbe2cc0010c4c94400080907c8300004480520800dfd0c0030802c0af5f80078469d48005e05933400501fed6c00b4087cadb00002c80b408256e70000ac802e08230d5000360803c148a5800802a76b8000c13bd30005466c638015608003a95f506482d40804b4900072c803c495d5c002608ebe43000010806003b2700064081a66b000108807e04c4940074b07bec0012080010f08001191b2201005e0b7114002408a18a9000024805c,
  0x80e311000cc48042c6d06000a21bdf640028c3f99c001839aa040014083afc10000a48012080a0d90019908012080326306d22c80644300440008087504300004c8024ca890401bc44214405c44db16c001808000c708000e51d39d500c408054a900924c81d0032efc00406749dc004e08018c102050880140a48d0000408008290b401880180ce5080006080013d08001f701e33d001810000a317634c800c5ed01c002008034e1001c248012085b93d000280803c0598580058080002b080006d06c3d9000c37c44000f27dd6ac00be08002397cd5e0804201a274004a04c41805080473880014027790005208012230010bc803e0805a770024b0805e084a131000114800e0850b8002403385000ea1860ac001c08099d700aadc80080800df30319f4804608870170000a88020080174118f99881e40803b03007ce0807408f37150000288064099750001e,
  0x8049ab000a148014b3dc74002808000133ab54c802c368dac001205bb68003c1678f0003c04c3b80030052af800360800059080009d4436b500d005a714010218c3d8049e092f2a100000c8084080018d00dd1c839c0468cc000e0876a47000130800c0817b39001688809a04107c00140cf98c001608003b30ca3508030082d031000090800608005811808dc802c68002c003606b54000521278e400080876acb0000f4805a081755d00036880120800f6b2022a4805408b826700001c809008027e301dc44801e0800107080028701e43100180801723053a808012080023300768480549eac9400880801bd70512348288397b84022a080009708000ef07ec41002a17347c0028aac1b4022e08001070110408240080470f032c4080200812503003980809008016a90087e08004081e3d70004c8803205a6bc0034145f8c00362f2020002408144250029b880320800a8b002b348048,
  0x8004fd3efd7c80100e898c00440d7fec006c5a9f740016080568f002c408014316fe8001038cf880002080025f29a43c80488c66a4002a0807115000610819e06dacc011402165c0186a0ac20007c0fd878053404ca400008080f3d1005830802e08a6ae300002480501a218c0006366848005210920c001a080215f001d5080283c8580005647a79c001c027f840012080d3930019c8800208051df0019ac806c0800b2340a18c800a02b27800720800af1026004800e080a3310001888028096f01f000018801ac2d7e4000a16de50007e08027730005dc82c4028df4023c100001d8ef1d481e03268c40348036f4c003404eec400128a2a78002a059d9c000c0800e3b0058ec803681834000060df0a400500df56400100802f4b041604801e0805c3900124880087303580016,
  0x89916100001c800408002650076ec80ea0804a6b005400806008001c93b4cc0802008181db000500823e080f4a3005394828e985c98001a080016f080033d01c8c500040800449928e24800c0829db900029480120b4450002a0389dc006e0808ef7010f4080900b116000640800565049f68805003fad8016c6e11e0032c082d251000b688016080009501b7a4805a0800313079e1880080800119080046301551900540800e2700c6d080044f1748004808004c7944aa88018028e78004a25c5a40024080f2a7005234804e3f2bd0006a622a94002408008f90430ec801a080abfd000e60807008000f1bf0a00800832b6300036080019900bfec8064023724011608074dd000fd08006605efc011408138ef001774828608030a3074e5080dea7391c02d60800ed133ea4880d824ad58009008062a5008568801a81564400880742d400540b49cc004407738c0010080a27d00ae3c808c,
  0x5081a0003e083eb2d00006480162b33f8006c08038d5005be080a80b31300020096370000c0800223080068500baf9004e08002410081c480120d3bc8007221fd84010c09065d100003c80f035208c00981f635404980800d8d019d2c80960815d49000850827c06fcc8000a0800dc7012894801249332000420231b4003c1e14340024080077900599480120804e170012d8801a5611cc002e08006790046088006025fbc00121836d8001ac998b40042044fc0003a0805b3d0035c4806008009e30afaf4806c024ad400325fa670001208672c001c08007374edb9c80ae080035b4e262880c82fb8f800b4080143b3069e081ec080279d01d06880580800a852dad588030080047f007d28807a080d3fd0047fc800a0803775004b30800c0801979007428805a08000f102d534803001c11c00120802e250036608050080892d0049c080520bccf40020,
  0x1f9a0005a069c1c00360800517bf858080820cca2c00120801433010938834422d7d0010601d93400020816073000340804c47a3180042535fa400e614de7800240801cb7005ff080040461e800860816a7500023c804c080059945ea6c8006281298001e08077e90003fc80480803acd0017648024b55b6400c84f9d8c000c080060704b8fc8162275cf8005e21df4400242082fc00320c757000400838209000330801a080096b0023ec8040077e7400020803b7b015608803c08004433ce9c08090080003b09a46085ee03d0e400340806fd300854480420800be1011508815c080c145000ba08114119358003c080069d05df00806208006f724df04800608006a100d15080040802987000558804e0808461000834802c112e9400040800337178014803e0802029000910805408004810033388010080108706a6f88026a6fdd4004c61dc4c0072,
  0x8000e908003ad02496d03e0033cf40060082b111000064801208260090005f88028080071f0946f8801a0815c730002b4801c0800c250e070c8020080187700764c8004535524001841e4f4003c05649c00200d455400a008003d1057a2c82c613288000c4033018008a080009d08000ad01e27d000e03b548005a08001c108002a5012195000c03b8c40012490b0800160801af3000bc4805a0862f8000e06e1dc001827fd640028096f84006e2fa9800076081e5cf000fb482be098cc2300001881e20839a4005808000df08001a3043e6d00561000011786038800c08016e100d660800a1f57d4005c08003fd46448c8094091a21700003c8002080069d858ed8802a4720dc00b401dd4c001273acc8000c080285b0012d0805e0ac1dc004808205930000b4805c085c7250000ac804610386000ce08015650010dc811a02a8f00036192514001814d154002a,
  0x2473c004c03ad4c00320f266800168a18e4001e080007101f95080020803ebd0003ec803a080094d09382880300801bc50918a88072b3271c000208001af009d1080f4080a9a3003798800c11b89000540e9148004e08070bb00026480ba15b44800780357d800680800f25027fc8803408004bd008cd0800e08001f700b924801608011f5353fb8800816cf18002808005c9002c5880060802f29015654800e138700003405b428003e05a6dc002e0806421011f40809203577c00f002785c04e005a6640028080166d0009e4801408038570083848120080303b006284802208008e10030008024019de8001e02ff1c000816330400ac080099b31941c808ca540c402b00855b40024a21c44002630b008004c08006650099f080246671e800180808b0700e478801430dab0001e08036f700a2a48090080136d01481c81cc,
  0x4c8f8001001d7a8004e1f8fb400240801a7b042abc8002080602301441080403a44f0001e2b26e400120804c2d0105f0809eb15b0c000a080004329bf8080180800b3f03acb0803002e290005a08032b3001a4c80260824ab5000190800408011c500c8e8803c08028bb0418b080440800fb30534e8802458c8a0000a08030cb01b96c8038080e8510009d4801e080204703cce080cc08006170026d8826806eaa8001a033e8c001c526b0c000608003b91e9c0080cc0805675000948802008021b5029c48814202523c01a632658800ba0a28e1100001481c608109570001c880bc08000e3021a608030080035b0c8c808016380000397945c8002080b735000c7080280803cb5002100800e0810d630006bc800c5a0c4400720871cdb0000f880101424b800661a0b5c0008840b0c001c21fa2c005443b18c0026c46e4006b80818181000e10802c0244580012,
  0x80241707ffd4800603ba1800ce8e1584000a0802051001428807808000b50470b8810203945c00d408007db1dc0548048082f68300037c80520800355006468801a086a3cf000064802808020fb07191c80120801d5d00ddd081c208008dd444c6c80fc037cbc000808671c0022084e157000240806e060b8c00d208000f108002b3020ec1001202ad64004019269c00da10f238013c08003d100d0b0800c2e222802460b4f9c00143b96cc0016080055d5525e880e60802335000fd4801e080022d09d4f0806c08061790010e8805a08084770105c4816608d9f3d000078801e080006d02e4dc80bc080143b00160c800ac3dad00036080c24b009aa48056080138b004a988060080089f08009ef001c5900e20800905093f6c804a080df870032e08006080082352ebe480941fb26400e6080010d080010f040121002a080004f03de1481f212d67800420800cf7005ca4802808008594f4ab481b80801aff00747480401c2b4c03b6,
  0x1eb94001407819400a82cb2c400c45902140032083ad2f0005c0802202d63c001220122800c229a7f40046080010f00e658803c08018d100bdf081f201e86401280801327005a7480ac0e71bc000ea25a38012004709801aa3b5abc00480803865002abc8036045ec8006c859840010c24a338001ea0a94c0048085fb03000264800c081c28f000714803608038d700c3a880c20800a6102228c82aa02da8001280f64f00070081c94f00063080066a44cc0072082c521000ba08006053a9c0006080065500b898802c21b21002f420900801f8352ef8001606abe400446f8f840010080049342894c80382a1a5c003a0ed060001e08000d3014844801808001bb069a2c801a0ad540002a6786bc00b4087b3d30000dc80540804adb02f32480540806f1100344c821c0830bc00dc,
  0x7b894001e02181000303635d0001210c98c004a4e989800763414e40008170b3c00040812a63000264801e08fac39000018807e59457c000ebf2240002808445000560800373544b648040067794002408010fd00381c80ec08055a9000f94801c5f2ca401280800409057b9c82f20800623ac540881520807591001cfc813e080524b036c2880543e6810002408009a900a0e8804008020890024a880e4086c3350001e0803c08008db01a568803c01fd10002a080660101d5bc80081d4034002a3583e80052080042d67c9a481c874aaa40086080011b0a1d688024083f05f0000508030080c17900017080246dbdb800b80d2738000608002e304c5b4808c01cd8c002208003550800a39004351030e02894c02a616cb08009a0801f0f00c984805c396cec0010080006b03cf3c800808177e90013dc80460d18e00050d90880002e,
  0x80349d000734806608004275b0c4081c037c2c00030080612d0005a080300801e6d013c808200082cbf30002808246080aea700067480ac08000d301bf0c804204ef48000205e9cc001c08c733300003c800c1f1e8c007a55d510006a02088c00080800f0b01eaf4822208003350a04a8801c102c90003c09a4b8d0000188012041d0c001808001e700ee44800842df6400b2082d00d0008708030080085f0ac9b0804a5400dc006c05e63c01420800fd3005a6080088c78f00040080b8a50009308090161f10002c0806e8100027880a60804b07000d2c800227da08006c08013074226f0802e0868ef900006c8074d4911c039c080881f00169c81bc02c5e4015008196550000f4802208002811c53788048080010100f6188048978ac8007408002b308003df00caf100ba2c22dc00400800301008904807a081c975000118807c080263f06b1f08030050490003208023dd00316c80a0,
  0x87bb6b000084803008019a31dedf480800379cc00061b1bd00060031f1000640c1db8000227c99400580800f4d2978f4801e0aa988003c04fb000002171e7400346542340080082cc8f000b74801608035d50367c8801e9ed5ac0072072b88001403b260001608015c5008ebc800e088c2f9000038800608074a701106c802848ed24014c080002b0ff50c8048080026b881bf481da0a9ea0072608003f109046480401c4fdc006c33921c000c99d08c000c0d4c3400062b8cc000a8080058158b3f08002080f9fd0001cc8040080157f216a14803008026ad0157148008080058f7fa74c805a4939280018080430f0379a8800469e0d000064d67e400800800de55d14cc80660806c6500f158803a182d0c0152080040f01b260812c0814d41000898801c0800c9d24e9708020080006108002a11664310004217a88006c0807f3100cb108032,
  0x80017f72018c8018080dde70006fc80688b59f400f608004a944f0a880060803c4f00053c80900e410c005e08003d7009d50801a085131700020c81e4080060d00450c80ce0b6888001008000290800241150c49006e0dcb2c0004080007104d6dc802c592ab4006605195000b808002e3007740820601d80403ee082f0110003d8804a2099a400b272eca00014a830b8000a080014b080021d00ae9d0020080122300154c80240800c250015ac80220782e800080800fa114723880940800175b452e080060333b400120c3270009e081b7bd000eec800a0800083080010f05e561000c0613980030080876b0026e8802a32385c00260e69380028b69b0800140800e570084d0803008241630008f080662a38fc005a1c49900126196334005808544c008c0d034c032208005e747dca8848c08000611716c08002061684002808001eb04e8f4800e0803d79002510803a,
  0x8005db00ae30806e034f9c0010081cf5d0002348008080065500254c801008d691900006c80480d33ec00680803d3700acc48046239a4800306b4af80024020f7000f6080055d0075fc8014080428900070480540800745bfd1cc80b8107a5401c80800eb917a5dc8086be9478001c333150002a0800469003d5c80020819d210009c8804e0802405004174804e983aa000f002b84000ae3c941c0036802018001683c28c00502bed6400302574740016080037335fca08012080115f004a1c805c1174fc00b8658d0401c20801d1b0015308008080025798a640802410bbf8005254996c004a084ec0001808019fd001c108024110908005e3957b40212080413b000b7881127637dc01ce08680f9000198806208006d94b136480243d21ac0024080edf7002ac480040c8e44003e0beaf000400800c310036908006,
  0x9914400661334e800301e5ec8009602757c003e0970117000020805e08053b900843c80060a9f98005a2f645400926061c0001639a23c005a080018d00a7a08192080130d000d7480f814c2e400460806c8f0006c082c608016930015dc8118080a34900033c83d201cf200002025a2c002e081bd93001200805c086bfd70001b8801c0805c33000db0800c08017cb01e70880180979f80038081cc81000a288012085d3a3000164800c080f485002b348004b574240032070a90001e04bae40018069a7c00460818377000138802027d50800c60803215008dbc80a608006cd0051608108186e7000145b63a802520321bc01b6083e77d000118801e0805491000514804e080179f009580801004eba00014080dc39000ba8800a080008b0800623029095006e08930b900006880b4089860006a274fd4000c0809151000624807808218390013bc838a,
  0x2306400a80a5f59500000c814c23891c002a08083650002c88046080068502541c807a080041939213880540644f00004080032b290ef88032867c4c003c3f074c0030082b3d90000dc826a03a708019e08002230800551010295002e1010a0008cc0ef4800166408fc02064692b001503c4730000a080074f01f9a480300807baf000a4480240802861019e6c801e62cbc8002403a5900012080013718411c803c0801d3519afc4808408010a50116f480064043400012080043f00537c80847f9d4c00860802a65005888802408039bf002bc08054048c6800362717cc011ec4cb30030008038470058b08044080007f0800083090b79006c080033501d170816e0855129000094836c08007370035d4800c03017c00420800013080013d0cb541005431e7a8003a2c2be4000c081415500039c80060800425081c00807aa1f6bc004e0802ac5008270801e0a02040040,
  0x64ab540052103b900042030dec0054080f3af0014ac80421eda40002a080026525559480124fe1680002350e6c0018080037700655c801e080103932b1c880880b9118009e0800283068dec8006080f8c900020080e40227c800120802135000dac8028080f0670038048054c6c024005627b9b00076080ded100015c82663cefa80190081e8dd000a6880da08036370433dc82d0b377fc00360891111000098805408012fd001f30802e084ed2b000054802c04eae4002e080026b07b720803c080ed07000588801e0801c2d0389048006082aa000a20a80c3300000c805605653000f008097510071b0807008003f503057080c20267740004080098500e994802c080080f736b34802e080037101533080aa0800b510025dc84060806209000b1080ec1762a8004c08008210a37a0803e2e77c40016b39148016e2d6324005a0806e75006108802a111e340030,
  0x95e44c004a08786a1000020801608022db005d84807a45bc00004804613000640802f51002808800e05e77400ac08010fd04db5c80140c69440012080095f017f78801ea5279400524e4008002001c8c8001e0800df34d8ea48006080009d035380801608031f703a6748086083eaf50002d8800a08000e3131d9c802c43ef1c00040803f7d002484817c0e677c0076727b300072185c3401aa1a3e9801860864a8f00021c82a8022844001846441c00240817c630002bc803a6c62d0000e74941c000c5cb1e400105e284c00a408007555714a4802408005fb2286ac80ea0694e800040801613018810805c080006508001f31411590034080027700f5d080b6825a8400544ec8cc001e084be4d00004080280800af32304f0801eb3bac400060800c11006c18804e08009ad66aee4803803fdb40388080e3fb00015c842e657d30004e,
  0x80155f067914805c080065300e09c8034080031d00816c803e08006a3081868804608008ef238824800608000c7080013303a891001808526e10002a08006a2f1d4003ed5bcc800ee03528c00e40800b0300bdb4803808030910004cc81120b6fa0007811ae700002022fc400120800d8d00c9c8809c0515f000400abd500032085834002e0803c1f050f1080141ff6b8026209d9ec01e60802abb001068805009303970000288004080028d7429508042046f8c003e6c10d0004e0832575000104803a02fe2001380800e7d02ed1080b6021b4400601e0034016e088050f00006882d43ebb00000c080015100e538800e21d294000405a60c001a08021f1011b908036045d3c00040405fc008c0801079004a4480428547800004080002f0e9418822e5eaa24002c0800b7b00297480280809a6100057c81c2080068312e73080120831d1b0001d4800c,
  0x8002c501306881d008006d301fc28800a0610a4002408606400140803a63044e84802219ddc000aa2baaec002a08014b100dda88028081eaf30004c8816e01aff400bc08084110005d48072236150004e0800f17002e048028081d471000f3c80d20801d89014a00800e053974006406fd8c006c080a17d0013a4808c1150cc015c085ad4008e08067850157c880500801247008ba8803a0800053080009d0aed450230080f751000c94803608406db00041880e20803e1d002c4c82160231d800124f1d2400240801f4b00116480027d462800041a3a9000240801aad15f4c8806e08019fd00c63480840801b3100098c80340801b7304b72c8026080089f00d6308214083bf530000488224080100f0023c0803c0745e8000c084be23000070801854890000100801bd717ca6080120800cbb3046bc836213ef3801300884737000138803e081623700013c807810387c00c6080535d0002e0802e,
  0xe67600020373520000408005030b8278803208001d312e20c831c0801a8901584c8014080041b0147bc800c08012b9002a04802e081ebe9000ea0801a139b04004e0d00d000240c3d5800180800517003578800a0e3d8400b604623800280807faf00496883bc0800ae7436d908180080036d034ed080300801537001970801019845000200bb5d00048867700004c08018d124c37880209c6f5800286aa0b800481a4df800380803661000e18802e09f7bc0042082327f000258809001f878000e02cd7400a60800d2b504f9080440800329007628800c084915f0000708010171330003c5a4a88007808003df39be08801e500604006e08028490b49b0815408000c1116fe88032080ea4300042481c2090a600118080004306a3b0800c0471d80002265f4c005a092f3910000208040080033508004e10085e1012c080275500997881644b6100016c,
  0x6e39400360800c7307de98806208052c70008fc808e05abe801a604af8c00be8078a001167be894058805726c005a0803e2f05e610800c2470e8003612373c00641bad940024080063d03a41c803c08016931804d480320800419385900802208015f703bdfc80388e45f4000ca56b0c001c08000c70b52fc802a02a1f8000c08001cf073350800e0a8dc40066080013903a0e88018059708004c080010d0b50e08030080164f00a38080480803085010770805a06e0dc0050084cf2d00008c810e08008150c9b808136080253d0340bc800e080c8dd0001488168080013d080015d066a190046080060d006c2480182a0dec0060080080f08763c801e080010f08005a7011a9101fe09b8cb300000c82c4082818700006c81980800067080010f0eaead003e16414000a801ced0000c2d28d80006283cf40066080385f0023008034080011901309880027e520400220802c9300ce708078,
  0x8275c5000060801e0800737029cdc8068be0304011a0766600070080003b085e0080d2080b69b00024c8012cf0cd8004e3bfafc004a376f7800420325e400900800bcb0ad7c4800c085d5150000c4800608027770b8c4080540800bfb5dd5c8806a0800b470050648026725d68002408005f30039108030080594b002e30801208003290d5ee481bc0800a4904390c846e08004b100a318805e08091c100018c808a03ec88001e088554000e081d3410001f0804c0803b8900f5288066212c7c003c08065f30003e4811662c398011208acbc7000024811c080134911287c800402dda400240802bcd00579c801e333e40002a080281f006b9480660580e00008080059500e150800c311f08001031e498000c0813951002940803001eba0004801f1d00008063340005408006650085a8807e080083f01d084805408003d10e7bb4804c08000fb203304806808b1b0f000034804c,
  0x8004b131d9b8800ea08704009a046d88003606564c002601b9e0006408134090017e88098081bd2b0002d881a20800445080055d0044ad011a080016f080017b01c7710578468500001c0800511a247e88018080541100112880900801faf012d38803e1df5c4001208046df013c28801808011e70012c8809408000e397f6808068080476f0056f08058608400000201a3540028080015b00d5e48006080052f0067208020080bd41000e20806008041f90345a080541cccd8001008011c53983b8803c08005bf01e12080aa0810cff0007cc80a6082e3df000240824c234d98000619401c001e0800de5019fe08060080004f0800053957d21001a060d4c047287487800029f6c4400b40801b4f01cffc804e228a000006080125f01004c8018080422900047c802808000ef09876c80720800d870018f0802690d33c00160b97d800140803653001a30802a08001cd285a84804c0800b93003714805408002e3009924801e,
  0x2d2e0c008e03b88002c608076850126c4830c3dc5ac000408020ff00270c805a4d6e20004e2e13c40080080062b028e4c8058080018d080052f01140d0074095d4c005eb7b67000920d85b4017a739978001c08000ef0800133042361002c3cff080018d1d548004008079f3002b388024080a793002070800c9126480018080028d017238804474e040001e031a0c001208005fbd841e0804608062a5000654804e3b8cf800920800e596eb8bc815008000e5524234801608094a5000df8800c0803ca704581080120ff1ec00240803d91001a94800c08054b300b0f4816a0acd1804a859686802ea0801b3b0051a4801208009a3071770800686c4d400e4080028307a3d480241a4cec00040e349c001208028db03919880307e3a08000e08096fb0013ac80069a75c000100800e270d9fe08044084a4e5000058801c0800329066120800c0704280030,
  0x7bc1a40020083096d00040c801e10e6080016099e20300000c806235fab8003059f4980186b973dc016808010c12d12d4813073bd440012080115f0020e88078b535780056087e51100002c803408002e7008124803c0800821007a1c81705dabf40024080490d001abc800a0848bef0002a0809c08002a104927880a408ea35b00002080c4080077908b03880202ce5880058195f78027e0843beb00021481a860c414003214f6780136167f9400d4459ea4007c0800be90036cc800608d8a0000824b510010008001d34e033080021d8f94000c4213cc000c081c0190000bc81da08005e7013d6881540681c0004801b210001410029800223fef0400060807c93000618802c08030950180e08040080035501f9e0805a0800a75013134800c080a1ad009a74800e15d898000a055a7c00500b180c001008001e7320e748044,
  0x80014b02e7f88010080031d004d5885300858e47000188805a0ae89c003408c875900003c80123118f8000c080011906fea0805c0804855000bc8806615ac4c00a8083c0b5000124800a0800d2b344bc8800c280ce0007e78210c0078258474008004db1c000405745c005a15ec88000c09ab600128833c9000720809037003e24807e0803145003070821408008dd042d68801a0889fc00b413a104002a08009d906123880280859027000078802a09ce94008a0800a1f88da60803052524000380801f91001c3080580811fc900042080420803dc900239480240803865001224809608001a300fd388068083eb03000418807816a758043c0b47500012080056531dea4800eb807b000241a790800040802ff90007e0801808038b7012db0801e21a0a4003e6f73180048080321500bc38804e1587f4017e076cb0004808005ab002ac0825e,
  0x399ccc00020800607011750801e08a07c022201d510000403133800e408000b3014d6080200cade0005a08118a300065c807808011e7007cac8046083848b0001b0800e08006830cc80c807c2b1f94005c0802a5f09689c80944b854400480205ec001408029bf04a21c801008000bf08002bd01c9bd002a86cd900006078264003c08029d5001d1c800e4813f00088069ba0000608062db00d53c80c608008512192e880c60800599009c5480860801c2d00143080e47f4d28021002db68039605dadc00222f0d18003259b184002a08010fd002fe08028496230001a080db8500215c809608009adbc471080ee48978c00d208bcb2b00009080560ff9d4008a080011907ecd0800a172e3c001202eab80062b6c35c00341a0b44005a0211380012080035f04449c8018044e740012103560003c0800623005e388158,
  0xd3c8c00300bab04003201d3b000460800df30038c4803e080092f0038c880e408185d1000340804e022b8c019c0800e5d0144fc80aab3b4c80006020644001008001a500c9e4802408000b508002a102b94500020aeaa0004e08242e70009ec801e08025cf000b6882260800d0f01a16c81b0080081509f5dc80420801feb00079880020807105001fcc8004199a04000e11e330029e1408440050080009701c84c8064080023b080045501a04d00b66f9aa0004808003133db770815a5fef44002c0c7514002a0806ff1001e10802e08029a1001e3c803c08017a5008fac80201d30ec0070080127d16bef4800e0b0b60004c1294080038088d66b000028826a458bb401c2080325d001f0080520818125000c6c80301a0db4001e05d6c000480806d4f00069080480802a4f04d160802008095bd00b32080b4080d23b00021880d204adec0028081577b000ef480420801f6700f7808066,
  0x737eb00020080002b08001370b6f3100e81dfdc0006e08055b100523c808e4aaac8006e080188f0548fc8030118ef4035808023ad04dab48038080e0170006c4800a080f08f000b28803c0539a0004e4b2b140008080044903587c800a080019927ff608026080077900f494805208019fd082f50801409d7d8021012d2b8007808004450039988252d95584008ac88fc00040074340001a3a111400643a6bb4001824ed9c00540823f5300098480060800fef001f2080242ed268001408e5d00004080d48d0004c8805a080368f0004a480427799d00014026bd80144080007105a400800408006a102482881b861166800640801855087fc080b0087f555000020801008001c908005090083410012a3869c001e2663a0005a2b2f5400de081e3550000f0802c081c5ad0007b880e208001d342426c802608904f300008881d80ebcf8012e080035950894c8214,
  0x800397006024809608036d1002af0819abc998400a865c264007208019db00aaf880041805a0004208092c500612c803c08abaf70000cc80420806ef900db608002083d0eb000484800a0332580020078b0800461b9dbc0032082413d000128802e080b855000dd4801e9ba3c0002c8a9d4800040517e0001803e01000120925a400320d69e800a0080011b02398880a401c120020e407d9c009e13ee3803400e8e1801201001e8005c080013901eb90801c0800c31029418802a08093b3003c3c80fc098621b00000c801a0801bd10104a8804808004e1189098809418c7e000380808e910101908040148b3000e60800907003524800a08164a1001170802c379148001c11c100001475ff580066080135703e2fc80281d2d940056080016f010b50800c01ba58011808000d30cfdc8813408122ab00016080e208002a5080065b00b8bd0126,
  0x80730d0002288054080dda10013808158080018d0800373009b9100a0080f93b00021080300805639007e9082000800443031550820e038d84000c0807b350005dc803c11f3dc000e038a98004e2a6794001201de48003408000fb1ad840801e08025cf07f82480420841aad000480800c08013571f4208802a0801c550bc84480127433d00050019eb000ac08095cf00256883f208000490393ec80c6080be25005e88801835ce78003c0804483001ee0808808004fd08005ab004831002a08001f300897c803008001c13ec4fc804e08002b300c780808c080006d0661d8806608016e1002bac800a07ef1800180805a4d0104b88042083c43100047480440facfc001e056dd000ac0800139080029501876900480fa608000c080298f001890806c080030500f1f8827e08003df10aa2c81da124018009a50dd5c00140801cb50324d480b4088a5c3000034800a6282f0000c08058c70042188078c8584801f408001a501e1408142,
  0x76e24006809415c006c3c2d6400a210c150006608000c7014cd48010084617500030c802c080157d25a4bc80100801ff300bd24809e45f7f000ca61dd0c007a26d59801a2080024b02a0e4813e0800779014e98848016b048003008001390140b8801e09825d50000248024080254f00f2dc805409fc02100000c801e26790000020808dcb0005b4801608050c902b0b08020080065303db70807c0369a8000605d63c0060080085f01a96480120801b55003378803208006f1005df480540804f25000c5c804259d6f8004613df64004a19abe8003003a9a800300b1718002a080026b08008270091b50070200de4003e4f880800060801b31007954805a3d62880096131b7c00542eec740072037970001e08015430010fc802a08025b100de8080484628900060081330f00067081ec0859a610000c880de0800527025e5c8174394e7c0046,
  0x6183d000160801a51010eb48030080067f32433c802a02de100012134dfc001e080103f004a70800e080046327133c800670724800700a7c880068336668060a0801b59002724804402af3400225b4388000608006490b0034805c08000bf0800133015195001c0800f4d0045cc800e0800269080074b0082410058080179b002a30801808000fb028c2080680baf1000400819a3f000210801a06164c00160ac5300066b9dc9c01740239040126103b30000608032c900437480a40cc5cc004608009ad00e910805608021f50061048012800000004e08410c0030662264007808061c70005fc806a03e3400434abf92801020801e4d00082480a0080026b00fc9c80e00802b7b00371c800c08006cd007b7c802e0790e000780801b911a17b08008080048b005ae080463e982c00f20883fc300005080160807e35000804809808005cb015484800a08005030187808072,
  0x1b41000220952440056082a16f0007c080700529e0006e0800e7101d2f48382037b0001a60802a8b00166c80220800257080037700d8f1001408006bb0398d8803a1a46e40012086b8970000f080322c86fc004008e6dc1000024801408007eb001ccc8064080a52900a1c4800e08003f10277c0801806c55000460805f7700522c805c0804633006e6c803008bb7d500002c80781b938c01420361f8016808001cf0800647012169013e06752400ce534dd000244a8958000a0801231375c3c81280721b400220805eb700dfe0804e08009850527048110084b2830001948238080030124f834815e0800377255b78801007df58003c05d420003e0800b5700170c8018080b79100145c8012080560f002950801008077ef0002708020039ad000e4080715f000c988036080529d008ccc804c08002ef03e0ac8048067d7c02300803401000a3c817e96ac3800440802921036d30801e0801d350963348012,
  0x802d4d00190c803a348468004808e1cd10000188056153754003002410c006a0800209009d68802601e3dc000c0800f072414d48004084b52f0001ec8024db750c001e081ed97000888801e0800bc300582c802c08016af08d29c801686ba28000e042afc00900b90d4003608240fd0000e0804c0808a49000d08800c081b4870000f0801e080006b08000e50da03500b4080d925000384821eb564b00172080374f0031bc80740be6d67000004808e082b39300016881b001ccf80014080a457004ae0801c081a8a50002588044369320001008000ad035a008008080ed2f00013080dc08068bd022c0882a00915c2b00001880548349f0005cc1fb88001808004193a98e8802429e46000521bb61c00080802a5500053c805a0693980208103c680338685a78001008338800260810001002dd4802208013eb07ada880066a7bd400060801e2b0b619080540847f8008c,
  0x424f80020080096b04b308806c080b1dd0001a0806408018f501c0c8801e04916400308dbe2c000208009a9002c68803c031b4000426e32c40006080055d02915080a60800427004d94821e0800e350596d8801e04dda4003a08006bb061b48800c08000950201608020080364f0060208024080285d00336883cc0800cc70173c0833661291c00180256e4006a080052703dfb08018982e6000380800283040e508064c0f708003807695800a008019930a4cb880020800829001c3c802e0892fff0000188066047b44003e08030bf00107080705d36f00012022f44002408010a300a344803c0887fdd000054803c080011502f5ec807a0415a000a008028d5001fe0804e0238a40006080006d02fef88030080036d37bbe880840605d000301d4690006208c8e63000014818a1599a80104347a7000ba0243ec06e80800e175f53a4802a080011b0cdb18800e,
  0xe5bf0003c1307b8001808011d700fd08801e0f0774008608000e30947c0806608005cf8ce934808234cdd00054080058f0c59e882840893abd00004080c4080f8b30004c8810a0803ba70097f4800a080671f00e010800208020c30068848010080800300534c81041639cc032e0800f0d25d2988062080c83f0001f480ee080f5800480c1ae8005a12e454002cd2e504003c09fc74006c09f734005a497558000a0800509a0a63480120800469018c908014080006b080025f03dc4900f406f300010a0a1ba2b000014805e039750019e0fa944005a0939c00036080018504871480ce207bf8010009ccfab000018840e1c932c001a085314900012880101a7cd80008040778005a985e5c005a0805d5b00035080847310c800a80800713024db8801e080b0b1002d948024069f7c000c0802881090cf4800c0779b4002e0800be10e8b788018,
  0x80006b0e358080780a05f0002a080045d02dcb48014080026b80639c802e80b578005645b50c00120800c61006d788034080008901c680805608001159c3de4800a080037103ad4081a62b816401600806ee9001b3c82c66875a8006a081ae9d000dd4802c0ba2cc000abeb6480038229228000a36f024008a08003f504e6f080d80800acf8ee120804403c638013e091b0d5000014809a38aa0800ce04018c00a008069e30005dc8008080033708003d7006d85002208001b1a96818804808002ab00e508800e0810c3d0009148052080013d8bc3388084038fa00050080044f15b0c083700800dc7001da081463b0f0c002a04cb80013e080028701b42480360800b5db12a68804608068ff000edc8012339d98003e08072b300a32480820800989bbbf7880c60836a69000294812e278380024608013f329db5c800a04e8a000081906d0000608009f709781c802e08070c3000498809c,
  0x82d2000096090906f000014805408011fb05b7b48042050ed800c00803029010c8881aa0800fd90831a480fc70a8dc00fa7e24a8000e080046308005fb0084650064080139102c4e4804e101988006e08017b30a009c809402a15c00ea08170e7001110812225aaec00060314c00094080015d0b11c88018081e031000d68802a0c32dc004403bcd40042c6f9e8035213893c002408000b502150480a82664b400de0cd17000c20807ca300124480480800c5f0020bc802a0800a31247cb8800a0811603000f54813411d3d4001e080013d01bc1080a00800b29060450800e081e8b3000074804208003d700db108072052c54001e081c1000f408006d9008658803e080135d028a14802208034d3039d98800608019ab01287c8144507d74004202d870001408000c103c20880b40f56e002a608005bf1209f48070080708d00102c80e40404040068571ce400ee,
  0x80044f0038a0801a034904003607bb8003ca080a32100023480866a9360002e0803e8700534c80540800209db5b44800c0801ce114337c804a0800c830035b08060370ff002bc083aeb5000078800c5958600060080021d1df3a080484bc990006602016c0038110a7400160806e33000348800e0800119080036d06da0d000408191b90000cc803e4a13e8002a22ce44002a0db620006a0811d35000f3c800207ef38002828bca80014080155f00359080580801669252ba0800e080c5ef005a74809a0800191080035500f03102ca0800fef0b858480c80801acf02ec54804208049e5019b08800c080b45b000910800c08615dd000058802458b250000a060f0c0050080640100499481560800925002350807c51ab78003008005fbac2348807a119aac02b030fcfc004e08015051caa4880540805873000ae080b4080292100da58804ad4e3b4000a080013d051cf08174c24a980014,
  0x8093b30001d0801808011a7006820801081ec40000c080033792d94880a808017b3113e9880026ee4fc000c16586c0030080045d050adc800402dad400546722f400200811641000c94807c08046f904c3d4804a0800e27096b60800c97f5680004080015d6954c080360800a13001d7c80240a0399900000c801220f56800623527e4003a080485b00075080247d2b1800242c2fe0001e08016eb0784ec801407a5e404d859cf040026088e8b50000408036080010d0800685015dad035ac9b8a0011a1e8c740058080004908001390e86d5005a055578005404f7a000241da4980030808308002403c0900018083c7d90000c0801a1428ac002208069b3001a28801408afa00016080055700353480080e4dac000a080032bb405d0801e03954c000e106438003c080167500dd00800a0800fa72b3a64802408009250021b4802c027b9c0016,
  0x801aff000960801204f80c003e08012970850c0800401dd78006c080015b31116080382100100040095cd0004802796000685019b0002a332fd400be080059300dd40810e5c7d44016208018490025e0834208027b9008a2481f40809a75002aa4801e0a8ea81000008802e080c2ff000d2c80748219b4003c076124005a2ae97800164cac7c0074080011b08001df052a750006657358002e039e0400680313cc003a080624b005a488062080036d246134811a09343000780819c390000e08010043500001870e5d00030080161530f570804e0828d950009fc817c07f9b400de0236e006ac0800853001e4880480800f6b0024188084080042d940e908084080398304dec88024080079d19a46080260817ed9000404800c449684000c080163d02a0648016293d7800380800f4d0031d880be1c4b5c004a0800fef002ba8800607c6dc004e,
  0x339c80034080009db04600803c07ac280048080161b001b1880320806781000344804208000a7080058f038ef1022808001b72f4ec0806a0bed94006026cb8c001e8f4e10005084d5b001900804561000ab0804a08023dd00db1481a4b98fdc02da08234c7000a20802a080d597002184802c4870cc004c080003508000c72aa40501047e2aac000a080008b0bff40808a1d382c002a0802c5702aa08809e1f44f4000c01ae64005801d67c003e08000f10c564880400807d800065b28f400a40800be101027c8094080158f02db6480062ff190008608005cf05cf9c80ee080029518f49881ee5e0f3400cc1e8e3c05e2080c2cf0026b08006324a24001608067190004c88024055e30003e080f4c3000884803c0a1d471000014801608004ff00a3b08006d48d7c009c0800bcf24177c80060288c00002080877f00be2480a608007cd010710801401f8e80034,
  0x3cc01800bc08002410130308058080003b8cd2a08050080018d099340800a01b774004e088f03f000030802a089bd4003e081d61d00044082c20c771c007208028c1001728800c2ffdc0006c9326b8024e29e5ac00166cc42000420800b512eb4a4800e804380004208fa09f000014800425b50400080805347003e3c801c04f43400027d59b8002403f4a000e8502710006c0804dc9002808807401d5d0007208fcb2300004480042bc59c000808018fd0012d480540877f410000ec8022080132d106338803e08185690000dc84a808012970a69bc81200b7c3c001e08000670826e0801208026f50183b4800e08009f50ccaa080d8080443b0079d080900800da3603eb0811e08058ab003ef4806e0802e8500071881f608008efa3203c803c05f3ac003e3544d80048347d28001808033b9000598804c0802c090006c0800e080166d009094807c083c4990000548062,
  0xb5ae5000120804aed01f3148036288000002408012d10b4af880f62ac87c000613bb4000780802683024810803008004690266708086718bd4008a080011908001bb0ca67102be0801537005bc4801c055d34005a080184d0d46e8800c0802c41004c50806c019a28009e0804e17000484801e0801d390012808028080213500ca50800c55c0f8002c08001eb01c6408028085fe250000308018080007f0e70c080487082d00012080046300bf1c8006080557900f480805659b5140076074c8800960800407025584806e0de1a0006a01b5c4002408000e302c9ac806e1b9dd80078080b66f007cd882c40248f0002a29836c00660828571000890800c0831ac50001e88040105618004a4f0ab402406e9d2c00280515ac000e08005cb0fca488076080036da22ed480301057a4000c0bba9400620800043196510805a0801aff0a618c805203dba80018,
  0x64553c009a081830700247882c60819f75000f0482e2080543b00314881b4080c547000e70802017575000160803347000bc4801e0800c6d092cb8803808019b1000ab8802a7b166400043424a40032126418003a08031c3004b24802008695fb00019c806007529c0064080128f01df4c805c02ba140084080a72d0030c4802808016e5112c14801a08005ad1a19b88004beb5d000381045a0001cc09c180054080540d0006c082460253ec0198080006708000970472ed00bc08005b330d43c8090025a7403244544740052080008308000b50dbd81001e080011913572c8062083faff000080806a08033a3001434800608007b55173e080024bd79c001e1029a0004c08005fb004338803e4f2824001608a120007808008f96ebad0806c08004b10f74b8809e080d48d000c2c802405ec0c029410573c012608031d501de60801008003a90141c0803004602000300800e59008e808078,
  0x80049308006b9006b89000208635630000ac80220213f0008c3d0088001008021a1032d1880743647f000d208004b14284ac83720800607037678805215b1cc009c023b2c01caba6ea800ca080194900d67481562800003513048801e0800b1100d4f480660806593001fb08008080a529000580801e03d87c003402a7d4001408258170005a480880800db702484c811a080025902d330801a08183c00160801597009150802a0a20a2d00000c805a5a0468000c0807dbf00543080087316e0000c0802c2f029bb8800a9c3b9401580a5a9c0180080359b00121c815608019970878f8809a086d1e70001448186080123100e4d8802c080015b080016103814101ce7fc654005a080023b007f10810e1f592c006408021e500782480080806f7900031c80ac07ae7400301bc4bc0024080002b08000831d4fe500aa08141a3000148800c080055d1c7f50800405bb18000608000bf2dc60c802a91baf80026,
  0x8d2040032080468b0003588054090d165000010800a08095b1002664800202f5d8006408065ff0009f0800e04d69c0016080078d095bc8802a080033d080051b0077ad000c0800ab53424bc8062028b580016106d4c003202ba68001ccc5c10039008018f50360f0800e0800089080008b12207500367363b800483c275800ba2d305c00940823837000204802a034d28006208d17c00e8abfdec02dc0809a57002e8c80300aadfc0008b4d81c003c0807fcf001864801008303f50002348008307504007e08024fb0abaa880061253b400780802d89000cec80baa503e8017201c0d401ee0805ed900f03880e40801583275890808e080baf1004adc800e08025810006e8801804806800520800fef0186fc80565b69b8004608001eb2171f480541da60c00741228ac002a047e8800580804d05000528801883ebd800380e63980160,
  0x8000470800065617b0100224d97e4003228c298001c08003f508004690095a100300806a870003c0805aa11d14003e01d1b000e8081000f000240801adbc2fc0004080008b08000c7099aa5009608008537ec888806808000a304a2a880b40800161012c2081a810b9f005a8923380001c035178002c0800bcf0d51d0800c080a71500cf88803008003470d6c7880460c0a5c000cc89e74000eb0a90800100ae4f800180805e9f015af88006080211300114c80ae08039bb009f00803208085d500056c812601ee5000764bc06c00020800137104b60802ac32aec0010021bc4000c08005a7314a9c80080e9e940016100002508000291afc59002039ccc8006c0a678005ce0801ac907884c82c608024f50008d8802208000c108003050773f50008080012501d074803c09bd453000014800406a1f40006080025700a488802a08862030000e48006083a95b000468803e08249c008208016bd0037c8813e,
  0x60ed9401ec221224029484c8ec0010080ae8b00297c80200801edd01b344805808001df296814800c08006d9004974800c0807e790079ec801e080229f001d288024080300d034260805c14bd480046045c9c001a08018e50303388004968be0003c0215b8009e0800e6b327bfc83be0803b890113d0804a04ec34005a0807151001078802e0809a7f003a4480482ea1e400360801723017eb080600801a7b0c2d30801e0c3e4c006c08a7a8900009c8038957e0c0022080009704f60880060241a400861b2b9000180b8a00004609e574001a08003ad005bc082706f1060029a0800139032a5c814e04125000380800a610194208046080076107ae5c802c0342dc000c0801a2101e28c804c3d2ad4002a6ebbd8002a080838f000b64800e35a53800340619e0002c08500f30000e8816608004450078848020080026900c0d4801c0801d4b000f6c8062,
  0x87169400b208001010177d882ea05a494003a0801433000cc08008024ef0001e0b75fc002204b750005a08015bb1869fc803216575800c4080006108000714c03b1002a265404000616a730003c080259f067c38807e57e6ac003c080bb9d0008f480d2bc63a000080802d49062770808e06315c00a4080701f0004f480e208020a10b7b588012080038f00690c80020800425060440801c0be728006208015d7001694802208004eb02b0808024080b683003c7880207de77800c608002cf356f24818a080667300e7a8824219f5a4005a081a1e3000f208066021ed4013008000df08be6c827208004d50099d080828e2774005a081304b0001c88036089715f000054800e075010002e08187c005068312c0022026130000c08002e7080044500907900a490527000460800be1001d34802a08000290c61b0803e080022300ff7c802e16f54800380805f0900a7d88012,
  0x2f9a80012040394001c41f84400420800125a35828803007a538025e080134900912c84da6d7a18017c080018d183fd0802a08060790128ec800a080f863005358800c131c7000140802dd3001da8807c0803c890257708038092e563000020800a080097106188480140800bcf05fd948078082312500007c801008000bf36ea84803c08001070800419013a4d000203b908000c08003554df600805a080033500d7e480420611980040080004308d228802c49625000240806785018fc8801e0c8bc4002428fc1c001808001cf08004bd008a4d0088081113500021c800e0822a5d0000e88028083d6e70002888074034a30007008000a3080024102b651003837874001ce0800d8b049cb482880800abd31385c80cc08252a700068c80580801a3f159924800e01ca90006c0b6fd8002ea5351c000e0825a650002208042080743f0011ec8022080e0950001c880480f3888001208005bf003e7c80120800df300b7c080aa,
  0x800c2f00193481443970ac00e4080b6d70001f48082080051703b5b08234c63168001808000f121bfb8801a0801db7015ecc805a11e85000220800dfd0056948002080102b02b598801c68f85000c0397fb000680802bfd007b4082d01c852000220804e4f002a248018080213501803c806208003a903b8a8806c3454d000641bbda8002c51209000e208006830046a481620a81c800660809e330087fc802408018430242ac8014407414006608000fb100a60806c3486680078034828002808004c126f2c880b4080013d0c5b20802608f2c2300002c805a11c860024a02de0402360e88a0006c041f38001015b9580030261be800205ca9080114030b60003c7ef06800b208003b303decc80920a30a000ea0805713004dd480a00a6930b00000c800c080033501898480c0080013708001a502f0c500020803299005b7080125295ec005a,
  0x2c94800ee058e24003208017d500a28880285be6d8007204854c001a057830005a0801565000d4c80844c87f4013e04b36801d802d168012229926c00ac08020fb006354800c080004703855c8018080115f03647480480803eff001644800eb008a800040803455002310800e02485c000a02e7a0001a0ba764007e022810001e083bccb0000ac802208009a3036090809650124c0050025e9401180804ccd02b80c811c080051100315481000808351000cfc80b6080a30900839080ae080335f0017ec807801f064001003ad040012080c88f003b408042080092f02724c80ea023cb8037e0801d750772bc808004801c003c0c3f8c00280800d8505b6bc80680805c290011848042086446b000050802208ea4c9000024801408026ad00704c80420294a000960ec554003a0801223060840800c0800d2d038b0880261226bc003c,
  0x801e1718251c80883ce2d4005c1091cc01ae08001a303ef588386080103f021bcc801c67d1e4001415ce440036020b00012c080136d06a95881c008007450027a8804226562c001e080732b014f58802a080214100af8c800e5e0238000a087d3bf00006c80245fee0c000e083e3cf000580803a08004cd159dbc8026100037700f1408090080161902782080b408004eb0336c8801802985800280b8248005c080064d0055008018080387d0018d08028033d80002c6f4e680048080427d007f588166080ddf50003b48104080be27000c4c800608042cb01f14880646d2870002604f864003a31e1b0003c08001cd057af881b207142c01b4138abc005434b924000e080808d00e8e8801808030a300d4d8807e9795ec00f002aaf4006a08003550045788012080019908001af06eae5017a0800043080021d04899101c41558a80142080020b08005a7007e25001a08000ad08002cf0234b1003c,
  0x800dfd403d58801206ed0c00026bb00000ac08091c1004878802c08001252e159080a0080067f055350813a09f18401ae08000c50705c0805a08008f903be14809c03d85402ae098b2802bc0e3e80006056cac00044077528001608010210431ac802c08e04c0006085b38001c2b3530009208002dd00e7d480180801e89000b5c807c0803a1300471c8006080006512f978805c082f94b0000a080960801f7b0278bc80120800b510016108028080079d022a40801e09d6a400603390840024071214017008012b9001f9c818a080118d01093883680800b030019a88022096a07500000c817408b3e370000b4806c080d2a7005ea480900802dd30882248078080308509546c806643891800320805a010003bc80541000017080008352c5f50052989fb800c81438b8004608049d300120c8014080004f08000df2f71b5004e08001af01947880060ca7145000004803c069e0c001e2c75f800c6,
  0x801e07056c28815e080038f004a84806608003d70047e0801cc5f808004201ef6c004e1f48680030080d6c7004a88802a056b5c002a08001f3007a40809c670db80030038448004a0b35e400fa08001cf00efa0800206e1ec007608001b7c09750855a08247670000a4800c08096310041d4805e090e4df000018800c080048b01743080780802231062160801e0800a7f0a026c801808000650d0dac800e26bd48001e669e9c000a0800017080029366dff9000c08001610125708044b80aa8000a04ed8c00f60889ab90000a8806838e1c800040805d4f000570803c473c8800300800419484f68801408061cd00bef0801c080120d0e11c8802a084f7dd00003c802a087c6850000908030080009523e830806c0998580066080170f04a9ac80e0080790100217480d83f3a5400ac080489b010a1c8012080004710000e303fc0100180f7fb0001a080096b008354801c0ccf6c00aa0802f0b0005b080f4,
  0x8134bf00101481be0800175b36990802e08000c508000fb03cfb500480388d400a208000e5bd030080088681300016080040908ca9c803828c864001808098bf0032cc80240800b03001a2c804e32c1400028080555b0005708264081dc0b00007880440429e0028e081c00100032c818c0c5df400884e05f400e6080269f00061080400800071080010d0686d10048080046903a980806c0800821002268812608001c902a45c8092034d380006080a1750016fc80305efabc00460800aed007ec08038095930002ebdb2a4003808000bf01525c802806e24400c0024864003c0805c0b00027c81200800ac10466a482003354ec012c24f57401a40816ec00d812e80c022803e314001208072070002d88022530334003cd4e50c001408024f5000fd4802e01be88006008029a1000828800619466400120802a1300b9b8803e0800cc70169f4806c09ef2c0046,
  0x1f1ac0012080026b00681080bc0805afb0026f880340800ec3042bd080b613f5f4044208005d100b88080ba01b0cc002cd5215c010e30ff28028803e0f800820800d0f0398648044080067f0354ec8006ceb51000100f31b0004e0845283000054808408002ab080037101dfc50008080076d00d02480ac085254300003c80360802eb70178f880620800fbb0397fc800c0725bc0064082b1890007ec80360935e800381c57b8002e0803637079af4801e02ea40000e0848e5300005c804c08034af078c6c804e0ae4500060080543500981080381ec4400018574f70001c0541f8000645440400d8080055100ff54822a07907804f0080002f1913e8805601a86c008e080006b0800727045ba1005408007092a7968801a16c72c002212b580001a0800d2b040d44807c080040708619c80120800065037bf080080fd66000300801a7b02b240800608002816caf6c8004,
  0x8003e501091481b2080041b06c6588024080326f000550801c01ba9800ea080ce990017f480620800f070015e0809008007bb04460080e2080358d004fec80502309ec00480803d1f00739480f60805d3d000da080ca081af1700021c803e0801ff300edb0807e085b37f0000ac8016082457b000078801e10bc9c00c07ab1dc00a20407e8000849bae80010d4b2180050088bd4d000058800401d6d000747156b800460800d850e3afc806810bd9c001008133d90001d48068080089b001a9c8016080c81d004890857804fb4000100b41e0006c08017e900db48802c0267b0002a086cdaf00002c80600800449005ce4804808071c300e65c804c080063d0792cc802c04549c0024a8a7ec007e0c8df80108081984100024880364cbe8c00100801a17005cf4803e1de480003008005db003ce08010080bf0b000900804e16b72c0030080ba65001fa48030c6df140018,
  0xb64f880066071584010c0807d4d000b64803e08036e301812882ac0803a6701fd2080ba0c1da40046080706301da6080140e14d8000c080538f00baa081c0080157d02c6a0802c7b26a8001c0800251028290801e08069df000ccc803e1239680028133ba8006c08000c708001910c3cf1004208003737eed24808ca6fa3c023408000fb00e5cc81840f747c010e0801433007ff8804407c18000542c46b800a6062934002c08064db000ea4804e0800c2510a8d8802210fb9c006e0803dc100a6a88022080189d000ffc8174080045503d4dc819e08002ef03a0b080380801025035020804e0801c450279ec800608110410003088010080020b0405d8804408492850002b08036080085d0241f480ee1e0708019e080224f008274803c7a0334009e08018c10069b88016a3aacc001a08001a3080082100a89900307f1128001e047bdc001003d4ac0014081f769000d6c8064a1354402b8,
  0x800095081b8880a80803fe900c378800e080236b02089c80a0080013d18e96481a00800985222b6c83469a1250005c6043e8003a081cc4900063c805a08004c73a21b0803855f2a0003c081ec31000808803a08078770059ac80740802b6d00335c807e08031ff07e1f0806a04ead40018080609d001a4c8042965b68006ecbb574008e49b21000f80800b1148f62080f402e008000e06f92c00d2080426100123880340804ffd0006908048b7924000b6080062307d4348090803024020e1f945801be081dd0500024480640866dc00025ebdf001541359a800060831147000084804a080125f00422880a20819fc10016c4801c04a8a400203f5f44008a0800277a91998801c080001110000bf305701006e0800ed50013c4801c0806863020bbc80245b6b24006e0806241002b78801076fdb8005a1b9e64001e08008ad080099b001ba9005a0251ac018008020e3000abc8176,
  0x8001b1049a0880106e75580048165c78001a086ba79000034800c9caff4000a1bb59800180977b8003c0804601001290808a080043f38826c8098085a70900004c829e02ddb000600800d79603c9084b8080025f08002a10084410004458da8004406aa90001c07b528000c0800107022ce08020072160004e080038b00422c80d66dc8780006381fe400207da4e400460802803005e80806e5685ac001e08002395d7ef880340801391011400801208019cf0058ec800c0801169181f2c806008021e5000744801e0803b5f0601f88048027a98006601e39c002c0d793c00060800a81966448800608012cd012854801e08001010116c080287866300048080064107c62080440800fbb000ed880960800af30054c481681f78f4003c08001cd85021480280812ea50029f4805ca56c7c001c10b9cc008a0800f53003210800608035b7000b94803011fa84001e,
  0xbc0c0000c0809589000a488006031e7c0016080151103f93080020800cb301f2bc803a0800301009768802c08c9697000020801c18787800c8080031308004eb00f5f900840800eb1594290849808025d90bd920844e0ab51c00080848ff7000064802a538ee000125a45ec000a2153b8001208016750010748066c94578002c080032b0070a08010239880001e08425e900003c80a208027c1080a0080c0080095910fc80809e080006722825480060a00617000008800ca772e0009a040c74001e08107c3002070800e02dbec0022080038f3386108012082055500065480260800b6f001fa0816002d1e0038c4c2d88036a0801f4b0047ac805c0226040046342c300044080cdf1001808806c0acd50001667d1cc001208afc00054080042daff608804213ab140026038c680010080185502bd28803801e668002a0801499266e04808a08013690052d08054,
  0x8002776411fc807406c4e4005a01f8b00028682c20000e0848a9100019c8018080a89700451c8280097697100000c8480080060701fa04800e0802b3f0008a880782be33800100803daf000f7880320800151021e6c8004080021d06573c801a09f08800120c4e2350000048010475c4400060800b572b64e8808c0807d03000be0801c080042716ebb8805c080016f13ea70801e080d17d00152c8028059574004808025f9050f9481145bb93c002002cfec00220915667000048800843d098002815544800b0081a23f000148805217fc64017408114df00075c85120811f4b0001188072acf154022609d3267000018801409767b9000020802e29697c00020802a8b0038c08078525b30003a08002950a0104806c8b73f4000608068ed000fd88026080564b02831c801608085eb000d80803c052b7800080f807800420e01a400100802905076e9c803c73e93c00ce,
  0xbfe128009608005d10b019c801a0800b030016b882ac080024102933080101e7c50001e02e494001e0800c611f22e8800201da74000c14a9a4003408031990084fc80562d7f5800ee0f9c3c00423483d80012081ded300078c801a0801fb50af970801e95e1bc0022037a10009203dc040022c0592800260b9c44018001a03c04ec084afc02a605d448003a850d04002608032750132c880340584d0001408081c7003188801c1336b0003e085dbb30000dc803a0802d49007aa0805a08030df0009b48006080144d00b160806c1955b800120801dd71b1b9c8030123a14004205e50000060800223826a7c802a04aca0003c0800269544518801208711d100012c800805ed24002a08017951158a080120804dd7006ed48064392a6c0042b16270001808001c1009000803c080011508006fd00d9c9005c080006d08000c5a1ea510022,
  0x26750005e0823911000e1c800e080323501343880a6080043f01d70c803cb34ec400360800cf1001848803e20899c0012080bd9b001b6880341800005080001f57ef4100f208181f10000bc83ae4e8f00000455b25800ce080729b0087f4809c0281cc000403a0bc004e08000a7067080801ebeff4400660ef898006008000290997c880840343b0035c01a7580052080090703c3b4801208013c3007c50805a080b58d0002ac80200283e400ae080010f01f0a0800c02b778005e04719c004416c48c02c208019b11cec0080e04519400042080173309d2348006420f10007c08016a9000a38800c6c76e000c01bcde00002c23d440042080673f0006b8800463c69000060fa53c00620273400018064a90000c086876b0000388022094d26500000c801a0800b89030d00806cd016a805da0800f5300120c804a0486e0001c,
  0x80020b0117a880420801231083dcc80920201d0001ea1dcdc01eab4f660006877b5d000a608036e9000414801208000d3080015b13f6e10062080004318390480961687d005f8baf0c00020080149f009b00801c259e48004a157d24000c0800dab07c184801c01a67c004208001d319902080020dbd94001c0446ac00186f4ddc00f2080089f0023b080c40a408800440808f9900070080340800713026688803e08085fd0092ec80580802a8b00cc24802a08002410e9da880260807cd50001cc800a0801b370c91f8804a0819061000634830c90b23c03760800233037e60800c0801d69007ab8800602c49c003608033cb0135f0809883d2600004080091d9f62b8807839526800500a98c8001010b52800080442b800780800d3d016a78803a08003130079a48012d24c500068041ec0006608035c3001594816208005f307a77081800800b290744d08030,
  0x80289f000c4481a21c56c007ac0477b8001206d204000424c6e4004a0857b5f000058800a0ceb2c003666a908003c08117ad0007b0805c0803eef05c3d8801c0801cb5043d40800204cb34002e19f3200012020514000c05b3ec00620804fff001ca0806008004e10baee080121156e40052300fd8001e08037a900f9fc802608004d50a8950803a080061701ad9c8018080018d1349f480a40801567001b2c802e2f16a800ba0e34cc00e0085229100002c85460819fc9001e0883a202aa7c0018080c8dd0021748040075b040030a7bdf4001203c150006e0806d9900028480040c70140030080098f1111ec805a080150b099048802a0803533000bdc8044080ab070002bc803c0800c5f0021d4800a100000d9d6c508050080050901c3908004037698001e0b1c0c0036542ca0005a01ab74000e0807c07005d1080ac06e2380030,
  0x263040036151e3000421003740270081fc99000234802c0803a27006b74805a08468910001008054084dd170000f880b4080026b01f73080d8a798400126baf6ec002e08078a1001728802ac0fe04002a081ce730006308096089874300009c81a0080015102c654825c08024050012b480260800a85002f80803408003350478f8802408481bd0003f08038080159b068660800414c1d8000c0804273012fc08062080378d00073c804608002dd294150800e339bd403ae89d62800360808015002ee480462d3780006e079dbc002e14b3980006132edc001401d77c00162b7538004e0802527001194800c080468d04542c800c080ace100051c801a080050336c068801e209dc4003a080009709caf88048082d3230008e880f20713e4001206fd60001c080085f03e4d880145455400022080035521015c80302060ac001e143ca00014c7b2a8005a,
  0x111228002c0817e87000d908010082d5930000f080200a29783000010806008004eb00b0b080400800175016fb081c40800959037418805406df4000540847480024332ad0002e080195b01230c801a0807ef70044c080161a75c400240800c1105165480d23db88800ea1a183402d808000970272cc808e088098003e730ae40040b0667c00c20800d4f026488804c01c830004808004270baae0800808044c90072d0801e081843100032c80a608332bd000918803208026c901100c80f61952a80028080031db2a778805a2937cc002a025fe000560801a05012bd48186316e6800781bdb58009c080059300c5c0848608001df02df7480a003f4d4000283b6f0001c0801ca503faf8808408199130012f0802461a23800260808da70063dc800402487c009c32766c0018080cbb900036c8024041f7c002a2c655000180800b5710e7208042,
  0x800827001dc880d8080986b00f6e881a2ba132c00020d2a70001c08001911f62188024106b300002399734005e0800f4f011d30803cc40818000e2fc74c000a8cc38800020817cb30000dc80520806265004d4080240803fbf00e238808c08329bd00022080421a98b40060080569b0166ac801e068ba0049c0802ba5001e7880720ced3c004a08310df000970800608018130023e4804208003df008a2080400800955260e20804208028db001b6c81040800035080003b2fb4e54016073e1801dc08000df0fc1f080be080513502a234811a06f9000018604e90004a34c1bc000a0b86f80032081089500371c80067134f80012103f34001c07f0bc00020800fef008f1880c419bc90002008002dd016a30816c087a8fd000048809208002ef026f5c8382092eb0027c25eca8001808007b5004fc88032080107b0cd7748004080325d036fb48050740bcc003a,
  0x8000fb2f0058802c0f83c0005863b07000b408005b301a1788030080a4d1000618803ebfff8c00dc0804eaf017e5c8008187cac0022b6f7c0005408006170051d8802a10235401020a0ec00032080303b0403dc805a080218005a1779140022338250002a0801a7d0799bc807408003b93686d48046133e1800320801bc500cbfc8022080002908001511b1a41001419f328004c080179f021c00869008010031591e080e008016af013d20809c0800083088bf8810e0896f79000064809a0814f5d000288808c08022e1000680805401e9f800040c1590004430d658004e080008b114ab4804604d82000060e99f4004e3a3548003008013d910bfa8800c080289f08c400801e08025f700ba6c8002080010f0800115012441006c08030d70021288024080fd6f0011e080540800c415698b8800a080051b00ec9481e2c24a600222080df550018ec8226022290005a08015b52122bc81ca,
  0x113498000408002bdc62ee08012b837c400a41e70640018398734005a0498b0002a08045770218cc805a0755a800640800f2500b0408014080015b0132b880160804f670007748020080bb270006d4802e8704b00044080013908001850132f90052cce21400480860c59000084809e08008a5007eb88124081202b000150831e2282c4002a1000035144300826c7313f800d0081b79f0007f8804408001a503b8008010080335f024120800e087b94700005c8064b023740056a50530001c0419280032080f06b0022ac804237dbf000ba16b87401e608000b3080041b0785510018310e400028082badd0001b0803808183a9000500801c0800b150cb1788108547848006e3905840118080a493000ccc810a0803cdd03df288090080099b0035a880060d204c00041d508c0012034440001e0800fd300648c801246b1e0045205aa04012c34f8ec00a6,
  0x62c8c80092033e6c002a080f4ed000aa082ac033a58042a08002cf01aacc801e036fd80012080636700144c801408000c708a83c8042081ba7f000098801c7a0e500012080317f004e0c80d23b4d68002625e94c014a7401e8004008214510013088012021da4014a08000c10197d0806e080019908001a501502d0082664ef00012080356500054c801e080031d5f727080182368e0005c08437a50000b880be0800da30c9e04803072134400262bafc000ae53c6d400040801fd3002ebc80980800e2f009ac4803407109400200800277047da4815c0b2294039a09b34bb000018809c0800cb54d526080080818cb9002630802242bd54001e080045d080370803c06856800c6081f04b00012c800e136010006008008bf0253f0802a0820671000d6c801017a4d4011015e21c01e42078f40074501f7c013e0802fd105a53081540803bf5000be88050,
  0x2019c000e08007c9ca31008022dbd8840098490dec00180616dc008808012d1001e2480304b9a5c00bcb73a5401ba5c01000170080341b019960800c0806449013eb8802e089bb0f0000e480380815a9100188c80220800edb00454880d8c36468008a080138139d944801a08002ef09200080a0042fc0002a01a3c4002c08002dd00928c81ae080616f001f98802ca932a0002a03604c007c084cb4015808003373dd14480061df0f8001e0821301000a0481c618837000ea0806cfd0015248378080201b00d8548002061e08001e0802ce900796c802e08009491b1b9080d2086596b0001bc803606c960010a04389400be0863703000090800c22d6e8002a13da0c01dc2510240048080013d080017b011595003608008410069d0803c028c88000a080029348929480060226c8003208010f327ca548054cb327c002e0803229000690800c,
  0x20628002c040630004808380b90004a0816608003df00b6c4807e080b25b0069a880380802969003ad880464409dc01982397fc038408394e700051c80d233e40000e4080009506bf5880ae03ee44004a080033d08004fd005009000a091c8c005617ae9800b4080a33100bba0801e0801625065f0c80640232a400743aab4c003c0807af900f01480664ffed0001c08001af08001fd04a9e90050089207d000118801208006bb026ac4801e0800f5901d978802a3b7784005a095330003091c45000100800a57504810804a080016100ecec8072080284903ddf88010030ee801b008005a7109ed8855e080219700f9b482240801d75084c5c80122c2090001255008400040a622400260801d6901a7e8801203c14c007235f47000102f277000380804a8f003a00804208000a313c9b4801e27b3c00018b72930008203dd1c0042370fc80036,
  0x207a0012608244bd00007c80d813bb84066c4238a4009a2cb03800141c909000160c33b400240800c2f05ef74801208006f17fb798802a0801c4b00387c800e08095cf00c5d88058098ce800de080159b007f748006080124103dd10802008000e5267dd0801208033a3021854801c0800347030f6c80181166f400123de7800030950160004a02d704006408132b50002c48026081aa4d000398803617a77c00065f0000001608002f9023634801208000b31718d080a804e960002a08022e5118dac80aa0633f802c40800617002db085b813d3c000060806f7d0008548016337368001e01fcd4008a3185e8000c1422600026055994007c08001d308004eb00d4ad00080802d43050f3c8064177924000c080141b028b248006080065300f360802a08156010000b48032c3c1e8001605f79c000602a0f0005601c5a4005e,
  0x3b49801300e3cb80012080026900fc2480980801b4100608c806a0855a450000f0802a080176302da2c80de0800d030029a0800e17dd640016080044f1f9758806e08017cb0296e480121ecb6800424d394400becab94800ae052adc001e08002e70e64c0802a0800f47011e2c8002072de80028158a48006210843400700f36e400800803f6500fb2c82200805fe700183c80360803d79007458802c24cc10000605caac00405abab4003022ee1c01d008002f902d36481080809e8100339480a20800ed501a45080d2081e0c50003ac83880800a85020b748006080ff7f00087080300803d2d02055080680582e0001c08003350514c8802008023c9009ec88012080085102b0ac804e05ec5800280800359008f58801e0800551008844801808007e1020a0c80123e0aa8002a08009856f6eac80307a7aec01700803aeb00e7c480520d2870008008003fb8b8eb080d8,
  0x800d2100303c807208008f50087c0801e08006a104b4bc80380800329080061100833d00340a8444001e02a7b0002cb06728043205ab840022968c70000c4681f800304ecc18004e04ceb400320801459010dd8802a02b0c4003c0c05e8d00000483ea081a64b000878802e0349a40018080007109db6c80269be00000165a8484003c088a851000024800808002330c5f5c8058080326f0008ac800c0800c770206c4801e0800f4d02d648806008257a70005e88036026784001e0800fa302a7e08030080850d00bb80800808001990f4eb080ea0fe0bc00dc0801e4f00d35c8008068f74003457a3a400020804a890035a8802e0806b0500021c8036027de0001e086d95500015c800e0800aa901e8a88204bd9bc00132081c9f9000104805a080024151f42880ee0800bc300156c80063833400006168654005018fac400760802bf906bf28809616f85401e2,
  0x86536b000150802c13ade80004080009d0291f080a2080044300d6448018094b46b00000c800e034a60004808001a30174b080540cc158004008003b305fa1881be0890cf50000a4800608b96fb000020803c08002f505daa8807c0800923879e1080020800fbb006cd48054d66984001848113c006608000df05886880ea0e0ecc002e080420700c1988102af3374002a08006d905cd0080500800c77001ae0800c5027680006080229d00384480460252f0000605325c001a0807fcd012c5080b808001cf194a008006c828b400140817d0b00114484440800107080022301cbad01420800a6766804080260819c4500009480780c5e4c00122116a000ae08006cdd4c91480dc081199b001bfc815c08199c001a08053f300a9a080a608017b306a9ec8012080060709a710802609347c0018044f9c00121e5530004206dd24009c01b04c006a0809bcb004740804401f5f8000a,
  0x249154004048987c003c080122b0d95cc80301bad7c00240ca44c002009bf479000014804003a6bc0032115d2000d008013670d89c08030100004f041be0806c0805945007ae8802a02135400540802db50013448186859200008a01ee64015c60f84c00f24ce49002624f4b14002011758c00ee970bf0001208000c5227784801408092470001cc802208018df0635a080860800745004a2c8024022d9c002208117d100010880662586cc00120800251035a1880380801f670056f8804008001cf012be88056080733d017d8c80420806c1901551880480b05a8006c0804ed101847080760806d73006264809c8058fc012809374c002a6ab8a800e40807b4f004c4080960800d130075bc83ca08004494ea980831a08002412d857c804e0804a870005b0802e06585c001a0814a2900176080040801c7304771880140862f050002508004080d17d0008b8800c,
  0x16140c0056303088000c022d300012080158300533c80280801c3d0121a4800662d3300030072f9000b6ca1864010c0891e4900009c86a41d1a7c006a08013ff0012f0807e08085ff002b148012080025101c7d080089057e000180449500046089b1cb0000cc80060801faf004128803c08005110af6e080080800cb9003910800a4070dc009008031210089ac817a020c8800480800119080098900d7b9000c080041b0162c080262e9454002408002cf057af4801e0b4350000c42ae2800ea0f6fbc00060c42e80004080b309005670804408000a7080037701829900520c1b3c00fe5dc4b801aaa5ec6c029a110bc001ec0800a810edba8803406ed00000e152abc001808007ed01daac80462957b800240ad9a0002480a3480080080abfd00038880240806929000dd0800608006d30a10ec809a0ab51000020e7d4c00b4,
  0x8010a341a580810c10000251029a8802a080bb2d00303c800c343f74001e0800751199d40802c0866a8000c0805afd000f5082e80800029066c80819e08026b3000a6c8022080010152d100804408006fb013588801c08000a7476dc0823c4c385800a208210b900013c8028594f3c000c033084001a08004c7193ef8801e30ed640004080189d002f64808642f818002815e418002c0855d3f000310803a08004fd00abcc808c081b0370002448052080006d7ddb40806c080179500688880200800f672433c8803a0500dc00540808e75003fcc80425331a800020806cc7005dbc801e082cd6d00009880c008018c1033cf8802e01e5dc0012925cf8018008118e5002e388578c1d5a800d00802011015c48814c080222b010820802408002a5c5c5e8800608f415300004c802808006fd003e7c801a0801693000de8807203d2dc000a080033502a150803c1e3c180086080d40f00310c802e0919cfb000030804e,
  0x3d158000e08004fd00b78c815a08c0280122080092b7d646480ae080408702100880d80802abb0133a8802a116f2c0046049998004e01d574006e0cb89000540815e9f000fe8805e0800599006354808c08184e70000ec81000c01740218c7f18c000caa4004004608000df012960804e080033b161a0c808a5de0100200080028708def0825689aedc01dc4f7aec0046080040f011100801808000bf03a650803e08009850134d4801c080254f02ccc4800c080dc270001a4802008fd1400281173fc0002080016702255080e20937ec0008237bec0010036fcc006208011ef003a588034080082100ea908038506720010219419404060800d550083d08024080661d001668804e5311740006c9c4e0000c08029c30c7c688030080015d01b7688014091e05d0000408024a612a8007236bdf400cc16d29c01000427ec00fe,
  0x80260f0dd1bc80040800ffb1dea4c800e080b76d009640802210f794001e080102b011c4080a8080abc500b310804ab073740004080d67b00014480780800dfd021d14805408043e7001d34800608d75000360a3bcd300000c80140800fa3007cac801608b5e5b000090800e0801597000a4c80c42dcd5c009c1a97e40036021d9800540808fb9002880800c08001610ccc1880483244380006080058f1a5c2c8018075e1c0008019dfc00640d4b5c0066080671f000798802008012bf001bb880ee08160b10009b480ba081e2090000a880aa0cb644009c08006c50d57f480d0080bcd50001d480029529b8000a080064701d43c80120800409450f008102d1b01402d0bb08b4003608087bb000bd0800e0804f0900032c8046080011500f37880500286880022719064001e3a348800d878a158034e08005774a328c80261d5f30001e0c7e04004803cfac002e,
  0x8005d50c38fc802a04d180002e080038b0198e4800208000df017020800408010c1015918801ec149ac003029934c008408021a100ba6c801e07d9280086849ca4018a080009508000c55f221901160aabcc03cc7499b401d802d0e4008a0459300048080000b1f0200804a0800cbb016874802208000c1b1c8b8803218195400100a685af00000c80180801f390048b4801a080043f3eadc080520800779003e94801e3f5160005a08bca2900003c800c6cd32c00627d339000183252a000120b87bff0000048046080027728e03080241658e8005408000b308000fb0174010012083e9e900012c803c08091bb00146480a2061f2000b40802acd00094880c808013d504d51882dc08018d1000d308114080040900890881a408068e100dc0080280800d011f3290803611de9400140800fad002464801c541e6c001e03ded800a208001c12cccf48026174b680288145bb800d2,
  0x11f388001810fb4800e001d248012003333804a4080074b09794080160a2c24004e1100e8005008187d900062881560800b7b0015f4803a87b418000e1a054c0010096815500000c802403f39c0042242d9000020800c910a9354801c084f90d00003c80cc08001910468cc803608000533cd3b0800c04a808022a143a8c005a0804f250126508036080264b012814807008003a1080061f003cb5000c63edfc008408035bf0328a480080802573001ab480ac020a54024e138aa002861c463400320805ca7002990801c08330850000a881380e27e8000808009250022a88010080036d04e0d8802606f77c000a0d3728027e089061f00008c800c02e51c001051b304004228680000f8080033504a53080603f32b000d813ce20000a08001cf008f1c80145f61640196080059f3ae468800283f5ac001e038fc80012,
  0x85fad10002a0800cca1f28000e080314300915480820351480132035c04028808e4ac0096080137b004248800c080013900e0d08074136078002a780dc4001c183c24003232f7f8002a1e3cec003c79267c00120801a0504ba2880361b8d640036080065b3138708046080020b00e94c80aa5ddb70005e02e9ec0002080152b133f90803a105534008a0800d8b0016f88444080094d0031e080482eb9f0000e0801933025714801e29f7880010080011504b55880bc023860001201c8f4010802cf5c00ae080024b09d51082e01b79b0006e4e59240022178650000c08001390441d88002080eaad000ecc8034080027700ed3c80140802c57000ebc80120998d1b0000208030ca490000120202f4000401c89c002a08000b5080033704b48100a40800a572828d8802a15a41400be255cd80002080e027003ac48016,
  0x8006df00ad40802a080ecc9003cb48068b08bc40022080258d00808880840460500044080c23f00078880108e219800300292c800422b8f840018093470d00000c804201c0b0002a02556c007208009f701645880380aea880118676c68004824a0c8038a080035b0944c480060a22b800080800aa9011f48806408060f500093080140f4478006c080bff3000190808a3debd400700e00c402c60804e3703d3108138080006b928ac08046080039734babc8014d7ffcc004cd93434000c0800f07154cbc800e0f95c0003008063eb0199a080de080475100e0548036575e78004c083559f0001208056b2f4e40004080397d0020c4805a08000e307813880ec1c142000220405cc004208d7dbf000078806c0800527003e4080de5d807c007a08337a50000d083a8051dc000c043a440001c08000610800101ccf13900180800745012258803c,
  0x801b830010a880b203366c001483a7fc00f4a1e56c0024080074f00486c80187e29ac00380c50bc006408001bb508b2480320df0c0000408013eb012168801808a849d00001880663df734009e08797030000808016080b3e100945c800e0c6a780024c912b0017a360d4c00780801acf0063a4802a10af18000a553d0400780800233095e5c801e6dff38000c08044fb000660804e0809a7500164480540801813001e54817c0923e1d00001c8594487654001e0806b5700094080162806d40006080008308006170352c9004408003350800745007001005207e0cc001202bb1800360848d850004448030078ce4000c070974005c080059f01757c802408c2d89000014801608020b9000dc8807e4866cc00c2022208007e08007611ccc0c8016080003b08002e7190c8100540800455003858800e065c8c0022028bd8000c9e32e00054192018003c,
  0x813c91001530804a072a04004c08a718b000024800ea3fc5802342d7240001c08001c9014118805c0e9d10004c06c3a8000c080425301fc20800c080823f001db88024ce8a4000fc08002cf0062e88014066ee0003c08058d5009da8801c080079d0840f08066080051b10584c81f2064ec0034e080036d50c33480727ed5c00066080018d00b7fc807838f2d4002008001af107fbc801c12a7dc000e08009e38ec6108030381290002a71c36c008a08008ad1a4308801c0807bf1001770801408a728005876ffc8014c120700005808014a1007a10800e080032b0d7bc480fc080340f0008a480a6080002908000b31dd9910032134174000c76e49c001c080fc41000a8c802a08021dd13a14881dc08008db03fc1084fc048f1800120efe440008a54de4004831aa9400520b1570001a080f47f0051a4800a08002d7031308800c08462070002108014,
  0x1ad6c001e08020fb0bb86080600826ef100006080060800d2104df6480260801faf00cf288006a575ec00184b748c0034080146b00188480120800a7bb12640804239753c005c083602b00006482340803b5300466c8136098cd000740dd798003a080269b0013bc80360895b2100001880780b4b880008080021d0df868828e01ffc40036a179200072080661d0122d4803c3df4ec001611c6b8005a0ca58400ea026790036208033f1000a0c80120804d9b0017a8801c0805683000c30801208011d70308c48006080021d074e80806014b2c000121a463c002c09854c001cc5a2c4001808079b70006b4801e0d22a00006085179700003c8012d84470002a08015bb0b27dc82841cbf94016890d9dc002e69fd980066080062f004884803c0871d400b0080786d000afc801008016e100bea4802c057284001608037c9023fa08018,
  0x2d778002212addc00200815913001d5c805808173710003cc8012081474f0016808012031284002a08001a521abd8800c080575f01ef90804408000bf03419880cc08000c7013b108010080003508000d35bb991001208005ab0073bc802c1dc18c000601ba48019c0801723247e3080fe080050b0e237c80107e318c00a808000b5037ecc82ea036a70012c0801b4f001288800a0f447c00080800b7b003a4c803461413c003065b23c00380800cc702048c802e08005add9caa0808687244c004208000e54c8050803a1b20f4003c080006d08003fb08015500020802acd0125e0800a41bd34000e083bb570005b0805216a814005a5dfb88008c0819e23002080834608045ad00a55480244bdb840042080720700151880082aa138000c9259000040080005308000a3090781004208144ad00012c80807d4ae40168080008b0df3dc80b425735c016008006f1c70254831a080cfb5000110803a,
  0x840a54002a08011fb1d75e0801e0a0ebbf000014808e82e348009e08001e70980e480ea177388002201d76c003e080017b01fb08803009e02e100000880420a8ff400301aa97c00d808000490b11648018097ab0300001c808408050e30008bc804c31769400622c7eb00046080067f0903fc80480800c411d310c81160d5338032a080c0d3007a14811476ebec00126dd6780058081d1c10009d880201771e80016095c869000024804e404850003c0800b2d007cf880482c2ae8003c08039410025b0806e08039a1009a1c8072559a3000820802db30085ec80de0801069005190803e2ff024001c099534003c27a68c000e080f7b10003b8810c0df23000620e671c02aa076398003e33a7bc004c35d3240068726664004009966c001e044b68000201e1cc0130c6b42400f8026f6c03c6,
  0x825723000708802008025bd068c48808408449dd000080801c86368800201674b8004e08003b90800833005f6d000a08008bd0b3328809ea4d0bc005a0585e802940874ff500014084380802eb1000af0800a080094f82c38c803e65204000280800313018db0806c2a505800b61930cc011a0d2088000408000830227d0801a084ccc90000c4801e080050309b600806a080010704d1fc805a493518003c04b000000c84c318000608106c9000114800e0811d4f00034080100801241009c60800c0800371004e48802a08032ed00872480260802417001d3880400803f0d000498803c0802f0902df3080e60801b910055fc81a830e5a4009c0806f7d000534818c0802c87059c7c815667ad48001a083bc3300007c807251a1c0001084b76002820803b03006c0c81ec08b8ceb000054800650b2a8003608480d30002ac803e0800aa90015d080240803079012f98800c0c5090002a0eded40054,
  0x80042d019c5080321b0b54000416fd4c000c080044f2f67248032080130d34745880460a39a0d00000c804a08080d7000428801007666800260800c8300815c804605ad500012066ef4000c080028313bccc80506dd8f4003008152ef000d34809a0802443002460801e08111ad00051c80b408023ad0307bc804e08002ef0b2da080021061740028081d4b9000774811402286c0572080433700d3c0802e8bd10c003e08000a302ef28800683d88c009a072708000c0800b933521708030062e5000129f07a4003008002930640d4802a2dacf8000c034d40008c4e389800640800089031fe082ea0805b2502b0cc8046080c01100378080060805da901545c800e461d28002e496fbc00360804705001b90805008035650010708024045ce800060e1c9400660808f83011bf0800a4ee4b4004808dd62900006c80064b54600014080046901c6d88118,
  0x8044c900e2bc804808000e901fcd4801208009e3003bd080a281f63c0002308038003a0b32a40018808764008aa158f0003008000610800133091f5100a8d38120018208000e3012e3c80400815c9500026485ae1e1340001e15fd0c002e2f7eb80018087b28003202363c00060801723007f2880520829b310000b4800c03f294002601bd000022046d1c003608c5f27000030806008003a907563080120314c4003008f81a300003c802a080028700b208802601dac400160810f7900054080c6075ef400120473d0000c080f58d00340880680818905001448805e3a14240086080c4cf003e20805a57d31c00301eaf3c007c6ebc2c000ecadc1801aa0800c7334d47c875c0866f6d00012480160800b1147bf80800c0353580038080a7d10009f8802481d4b0002e46385400906e55e4001808001cf09e0dc805a,
  0x8004e1003a48801e0918ac000c02372c00340f79d4000e08002b36e218080240810c69000d58803a0c85d4008c0800fb3003b8c800c0800ffb01460c800a49e180004208da96f00003c80201e41a4003c0805f7b005534805801f20c00aa96d34000be081503d00120c806c08091450007d4825412ce0c0580080548f0102548134088ec490000dc80040809e51003dec801a067a20002a0804e1d002824801e0820663000590800a09f15c000648abf00050082249b0004d0800408000fb02ce388024080041b5700008032080541900267480ae080254b01f1c08016080002f053d2480b00801645026b9c8034080c46f000fcc8006053640008608494690001848024080735b00775c806a02290800721526640038080a2b30039a48366082ec1f00009882c47d6e9002a0c85ab0000608030fb0147bc801208000490b4100804c030c1800086450580060c75148000a,
  0x220ac001608009774cc27881620801db700a854809e04aac8001008024f702fe38803c0800b150130e08014895fb8000a26444400901f143c01040801c810d4aec80060801369004090802a1c2bcc0052230508006c0916e0009e08000a3080023301c2f5003c0d367c007e254a10006a02540400b6631810003a080392f001f2c802608005d58d93b0825e087e72b0000c48108057ac4020a31add0000a6a73f4002a0633180012080035b029b4480121bbe2000060800e9b02eac4810a080006d08980080ac03baa80074080928d00b3c0805e1059840002023b0000dc04b978024c080002908000e31a0f710026abb9cc001e080cd810002a88052080155f00a37480020800d85050980806a080043f046d34803c3b67e4005a08000b5d8a6808170aa40e000e81ac9d0027608001af05150481800800db7010e54810a0444d0003c,
  0x71caac00040801afb0db924801808000672e76f48050080696b0045a4801c0800be11dca5481ee08000fb78e0e0806c8cf978006a0821f0d0002648038267f1c02043ff05c0516080a81d0006d0801008003050075908036080002b4230e480240459e4003240667800160e48f40048080047f038b748066080232f03a3508030023010008408027af02ae58802608800e700001c8006081f14500017080242260880058080036d006588803006a3380066080058100fbac80560801ad518be00802808451001c20802395035ae4815817bab4000a0803feb01a2c88066096911500000c811447f7fc03d2080253d016950800c1d323800026770fc006410a49c00320802813010418800a7bbd0c007402d314004209a8980012080283d01f73c801e0d1188007e08016331711fc802a03414800360801cf902d69480d208004ff21bff8803008310c30000588042,
  0x801163001500812808002f5681bf08040080082900ec10802064721001e005537000e8c3d560001a033d0c0004043494007a021050001208286d5000284802e0801ce1000cf08072019c8c00c008ed12b00002485126d970800100a24c8002c1956b0001c081b9910004388020790b380058080457701c27880d4674960003a08006df02c6648002060038001208f3eb300001480be0801f670016f8805408006530066608038080006708000c50480d100ca152cc400080803c0d055244819c08002dd0094bc8146043598000a08002830e31b4803e0800b6f015158805a08003550442b4800a08097390006908260062ff001862c4ed402d401fcec001402978c000648db3800526af2fc002008b9a1700001c803a08001df105090800e081adc000408008330037d48018080576100432c806c08062ad001d4c80784a43cc000c080e9b9000e948098,
  0x80011533a760804201ff54002a0801639015d58800c080096b002ab0804c080a793001c98808008077b3000418817e08008db00d584800e08005fb02e9c08046081df1d00050480a4082509700007483400c3b7c027808139db0004b480280801cb500339c803011844c0018080001f122544806c080568f009bac80aa0800fd12632f0802e065c04000c0800ad9033c84801206a6c800d808000d31157b880806f9f680006080854b0012bc802405ba14001e082f537000268818c080396b00370080285f5410009808007cf017d80802e488f94009808009a9adca14803a1e6a80005008000e911c8a080de019dd40148027174002a0800905100a408080080305501ea408016493824002a021cc0001e0827cf5000084805608002c500a328806a08001b182ed8c83480ad63403120800e5739657080200800d4f0045d080242d39b8000408000e5080023b078fc10020051c800036080ca73000fd4800a,
  0x187ac400620805fd5012190803a0803f402781272dc02580876a9900005c804c141684002a052530021e0803d1900428c80e440a1dc008203c7f8000e080391d00369480282af83400600c6ffc00500800ffd00260c801c38802c001408001cf017b0480360208d0004c08016f71bdf088098080658f00a2f8803a0801f97001ca4808c0800853017ce480b80801c4f00228c8056993ca00016402edc002a082b4ab0007e08048080159b081570802c0810dc5000358805e13cd340042dbfc78063008000bf229ed8824268bd84003a0b51a0009808004a300b950802a0880c5d00014c801c080a691002544801e08a30eb000078800c08009c70f47d0803c080085d1a8f088012080009708001154f4e450008085ffc50000448006097c880090080007f08dd188072064964001c3c92f4000c0e820c00020800fd91b2d40806c08034c9020d9880280972d8005c,
  0x2d96ac004623af60002a09978c005403addc00b028ffb400c601f7d8002408002a120a91080280802d6502d420803201d1ec00060513b00016080546100081c803802f18c000a0a788000240ee4b8009608020ef00f984807e02c010002a3c5544006008003fd04728c800c0801d4b0306248036655a2802360c6cdc03fc08024af067ad480ea14ecc001087341b0001601f824000e082d121000058802808006c500445880cccdbf0000140a5268000a080353b00342c800c080013708005ab021ffd0012080377f01d0b88024108fc0004202b674004e080009564b9608048133ad000f20805ced0015dc80700800371667d7c800607bfc0003c080018d017d1880320cc2a4004e2d2128008802c02800605ef8a8008c08041ef03dae080040df4b800621222ac003a080021d0398a08036,
  0x60c6fc004e0a7f10008a087b32b00012c806c0844bd5000354803c080006d093c54802a9918a80062080cca700064c800408006535268b480440825a47000334803a5002500078091da000fe080015b08002dd0698b5003430fd7400060802363001ef080c66db9b400140800fd30289648070080002b0a52948068b0f894000a08bfcab0000a880722af54c012e08c405d0000288306080068500ad248240080277f000bcc801c048f8400560825b850006e880463ecea400060801ac908aed080080800a8b00de2080160802333026034803c05ace4004408000e3013d14803c06ec8c001608041cb000a5080a202942400060800b99040680818c021fa8001e02118c00ae1bdb3000180800107016f208008080016f00ee7080368260e4005a82e4f001320960e5b00001481ce085fbb10000d080f620888c034840a95401124608f00002080036d015a4c8090,
  0x800acf04a22c80c00719ac006c035e44002608186d9000ba8800a1a9a2400de080172702c268805a080049d02e824840e0374580018c8554800381932b8003c0801c2d022dc0802808067001dc25b1a8009409195000081081000030080149f1da0a080180d64f00042082cf350002b480520800301015f188068095b48008a0800ac1009fd4813e0800125080042702f19900ea080c455002ce482a60874ccb0000e8801008086d7000588800c080004908000c707d5510048080013d080015b0fed0100328a071c00ac0207fc00e4080243d04bf248024d40f4c007a080ca69001f4080401c6d4000061238c400481610f400240eb86c037a080d03300050880b40dc580002a080cedd002c74801608007790bee00802a34d2140024080006103fad4802a021e10006e02abbc001602aca8002405a3c00066081f90d0002048008088f8ab0000dc807c,
  0x8948e300002c81aa2ab3b001da0ab65c002a08006d903c5c88064a01f400008d5b5f0001608018d90041dc800208003d701588080660fa6e400223bc5b0001e0a8c47100000c80247c6aac001a08112f900093880120801f910e0c24802802ff34008408077d5005b2c8036080092f0024f080ce091c3b900001482fa0805a290128c080100800d850035a0802406e0b8001a07db0400707749fc004e0803be300160882ca082930f00006c836e82b5d8000c0803509009ca08036acd8c40016304b4800080845a070000388088053508000e08977c001640362000021003f40034539acc00ec0562ac001c12fb3400486a2bc4000e0823e91000b08801c08054df00174080f60801c99044b5c806608062210009d8815608032590004a4801a9dbc58001808003ad004c58800c0995e000060803d97002594803093fa7c00ac,
  0x80d72700032880426b8a2c002208000ad0ae840800808003ad0dca50803c0801bbf01b0f8802205583c002c08017630050fc80600804261002adc801e08019490e55e0807cd774c8006011cb0804c208043eb0006e4802608287930000c880848b6ab0004808001af080041b00cc81006c9f90b8000c08004271b8590804c084424f000258801808341050000a8801208001df2ed2d481c8b3db94002c080205f009b6c808a32b3d800281d96880078082ef79000438802608045af002ac480420812077000628801208046cf01e274804c06a32c0042101568000e0e5084001e081700b00130080a20801b91000bcc800c080246b001ae480060241e800160800ac106bbd4802c1484d400ba084f4ef0000a082da0805633005604802604192000845bd6c80046080cf9b001194801241266800200800065080006752b18900120801e8f008e648022032f400080469c4000460b985c01e8,
  0x805347022b24804e080008b080019111ce21006e080010f9588dc80180c777c10000048012080d84d0001f0804803cf20003a081418300098480020801acf123ed8800a0fc02400ae0800119080035b010129000c086ef530001e080800201e00060080121d1cc5e0806a08004070c9324817a080dccf000b588074d169f0007e035c3c005a097180002a082abdb0003f4800a08000650cdb7880200826dfb000c888022080766300168c80fe080a90700026880281fcb18001a08112a900070c80100e7624009e025ce8000c175220003a0800bcf03fd14806e080052f00d7b08070080a10500093080149cf0e80058080473504c278826c094dc000300800517020620809404474800e0811f880060080016700f8a8819c0800025080039708778101080d0050033c08340ed00004880062ae67c0068081e17b00022c80600892e1f00001c800a08003c7010038802008013691266c8807c03cf90001408002091cf1988030,
  0x1104c003f22fc1a400064b2ad000126d0acc001808015c500c434801208005bf1a7598809606101c000a080004f10e438800c0800e8711f100800226fe8400120b1218006c080003b08001a30bae01000408000890800409055189004a0819d210009f480040967d402360803f3d001df08066085930f00008c801e0801b37145e3880160e268c00300804c0f00210c803c0803d1b00a794802a2421f0008a0818c2b00099c803675ddd000e4080b345001bd88102080032b004bb4802006e6e4003a0a63b00086080ac370001ac80120802eb70a9820802a92bb440036171be000ea136f34001c08001992235e4801202c6100018083fa01000240809c080018d08002090cc8290036080aec5002f7c80a2029a780032203944001e08e4f800060800b0307a51c80a006938404380807e790128f4835a3b4378003e0323d400540807b370038b48072080f93b0004c08022,
  0x8005030902c88052080013d0800293031dad007e0812e9f00034880d259eb9c01b2080d3970034f081622346ac01aa0800c11022348809008008bf032ae8812403075000620b6b640040080ee8100054c801208050d5000d9880142ae2c0001608367c002008038dd01e6d4801e0e86b80058025b78002408001cf31c320803e0812619000244805e0806fe9000e588008082500900036880ac066600010e080079d0105b4804427eca400100801aa700552c806e0302600112080202903f33c8024080042d0e768486740ec57c00223a1d18002c084101500035080901c1ef0005808085cd0010e080203199600010019a40000e080201100169c807e080406d0022b8800608007570046cc809608003710101b08018341b40002408412db0001a8803a0805c75003024808a16c470000c08cfcd700004880c0080018501090880c69970d4020a1c567801d401b3300228,
  0x10315c0052080189d0010b08054069a98001e08d4bc00d8080102b0061a48038125ee402a67dfea0004c4cc00800a8738fd800120670d40020082274b0007dc80780a14ac001602fce8000808000492016b88058081257d000168807808088a50070f880020800281009194801c080014b047784804a075e08001c0800ae502640081a698aa54004e837de801fc08009c70032a080aa0800059135b14800a0801a7b002b98808a0800fe906092480d2309000001a153fdc02f21e2d48016e08003df0048fc8072030468000602c3dc00300800565002c34800c0805585002ff480121780800062b8531c00124e8a58005a080085f01415c80d6080092f00a4b880c8b278d8000aa23dbc00060800871005c28806808045e301e278802a080243d007d54812050df2c0024089724700001c804608001b7017370801eaac16c000e,
  0xa936c068808068570009e481c208002c500d39880783223980030080023b0463988014039a3000660410cc001608ff233000048800631ffec00021126d800060800d1f0028c4802e2871000036b98f2c011ad5f2a000260803541003f7c803c08095cf002bdc80540f88fc0010080099ba6aa0c800e081a69f000178800c0800cf70b3c2080120801e89049ba4803008005d1089fe480a01fe12c00260934b03000010805208003a100cabc80a20800c07007c68806e0804bbf00916c817e3a29f001dc0d36a800cc317a8001a408004bd003de881aa08462d90003ac82a60541b8000408002e304f5f080600802fe7000bd080180850f8f000060803c08b045b0000a8808c080069d006eb080520d092c0006025620000208083b900bda4806a080003b2be25880380800527057448803a0801eef003bac801e0800e5d0015d8802a3095f4002c08028810920d48018083a247000434803c,
  0x807a9b008b70800401b8580096599f1c0072bd53b80006a9e6b40272080712100398880300811aa10008a88316084d0cf00006c816e080186705dae080c021336000142734b8007c08001a3011b80802608005bf0625e48082080051b01ca10803c08394a30002288048084413b0002e880380970b8003008019b502066880600800b510293788004049950000208fc2c5000014803c080136d08fda480cc07b4cc005a097f280076080cbd100015c800c08025d901a1cc8050122644010008015f70175d4833208013ff00164083e405fdf8002201c4340002235eb00016080af57004b0c800825006c007c04f5b40006080026908006b900609100da310aa40046080205104c0508024080545500dd88804e0806b1100318c808c2d1ccc005aa63a80003408001333ff2e880120800727002e748008080337f000c94801c08012c10023c48056080013917bd0080120681440030,
  0xaf368000a40811fe300168880fc0b84c006e20806d2b000abc803c0802813065ae48024047a84002408004552aae248042080007f08000b502f2b1003e08009ad036f5c804e08000e328052880460487ec003c0803aeb000744800c080644901668c802069e9a400d6080098f006390802c02e1c8000c080fe7b000d60807205570c00160863d0001808005178ebd20800e08042f1003794804602df480048080038f00dea8807804bca800020259e4002a080074f009220806c410318004e73236404240803f3d000ec4832c08004cd01bc2c8034080235900575480082b97540028099477100000c800c09c894006808241a90008cc800c08005170b28a480360815edb000c388004084ed0002a08021dd0b79e480da08008dd2f687880187a96d8006a080032901455c807e0801115001578804e080883700033c80120809ac7003c788104080028d02558081620bab5c004c0800a7b629634804a,
  0x8073c10082a4803608009850ba4b0802cd8bdf8002a080153d0116a480647c2da4015e1c9b80001e76a3fc009008481450000d480b80800859002acc80201e946c001e049bf8000ab83efc0036a3a448009c094f8000180809985000b7080020800617017cb4804808001f300dfe4801e3d0880001e8c96cc013c0d03bc00140b87b2300000481360800493015ac880cc08009590ac1a082960535f4049208082250002b0802e084e84b000294803c032d84000c080032b08b764801e045b8800120893ebf00003c80121d75a0002c056138006008019a9074a2880361ec22c003008a5937000064802a080490300b548800a08000475484e4803c11c124002408123dd00141c800608000f1097098802c08010c1003fb0800c327238003a086b6a50000cc802a0800fe9031bf08020861f10004e08024b502bafc80480802e5b06febc8006ae7028004c,
  0x80e42b00062c8018449ca4005845bbec00b02ddff401120801ca300aa708104086e14d00003881600865bf9000048836e080061f01e3448006080363502e880807e08001f3008464801c0800d8b0504fc800c0802063023cf4802c7f4d04003408002dd047e1480969c7ea8000e0444ac00820813af50005e880a4080016f009da0807008003d71f5900800e08005c904db6480040801223002eec801e080050300396080020800cc70030d480fa08008ef17c20880900815af100055880540800d0f10e06080f61000029b62824801401c22c009002e67c01aa929698009c080121f04e16081b008068bd000440838208116bf00012c80321c2a280004241890004e0800dff2c2e9c80024ce6700022080169300359480920828b1700047880b2080075100a194800808003f536c89c803a0800107024f60801a08ff2c900001c80f06f1264005808016eb0835bc803c080183700b4e4803018b2bc001e07b7c80036,
  0x802a1d034c6080fa019e240306080033708004a900be21001208072d7011bec8008080044302236c8034082362d00009c807e08c68f5000018803c0821e7500015080d808000c50433e080320801697000e5480060ed170000c080e48f000c28800608025e10106cc80240804031023fec800a08004b1032c70806e08004eb0036648010080017b1d379c80120856047000030803808192e5000a6080780b8870004c0da59800020b4cc401ce087e32b0000e880f608001fd19e4ac801e08005cb00f05085f4080041b0075e880180803c11000e48802e08001df08001eb068095009608001bb0332d0800612c7bc0008081d4e90004f4800a080036d0a4340802a080004f20a8dc806802dca4007c0801e6d00105c80420d6b60001808061cd0010b0801a0802ce9000f348010bae2bc001e32da20002a0800b1b041ed4804e08002a1009e70802a080135d0101ac808c04eac40094024054015c04208400ce0800c31005278807c044310003e,
  0x808fb900056480360801bef000cc0810a080d67b00661c81f8080c3ef00014c802208034c90030d8800c0800095855a20802008058c10165208042081f0f100016c8004080070901c0a4802608155110005788054285b200004080491900a9688018081052f0001f880300d82e800120800191011ab480ae06850800480801db301bdf8802c080013d06b66080603933a0002208009d900327c804a0802239008a088048081bb6900008885bc31cb00006008000d308001d301a4c1002a080166f000f3c805a051888006e0800dab026f0c81420806c5501fcf880ba0808a0b00b82c805a0325b00002264544003a04d778003202ff3c00240d92a400240803e870007948028080026b03c3fc80bc0293fc002a0801b4f000d48803608006d91bf4848030080259f01dffc808a25fbe800642c538000300800eed05d8a080b608030df05a94c801c0800dfd003ce4801e0800fef29b14080380800503183610813009604470000308368,
  0x5548580048081171d001b9880240800119024280801603f264000806481c002208009714f8000802609482c00280804a8900d2b480ae082b2d90002b8803221422c007202a8c0002227f48c0026080027700a730802a080069d015ca4802801e93c005614e9a000c058606000580803d3f01dcd080ea9ca3bc03b608000ad170b90806a408b9400840800d0f01d1b48332080e72f001bb080100288f0000e0734bc00c0080c7f90047a4813e7dd8f80022023cac000831f1b4005a08000fb0dd7708004080295d0008588024100010d24a8608054045468001208020a100cd2c800202f950008a08005c90085e4801e08015372bb980806c08007270a46c8807008002230f78a8803cc0af50000619ee04047021a2c4014e9af2a8002c08005fb059630803c080024b0061188034080684500111080540800a990020288092082c4950001c4804c,
  0x84611700003c8084115aac00f2080730d007af080583aba80016a0800ac10315648198992494006437cfd40024080a7b100039c8302943358010e0803b9b0032d4808408035bf0152d480e80802e25016b6c801ec089e8000c08dbaf700006080560cde74003008005db54709c80160234d8003e08009ef019d9c803a08009a9001d88803647de640006080032b00528080367b758400120800db7014790804e081c1350001a480980800d850030f480640878b17000054806e919280007860eab00078080042505216084c6080341300386480780801f7500716480ba081d3c30002d0801808001fd014b8080740801f9715ebb880821245e4000c13b90c00260bf450001201a6a400280c270c003812d87c00420840e350002a8806608001cd02ba5480100803707008f1c80b4080010d23697c80420802a83037170818e03658400ca3864c000540800a570157688020,
  0x80156b0e1cfc80200805fbd01fba4817a019ed002c23bd45c005aabd63800180e0838004e0762b4001208005ad078e2880a48eb74000ca8de25c0150080015b0800761010915007244ad98009605fe2c000e08035330012a08018a3c85000460800b5d00647480c807a0a400ac080275301004480ba085ec25000078800c1a98500002215efc0096020600003645a594001608013f90511f8803229a20c0028080d03300783c801e10fba8015e064a8c0220727f8c01520822f910002d882440805e2700903080f8da28200058080003b08001df1aa21100142f9ff80052076494009e089f68009c080512300095080dc0806e890013c88086080842300205480040301a400320540400094475158002c2e06c0001e0801ca5001f1c806cc8b0940052080207d026358805028efc8000a52746c009c,
  0x809e470021b8801c08001df08007d300a38101a615b78c03060ddd980084529220000408011f5000eb88024524310000c12ea480012d258d400a20396900006080016f080022300fc0d00aa0808a350001d080f00802fdd04ba30800a08082b500887480188e23b40024080692900069c80060800e27083178803008620dd000048805a080098507c1c4808c080832d00031c81560800d2b0e78e080b20801fe1142d7c800c080480b0013148056081cd110000c8805805a9480086080bf5f003364844805723400480d43dc0072080016711c3b880380808f23011af880406163380056081cd410003d480460801f99003b1080e6080056519904c816801ed8400160800607009828803c08004a904a6708020024830003605b6f4009a080510b001fb080120800971497154804e0800be9054690800c08000bf080013338920900480e60e80038080a5cb000268802e0e0424001e08000953f87008012080016f01c4ac803c,
  0x827b33000084803608018a70698408104998a5800520826333000294803c080009d033cfc802a08abb80060054a080018080120d003528806004a148000608023b10019a480ce083268d000230805e6343bc004e0827575000198804e5634fc0020069f04010618de30049a07b424018608214550000d0803c0818ba70019488046995c3400320800c6d008de8803408328e1000060806e2b4e84006a081258d0000f080d408001f70232d8800c14dc7000240327f8000a0802fdb00198c80204ceb6c00a60800c61007de8801a2d4dec001c0801f49014cc48044080e3750024a4805208024d9002310801a0b8ffc001071d11400082911f4002a02adb80028cf44e80042666e1c0012db4800000c88f6f800269e006c0132080147504e39881f20805f110002d4805208179290005d0802408cd4800f0080011b080017503a4590068,
  0x8e8f6c00e609eae6d000010801c080017f1464a88006081c50b00183c8068080857b006ac4828808004a9008084807c177bc401040800dcd2a1504806028e25400c008000fb08005570195050198350804001608040eb05b9b0804e0802681000654803643f8a80072047c9400145705540024aadb44004c080005308001b13269650030080098917a51c800c075d1400720800b8d0ab8a080c6811c74011602433800466f578400440946fc900001c807c45f2ac002a78f9a8006e08033fd008fbc80d29336c8007808000290cbc48821c022ca00022080011502a294806e081745f00260082040803cf10006c881da080b1e50039ac801076017c007e05a708005a046b540012080045554e1f0800201a57c010208196750012c880d80d87d8005413f450003408000df0b3e98800c086b069000030801e0595d4002a029ca0004408062a5000aa88016,
  0x8003cb0070c8806c02f37000800800c078a3d1080160880f5900008480600fbed40002080013d080033500d0c100280810c8d0002d080a21827b400022f6618005808052ab000a68806c08002650800281019aa100127be7cc002a08000c108000c70a2469000245afb4006aa4f73000c00803bb7005cd081384dade000b05d3380004208143470014248012080021d1e71d8803a08170e700102c801203fb4004ca345d1c018433897c001209a380004a11a614006c08008f500a9dc8030b982dc001808184fd001e34806c08039bb000b74801e090590005202c01c009e4e1af000160800bcf0022bc80080c4a6c00300514dc00c61f9858000c911ef000045db928002608011a5004cc4803a0806c050038b880680f15e8001c081b5e1001080800609f95400540800199021e7c801224aba800b61b725c004632dab002fa,
  0x8004090186f0803613a64c006208086d70022a080641804f8003001c9f800183051a80038042ec8006c080120d1dec4080820808be100044480560c59b00366b0addc00420801aff1a02c0801e081761d002134815c9a083400ac0806cfd0047f4801e2b3d8800cc0278a0005a08001cd08001eb00d1dd001a07014800728a0614000a08013270e6c4080080801c2b000a90804e08005d100e68c807c822c6c001208deb80042088b0c00b4081034f00078c80480817d0d000c6c808a080004f09190883560708a4002a080a021000428807608002b308004bd005725000608146cf0017d0800c0807489000ac8805a235a6401d001a1d4028ead4818001e0800833015cdc8004080009d04d49c803839cee4002a330fe0009a0cdf740038099f5c00343456b4000c080095500d59c80060806c7d000c3080360692c4001a086e2150000508004,
  0x807f6300024c8108084a33b00006c826a8791c8002c08011150206f080100821631000a50802c3287a80018263bb80046080901700036c800e08001d3011ec0804202854c003c080927d007f8482160c69980102a6e94c01ce082bd470000e8801c080052708e4408014054cb800360806f53002a8c80280a4f39100000c80548ff2d4001e857b980092b50bdc0196642918000c7ec5d0005a0820533000084805a060948006c080042d7e351080a8080045d02e380800e080023908e87c802401c244000602c7b0003608068450018f4801e08000470b8198802e6c12fc008c8771a40118098404500000c81227ac78000901a6720025c080019908001a50097090084081e2290008a080504800002a1520ac1200763c0028608011c5000cfc802008014cb00e07480160800989010488801a2c2154002a08050450044c080940fe1a8000c0803c110007808078,
  0x38ba4003019c92c0032182f68002a082bda70002a480f008498f7000074803008045550046dc8012080028d0f6820800a08002b3137a6c803801e7cc008a3fafb8003a080177b0e829c80020207500064991ff800ec08003b343a83081380800641051e00812c080025921d38880ea01fccc006a95b500000c3068e8000c0800059082d10803c0800d01001ae880380866103000118811808000a7cc3828802c061420003606ebfc000a080005308000fb090c61005c1a880802b008020ab14527881b20aa83c004ebdba28003099566800280bb1b8006e08000ad08000f101ac25001e080017b012100807c0838c8011a0703a4002408089d10023dc81b60217e0002408001d30bcc88800e0803c6b00592c805a080d973000a188004080394d024f00806e03c7840010080074f004bfc808601efe80006080348b0039ec806a080298f0060788080080631700077880a6,
  0x2884f000660805cdd01661c800a745d70003608005db00381c80ae0802e070020b8807ea97d5400500803145006a9480780886dc015a08001b724bf8880961b3c84001a08030290288988058be3788002a082f95f0000b484820801079004a80801008007c9203be0802a01adb40006d6410000140822dc50003c8809c0800a2110fca0802208057d102091c805008008ad0258948054515a34001c0810da70004ec81403146240346045bd0001e62b47c006e0800aa90bdb18801803417800600234b80072080003d18845c803c08013bb00eef48010080090500fb648006080026b01cec08018080051700d0b080667e075c00800805ae5003dac804208001610568c0804232e36c00be072240001808358e1000630830008004eb0418b0800680295c001808001a5080020901182d0002080263f01e6b08054080c91f00015880965151ac009a08070ff0015a881225b6bc40334,
  0x804291004e90806617477400084ff39c004602eed801380800fa3003138803008080770019f8802474a7500042024d74003e1d16d000dc080038b00ebf883320818fdf000b5480288d69540050097917d00001480161db90800e4080025708002e7012cf1008c09e318004e12362c001e080124700d940803673acfc0030080266f009e5c8022081e04d000570809c08002ab3a7f2881080802cb3000e28816802f1a8001a04adbc0030080010701ffac800a039c90000e08002510800359013c3d00240809fe50001948016758fa00014b0bb98000a08002dd015edc8198080015b01e33c8038033e2402520808041004c60803c08002a1019328800a08022630839c4800e01ea880058080019900b47880480803bf5036f48802a03d47c009e030ad8004e2ed63c01fe8e70b0001215aab400340815a910000b4800c08024cd000714806c080002f0f69b48002,
  0xa3d70c00540800aed0105fc80360c3c00000e68a8b4000a2d5670001a13381c001608011690d0a7080320805147006cd4803607f660004c0800337022b78805a080755f001e3c801e080b4bf000618801e2023bc008430e6c4002a2f2980003c08006df026238809640ba5c00323a9708010e70c034018003020c00100807b3b00a64480060804c4b00087080300818a75002190809c080368b007608801232ca840042080009d2116b0801a083fbb300034c80120510f800340802b31001890803c08000ad0f883881d0db20a803c01b3628000a0803fad00fe94801a9b647000101be6d00078080016761ecc080a80805b250124b080aa04336c00c0c648dc00a2290648001c08000e3080010f05cee1001252a6f4003802b03c01d4080010f080068300d655007e10cec8005e08012971ce8c480120800ae702bcc88066098a76b00000c8006,
  0x8b915f00003c800e08229630001a0802208009a301ee1c808c081039f00079c801e1bf8a8004208015d700367c8036080008b484bc8805e08000c5080014b02382d02f608005b3a0a5f082345af2c80004080038b08003a101188100ce0801c19006f1c801e080f653000128804c08000e91dcc70803c15cd6800620801c8b01a764801008033f104bcfc801ed91f28002c2d8fe0007c0801bef00c168802413a9a0002c080b015000188800a66ac8c0030081857b000d5c8018080c0d70004bc8182081a7010006e0807c1822080042168a14003c080263b0310748018088c440036080c29f0001b080360862140008090d5eb000014808a08d740000409c64f3000018801a080136d2e987480340800071091b54800e08000b5080020902c3010018098125f000010806a0224c4006c937a64002a080018d156cf0805019bc10039c36a5580564076b70000a080029501ed2c801a089bf770000888060157688000a,
  0x242ae800de0e0c8c001209ef9801240809311000db0801408011470722088466080015d08001b707d0ad002c02a35c015c23bd9c00040801c990054cc801808003730103d4803608554e30000a8801ebc3d84002408005811a45ac801808004cd00507c8026081e81700075880340800d2d03bd008164b344b8028008162230000a8801e29d33c001a274c18000408000e9ccdd40806e0e9704000a08173210009f0803e05ee5c00220818eb70021308050080aea70001f0803c0808609000248803c0800da30ec08080a6080250700614481860dac2802be080e171003b34808c1ad92c001208001a300f5508040168810004e080457d00086480380819a470000f4811805f4b400420800ed1131e50804a080715900340c800c0800509336c4c8070080005308001d31042a5009c0810675000a5c809c0802a010007ec80ae15c858000ca69140004a478b2c003c0803dc103c614804e0800d4f004f4880ee,
  0x8001a504f02c800e08007c90d7a80806c084328001608011450c75e4800c43832400260801cf3052b38806608013370023e481e40801faf0337a48146111de80004c43d10001808acc310000c08042092ea4000c0800265be68248014080ae2b00193c80541704a400180810e49000124803608011f503c62880100808f9f007158811008079570007588028124e180044089b09f0000e08010080017f0ec8808054080575f00064884d0081e3ef0011a88036080207d021844800a080046908a858804e08b4e89000024802a084ec0b00019880080823a830000e8802870a208007e03135c00500a1e6c00520f27d8001805d108003604b5c4003808042dd00a4bc803008683c001e080006d054e8080245c27f8005a01c414008408001cd008c3c822003683400800800833006614802a0800ac1c32e88802808002594fe4c88014088d50003601a4c4004208004552c42808024,
  0x80163900198c800e0b313800180c6a28002e031a1c00120a43b800303e91a8001808002f900ffa8801e11b65c00ce058fc00048139990001e03c8bc012c15ea340120197bac001e2d8020006c083a2e900012881fe11a8ec0214080098f006b948140080553d0047cc8234a2c91c00281f0d04000608263e10001e08014655388003c08061390157c0800a04c7340032338d080022080058f034ca4803608029a10026b8802a080068301ea8c806208036cd025a00800411ba58004230684c007e080017b0800269029f59001e7b5e740024d06a4c00309714b40002080078b02adf080400800425390690817c08005170077a8815c1597a000c40aa838001a15439c006c01d3b400588721fc0072085b43f0000488572080087143b5bc80040c7944001208003292f9748801804522800ae,
  0x8005b3002744809a0821bff000498803c2d2bb0002a0800d2d46f9bc80560800761004f1080280800133080018d0bc16100443681f800183ab1a8055009499802b808ee9270000188014144f70000a08002ab039114805c343e74002808922b700003c800c08069d30067ec8012039eb800260800eb1027ae4800a08029ed09b0b8800e05500c00120816987000848801c2e2900002a08001671e57e480020800cb905a278805270d70c00560b99d800360f9554009608000670454408054021de8002a097008d000014813608002a110993884fe08011690c804c8386080f74f00073080121afd1c001e2661b0000408007f70382f8804e08e38c006e29d650004e0ee6b4005216cdd0000c0bb3f8000808002c5081718800426e2000006,
]

theorem S0 : RSFrame.seg 52065099000000 52065099997586 0x410400000110500114000114100000414410015451104104441401551004450445545451555455451415551450451445455555555555555450450551515555455555555555454515511455555555554515515555555514551555551555555555554555451515555155455555555550554515455555554455555515515554555550555555451554555555514555551555555545551544555455155554515555555555551555515455555555515555555514551555555555454551555551515550551554555515555511550555514555511551555555551551154415555555554551554555515551151555455515555515555454555455555555555555555554555555415551555555555555555555555455555551555550555515555555555555455555551555555554554454551455515555550551455555555555555455515555555515555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065098991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52065099000000 52065100000000 52065099997586 0x410400000110500114000114100000414410015451104104441401551004450445545451555455451415551450451445455555555555555450450551515555455555555555454515511455555555554515515555555514551555551555555555554555451515555155455555555550554515455555554455555515515554555550555555451554555555514555551555555545551544555455155554515555555555551555515455555555515555555514551555555555454551555551515550551554555515555511550555514555511551555555551551154415555555554551554555515551151555455515555515555454555455555555555555555554555555415551555555555555555555555455555551555550555515555555555555455555551555555554554454551455515555550551455555555555555455515555555515555555551555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065099 * 1000000 ≤ n → n < 52065100 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065099000000 52065098991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065099 <= b) (hhi : b < 52065100) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065099 52065100 RSData.cov b hb hlo hhi
