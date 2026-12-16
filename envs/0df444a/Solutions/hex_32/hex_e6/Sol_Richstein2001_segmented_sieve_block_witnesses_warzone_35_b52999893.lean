-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999893
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:46.23283+00:00
-- url     : https://prove2.me/submissions/51f8bf4c-9eb6-4ad4-bf7a-b5be396091b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999893. Every even n in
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
  0x6a76d80004080bd670062a08080080422300092080300c97c0000a080015b00f12c80680c960ff000004806c068dac000a01b93000060803d3f02adec80140801597001e44800408015c12253848012080042501b3f0805c08025b10070e8800c08008bd004f40807603d974001a08136f9001b20801036c48000120804bf700294c81aa081178b0007c882280802d43091488802c08001cd08005090170e10532081595b0001bc804a0803923000f0880180800977259588801273ecf4001608018c7057e8880b6080166f052b1480180aa77c001801e52c001002a53400b60802881021e3080a008121a5003750800298146400281d2d04001e0800fad0042c08020080021d124b808076084204001a08211090000e0800c088886d000028808a0c17bc005e0802d1d0662588038c8cb8800ac6fe730005008283b5000910805e46a8a400080805e8500fca4801e4fa7c8002e03f9fc161a,
  0x2a2a2800420bdfe8500000480220800c8908bad08002048764000a081c8c50001c880240388b000da080a4690013548174045cf400460f9678004408579ad0002c0806a08006fd00768c80f60801b3700a5008084080008b080015d04ad490078084f3270001c8800c0800d8537d730802c11d08800160832e030007bc806208115eb004f28802a08002950a1be4801c1c01ac0042056f58000808b376b000058804208a3e7d00002c806a080260b00f03080120882849000024808c08001a35028ac80a02d16d4002a2810a00018aa23b0003608023ad002d5481dc074a74001008039fb011a2480440805e2100416c80480c2fa910000048022080002f08000350646b10180760410000c080035f026388864408009e3002f508010080510b00e6d080cc08003e50800827003dc9003802568800420772cc000474c3c4003208a505900003880060851740066a00300000608016131dcfbc802e0801af3004a588038,
  0x80125308d2b0802425cb080042080b1dd003c44805ebabda80006080062f073164801e084a1e300006080380fe8d002a032bcd0001609e7e401405ef324024004702c021c080384102803c80340d854c000c023a9c00060800101080015b1fe00100900599a000782f3fd00014083fed7000068801008585130000788002081ad190004b480580800371080044900c7ed003630ea48001e0801b2500f7ec806c08127010000fc808a141ea0008a080018508002650369e500f20800c0719cf588012080158f00a844800a0832e6d000150801a080160910d66c804e085e20002e04cddc004a067d30001c080017f793038820c4e8ce001020801337002a4c801608013ff05d690806c082af5b0006788024a051b0003c081bf730000a8820a01c5fc005003a124001e6af388003408044ad001800803830fa9000400800185685e30802a081110b000e64801a080028108002c5005ca904f8,
  0x80259f03c57480a60f4cc8000c080060d03930080501e1720012a1cc8cc01880818be3000f1480ac0acbcc00aa0801db30051108016080263b02c79c8024080024b04d2ec80e01d90e4020ebe8c0003e0091f36500004080060a8e8400040810c81001f44804e0803ae10013b0802c0885a1d0000f8800408007450138908018100000d221100801a0802795089a7c80066d4440004209f84ff000014800ca6d9e4001e0220a800a802b1d8001c0801ec5019b6080d208007db0d2f5480c2080232f01320880820801e3d04029c81aa0801f0d01ce60803808001f781ed50807242383c0046081943b000300811a08018771b6f84808002acdc006a080003d080004709f4f901b22442ac02980816343000894816a08068450184f0801c080d531003fa880060806449003b34801853769c000c080ef630000fc808c0bdbec0006957d600018080660100ee90801886bd8000040226f80104,
  0x83600d000330803290cc140088103b9c008008001eb09f3c4800608ec31100001080661a0af402ec08006bb08007270025ed00b408038c506e55c823a080003d1e8a90801403a0b80022080009d05be6c8066042be8002608033410038e4806608000a304310080b4075358002808141410024d8801a080175d0020bc801e033e78007c813f60003209bf0c00101585ec004408061c7026b0480481761dc00306ef59400a6080321d01d6e880324fdd74004208006f7002990800c16c6b800600801fb501bcf880e808004d50043f8802c08006fd0133108088080f373001fe08072dacacc00a4080036d29e53480ea0f2a2002e208079ff0023b4819c08040b1059694804808001bb18a4dc8150080009d08007e10191f5002608361d500008880100800ac10638e8802c0eb9f0001024999000560801d4100c9f48070d634dc0002080068507f900800a06b7540018125634002c,
  0x8105430026fc812c146374010c080725500fa44807e193bf000ea37719c001aabb60800c47f4d6001b208011c5001864822e0801f9d00d060801c17a228004e3a29b40020b5e10400160803659000ae0803293ef84002a08033f10009c88010080833300106880440893c8b000040806408000291cd8c8800e5ca41c00880809b8d0011f4802005d23c047408d0b110000148076080187d00b17880900819cd300094880200e550800900808f23000cb8801007abc800b04f7f1800160801a030651fc801e09a5300038080136d0b9360806008003d70fd4208004080040f006a08800613835400bc0565b4002a0801069002540801c08002330295f88012045c540030080149f000c0c803c1ad1d400720800269551a78802a08000f10112d4824c19692c0006080021d030db0803c01dd18001a08004633446d480040800be9054d5c804a0804307001778804c,
  0x56c2000480eaa3000e4088670700002880303c57c800340816513001e00803e0809cbf00395c8082080001d08006fd0bb981000c083f8290000a88092080800300035c81620800427090c8080e20800617bda1dc804a08000d3080016104f20900a80625b8002808011a1001ed8806208003051e00dc802a080008308000e51d30f101781b6a8001ec080215b0065b882e80800a6f22a2f8806c19860000080cd870000c08016130bd028800c080296f004dc08054080024b02ec78800a080078b0063b480060800e270af3f88018080dfc3000f18803e64e2a400520829c470005b880960800061080009d227305004808016d3011de4803c093fa8100000c80ea0805b19001da08042098edd3000024801450bc240006d4cb78009408015c10572408014081494b001d78805a080023b0afa5480600804207008d34801e4a5018007201b004001e3b64e8002808a815d000048801e08038b7002c1c804abee1b8004c08bdccd000090804aba77740030,
  0x6bdc2c0052080ac1b0005b8801a1f7f84008e080489b0042d88024080134f02d4e08092354004014a14795804560800ae500154c804e1281a000a008008f9017fa0802408005cf0a31b8801e08653270000848072069738006c7a30a0003e05a16c001012d0bc004802169c0090080095f2a701480a4084e0c700025c80160811489000d208018080c3d1001290801e0800cb904cd94809c08027730232bc811aa1eb780026cf196c0004080033d01cca4805608007e101f928800c783b900024020c78001e0800883093c6480a20801a9304f2b881d408005ab13a180809a0800d811a06ac803c13148401b00807e29002ba480269ab878017204ab74017a0805a77006810801e08371f300012c8014029a7c0016080474b00144080500800191132be0804201d11c008408689401300811083001e24801e08000c7080010d1c7a49007e0fb52c005a084b1c30001688014,
  0xfbfdc0104081320500190480540b9f2c0208123b34005a0265b00006933da400f8275954002818a3d400120800283006720800e0800125028894800a0805d9501b15080320816d77000a04807618bee0006208003370fda0c81980800617003d9481861264a0034c130a28005c073b70001c0800dcd04e1f8800208657c008a080006d08001b1024381001008040a9003ba080744db0b800be080024b0b229c8012084a7010001f880b61d0fcc0042026a98001c038610002009989000960800e090c0b0c800a129f3000780747c0001e0800a49aef63c807a080139300c07080600afdb000220acc1400960826e3d000060817c04fd4803468f37fc00300ee824001e0b1b40000e320d1c002a0a04f000040802519000b88802c0b90300028107460001480b6b800ba08011630451948054,
  0x80024b062ce88002080959b0010cc806410000259c02ac800e08004d531d020813e08004cd1dd9ec80c408019b502d96c829008001330ca3c4819e142840019e08001eb2294ec8064080e6ad000414800c08000bf01baa4800608001b70160f8802a0a3803300000c803208121730025a08010032c4000200801cf9008200807c53ca48004208058ab002f9481f808084f70017f4802c063e3c00180800edb001c9c804885bff40004081b089001d7c8060144b4c0042101670002c08286d50006c8804c08007f77b00c08030080ca9f000ba080740801f3900c08880466e5d1c00f003cc9c0080084fa71000044804e023690003a08011ab1f7f94821808aab87000074804c100001f4aa90c8318024d1400b0080038bbc5e04800c09d772d000014801e080004f1cab10805e44e1040062097510004c08990f1000048802c01c2e0000a05906401700800329024c5c803a08003a903445880200809271001a18809a,
  0x3deb2c002a080141b00e5e8801cb65080002c342aa8005802503800060802ec30005c4806001a90400cc09660e700000c802c538ebc000608006a107cd90802e08004490b9cf480240800be100756c8048080003b0bf9c4806e4baf60000a02f40c004e0800d3d854670809008001e708003a90128710206301c24008a0bc39000160804de100032480a208001a50c0fc08006080cfb3001fa4806c52346400ce197fc000b48d33c801260804541008f9c804608006790b0880801e08511bb0000cc800e079c780010080cdc1000af8802cacc9900034080010f1138c8808a08008db052614802a080062f002ca080543e4cd8002008027b90d92888112b87de4028402104401a80806c55000684803c4515e4000608000c5036708802c088f9590000e0802e080010701d4b48042080001f30f3c08012080db670001148060094b7db00002481f4080298f04ec4c80cc34f5f4006a,
  0x353514001e08030d70409f88050080300102bb5880a802bdf800664aca4c002809a5d3500000c80420801b59092dd8809e080a289002f74808808ea04018008008e9012dd480361396e000de080011b061c2c802608656f500005880ba0cd69c005e080a57700076880e40706200066080024b05e6748576080c7d50026e880200803fcd007298800618eb7c001e03a7600006080329f0004ac8004084c31300006c800208018070020f8801e080015d01007c803428257c000608000c70336188056d939ac004e0800199024a30802807d34000a8097ef0000808016251a4da0800c0804aed000848801e482d94000c0802669103864802e02c208000e4858fc0016080b477000150808c0d1008005816846800620800b1b0072c4807c80dbdc0032252c58064e9a9dd401aa08017c9001be88012128df40066087ea2100018880640800107021e40801a,
  0x80027708002810333a1007e0951ac006a195f9000680800df300164080c00521c000be97997402d20801ad7013d60804808005ab67db7080063d7e1c003008028d90009348006b4bb18002e080efc30001a4808a082674f0001c880363e523c00d85e6f74001a085b98000a08009a30226bc8006080085f2d1158802c025ea0003a0803b1100d97480da0bb1980004281f7000540996c4f000018809608006d96feed480f00872640476080012502ae9082f828f6e0001808001b106fb1080067b906c003608005991bbbf8800e0802c0f003d2480ac0800191080040f01386d003e0800a3d3189e8801c8f3130001808079b7000ea080304638c00062a26e6c0012021a18001e08051f500518c804224de6800185f63780072080015d0ea19481565be1a80006359b0c002208002f5080032b0084d9001a0801cb50078dc802208007d347a1b0804208127790002948054,
  0x8bb39300001880560aa50c001e182320001830a31000b42440e8000a11e26c002408006a302c784801429a1cc005857cb94001a01b520002a04f4d40054080398b005d2c80302d916c006c080574700060481ec0816eaf00097c800a08009c70022808146058db406ee087659b000198801e1c94dc0080250ef4001232991800280801a2f0b086880184c8d98000c08003a10f28e08036031f440024080039702331c800e5d85300010080096b0027f0803207094c000608000f102a940805e40706400080fb99c004c081ba7f00014480507ce76c0024080188f0047bc802404973c00041e302400180800e753b98d48068087627100005c801639af980026080026508002a5039285003c43dd7400d85484d4006a08149590001508096032bbc03c00804fb7006c6c80bc0800cc71971f4806a08001b77f5df8802c,
  0x8024fb0aec54803602235000260805d4f029c6c80106fd2e4003c08078bf0050348036193ec0000206adfc00100800af10bc55c804e1f2780001e0800d130164ac8006081181f00064880088eea28003a0634d4008a01f020002c436ee8000c080de59004910815a080062f94b45c8230c5ffbc01c008003b900471c80a41dce7c015a080017f04fb6081c46815c8002a25fa5c00761e1428000e0801e2f0019c4802e0800049080004f47c8e10054082c66f0002e8806e080da290013cc80c40829cc30001a480b6a52d08008e14c78400120800641003708800808020a1003598800c0803991015080805203a014004a5b685800221cb23400b0076b140066080006d080010d03761900a208e5c2b0000448028080060d0712d48378080006d687c0c838408043a90196a4821c0800ed10763a4802a0800133019ec0803c0b8c380002114c7400040800eb1007734805a,
  0x157788001a08004559fcbbc8016081190b0002e8802a01b4440006080010d04a44880140800b990328c0801204264c000636bf90001e08004c707021480b803e0340056081b8830003c8805e10eb9400a4bfbf2402f808025070718d4835c0c1a3c004e76a570000a0574a4004a080021d26f0a88004042240002a165954009869c5d40052d3e4f8001401feb0001846084000160801b4100585c8012080cc1d000150800e0c535c00100804ce1007104803c0809bcb005e8c8042134bf80024080059f00c3f0803c08052c90116e8808c08043e1030f208022080999500267c8012081e0970003d880560810dcb004fe4810e7a5f70019208006cd00439486ea08006830022888016080013d061f8c8002080058f064cd88004080004f08000590b700100368a16a40032021970002a0846d7100005c80be1cf6e000b0080f70f001400806408001af3f1308801e,
  0xa8c84009c080dae90005dc81563e3b0803e6080ab0d001d748036429490003a080064d0625bc8008080876b0028dc800a080004f02ed88803c093300004a080733d01d7bc80d0086f940066134a00007810bcf0000e4ab66400100800301046c2c801e08000478a3318803016be880032db99c40042359770001e20435c004c1991340018b4c474009833b15c007001a934002a08017cb002688801204e95400565b52c8004c080049372078080a808044ab004cb080ce041684000610ee98003602fb3c00d20805aef00099880240805615000350804c0785280066080893900510c800608025e103aec080205e718000720fe0840082079ea802305f5478004602258400366c4d4002e408003f500e078823e019fec000202778800040406b000020812c1f0001048022,
  0x2e8334003005358400d6083e7730000a880127b665400385c0d1c003401bc9c00ae0804dfb00a2f0805408026810c2ec8806016e138001a0803b8102f3b48028080008b01dd6c80660815af10001c88002080213501f27c8028088659100006c801a080009d08000b5409b1100120823e81000094805a071c080024ce8d5000220800a85001f74800e23e2d0010208084910022c480280802b8d01d574802a080b1f100163880b601ab04001e1844c00864080172707a34880060800805038924800a080c937001c68800208138b3001784809608000bf48aa08804004678800080802ba90014d880521e413400120825bdf0003f0802a4975d40006080187d0690f08030080013d134550801a08018070028c480a80803f910076c4801215ec0800040800b7b0a9e6080140bd9f8000a0cfdec00ae0804fa9039168800c0800a1353a1b080324634e4000c9d76bc02e00e47ec0024,
  0x800a4901ccb8800c9dc54000e42df9e8022e7eb044018017e1b4000408002dd380d3c800c080119b0206ac800208d84800b40806b5f001b50801c7ed8a800aa0802c3500094c804620000072b897880180789a8002c08004272dd4f0807c0adfb80030080060d10b1988036260874001813067400020800e21234a88805841f92800c0997c08006208031b101733c849c810594009808bd94100008c80040820513001794806c556164000208032090009288046259f5c001e04d6d00056081856900053c805808007cf3bfe14804a080009d206380801008069b300036080d4080bc6f0049e8801e039364001288f3e8001608001c1080075700e13d002c01b0dc002e135ee8001207158c002c45055c006001c2f4005208001370b3628802a5c41a40794035704003408017090bb8cc803284c110003c08000b308002d70538590012,
  0x80015b040880800a03285c002a09c588003c03b8e000e6080051502901480300800fd10926bc800c0aed0400b203667800e608009eb0186648078279e6c01b6026e7001060800a614da2c48086338668002208001cfd7d024803c021fcc005008014b1000d9480700841d400663a9e3000320cbbf4000a080959f0076c8806e04dc540276024610011e01e0fc00967206a800360a4e8c020a080033501d0e8804e083f9dd0000cc804e151cb001b008004a302673080080af5a0000408520bb0000a8800e083b581000134802a080008b04b898801e080341b00079480780801c73070ea4801e08002d700be008048086cd4b00007080580ab540002a119dcc003e4fe970001e08524c900005c800408001eb04092c800c08061e101d04c805401b4bc00f8279ab40264086ea6b00004c81a20800029080040f130d1100421d92d4004a,
  0x68b044003ccf729c0008d50dac0028122afc0008080664100f2e4807008009230b4c0c80440cf1fc00403fc5ac001e0800bb700ef2880aa0802d89002f5c827c84218c0202d59c780024080028306c930803c08010bb003138800e02f6bc001c08321c500059480928d21800034081eabb000078800c0800aed095a0082c608219410013f481740af32400400ac82400b0027b6c009401de1400020800469006980800a083a58f0000e4807e0819939000a5080e614599c01de03a1b801f40800fbb09d400802e080004704b81c80320804b13006ac080120c02277000004801608002a108002c501023100240803edb007d288026036a6c005e72c2a0007402dc88005208361b50001a4805a08006fd33c2a0803032a9000132501ffc02ee080019101524080085558b00012039b5c0028082265b00120c80440f12ec001e06e6d800fc,
  0x6356a00036048b1c000e0805c0f000ad8802a080048b1c861c800a080958f004a1080660800641007bcc801e01d568002008967790000e88004af87e000600bfa6000ec0551680166080ebab000d2c800e0801bef1f35e0803463e2680012080201101083c812e9228280130081d3dd0000a8805a08009fd0cb784801a0826ab9000170805a080177b0ff10c8022080f7910008288002080020b08004a900f49d005489b61c00a608000250783c080123cb88c002003d4b40058080059902b35c801a08004d5053ba8808a0805705003e8482a40800095064c14813808af6cd00003c800252d368007e08015370580648024080753d00caac801004e264003c081620700254480180811f0b0001bc806007d67c020c0803e6500115c803c02309c01c83406fc0144a5a7740018081f44000c4bba2c00ca0800c6d2be9a8804208006bb011a0c803608000c10308588020477758000a,
  0x132c18001408019150016008006081fedf000dfc803a0806917000a808060080a673000240802408021e9001518802608188050013f4800a08000e30138d8803208001c1046acc804c0800b038a05c4808a68e8a8001208014b10e2824839c0800acf246084810854138c000208000b5080019107a919007203dbd4008a08004a95fa1a0800c8a16e8002408104ad000140804e0804cf100331480b4080cdf1000b3c805a01a21804600800ec30230e8802a08000b506c264801420e004000aa085e800b427beb0000c113ce800567218dc000c029c5c00041b8f4c008a0830e8006c080003d0800095b05e01002a080beb10002f4815202979800cc842ef000bac1663c0028080004308001cf0553d5003604be40006201a0b4008e0801079007f20800e080008b020cbc8052054f600020021320001c0f7878008c08010b1004c90805403dc1805f40836f350000808070,
  0x8004c105da34800a667fb0000c08005c908f4d880081a8d08001c080163d00cdb0805c034378003608054f7000b2480060800265023aa080280feb50000e2f08c400e2080004908000a703b01101e8080205f042e20808e0800e3b23dda485a0080015b0fb1e48014160d140034080062f0751bc80ec8daae4000c080503500dad480120f6020001008004a3966a80804e0f0d7400080800ec3002bac80a201ff70000c187538004e08030d1004b7c803c080010d080017501bca5002e0800223041bf8809c0800c0700b190802682d704008e0233b80014080045d0037c080040801fe700af98802408123fb0002708060b4465004860803923000cb4800601e468004408005cf9c4d90809654355c01d208032f904d4c08384cea34800140800167060dd0800c02ae180012d121a4003408007e10180248018080665b00104480b0080050b3483d48012080014b0800355043589007208e4ec0016,
  0x25eb2400ee080116901f9f88096436ecc00d8080202904bc24802c1ba9dc002408006fb0021f4801e020750005204428c00720c6e2800183bd07800ae081902500027c801a06a8b800520800f1700558c80c6034758004a08013f906a1b4802a0a9910005e08716990000fc80e6083816b0007d8843208018fd063a6480fc3bcf3c008ad3b77801f606b57400381f95dc00160800fa30060f08012080025f2112cc8174080b047000774805008012d10042d4800c080202d002e24802e080275300af50801e08168d900099c80140ead1c0040123ffc0038020f44001c08017a5019af4803e09513970000288046080445103d6448032085d57b00002885b6030aec0002080060729a868804608001371bcd2c80ba058bd80008080007f080016f02d0e9006635a37c0004096150100000c802c1848dc01540e4c540038192e9c007852fd5c0060,
  0x1bdf4006408b1ac002008305d1000464807c02b194000e234c08011810543800263550840084080206901b7b4800c01a3bc001e0f1ee0004e1ab52c029408054c0060080b46700061c806608014752e6c10804e9514dc00c4063a4400240800097120804811a0800301008eb080920803dc1002f8480243c509c01f803bb9400fc0e1b2c0040081e77f00063c80300801e9504130480843f57cc001a813800001208010030a0f048034080074b0033cc803c0800049080013d2de485001208002931efa6881140bceb00042080017f07236c80020800745002ae880c6080089b11ba8480c60802135002690800c080045d0700a8806607a2fc00100ae1d401146c83dc00a4080025971fddc80e81e218405721c049800300f1e38001c08002a108ead0801419caa8001e08015c1009664801c01c284000e08212f9000428802a,
  0x8004d5a1a4f4825e0237580082100001f1c931480960860989000078804e08006df002a54804a01a678001e025ab40006080cfb3001300801008002650571e0803608003f579563c802a796260005a080c76300111c800c85545c001e0801583020118800c0823d0d00030080a808030790727b0812851e1a0042a08000b508002330ae0fd004a09f45ab000008802e080009702fcdc8012d6a6580008029ab8008e08009a90fe5bc8002af7fc80040080096b12580880020800b6506c3a4803008115f900010c8036080d3eb004aa8803c080413300d30080b20300840152024f080016084e821000384802c08002cf3b6dbc80280201e40054045d7400720800a9f06e4a880f808001d305f708810c029b50002403bf280092023bf400540477a4007c059d9c00d82f56ec000e1324580232080032b040fec80ea03d080003c0800641080080f0038e900a80d41a80032,
  0x20c7e4005a081106b0002108044140fc800a2a695ec008e080dfa3001ea880e4d511400044025aa800c0080115f0073a88064080041901e03080c80808891000b2080ba080103d0022f4804c080327b028b24803208277670005308028046da000180800b7b08b5f0801e08ee9c001a02ed00001c057d0800fc10e210037809606001100f7fc001360bb17c00f0087437b0000cc801a08025cd006040800a086173b00003c80500800e27007f1c80284a7c0c008008082b500176c80600498440024080092f002ddc805a08027170d2c80802808006a101851080620e96cc005e05ddb0001208013df1fe1a480fc0801de10da6048002081ddd300017080424f301c00660803ebf006bc080a20800cf75246cc855e080136702e0c08028080003b05e3b0801e075b1c005408026dd003f54800c0801ec108b1c4800e0802f05029f08800c06ff400004da1bb800aa,
  0x80078da419908048089924700006080060803f370624e4800c08051790005ac807808002f90760ec83260833dc3000080832e080074f0032ac8146080636d000e68801e02922400229f60a8005c7ac720004605856c000e080032baa3608809a0811d1100090c801e02ee18002008005b300f238804c05d570003008c5c57000030805c2546080004091ef0003c0801b7f00b7d88006045f9c0002176ed8002a028afc016c99738c00320985b8003411be300266080083327bd1481689196fc03a2091e50001814b2400040080363b014c40800608077f900045c80d208023e3001230807208127bb0000fc804248d278006808035e7000d88802e3aee64003eb1c88000286117f0005a0810b9b0026348032088d16900002880c007c8e800b25d81e400f008002cf017ebc824e080438d00cb4880580216a8005cd007f00016,
  0x80279b003340800ab631cc003208043eb018da880120805bfd000f9481b408006cd00c0cc80560952900046971c4c01b24b6ca000d2a53c74024c0dea0402f84e7614000608004cd0037988006080007f220c5c80120806a7b014718803c08041f3000840805c5689b800540800ffb0780e0804608175330003cc80380804111000eb48036080258d000778802e0656dc00500809851000a34801003861c0008080146b2d4924801608010f1034da0812608abd0900002480600803ba5009a748026250c5801440edf4003c02ee5c0026408008830181e880060808a0b008d04804608004fd010860803e04c60400520804f7500c84080185b91d00014048cb8005209d74c004a0208d001144926b8003c06833000168956ec004408006f7066ae48022080007f036e288018080039701a358801e080d5650030b4814008002230123ec802e080071f2eb1b08030,
  0x1abcec00800806f850005cc808e0b1738042c080263b0097b0800e12ef8c013e081607f001478803408001cf019cb0801e0a989c0006080109d3cc7c88032080055708007d3003075006418558c0042039b280008c82348005a0b9396700000480480801093007fdc805e0856e0d000228803c081b45100015080200800c0704beb080300941101000010802e14f874001a080004f08001eb038a41007c080004708000e90dc3c9001408037d502c7a0804608001e77cfbfc804a04a68000060923e4003a08017b3001500807e100001708000952179a500d80807b7700048c82100270cc0344135a64006008010af017eac80420800833013ee880040535e00008080263500be30815608044a5003b6c820203efa00066080103d01683c802c0849cc7000034806006db8c005e080044f2e4700801228ebc400620881c7300002880220806403000d2c8018080002f0fdfec8054805be4000616e39000860aecac0012,
  0x805e390009b880120801b91004e6480240812ddf00027480462b4730000c6b36b80078080047f06b238801eca5fe400141634ec00220801c2700b820800e50bc94006a04c6b0000608001bb40e2dc8014d6d4f400127955f8007862ade8007c03bc70001a080e1290003448016080002f080040907daf10050080052f016d50801c08007cd050598807a08034d301507c80a8137dbc016e0358a8001c08012530765608030080155f015900800c0801b2309064881d6234b7402a402e14c01a402c85c02122370980060080325d001cb8801298543c0052080094f02a900804e08006fd02778c801408011ab00451c804c04305c00840ed3b4001408047dd002b8480040814e490002ac804208001a500a2a8803c03ca5000626329cc000608002ef004d6080a0080b827008fa0800e080274d001aec80ca08164e90000f081260800b99001bb481a00f687400a0,
  0x3036c006c081abff000e948020080a37b000d048018388f04004c0804eb50004148024080049d07fbfc81260d806000bc38a878002a080fc4300106c802e093828002624e644007e0803a7900419080a6189714006204582004446e7b4800340e4e700030c9dbf00032123284000a0414d8004e080669b00b8bc809276d4b8015c0800125020020810208094e100274c80e4038b0c0022a84e30000c054d3800061b966c003c01d394007a0608c0003a25b0fc000e080bf39002410813608000ad160194805408415510000548036147bd00008080015b0161208046080019905562c805c0801163015524802e080003b0e2c8080fc584148006c3d263005c008141b9002e90807c04006800a421e3b000420c0c5c0022080652f00055880480804c010031388014848b90002808004cd20bf20802c,
  0x26b98005a08010c1027bc480620825b9b0000a080040ebff8000608029c3005eec802008055b100290c805201d7d8007239a58403ec0801159000f4480822883d8003218f2e40024063184001e080096b004900802208004e11eab8480065bcfb0007e080058100dd1c808a161be0013808000a36bf6d0800808001bb08001cf009ca1004625ceb4008013cd24004e330418001608008691fac3480082c14f400220352f800ec0804a8f027aa08034080024b016e18804a080296500a0cc8042136fa000360803db500077c81f80819f405b00871fe10000e48038083b3ab00067c800a71eda0008690bca40010080020900f03c800e085cfc3000178801008002774ff998805408000bf01a5b080140817497000278801c36fd5000bc01e208002801cea8000c08015970821108102082d34000c02e67400440801e250f6be4802a08e1fe50000388142,
  0x8041800ae02658c000c03872400140f901400c608c4200190432a8000b40820e2b000c188038084db6f000328804c0f37b00008080062b002e0080240821973000f9880820802cdb04f5fc804a08c08390000208052080427d0079d4800808016cf009bec800608030a90017e080aedd80f4009c82474400a608001bb00b880820c080ccd100234882a4080229100bb2080140644680030082255f000218800c08092ad000e80803a74f6f4000c40152c0036081456f0001f8802c08037f7002f5080a608003b301785c8006081cde70003a880300a0b4800d808172390005b8806e080d181007ebc8270080141b01270c802e080038f010fb0801e0800c890c546c802a080d5c1001c20800202f3d4001c26be0c006208010af147a60802a0bd04c01660800cf72712008068080083301dcb0819202053c02f408018c102478480180804bb50006d4800408002ab008acc8066080016108004a900ee210084,
  0x6d55800361844fc001e080021d01c7e0802e037e84009c08009891b21fc857e0ffaf0004608012d1007314801e2a4f6800360470dc001a0800611bfc458800408084830017a080300ee500000612c66c000e080156b008a68805a0801c2b0c6ecc800c0802e97012d4c80a8082fd7f000194804e9bd3e0001220027c002a083dc4b00011880840802a2f026920804e080033503bd94802208001b101a4c080a8094d49100003082b208000d382905c81c206d4b8030e08374930003f4813c080035f006d7480d208004190e03d0803e08005d105aa9c807004a6f400303d03d400200803173058a9c80120803ca7000830802a09c05c001208001370eef8880300a0168005a08003f500d73c806425650c00140805f7701228c805e080032900748880360806c7701134c802a081d857000348808c0800011080016f32d7a141f804b710026808000d305cb20803e0266a4008408013453372bc818a,
  0x800f310a9a10818664161c014a081085f00087081d0084ccdf0003b081185d52e000120800e210025a4802a0812017002358802608180af000254811473329400fc02dcbc0016080a2af00c270803808d5eab0000208046080686b000e94802c0b9a7c0066046db0005e144b7c01280a1efc0036489118000413a130000204d62400640256a400240b8e0c0048080234500114c812e82999002381f17c00056779be405220800b930114b08070080283d09093080241ebce800480404580038186a58002e23520c001462632c004e02ade8000c0813a41000170800499dae800060b001c005a06afc8003607089c001808a6465000024803008006cd28b75c803e081ff010009508030080394d02d550802808002a503b1008002088e5c00780b30b4002e08001f33521708084087b3290000788350,
  0x8002ef01b414803809641a100001c800613c648003c0b46b0009a08006850029dc821e081027d00140081ae080121d3f1c2c8012087969100018080ce080051b050054807cb7237c000c0cbd54002c080015dab7334808a08004b1037a4880820cc21c017c6e33ec0150080090500232481560802e33047860801e080013d080074f00c54500160845dd30002e8803c3cd140002008001eb00ee008004080006b287d1880360800139057da4801e080635f0012f0800649d7b40024080161b000d2c804208000b59c4848802602d87400c408086f500267c819a08002b304a4b0833c7db718025808099310008f880300802335002b48803408024af032e80813e1132bc00980e3aec006a324f0000ce08001c13f7f6c8004080096b01328480140b0b9c0088219a8c00300803853034764802a0801357011bb0801e0800a75984e1c801a048d000004080758b010578802608008a501b58c80c401c1f4002a,
  0x80017f01f7ac802a311538003e0842c5f00005c80540a9b94001605e218003c080156b006450801e08008f5437b14806c782f34000c080007f08001c928547500020da900008a083a04000c085ffb700019c8046025ea80014083b8390004a0803a03b84400f208000f10146488172080006d8ad7048048089292f000084808007690c00d034fecc01a60be1a802761352e4002e0800067080006b09ac21002402dc18003848a9b8002a08201e9000d24814803e6ac001206a7a00006356e2c0030080545300c00c8150080179b24a13480060803367024cd8801a05ec04006c03284c000c44c17c02a00800e950024d48016617e380050080348b03302880b23f105c0078080d427000d44800c35fcc400360800e1d259740803c08a94801880801279002be8802803f22801ac6421d0002208035dd00a2fc8056080a55b002560805e,
  0x4e9a001e614536c003c080122300493c85d60813297000e5080d297690c006a0801b37049f688006296004000e0af570005e08008ad0019bc80440801d1b00d0348034309d440060080089b00222c800e0800c7301b06880b205d00c002a0800a310b16f0805a02da440006080e78900033080060800cb500822c800608005ab0390a8801408003f507625080166b05a4001e7e98b800a287b7cc0024080041b00d3a480623be85800b408fcbb300001081f858a900002e0800925001bb4807a07eef00022081b473000084806e08003970110f0807c080c013002bf8800208a944005208013d5003db0808a133d6400080d4fec00220800841009198800c082367d000510803803610000b201e864003ede0ee00142160d34003004412402c602acb001fc64a1480098080050393ab98824c2e7230004005f1f00012,
  0x800f670049b080565a4db4014e081b7c70001988248080071f08ac6881000813f03000678812805a5080024080062f00a82081381204f0008e0811eff0048cc80f0419d8400240800151080015d02c9ad000c28b20400b6181e6800120800e35039d94800a0596d0001404d24800165a446400540800241bee99c809861171400820800e87084e408014080035b0be2f880220800095061e6c808c081d86f001984808a02acf801840d4b2004cec35ab4006e080ff8f000f28804863c9880042080432702c9e480ae080f0bf0039c8802ebb7a3c00c801def4002a0800257070dc880120820c1b0003f480a006fc240038080060d00433c8004080006508001cf24c1a500143201ac0018080509f0002ec8010080f01d00042c800c036b64000204bfe8014a0800e710082fc804c1051a400240801645127344803c0801f7500084c80420800a1322f5d8804e13686c000e,
  0x4e230002208633e3000024803c0214a400200279f4001e0205780028080061f00b5f8801e0435240032232c480046069f9c006e04cf60042a2d7cec0018082743d00018c802607db1000246e9b88001808072a30105588012a76804003c080001f08003050b320500123ed2480028080226706fa38802c01b4300330c9427000180801faf003560801c185da800f82aa1f8000a0801aa71182fc80200803eff004f9c80300801fb500ac84800c86635c0046080a4590027608030a25dc0003e08001fd6dd404823e080315d0081a880380800125012c28800c26d140002408a38ad0000588028080512500c7f880600aa808001a0a00815000014803a2129400060080043f02b80081080800e590145b080ae040b0c0012573ff000322508140066080100f0934c0802a57107c003025cf3c00f0b6129c002e,
  0x8053ab00258080020d7e84001e0800125080023b00d4c1007e05c18c00165d6d0800c80800649024b08808e081a0e70005f4823061927c00fa08026ad01afe8815c0479a000087779b0003c2de318002808011f501612880141dcaa000061353dc001808525d900007480061aaff8001e080010f0e318c803a20cce8006008007f700295880140809287003c80802e0876d150000e480560800b9910fe28808408e87000e20874c8300009c81e6089b23900006081a0023320038e08005935a9894802003def400160b37480012080043f019c748014080563f0075d4802a12c35800ba080079d1cf91c8018080467b01198c80280806bbf01506c8024080b7550005648008053c24000403549c0038080ac4f001a748016080051b00ee988002759b5c01ae7d4378001e1d391c0008100c0c00300c18ec03ac080021d00c9e48174080033d1cf9448026,
  0x29cdb8000c08000fb080017f013ae1401e0827e530000ec8024025124000a0806c5f002f2880a20800fd10051cc8062043900019c05fb6804bc4d65b00030080017b02c1f0806608000ef08001a505718d0044080064101cbc4800408004270094bc8036c3e748003e080017f030f5c8046080005307b660804a3ac3b4006c080046900c53c80ac0802f2700ba6c808608006fd275ad0800c2e3ad8000a08010fd3f5e44810e080b2f900061880261fdb9c007208056b101a048803c0816a5f00026080c40802f8102ce0880020806fcb00053c8022144cf000080f8080000c0806c770032388024349d600004080092f2709d8806e02ed8c008a080094d0299f881320800f07002c4480c00e48cc01f80809b35001fb4805acabda0013c0802359008fe880b45337c0002a080038f01781484980fad94000e08c5d0d000020802420c338004038836800240d8a50001e0800071080025117ec15002a,
  0x80092b0245e4801e04e96800846705a0004e05681c00c008050c90006ac806c80c18c0012686e8801ce44d0ec00820817e330004c8809203d06c0010066d2c00f60740b8002a0809bcf00180c80420807e43002fa080c808006ad0037d080e808002090083408314021ed80016080078d01278c81b008002950bb62c808404764c003202192000040800d8d010db880060802e0d028b6c804e080091d34743080bc08012b3004ee880de080232f00070480063b423000180801475133c00801257c7cc004822bd4c0016080006d02d8a0805418a818007e0804b2500eeec822e080044302532082e20835a730004ec8026081a62f0001108006749da4001e08000c70800355022409000608434f30001f4805808b644001e080033d00add0802c6ae0f8000c01d120003c035a58036a7536fc010a0805b870004008004082f425000318800e0b42a40012,
  0x803cf700a4648012080064161ca10800c08007cda396c8802a0800ddb00683480360809a750005e88284080015b10cb50800c08000e908006880040805beb006210804808006a3a145a0800e0b5e3401260db5f800520805abb00369c802c1556ec00b2299a48017a5020bc000e0ae7e80030080058f57d4f8803409558000e00e294001120b43b4013e0800bdd00d7a080b40697f8008c07c4200030080b041008440801e023bac004008019b50028a4808a080003b03d3b080de04857c0080aaf9ec00c6062eb8011202a1a4013e08010c137a118804a08003f108005ab0050d5006c654304004e0801c1300a28080d008003297a32e0819205bd4c000e08003e5080042700c4a1001c080134508e2a8806e0806023000404801208000b508001b102b8b900f4210d80025428afc8000c0800c5b121040801208008a507ca248052241de800420805f3b00042c804a080017501d260801e,
  0x1149d802de0807a050045f48034080031d08006850087850012080006b0394808048080836f0007b0807408002a105b568804e08097cd00641c806a08489a1000048807e080c89300038480b40800053982e0c81c208000e909cf9080681ef9e000641dbc6800240801b410096f080023f2a5c000c08000c706415c803a1a3f40004e08016970040ec80020800943043720802a0825519000acc804e0258d000460802a13000e948012142800002a216f540008087d5490000dc805e080137b00222081b235aa7c030603145000ca09eebe500000c819803c33c00da0808d5f0004888004080f22700021081460806c9b00071c810665557800205b7888004c1c5480004e1464cc00740ed41c002405a3d40012080215f000e9080520801fb50060cc802601a2a0017e0801ba71a348480aa2f7650001608002e308b76480428ba46002c6080556f00b09c81e66ccce8003a,
  0x80957500142c802a08001eb029ae080720be41e7000004801c465eac007e08009ef003828803e08128d7000b2c8130160c1401a4080078d0b7864805624290803a65b5264001208011c30071288074080179f0052a08024082e957000268801e080335f0025248018456efc000c1beedc006c45778c000a080283100505880de38dd44006c53de94007a08a46ab0000a0800a0b232c002a05206800aa377354019008000df017a6c8038081b2db000634820e4d0bf8008c08025d904df2080400800bcb04afa0803808062210003108010080052f26e530802008028030043108094080002507a058806608000a7080019101d09500b4ca5aa4034408002e704738480400987f2b00000c801408eecab00002c80767e5bf8002a0806fa3002004800c080028101c6a4801a0800043080018d056799001269d784004808cd1e300001480d608000ef0541688092080c8ef000e74809002698c017a184060004c,
  0xb213fc01a40e01ac000a1b00f000441f0be800820803a15001764806c059a24003630dd400078080c6cb0005708038054920005e5606c400060255a8008602e30c014e080017f01aaf08222080061f003bac801a08000fb07e6f8801e3f037c002a05d928003c81463000d008013d9002df0802c5f0d38011208005ab023cac8150080866300c93c81800807211002c1c80ba080026500f84080060804e3500adac8054080696501ad3c801405108c0060080298301886c803c1c9bac00460803401052260803e081a1d30003c48006172be800cc082e60f00008080780800097820930804e08007db003854803002ebdc003692715801061c592400ec04b5b40190081097500021c8044081386b00172c816008003371bbdcc81160807e4700ca1080460801525001cec802c0808d710001b4807641cb2000c208141ad0001ac800a580e78004a,
  0x245880005c082d6830006688028080006706ed48802093a1a8004c080005902ee6080c2078ae4015c0800bdd00134c8078bb7bb4005803041400064a8d58003008005ab013e7880d2022f5c005608032ed003ad8801e66109c005e080250100f6f080fc0874e5d0000d881200b9538038a080005908001eb02cb2d0036082098f000498804208020ed00398481040800a85017954804c080462500264c80186e5194003e0801e4904daf8803c0816f9f000410804e72a82c004808814400540816f51002a7480460411f0027e01faec00120807c67004f108030080119b00ca7080360800b9305af048096b656a800ee04932c005008000ad0782e48054174cbc0082d659f0000e080153d26bae4800a0800dfd0057c080cc080019900a608809e0803b2300bb6c812422508400f8080010d04252c80ca08387490000608062d45a44000a08018fd00a0c88098080fc650022e88156,
  0x2ca8c00d2080560f0004d0806008080770149b080280801df50549c0807808092c300249080a208000e91ae83c830208002b300635882461b0c0401f20800683007f18802e817ddc001a0800af1001988806c080908b005110803c0800dcd07efe880be08029f301778480321249d8001c08054130005a0800c0806e81014658800c044d30003c036348006008154090017e880180800abd030f7880720c2c34005a080e257002f108078080036d01458080360800dbd003cfc801a0c7ee0008e13e0fc002c09b77b900001c803c0800199021b8480b216fbf002d8080041b01856081d4264778016c4f21e0012e4573e400581d3c1c008a080017b7e7d4080120800d3d04d25c80060816d3f000f908006de0ef4002a0800407324f3080620a765c002a03c18800940836da50000f080680801655002ea0806a08006ad0947dc818e7e69500078080067901ce408072080335b000754802e,
  0x218e8002c16ded000a202b58c001008028c00a808001a302103c801e08058d5006de080360800bcf0d6c8c80260a23280016080043f02868c800c42bf64003208000a3017800804c08010af0fceb8802c0806c7d000dd0802203240c00240394140086c0c788001e08e866700003480d20da918002e0801bf70070a4804208268c9000e88804e080227307e804807e08004eb0233a0809c080092f0043f880a2080033b09815481e601c308030e47de8400040aa178300000c8026082492b000ce880ca0bc70c004a0800139080031d01d8c1002a08111170002e4805e0297f0015c0744d8000672ae24000e08011ab00623080160805c510039cc801e080017532c0b88024500820003e057efc00525eed80004408000e3080091d0124b90094023730006801e200005e88761c002c8bf17400668a3e200010080004f0ac8008008145090007e,
  0x811e3d002a6c801802b52400140800101080096b00fc75001c080a99300081c802001d1740018080a691001c0480160800067024bd08012080011b00ff848014080538f011f14809a08040430009f0804e08017c900605480180805171004eb48032d1dfa00010080015b38b080808a080009708000e957e67d0020addcd4001e08b5b00058084540002a08096a900272483d808000830a863c802c1458bc03881051ec000208010fd001990805a2baaa4001c0826ccb0003e4801a080065569439080545f495800100544f8005a0935c2900000c807223469000120800d5578fc6c809e08014e31b8450802e080ae590020c4812803e65c000c08001c101580c80160805e2100030081200800e170093c080060800713013c5c8002084d4d90000508028080006b060ae08050080025f0c4540802208001e70405e4801a0826a190005c88396451a7401320872e51000058803c0800b7b4456c0830c08d3be5000068800a01ae740036,
  0x803df300cccc802a08016d90967f880a20809e27003564804e0804b8500e2688002d7231c006a0800ffb0118b0802008005d5080a70801e1afb1c005208005f30cc81080500c4c10001e082262700029c802a0800fb3026900805a081e6b90001ac8042080008b2ce40880340803c1104b720805a06519c004e11ffd0004a8eedfc00d6080306703fd50861a3cc31400fcdc7a74008e0809f610001f8801e06eacc00240803c1700774c80660800cbb03b1a8801e023f04004208c8c800140800fa10017f08084080748d006ec8800401fd400026080013901e3dc800a080062b0039608024080e3770001f8800211263c005e045e28000e0800ce3001ccc80a6026af0000e0800af10015ec807e0373b800ea08039a1001724811208003a1016ce083800800029080006d1a6e61052201a18c004808001eb0f2a7c802eb8eb100008045fa0000673991c0018080214904d1dc8034,
  0x42dec001e01df100012526f44007808010bb0263dc80020803d3302a2d880520808f650002dc808c01e8e4002e080249b017c408020081180d000280800c824488006008040610004e88142080955700d8cc800202f0200034085a04d0000a8804a3346840024977aec0028046be400509716b400ba08001bb13fee880be08bde2100003c81f4080136d068024822e08326050000588250080048b06e7a880a4019f10003c0a719d5000008801e080844f00416c802881bd6c006c5cc70c002a080549100b6a0803c0803653009d3880380817b8000cd70720002e08013df1f317c800e07aa88001c080093511175080980800bfb009940806a08001d3228d74802c0806f8f00038c810c080096b001be480624e34a800100869bf50001088056080074f0037b480520800259007f6880ba09d307500000c80de617808069208040450031b480060807883000b48802a0800355021d54801c,
  0x813429000360805c0800829304aa880480800cb53e8cd8801c0800af3247b60808c08d428004608001d31040dc84102200c400666f0290001208a64c00185ca4dc003c10e4940006020fa8000a08043eb012ffc801e383bc80018080022d00cc1880304f54c800c021b3280086271bc4006409a257100000c802a157a70032407e07800260801091005aac801e01e560006008009efbf672081f6080028d0083f4810e080098931ae98805c483da00006084d915000074807008004ff2821d480020804969009250809608196610000c48030080c4bb00251c805802da5c005a08eb00010a08001a3147b448036040180007008000530800259248e21009e0800409004f9480060e2ad800720800e9b00187c804c0806b27009f0c801808000bf08003a902f25d000208012b5005f7881060802209005b4483549d020c033c199194006e04fb200034350e380006,
  0x800a39004e888004080305b033750807a0800a8b0090ec80300b99f11000004800c08006651e1edc80340800fb553fe5c8042021078000e080660702492c804c0800419416cdc80b64f2d88006c04fc000004119a4800326a5ecc00480519a4000408147a10033b48056080ae4f0006d0803a060a8c002455c5cc001a0800a670cbea0801252792c00245b9f34007808046a90005848024081714100046c80040800b6f00417c805c43600c006408039bb00846c800e42c3e8007c08041ef02f2e0805008000a331d680866002e7c0005e0803c3501074c801408034970290bc800a247a58007808040bd000be8803c0819085001e60802c230548000621e53c004208008232beaa8800a080069d6302f480080820a5b00025480ca0800da320ae408008019e70006a59affc00cc080903100176480361cd538000c05ea400056080383303e38c80300800f4f0225dc800a,
  0x4ac80073e0800dab00232480101108bc0030085bbd1000084800808002690f2a1c805801c404001ecdb1c8000c08032ed021ed0802a080a83b00117c80442e8434002a08004e100de40800c0b264800c401a5e00012b706fc0060080011900e2148014590734004008058150006e4800e0846fcf00003880102e60c8009c0801d95005760806e0d2164014e0800af1012948804a080fe27002014830408000c501905c808617cd8000ae023d44005808a35ef0000b481fe5f70a801040802fcf05bc70800408004a946aec88044270da0007008008f9051000803812d270003a3de624011a0802b310017e880080821c80090080152b08eb8880122697ec000c080162505ba74801e081624900184080100200a00050080086900f080802a50be8c000a080074f0036d880142ccb3000dc080006103dba882a0080028100a8a8842c0801475018f6080a4,
  0x89640d00003080d47b5ea800a208120170001248030095bd7f000014807208009f7530000807608ced40024080018575009c80ce08004a302bc90801e0818b29000a3480180409b4000457e634000c2f3694001208053f5022080807e080096b012384800e0810159003ff8803c080321d000f708012049ffc00361c99a000a00cd86000f61d86d4003201da100090d6efb0011e034044009e0852ce500033883ca08004a3323394807e082bd050008b880180800ce30014b88032080004f0800281051495002e08000c508002930ed9790152099d4c012c72358401380cffec00180809caf00e57c803c076ff4000421b9940042080010f020bf8801e080e23d0011c4807a08000bf05b88880187f0858001e178ab40058080660101adfc800cc535a4001408006f108044c80be08001eb0144308006100006504be4c802a080159b0642f080144eb968006a08007db008d3c801a,
  0x8003a91795d0829e081eb510013ec8140067bec01e408009e329d8dc81d60a892000b80816ff90027908006181c74008608004cf0158c88004080065b028fb08020083d8fd000310803610b794003ca17acc001608043b50016808014020698000408001df01a850800808015c10c6f40805808001e703b01080a208009050022d4812c080102101187480bc6c913400e40807a6500047c83e20800e3b2122b0818cb54628003e79093c000a06fa68000807c5f8005a08012bf00f2a481009fbc64004208000e908001f30a8c01004ab3b86400180800233a34264802a0435f80034350580000c08001915cb008806e08007db1c6e648108080894d00070c80be241e0001c857d4d00014081e93b000fe8803020e6d8006c08040b1002d508082080034701064480a4080bb69001c2482340800c83005ef480d608001c906dad080aa0800101037f7c8096080006106ad3080fa0800443007a348006,
  0x25f00001008074390019e0801e053b14003c395a84002c0c5bdcb000004800408001c9025aac80060802a650006c080c8611d1000341946280096080125302b854803606beb000ae08000f106cbac802408014592f9dcc800e08001e7080035502f3b100060f791c00d20800133080033b05ac41038808018d7010a1081440802bf30056588084080026b04c7a0802608495cd000284803008c605b000014800a0801723007da080320800fe913978c805808012af22b54c80c0080059f0100a481a65a2c8002262419bc003c08271090000848008065f54003608003df003a408058081ef2500081080080805afd0002808012058814005213bbb8002008000f126e478807808130cf0027e8801e15abf4013808114c10008bc807208003d702bc58819e7f7b4c00ac080017f07b12c80800873a2f00018481660e46d800302f36e8001e8b9b54000608305ef00039080360278dc00140771440066,
  0x800185080033700bd650022113058003e0201ac0040035cf4004a04b41800d2080085f1854f481e62631980120080474b001178803408003f106a7d0803c0800ddb005568803c065ca00012080019101d244807e03db000090080026500cae080ec0992d80004080682d001200801a049bdc007c02645400122472f0003e0cb25af00000480460801c4b007ba88014ac4480004c084a6cf000048807801d6b80032080c56b0083e481360801537242c58825e08003e557e55c80080804229006aac802808008ef0099b4804209c7a670000188024019ec00014098d58005e08003cb0536f480020e4bd80070080bf390018a8803e4b020c00780800773002bf481fe0a33100130020550032c080006d0d5688803604129c001c0850bcf0001ec8096080fa0d000498800c0809fb300ef708030cbbcb000b62ef6b400420839ce5000460801e0e1a6401f2,
  0x297d8001a173fa4001c08005db1af814805608012d1003e5080280800f4d1ddc0082a20bcc3bf000004806408323990002dc81fa0804831009200831601ac4c008c08042cb0245248022080fbe3000408801e6471b4003e08006c50260c08022ac4ba40018080033d080038f00453d002008018d7017b4c80b80801d630063e4804e08000df0800329042f01005a08058030002ac80269c9a0000360805eaf000b0c801c080187f0347048042195018002a08027af00549c800264fd8000100814b850002a080180802287038eb080120800025080008306221500144f1b7c00b408018d900466480ea08459d3000428815a080149f00c954806c1eb27401d608204e9000070805e17d24c000808121e100076c80640800c4101f20c830e080040f0037408156080106909a3f48030080251900dd9c809433cda400f20808c170002d8803004be38001608006d306b07c806001b084000c0b0c34000806e6e4001008007cd02193c808c,
  0x808341002078829a72c00401f6c724f8000c057db0004a0f7e64002a37e8a8000a26db1c00a80810e8900024c80d408000a705e9ac82e270f988001e060844000c25d8840012901ac0006008000fb080017505b701001c04c0080030080152b06fe288030161f5800485ae9e8001e08044ab0016bc8008b6f4ec002e08001af1e8d3080180806989000720802a0e63ac0002039f38011e081ba1900084c8048080139f00f294800e03c92000d61211f4007a080058f0044c0808204ca0400c009fc2c100000c83fe0800e7d03434081eac1f22400900e5f140002051bf80030061538000c4f48900016080732b001344807a5b909000366736fc001801a1ec001c081a33b0001a48096080189d038c7080624b866c00d6851dc00014080314300170881a20800ed500218480147c98040022,
  0x8d90db0000308026080108706e44c82620802ea300474082302dc3a002ec08202ff0001388006566f4c001e07aac00008082112d0000708012061b3400460800251053e80805008004bd2171e080183f15d0000a080044f00cce48008350b3c00060800f671109808006080625100dedc801e444118004c0800acf0b0d60801808017f500def08012080099b0339848014089a64012a208d70006e51f1940090081e5b700091c81080960e8f00002c80e20b8500002419ba6800360800e71016a4c804a18ec480036034ad4001608012b32cc5208006080022d3062f4800e0803e2f00a32880900445a8014208002f50272f4805c08059450002b482b8084d52d000034804608003e5c3ab60805a09804eb00000c800c080184d00102c8122080066531781080fa08018b301fdc4800e08002f500f98080420800977563bb48034515f4c003808020ab02cad480340801f850056048008530dbc0042,
  0x37d6000463fc48c00d408001fd0800265017ec50130080095904a73c81320800139080022d02c599000e051a84002209cf5d3000018812e2fc8ac028008005570077f480900824b1d000f9c804a080013d5c59d8800a080010f252fb4804801c4dc006208001af030310801208011d100125c803a9aa65800603fe4780012080527300ed9c800808029c306859c8030080010d08001f7020b05004608e90cb00001881383709380014080e93300398080360802a6d06efec80361751a800be0b927400e646d260022008041bf000420801459aaa80312080121f0331c48232080ba250069f080301831500002081c8a7000a64803c080022301a98c804823a59c000a209610002a08007b5b7af1480320875dcf000128801816f0b8002804129800600b095800d208014cb002ed480600803fdd048b34800c07c29c00321e71180094080160f0013b080b608a51a300001c80a61198980234,
  0x30bf0008408001e70232a8820a0800fbb0c6a1c84740801feb08192c801608000c10167a0809c3955f8000c324f90006608098fb0074c4819e427b1800e0081a53f000148805808118fd000168807808069b3001608802a08000c103c87c801e02ea580006081ab55001854801402c22400480803ec900f76c80120807faf0002f0807208012531536d4800a0802dc706d248802a080023b06f36c80961fd958005026223800600823e990002f8803008003710600e880540801f85001c1081aa16c964057c05705c000a0ad49000081cb920000408180af000738801808003d7003eb88018080013300cdf8803c063780003c0205c800300a8f480012080e25b0002dc803c2ae8a4001808024dd0015e48030036f9c005c66b81c00063b1448006005f2b8000a0800cb900384c804a080008b6f4450800a08028f701a4e4817c080116900bb84805a08002a5012cb08018,
  0x8003973c42548012080012515723080660f1644002a61f230001a23e8ac001008008710028748042080c55f00a0c8809008062e90106988446082f70500064c83a26e0858007e082f3b700011c804027b21400185f4ec4000c0805e270066b48006080033b00a398800e249844005a08001c11fd5e88010b0f838003c040fb0001e070c74005a81f060001208292030003e4809c0e3d6c008a080064d033b10802608002090116d4801c08008334b0264802a223968002c076e40002e08029e302493c801e02bcc8000808078fb0056d8804c080040f01638080420800049054e34805c08005295a2e8480120800cbb0038e0800423770800060a9f74003c08008bf06014480180800a815004b4809008023290574d4801a0cd7500028080eec9000840804208009f56ce544801808067ab00c18c801808018d100b6f48066080059f043cb080361dc8a4003608080650002b88014,
  0x1c7fec001008015bb08f1fc81d0112ff4010c080fc6d002bd4808a08001cd199c80803c059028000608001b100903c801a289ad8032e43916400f01cbb94015c0800ed10a052480ec160c1c007208017f502fb8880282a5bf8001e09ba6c0008797b4c0018157ba4000a08000a70a9f088038081ed730005c88030d24fe80034080107b05550080140b97f800528f34cc003801eddc006a0b7e7000081a81e000300a0280000c0457d800a82dd95800a0247818004a06ed4401660805c7d02b30882d86aeb18013828b8c8004cb35bc0002c0c8ee80010080055d01cd5880ea032a0c003208009f5001a3081b0065f300060c6d4f0001215b2f4001008053ff0017948054080040909b46c80200805d65009934805e0a06f8007818ce8800123114540030,
  0x22be4002601a10801480804d6b0256688110851128055c01ab20016e9259bc00360800fd1001c68800c08034bb01a640803608001cf0f74dc803e1a3e48000c083e40008427113800106a498800661d3034001a08000c5032a08805e117e4c003c41d4d4006208019a3004a608066081fddb0003748006080d6af0009e880186695f800300811645000a2880220800a936dc61480b0080033d1b5e7c80040808fb900423c801a080cb3b000118800c1898c0003c4f379800780e80e80010727218000cc919e00078080ea5f001590842802aca002d001e1c0001c147768007e080015b04e0e48014080d93900527c8070141c0c000801a26c002a0802f27003b60805aa8d16c00120530d80024080145920cc80800649d5f4000408030c701170c8030081fa2d0002dc80242147ac00180800d4f0011348014,
  0x8234b9000818801e64c72c00100814831001d6480242097240072080010f00d74080540800fef087798803008003fb10f6f8807a6d06cc000c720dfc0004080ea3500015c801a0806dcd0065308094080033b0059b88012023fdc00120802eb102718080321e64840108081f55f0013ac80700808e6300351c813e08015290012f080b0082e5002e614768403f233c8e0001e85a8cc00281f352400200808e1f008bb4800c0815ba10003a4801eaaf48000a82e5290002a0802da1069af48022080015d0164e880aa08071690025f48064b9dc5400203e137c00a2162868003a6ad574001e7c8288005009008800040800c910fed608050080013d054e00802202d1bc00060800b7b02e170800805dfe0000a026664003c0828a57000174805c080018d017044801c08121af0000fc80b408001dfdab5fc8078031df4000c0788940030,
  0x1f20800ba08b3a8b00001c800408000ef08001f30c7a0500601c0ca400200a6c0c00e43422fc036a080b5df000810805008004ff457cd0803a08300a10004ec807211ddc801d65c27bc028608092830030c080fc080421f004ae88048081598f0000a880120808c530001bc800821445400280800833002db480663463c8002008006d364358880a80768f80024080e663000dd0801e0bb3ac004608031ff000738803c08009ef43ba5080020801ead07015c803008006f1273b2c8060a454e40006221e60001e080067f003ebc8016dbca080044080434f0082f0803c0843645000118800a94f23c0014022aec02580800115080071301b4f50046080001d0f12c0804a339a7c0184964314001208025d900078080a80803143008790804208002830593ac80c20805b2b00173880a00800d69001218823008003f504740882ca5112f40016440dd8000e5457dc002208024050094388050,
  0x50680c0004c4e5f400140807163000874804801ca140078782cbc004ea425380010080022304423880aa20908401e4080149900392481aa289c08002c0800ac10084b0810601bd7400600800eb90025bc803c08013f300648c8026081dfa50001c08004080008b025068800603273c00aa0801c9900459880282f797800026e7e2c000c08065570006648024080587301481c8034080002b0800869055d35001408009852bf354802804824c009608c7a8022408026d5006f50801601e834005008006df4a13ac80220adc4000ec089b719000028804608006b9014c1c81a4080615500459c802c02005c0078080946d00637c80fa0446e80176080144d022fac812c255b540126080040f415b28804c0832cc900051080980893000016080a7e3008c4c80840800a630e799c8014080032b00b51c8004055344000c0b7d2c0014037384001608025930029708014,
  0x20ca0008608020c50015d4800640bf0800880802f4d00115881680804a1d009d08806e080021d080052f00dc65003608010210039e080100800067080006d024181002077d140001e1aed14013c5caf0c00680815e0b00011c81569f811001b408005f30037c8820a2d321c027e08003df0635d880842c25d0001e115204004ed900a80004d1c0100006080042504bce4803c0815df70001a4805a024c48001808285d30002e88096063f5401c80818e33000a14800e2626f0004208001bb28fa1480400802b3d004be4800e08199270000b08042080026b484264811e0800209103bf080b601fd3c000c086cd9d0000a480548f3f74002e08004fd00670880260859f890000bc804e080008b40f6a080760800443065cf480963ee1e8006e080108700e97480540801c4b0b275c84a203abc0000c5dc7f800300813409000d38806008001151f8bb880a444e840001008003df08004450118e1000e,
  0x833947000088805201f11c002a080019187fa20800c4545a800861fc8ac017e080136710cd40800e0808a41001514806c44caf400341b10a4004408085090061ac829e080015d054120810e54c6fc0354080047fc8d5948068080383500558480600808041003c048028080a80500219c80860801d8700143080be08006df14477480020802f450041f0801808009ef019f408054b49fe80028d72668000e080035503a904804604f3e0001e025dc4002a0800d550fb55080f008045af01adf080242e6e18003c6b1cf000204658b000fa082df0b00011481040804e79000f048010080560b00078c802007f8140078080110541cef480c6aa89e80018080017b00b8e8827c4bc0b004560d7504005e0800a7f00e3e8803c083f1a50000908030080031d068010802a0ba0e40002080017f5c7db88058080402b004968806c08000491eaf508002aa5034000a0e7d98000c,
  0x859a7300007c8042d5bd0800965b4e4c00480c878b90000048012107c78001204b13c00240935b4500001c80120804cf1004a7880160fb94c000808003d708007c90058c5004c081363f00248480021c8c70003c0800e6b02ae688136530124030c7ed95c00025479700010115bf00020081d5030016d08016812e2c001a0829a2b0000d0806612032c00d208017f303ef8080e8064a70021e79b50c002408107cb0009ec80945bef84017c045c640042080184301bb38804e1afadc003408007790261fc800686d5580054080025fa430708012080033703ab5480260809e3b000320800a2506d4002608018e501c900802e08022bd000a7480c608003ad02c328838c080003506a400815c0800aab00711881ec08003133ffd9080a2082ac9d00005c801604140000420802479000b7c806c050f7c00020804633004e2080400b77e000780800047449550802c,
  0x489ae400061abd6800400807cdb010788801e066c84001e08001a3338940801a080099b485a4c80400ef3c40066080bce1000b40806c0801aad1009f8801808017ff0034c8804244169c0128080030185a70481fc239214015c22d2ec02d808006110034dc80160800257355f98800e080013303f424806c02956c001232564000840801d75005b28800a15cd5c0098073cfc004c08003973cf5dc800e080d8f50004c0801e37ed54003075593c001c08036bb003f84805a0c39d8002a0985b49000024805c151afc010e2c5450006c01e4a800460800449008c34801e08006833db1b0801a0800dd510e11c805487af24002a084005d000040801801fcf000460427bc001402d3ec006a224cb801c80800ae736aa88822e01d0ac009c4cf1ac003055002c0552c6906000248e12c800080801f970007e88006,
  0x80629f020aa8806c0800829404a90800e20e79c00840807bc700225480780c5dec011801e5340060080011b46d214821e0801bbf02f390804610c4dc0156067b1800b40800de700747082d0081a7970000908026080358f003d6c804e0801b05012638803408000ad03252080d8080409100b0d0800e12305c006c0837ee500024480160808c1d000330805c08003f17a56a88006080ee4900062c80280800185959214800c082b17b000174801a085997d000070802808029210209a0801a084b269000034803a60b6b8006e023a34004c07d10c007408006ad6a10a4800601b850060c422398002438e5b0003c395a98001c4a19c0001407c0e8002e080004907794c8038706d0c00ae94379000de08b9ac000ccb335c0010080103f3757ec80060800fd100d95080060800c6100210c801e11050800a8cc103800480825ab300016880b60801df50058f4818c,
  0x1037d000208b9ff0000605d28c001e08451810001188058080043f01c5d8802a0e59d40044084287b0004cc81360811a230014d080b0081897d00053081c808000fb0800167163001005a0800d2d14d46c80a00800a995572ec80d2029dd800720806929002cdc8024080137b22967480623e3378006408001850108f080b608003fb05ab2c80c6047de803ee3f102c00320854d930003388004022350001802b4400038053650000408043af001ed880122c24dc0102386520005c312658021607b2ec00040840fc100006c800608bb48000e03b28400660ce540003c036cb8001c080016f0c231080b60804e17003aac801e0800b57006248802a0806dcf0003dc802e1f12f80024080048b009810805437c3f800020800cc7001f04802220b68001080adaf00024300168001e0809e230010ec80920807c690049e880182955980088,
  0x205c4004808002e7c7ea9480d00800e8f00150c80de0819dab0001508072080121f04dcac8056080e58b000d00809c08015c5003ae8800a0803d370157d4831e08041770005b880180818afd000138800c0802669005d90804a08152e1000524800c0907540084b1f1dc003008001510177dc801caaef2c00240806cb30002dc801409e57c003a08001e701e60080e60ece1c03a2080ad5d003230800a0800eb909e36480065d549000027782ec004622f740002a176544003e38b0f0000408082cf004ff8803e08a14c008ec349b000ec08559ff00008880520803aeb002904809e01b848012c27374000ba078a9400040646bc003201f7e0004c080032900907880c60b952c00fc0803d21006264833e08001df1c4de880d623855400de08038350045608032080c307000884808208000351ef52880200802501003b4880420817c5d000cdc80065d4838001c,
  0x801c3303a314802c08033ad030e3c8010ce8674004a0802da10056c8802a26c8ac04e008034d300a7b4822c0261e400b08f64ac004e080687100a300802814175000360acdc40002080007108001195509c1001e0800f470734cc804202cd80001c27f8e8000213accc000a0802c870b53b080120802cb3043af480361055a0007408008150086688016084b84500029481b0080fdeb00255c80b6080526d000ac0806a080019900d8cc813e777150001811e5c0002408123bf004278802c01fba006340326b800024d0e1c0064080080f00b934800808004c70050b480180ab5d40030098894009c3140a4002a08001150350c0801c159648000208049df001144803a23dd50000c081e05b00043880b4112650001e08001e7010a04804a0f50c000420805e2b00b0cc809a37d4d800726e84dc00680c2dec008e082e6a9000288809e,
  0x9d472c00540e129c03c005018c0028153f6c0002080016f046af080ac23fa48000608022670068dc8054083572b0001ec8038082b58300013c80720803bc301f750822e43a38c00660ea9f800300e35a8000408040a3000420800608016252204ac801e0ccee8010201ce9c00020806ebf000730803a6f0fb4001e0533a0000c0800175080026900fca900363d4784001e021f60003008011d700108081380801e0b00171080620b873c000a080202d000a68801201d22c00080802f05003a2480c43ced3c01a0080356f04bb54831008001a50d58c480060803607000a50805c087eccd000038803a045e34003604c938002c919b200088057e70001222c2cc003c0801609017e148008081debd001acc80180807621000fac80040b8a1c0036080d2b300774080242511a8006e0800a930024ec812c0800295080042701bc15008e080083300b74881da,
  0x1649500016151be400027f2be00028083fd0005a03a4ac0120080056500a9a4816a01f9b8016c08028bb019e90800608002cf0074ac806208083d70097a080a8080051700ac30805a1000017dddd6c8432082419300017880280df7880030080085f007638802408035c3003540801405d5080064080042d008130802a0804ac300fb7c803608043e7007bf08038026b600004080b5bb00199880380800d3d0c7448801208020a100103c800a56a15000500800dc907d650802223880c0146080afd5001d0081e408001a3050d7881c40801acf167e9080400659700024080cea70001388006097914003e8615e0000a0801d21000ccc800c035bbc006208182930002b0847208004cd018f24800c038a9c0030924ce4003e6b59780006cb600c0034083fed70001a48050180000db88ea4802a319e1000be08007c9001f74802608002e72d32c88076049be40038,
  0x3983c002a50c3e00082080354100045c8330080142f0913ec83f2080046303e428804808004078b1708801c051750000652aa9c004a08001c9017a1080dc0325f80024080075501a010809201acfc0094082dc400d808007b52a890480060804a41001f6880140800985010040807601af4c0024371fdc0014340dfc0012080e7670001c080ee08000950800161038b45001e21e5f80054080470f005700800857f6b00012080063d0ae13c820a08384a1000098815aac3dc40290083d1c30000d48012035e4001e6080ff8b0001ac808e429ca80018080326f00457881aa081196f000b04804e03226800320ef5ac006a08006a302748080140800ae7002528805a2e52b4004e22eff800100800b2d02e36880068b746c00440cbd9e5000004803408001eb3107348024080074f135c54804a0d43b0004c08037010053e8805c0819ee9000ac080fc273428009c,
  0x13b8800058566fd0003c0a0c0800800800b93030338805208003fb0039e480180800a490cc00c803c080017b692c648042080006b080006d32d13900303c2d18005408002cf05bc80801e0801039020cac8014b340f400600816e2b0027dc8010036c240008080029524a1ec80462f3d60002a0816d350002f4800608025010047408030080299b0b0fa0801e080220307e44480ea059910005c10995800063d4bf40040047ea400a88b7e7400c00e7ad40150031efc020c99911c000602f87800640809d3100069080e608005db00b5cc809a08d9b7300003081dc20460801d46888b000360819f97000484804208a77d70000208016080009d6faf2c803c080a5e900030c8014080003b08587c80222d5f70006c080044f0acc98802008005d560c0b880b264508400660800cb55da788801a0800509008c8c802808000e925c68c804a06bbf0000a08002a14b5c348074,
  0xd638800a22ec49c005802022c008a08000f1018060835616523c02f8080018dc4251c80080df40c000a08000952b33e080440806f9b0037788016b4273c006208005031b258880281ca3b8011a2d0e040080024acc00d008001eb03939c80660304f8000c3a60200014317a080060080b309004928807008000ef0800137036949000e0800dc9001a8c80360800a6f11e0d0806008092bf00731080a608006d9009984804816539c01460800a4900e63882e83bbfb803b40802d7106c070800408000a319d56880e4087eee3000060809c08002ef279b58802013ea4800460808da7001914802609d54dd0000108054081b3dd000c98801e02b634004608004c100a5608084043e48007e0800de5012e9480180238bc006070119c000c11253c001a2a556000a0040e600020080026b07e860827008612eb0001c0810e01ffe4030ca03f9c00c6,
  0xa2f340090091755300001c804209d76802e2080fccd000ecc802e186a68008402fb200054045be8000e080f341006574801e032f20005408018e5000f3881ce3fb4c400b8080036d0135e4803220a8680010051048002408038c90032a080d208047dd0229d4803c0b5cd400200859a7f0002fc8196285c780230080017b047728813c080010f135840801a08022ed0019dc800a029ec8009008df42d00004880d80800b23005b68810408001af0640a080400800b030019e080086ffe90000c3c35d8001e376f0c00d006e88c0030124b84002c0812d91000d7c825c12459c016403a844002e93b2c8002021a148004e263b6c00520800065694d888038721ee80060080078d0a6808805e080032b00552c802001b13400a008019990122dc81945f663c00420801525004150801c0d77d8003c08002330a9a40802c,
  0x3d3fdc02d408002b300ae0c800208003131867b8805a9be58c00060ed3280076095ae5300000c800c04635c002a08003f103c7e0805608002c5006e8480100801d230010ec80240803067000834800202eb88001c08539630002d0817a0810f7300138c81e00c555c0024050dcc00ea080219702acc0800626340c00082638e40012066d000036080062b006ed48022113a30000e42f844000c080118d0042c48024080074500242c808e0976603000018800808005270213b8800c08016af00c6108030081439f000190804e080701f005b4c84e4084284100003c80e608079b701220080e80800617c28a1080501e2330007e02dcd4010056a30c004a02140000221fb324008408646e100002480120812f4f001290804202a81c000208011f50170988066b2282400d21f9da800760800287bccc94808012b5f400160811baf004380800e08003590172c4803c,
  0x800d21017600813608008f52cae4c80d402d71c00900801e25027cc4800a080012501b88880060761c4002c1bb6d40060103f24007c08193f1000bdc8056080015b023ff0808a14d8d4005e1d3820001207d1cc00d23232c8008c080086947a2c0816234354c050e0807f4b000360813a2a8b0c00240805437002e9480421cce200028080985100fab0801219d70c000693d560004808001a50103b0801202becc0020025634000a0808a85000708809e0b932cf00000480540804bf100527c800c0800c0b01718c8028080386502604c803c1f72740036080080524895882a86a4d3800787427a8000420e3200014147ed80064080013d0b1150c06e08088eb001154800a0ceac00014080018508d598803401eed0005442cd38001ea8ea0c002a266538000c52596001284f1b1000b808b49f500006081be,
  0xf5b580048ae1d480058080483d005b98809c08000970b41b0809c08004a3007968808c03e120000c04100801661df0c400ae09eee00518080e1ef003a30800a0800445007434803c61908c003802179c0006098fa800540801b4f049900803077c1a0004c0801273034548801a08bd93b0000348082162cf0003033cf9000020d8a34005a09c598005e080094f00363c800208008f90638f880280800337006f1881ac0815bb900017080b808001cf220fe0805a03bb4400aa08d1d8007e1f83ec000a080006d137d1880500229d8007244a98c01380a6b4c01da50902000460800a9300f414800c0249b4005a08064f1014a788020080106900e3688166ba84fc01d451d7ac00742d9fd40004198e3400562e52c8004608013af15780c806c0809953001974808a0802a6d02df0080120efbbc006e,
  0x296100002080268300a7e4806c283f64004c08259cd0008f4800e0bed000016102da40054154764003208008710024e8804008006bb009408802a08001a301ae8c834a080e8e1003aa08060080072707e920824608020ed002cec80e803c7a4016a368ab0001e0f058400120800025080071f0bec91016e183bbc000408005fb0027e4800608027af0536a0800c08002ef0499f880b40800eb700726080680801a7b007e50804008afebb000030803608024cd000954805608003fb1fa2288052080037302c2a4803008035710406bc801a0800cf1001c00812c08018a70015f880360803d190690ec800c17c03c00340cf54c0024080172700149480b630eb480166400f5c02a0084a93f0001a4807a080189d005fa8803c131210000c0805213007fe8800649bde401fe081135100019080be2bf5fc0174045f0c0002ccf4b8000618365c004e08000bf080017b1b2621002e62619c000e,
  0x4f3680008084975d000448801c081bfb50012c0800cd543f8002a0800955015c3c800801a04400ac0801993074ea4803c6fd824006c0887e95000054809e1073e0039c28217801da68226400640800e7100168c800203ced80052083d241000084801e08004fd00f19880068970e4009c0800ce30082ec802602c1f80168222d48003408002411641008012081a3d100018c806226ecd800cc08005ab47ca8080e422f6180010068c580024080010f00ddd080e40816d800060831e4900009c80060800ae7021450804209c1bc003c21ecc4012208010c90019f08078080f21d0026c080a0086100003c08009a928b108808a08038330068ac811a08006f1003840822e0800cfb121b6c802008030d1089594800c443494004208256bd000248802e53fe2c001a08029470297e88004085f55d0000308038080130700190080dc9f1a28004808216050004688114,
  0x38b28402540c85ac0054080e915000914800a05d2b800ce01c1cc00060800b9b0092e0801614fa840012a71b100002555694001642ea6000240e6b68001e0810223000a14804e080016101df40803c0803f3b020b088036080dee300015c802a089b97d000018804a08044ad00129482a4080068519326c8270080f1d500695480ba05017800081ac8e800a825faa800160af41c003c052ac4007e0805fbd002928802a08009e3033a2c802608070a50047a8803628676c000c02beec001c081683b0002dc801a084effb00003880360804dcf00181c8046080002f080033d075c91005636c5fc02f4080e1fd0007c4800608043250034308040080b08d0018f0808a0e73b4001e08012b900ca20801a08010af04e40c816e080048b004670800608c62b1000014801608010c100217880f8080082100444881f8c43f58009021c068000a031f8c002a0817c650000f08054,
  0x816af90008e4801608005b300f9d880b40a25d0009e080006503b4648022080089b00603080120804643032d848048080156b00d16480200802eeb0014ec801e0800b15014560801e08010f100f41c800a22ae50001eb9dcfc006c080491900044480ce5b36600040080159101e8a0804e0805b8700387c804e08cda803f8a02d58009a06828c00367ec918001408f30b900001080ee14d08401520801fff004df0800a04a8d4004265a138000808031f7016868802a02300c0012070e100058080001d37d520802a08004d5a5de54801a8c4488009008009494beae88016080a6c9005f34804e0866bf5000030808a080074500c6fc806c93c324000c080142107946480aa080013901218880a20851bc300023c824c080095f00867482587b2104014a08034d303ea088058128ef800361ce2f4000c129ad400300584ac00307e444c003e08043e7002fd8802e,
  0x8041770548648074aaf17c00ae15a588005a34c9940024044e1c010ebe8a700004c92208005678ea4c000a0847c05000078808608006df036c14800a04f9680024261d80000e08000b308001af050c55004c3ca974000c0813a8100194483680802be700191c822008003d10b76b481b20c2e40001c083e02f000078803201d114001819cc7c0126194d3800462c5f44002408025310014ac80300800035a9b7d4803c0806d25009fe48002071c18006405e9500014036d1800240800043080028316ef410036088d4d900013c80240800fef054fc48004085c8150001d480720800db72b78e0802408006f700a5d88074080006d080055102959100ac0805f99007ea882cc08071cb000b8081ec082b6930000c882b6080b15b00057c803808001b708634480220800f0d00e928802c04ff90000c0800a8b0097b88040066ca800300803f41005aa88042080028d9fb01c800e080000d2376c880ba,
  0x63d80004a0800e2f01f89480240800de50f8b9c805a080074b002b70800a8fcb2c001226f0b800200812ac10006688012080118d25fa3c803438f52c022a109cd80060080bfcf0002a880900808bfd000248801c0801ad70469808060080022d00ef4080aa1a97c400880800eb101bffc80a43021bc007008304330003fc804a080017b0b93e080240804357000a28806c03998000160800755003ffc820c86a79400882e2e94002a08069df0003a8801e0800b1b013944805008084ef00055c804666c270010e080a65100222c8062081e701000eb080ae1172b40010080026b23c364841c022724003c080580d0093748028a7c304002026f6d400460800dfd087d6880a408011d1002500800c080089b010bf88012a3c0ac00720823d9b000d60802e038eec00060802f4b001a888042080021d10020c8030b8c3a4056408001670137ac80140800cb509a70c801809e3b40034,
  0x13a948004008006d9009ca8809208fe5a5000014803008011d70695ec805411345c000a08042890184f88008080314b0369e880ac2dc330002440a118000c08027550053708030080006708000fb175171000c080292101588880aa08033a108dff4801609a1e8002a080027708002f90259bd001edd23980024053ca00008080040f02a0708022080c9af000fe4801237af280066045aa4004830c1d400326b4d7800220eb1c4007208005b304d040802408013ed05d9d88014080ae6b00043080a627f60c01400dbafc00a80800301246ebc802e08018d1198b28801889ca18003ca0317000620800577249e248112080c911000a68815e088ce0900005c80060803419000c80801c0800833004a58805408002dd006f6082ee0801d710053dc80ec29099c001e080260b000650804608010c1028ddc802459c1cc004a08010930034e8813641b3140384080020b016194800e080024b012118801c,
  0x88164f0000588006080024104ee0c8090086fea1000034801608005090f4740803e08371c0006d28de800de08005570e9e9480ea180b180120020248025e02c2fc01fe08001851d89f08004dc0e780042089abc70000cc802c080021d08002d7007d0d004608004bd5610c080660808065003b1c804e08000c50800233151ab900309cc8b8000208324a700043c8028080013900ca2c801e055278001e1988ac0012aec10800481b40f800a2028f2c00120806d310009908080080254b08f11080460800f0b06d8e4801e1c225800b4080a83b001fe0803212c53c00281c9bfc00502937f4002827a3bc0086d89bf0002e08006c53d3ca4801e0800167650bf8803603f7bc001208003d16c5da8801a3bdcd4006a08000e301080080420800223080041902630500321c14e8011801b64800080807a27000ad8856408029030008b0836c08016eb0292d8805a080059f01510c8006,
  0x800265019b7c800a048030004e0802f81000984802a0803ba5004ec0804434e99801c24999b40316054e58002408e1400042082515900012c815e080008308001e7100401409406022800020801c33024e3c803021e5f400106565a400180800dfd04e75c8018081f69d000624804208004c11a0910801a0a2a2400460f38d00060027510009e08034bb0004cc816c03029401c83d7ff40006080dc490015c080560804d510007e4801e0800053034f588036080335b0071cc805432426c00c00585ac000409887ef00000c80240800d8d007314808601c47800ee0801d9f090d5c844002498c0004080591702436c800808029a10293a4801e059fa8002808000b30a4058808008013d501e0c8806608004c70087348076166a70003c0800d7908de28803c08005d103bc40802008006b9009e808010181fe0005a0802ea300762c80780801f670173dc81947c4a7c007e,
  0x81a9530002d48030080a3310006d4804e08518e10001408040d509c00038044e300028048a80000802a29000de080107936a4fc83640801b9d138dec80a2080045d070788803eb185f400066331a00004449538002008001f708007c300b909000a0584c40026086c780178080085102bc388420791868006c0800061080020b026971005c06674800183162b800be08001cf080050b008f6500028e703800040800c2f1b6900801401ef58003a04479c006e656098010c080009d1574d081ce080041900b18480020800751084070801008078950004b080500819bb9001c70800c034a380006080153d019864807202e9e8000a0a6b8400d4037b34001097b2c4009008059b30281c4807208193310000d8809808001cd080087100944900b808024290092e880da0800067076fdc81840e3454002c080066574b18c8018109174000c0801c0900d9e4804e089db00066,
  0x1c3e2c000c05641c00040802f7500a404803e8803d800820803509002634811c084396f00005c801c05fcc40092080269f0024708028080094f032e80811c56ccd800840800083050fc0800608044fb001054801c08d5ac00560800709072d10804c0800cf702d168800e07d87c004e46c400000c080567500a828804eab9dcc003408063f5000e3480c88f10a400a008004070059048030080b6b100051c814c0374bc01a208009d9049c0884340800aab00a3908004080033d005dd88048031548002c84bc8000460818c230004bc800eafcd1800341256d0006219c0cc001e1a18b0000c7e5ac8000408006d9bbf410808c0801ad70a3ad8806a080028100d554801a0800a49024ef0801c08009c7001e1881c80ea6d8000e080a8d7000c34805e080013d08001f70fc69100440a72d8004808000c5080038f023dc90066206bcc001e0804639001870802802b5600032,
  0x905b00004e080303b002ad4802a2778b0002a080062300e8fc803c118f3400640814b0f00183c8008083ce7700067c806608003550069e0804c0800a9300907880980800067080010103851900a2080130d08acbc81de586d580176a92cdc00e2192738008a3c072c0474083856f00057c807a055528007c5046c00008029530001cd5f228000208033790623b4800c080c895000ddc805a08001c900d9488040084a72500004880361817f4002a060f78000804a7c800840de0500036af5f7c004c124d1c00260803b39008780802e10f26c005c0800fa10a335480de57c17000a808038e302d460810c2e9b48011008730f10000288022080b66f006a448032080025900aa80801c4172e8007ab307ec009c0295f4004803b8f400dc094b4ef00000c80660800f29016908803608223cd00104485840820c450006f4800a080f2ed000780803e,
  0x1b9e5400660c5bd800b8c7741800180804c01004cf880b40288600030080003b0800043073501001863cf30008c0800ceb48f758808206021c047a08003b300a8c0800c3b19a8000c0844455000150802c080de1900012880427f90940006080be07000398802202ed34000e080045d0609f8800401b3c000383747d000340836c050002588008082b8800066042dc001208002a5011f38800605848c00280801a03000c3c805008007bb002974800a0ad1780054080116f03765080c6080134f2a914482a6185e0800920b99cc000408007130029ac80b4080010d038d0c81d0080546d0165c482aa900270004e080283d00d26c80aa0800fe903fbe0800c2404e8004003ea4800060800f170097d48006080151133a59080860803a51003e5c8006085bbeb000028801608005bf09c6fc804408006531187bc8004080c18b00018c80260800191038170801e94e5b4008a,
  0x800e5900d9108288080062b1c55c0803610114c00240240a4001c1591bc001840b204004e08003df0190c880124e5a9c00843c911400320800d8d05dfe884cc08080f50076e0801e56cae4001a43d9f000103e6250005ab86bcc004408522130000a4801608567fd0000788012080024b03d0d4804a09dbb85000010801008005fb003270800c080032b00a1b8800c0819309000660806024b2e0003808423b9000070801808006a100c88080ac1da588002a0801dd717f45480b409a302700000c80ec08002f901001c805e8a6d98012008000ef048cd8813408001390506b080180801327003500829405d03800162114040060080063d00650480444538bc01060803f3d0270d8800e080614b015304803c090565900005c801e0a01379000008805e9635f4017609bb2b7000020802a44d59c00100f614400120800b93003a08803208001f708003fd019355004212b8a00396,
  0xa4970000e3e9804004e1806f800700800e9b001788803c08000b508001d30c4621002608a464500004c80301c906c0054080075700b7f4802e08001617cf29080320226b4006c31f9f4002a593da000300800407005180802405006800040800053080006d03e431001e0800f290bcd6c8096080063d046788806e215314005e08003a10dbe1080960802635000b4c803c8978f400080b44c4002208003a90624d88018080035b0310c881580807cf7007ef880dc0800191057f60805c08018d1014ee88028080c5ef0011e8812806218801fc0816d1700099080d8080007f38e560802c0801bc5009e78807e082ad8500011c8120cb402c01905af414003c082b0e10001d480260800f25082c588096060be4000a0800a61039be880440e116000cc5981180100090770d000018802006a978001608077f30004448030034c7400180abd65900000c8024350c64005c193a3c01fe,
  0x8002d70a83d8801a080020908002e7049625000a08008ef0cdd708008080025f0dcac08130080060d5017e0801a080011508001370c436d005425957400be083371f000048813401efa00004081ba51001a8880060800d690085d480200801273061ab4803408030790970bc801e13b558013a080009538cc0c80c0abbb3402aa080042506ee20813e080017f032334808a08000bf04293080320800ac102705c800c5c473400b40800943010a5480f408010210a9e9c81ee080f01f0000f8800630392c00180801fe1005fbc8078080024b087e2c80a6081d2c10002108026080013900c6bc8076082c719000438806e03c44c006481c9b40054080332b008eec807414765c0058080204d009dd4801801c92c000208001991dca20804c080010f04c428806c01f6b0002038e3700016080127d0015e480fc0933cdf00000c800e2c61b0009c17e7f801f0024e280368080771b00f83882920806e2900792c800299bea00058,
  0x2e63400300809f7700c8cc823874cf34012c080268f002e2c82ac05477400f60750a8000c0b8890001a080011b0800269039f650034b7968400260b68d80028080360701378880ea083c8bd00024c813e080d01f00499880c805afc800c008039bb0007b8801069b2c80054080176301b9f080380800ad9009da08048080006d080014b0315b1005a430c2400300811eab003b6c80288609dc000e080fa43001750807876a5a000780803b1b00ea50804e2e53c40090359d7c01c20b9fb0007e0801d230024f4802802a9cc004e24e478001e4d8854000c080215f00bbbc800c08007db0328448044085d53b00008c803008080d7000f1c8318080096b2bf3f483160800097121128806e0800d87002f44803608002bd041e30806c338e8800be0af3740012080178d00caf8807808002dd03766880020807e6b00731c8016080079f1b3a0880960802e3f033f848054bcd03c0006,
  0x82e4cb000464801e03785000280804c79001140802408076df005c58802c03c260002e3eae7c012e13f6e801148b8c40004c059d18004441d5e0003a08131c5001a7c800c0dfbcc00080800313077f248084080021d0cc25c8010080016100a5cc801e0800b9b46fce0802008369590000a0806408039950252d88032272464000c1c319c003a01e8e8000c080076d11caf080e4a1d2b801081a87880374080037100a510807845bc20000a0816b77002f64800c042b1c000c080028d07a91c8048c12414000857b27c00f608009254bb330839c03d0d800120ee19c004008001cf00e1e48060080118d218a54807a04ae00003010e460008e080bcb90001448032089efb70000e0801003b4000048440610001e0800419005dfc800808018b3000b0c804601b9a8000c080067909df80804e080009719cd34800e7694c8002a,
  0xed48001bc0893cb900004881883845f8004c01c7a0008c1f632800c60801b3b10b04c82d00804db100050c828e73fd00001007e5a0004202298c007408011f500150480460848c25000168803e02e3dc000a08008bd004b1880120803341026fac802008003ad01d74c800c080bed9000f448006080007108000e53b78b1009403ba4800ba04bcb4004ed65c78007e080dd0f0054b480660bde70001408087b30001b880b47e02c000a8081b4190006b080340801183083dd880204391780084083eddf000040803a147b7c00ba080109d2d0b2880a2080049d01c5fc802a0806553000840817c0a1a28006608010af0939dc801c09d2840012080120d00b9a0805c08001c90e5ac8801208008590661ac801614ffe8006008017bf002988803204f9b4006a592aa0006e0800823130c8482bc059a540356080015106e72080f65f5504009408309790000848020,
  0x80022d0800337008819004e4aebac004876d93c000408004bd3c45cc801a6cb60000ee08000bf08000f105eeb500561fbf9801a2080c18d006ffc81e2080007fbcced080b80800ac1079b00805c2e6d78000c083d50001c0503e8001e08824bd00003c806c080582b000f8483624a3de00088080f2ff000c3080c8080829300118080540800cbb50f2d8802202043c002a081ba150003c08026083e6bf00004480b8100c2c00da0ac99000122855bc002e1c1a900090b04ed0002408000fb0103c880540801093002ac0800c0814a01000d988002080105101b6bc80305041dc012a08013270072308282081066d00012c800e02bf3000100800083031a108020080062374f470814a0de07400488ec7ec005e0800647b7b310810e0518f400182693ac002602a5f80012080112d00120480160801a1107cc68803e080bdb300ac54800608002d7cb6b60814a080de6d0025fc8046,
  0x802fdb01399880184f3ea800420800053092a548050176c540076080035501483880740ff760009c080013900d4f881ec0bc95000160254dc003c0800b7b053c04802c6827ec00460803b39000a98801408007cd00e02080160800745080082300218500140801813244dd4801c080015b0182c4802a0803367013ec0803008007135e38608096080d1d7007c5c806804cbc40138080044300929c80460800a21103b188068080242900cfe881ea9583d402961440380004081293b003a508012088aaab00005480020801d09000bc88024064fa000160514ec006006123c00983cb7d40160a9c23c00c004f914015c08a602d0000cc81a6078d4000780efd10000a8c9334006208077ad000da8800a15696c0080bb718c001c02dabc001a082b82f0000f880be66adf40032081518d0010d8803608072cb001e74804c08216b90001ec8054b9f13c0002,
  0x803dcf00102c827008005cf349074818e0900a0024a0864f9d00005480f0285b6400360825c910005408038080038f041d10807c0f3c48007408002f50495b080180647c0001048fa20000e08001e707318c8030080122b00e4348034336204001a080357107d6988028089748000208000a74fee6c8072094f8c700001080460805e49001c74801808033a3072e1c805608005d5005f9880040821c95000120809202377c005e080024b080026500d081026c905098021401ba8001f4c4a33800ea031954003cc8914c006aa6cae800300801d63002cb880c013b0780018080006d074988800e0809c7f0008cc80a61011000038080201b009970800a080149f00a71c803605b7d00008080001f4bf8008048080125f01283080181220c0002e08020110d56cc80ba080261501d790807a02a16c000c0801ca50cfd9c87240800bb700618c8014024994004c197b44002a,
  0x800f43001034800609e29d7000008802207d25c00560802665006d78800a08052b100efdc80260802e0d0a5298801c080576d01db50804805fb2000c60800115038e8c800e08004693a35e8803c08048ef0025008006150d240018036b9c002e0800709b9e5d88012080011b02451c809216baa0037e0809e3b0012a4810808003df97876482b80813c7f00011c825e042548000a14f4cc0012091bf0004209bb21500000c805c034ef4004e08a680d0000388054080024b080028d00e4d100280801ea1015a2080600917a00038290f30001c1358e800424d7a5c00180800713003654802a08089cf0007508096025164001a5115d0003a0821de700057c8020231d24003a080015b64fe78805459a0c00038279550001050b4d0002408009fd00a0c8800c08005090896108012ae1cbc00260944b150000208048080011b017a7080460816bfb0008348264d95ccc0030,
  0x1701d001004406700272082a94d000b5c81b408002f9090ccc80269c23f800049e8dd0000c0806d0d011b38804e08012af002334810e080b80f0002a0800c37b0d80038088abe100002880301316d8004624711c003e087669d0001908012849b0c002a080006d04f178808e08002b302403c80260374b000f40803cf104d2f88014080028368ce40800a081bac00122c28a8005a080238f0055bc8008080673100035c804e08077f3004598805a43898c001608075e5006b5881580803d1f00213880280811b310003a8801411c4e00012118aa4004e08029f3004a60800a0b2e6c008625d84001cc08004ff1dbb7884b80805507000c8880160801ce11a7a148030d4508c004402f83c0016080364f005148801405e0f0008808001f7aaafc081e0080006b0840008042080a289000ad48056a424f0001e039c4c00520802a1d0422108050080055d00cbf08006,
  0x6677c00060800107416290800a067b5400141e5f2c00c4b9dda4003c0800821188094800e099668007e6d98a4001e1aa220003c086438b00002880040298e0004208006798fb1dc803208007610580e8804e08908b10000d480160824e510008708062169cc4005a08012b300a2988070083f649000078845008028ed004b1883920882ea9000094801844c77c004e0800f53021638801608001af080021d010e5500aa42af5800160800815a8969c80620811bc30024f8801e080541901aa148016080568301c7d0805408006f70041b8800e0801c8b0ee07c801c08001c900a4c4801e08001d31996c8803008010bb006df880ce805ba400180801b3704a194802e080006b063ff0801a080b8af0051a480042107a40044080587300a57c8010080077900b6048036080009721a9e080a8080002f359a30803e080b381004bf48006080064d023d3880a6092a0c00506bbbf401da7329580124082c5090005a08188,
  0x800bf5095eb4805a0801b0507513080a608032f301533c804ea4b428003828a138006008a78800540805dad0007908040080006b040590804e0e90ac004e19e7f800e6080142f04dda4801008000890eb734c080093b740012194ee8000c023e90001c0eafd80086087737500004c803c08011690a00e480be08023030178c880f00808b0900283880c2081596b0005a4852c08ce6db0000848078173394008a0800f0b001ba880500589a8005807f51801b80808b570005188018031af8000c031750000a0a41e400320801d5316c5e8800665cc8c003608003fb3a45a080a008000d30c582080140a98280036080345504c8ac8028093aa7d00000c807408047390013e4801201fc10001c056fb800140bb8500094041e0801da9cdcbc034e04654801aa0961ec003c08013f90bc6dc8042026fe800126cbcac0014,
  0x8773390001308006035f44000410734c002a080143b00a0f880180802b7b0017288038025df801f246dbcc00d808589eb00014c801608001fd0126d8808a081ed190002348006080b61b006528800608005170a55dc80a2080f08f001e18803c08009230ee0e0801e08803b900006c802615146800826248dc00080911d400221a8bc00044080003534a878801c080028306078083b0bc09600150478a8000820ca77c007e0800335bc5c80830c0801b371c3f0880122174f40038081b0310000f48004080016708001f702519500208b492c00600801fff0187cc802a080375d0045f8802e080385300114c80980807a5700107c808e9e97f000260801615001b1c800a1f6350002008079930073308052080521f00ce648038080006508000ef072ac5001808003fd08902c80960b96c0007801b0b000d284175c010c15c4740104bf3384020e2e72b002be08000a72fe7348008,
  0xcb120026a08002f50f224c801608dde000a80cf030004e089dac900006c8018887d9c010407de84002a080079fa254c880060a78b400ac080008b3a8a8c80de5669e800aa03c254000a08d13c5000060802608099ad000194804608037a9056a78804832f1a80018080020b03499880500805beb0054c8809607bb4401180801e2f0b8554804aa343f802563adc3404b008006850a8b4c80023d0e58002a0825ce100086c806010adc4001e085554f000118801ccb5da0007e0802cef00c1ec80d208006cd054fc080380802b3d044c508036080803f0019cc8036080015d13ea8880060687d400040801c27001ac4803e080049d018628801c080023302e530807202649c01923316f800181099980038080070902e7a88022021f24005a08003d156c31080140800c8901f1c880fc0f9d3004080450e0015c182a68019e089f4a50000a4804e,
  0x180c10006408001df0792a8803618f78c001e5ed82000209aee600006080004f057ddc8016080445300898880201c4ca8000a1fa37c003002e41c001a42710000ae0b224401000800f31114264802408003cba8231c80ba0800d3f06cc78864808029050380e881140800b9b017c10804e17112c00082ad5640012038f20008428a488003c0800313007ee08004080014b406ba88014b4d0100078080002b05fe40804e08002e30800647006afd004e08190fd000de8801c04fc50000602ab1c005a53a5100008080d5fb002380805a080309100259c801c05247c000c71e0d40056152a1000161056e400200bf3a5b000004800c100035500553480fa08002412feed880b409a4100014037598006001cc7801080801307000fb88294080fed700077080ea0637b400180808f59007624800a380da8007e11b74c000e,
  0x1ded3c0054c8cdc40064035844049e0800fd30158b8804208009eb00bcac800e080024b00daf8800627923c00780441ec0004084c43f00009c802c068c0c00460801349016980803e01c5d4001208087a1000220803c08100800400800d8700c6d880020804577002f84807c0803145003c0c801e082819b0007b080aa0801ba708f8948174506c8402980ad529700000c801e0a7dd800080800dff0045c88048309cf8007c0800419a2c3f0803e080253d02f29c8082080004f116070824811c960005e0800347143de4801e09f382300001880ae080360700665480e408016a912dc5c808c080015b037334801c03c8f4003809892b700001c806c08023510232fc808e2c5410001a57f09400300800ad907ba1c800a0801d9f05e848843a0802c390a7bfc80340800e71002cdc805608004b13fed20818a0a911c001e0807e05002f10809208018df00db2c8006081a07b000ca08094068ec80074,
  0x815ee900014480420390d800140800599008da080a0025ce0000808011fb00ceb080ac0802875000858804e08003f54ab0ec80060800301005250807ec354cc001e08006f103f0d8801e5841b40006080033b40e57080083919c0003408003139dfb48803c0800125a0ef60809809db50002e082bcb700062481380fea9c008a080da0f000270803807dae000ee1d5ecc00420805563000a8080aa0800e570128d48072029758024a08010214f3f8c8230b74b1c0010080006b07ae1480c220c2f0011a386bfc00dc1558ec000e0800c5b3dad2880100b56f8006e080468d03c884802a0805a95000f88801ea7a974000a43bd08001e55f854003008c937300003c804e08001bb0131d0809808390d70000a080160802b2709ceac83cc08051cb000edc80380804f07002bac80040514740012080007f0b06408096045294000c08000830800329045c9d0056775b50004e,
  0x8002c5032e08803e15741400c42d1eb4020c057994007c0806efb0042fc800c080035f0060cc8002048298003c0833dbb0001d08024515698000c022790003a08013c32ea0348018040c44003e369f50012a038e440116080f1930005f084082df1c0011a082f07d0000bc80828c8f08002601c424001002e50c00e623c6f000720ec63c001c805764002a08037f701b9608048083f3cb00015080260910b6900002c818408037610502bc805a01ebb800080a40f80004083b34d0001b08020989e10006008002bd207fb0800401f278006c082a6a1000d5080b4b6959800a2082cef900011480ae027138006823cc98015a080151700177c818808018d90125d481ce1082a8014a08071cb00050c812a31d0d0010450ebc800221324bc003804dd8c001e0790b80046a0530c0030,
  0x157598010c47c850003808009fd0ab640834c29773800e03a3418002aa3b01c006a080183723c1c08008080055d0134b08034028578000c081c58500015081fa07a3a4002e0800035080032b05d1210026080a5f70071b4826239dd10002008004d5016f10809a51cbf400180218c4003e08031b1002810808a082b53b0000c480340801d41008184801e07b76800b4037d10003c08000e508191883f6080019108003a100c4d50018112194000c0809c2b00024c800e080cf7d002108800c080079d4e3d108012080e431005a4c80483d7ad4005a080019900b9c880e402450000ac08000c707ea688032a0e68c02b608ce57b0000188012084bf8f00009c803e08a478001c0825a2f000300805c0800e7511cdb8802e080002b08000530ac92d011a09cc10b0000188098080036d0ccd18803a0801c55001fbc806e0800277074fd88006080090517ae2c803608005290068c0801c08002395f2ff88032080028100f1cc8016,
  0x1d9a0007a08044bd0012d480126665380556080314b008394803c3d998c002c0800fa7001e04800c080016f012c14800a080249b000d2080028a68fc00b208016bd07da78804a82070c00463235c80018087318002c08115430011f0801e61be8c00c44a3a3c0024087facf00006c809208292550000a0808a08093430041bc800c0a0967500001481200833623000094807808010250018d480040800c1100a05c80060800c251242308018d84800005a024d1400ba081c3c90007c880320c7c2400be02d58801dc0a9ac0011e56ab1c00a403031c013c080095900a8fc800c0803b23008ff48012080017b00f9d8802c0802149011650803a2da2b4004e080001d0a6860808cbb4428025008039410004c88014019f400024080adf5000a8880b808000a719f038806003fe8800140557e0004c0805b01001ea880b408005e70191a0802c08023f90b087880c0,
  0x619a4000209480c9000038802a080142f00190c80040986b5700000c8002dd0ba8006c08130690017b0802a8c6194003a08001851cc18881bc08f79002880803fad0178e0817a0545dc00840b2584005012343c00220f0fc0002c0bdea800060810e490052f4804e17dd40000c9c60e800304f5a7800ee0825ca30003fc802a08007f7943e188026083003700008c804808001250cc60480428b71c8006608076400408ce5fc036612d020000e08006850033d4805a314530008e5a7b840020080040f0114dc802a1c6fa000040d96c8002c0883633000040801e080754d006aac8010080d02100018c806e5fbe68004808004e1137ba88078081fdf90001188048080259702fb788154080f7cf005b5082e40801ef7005af8804e1570840064100014b0694ec8018080183b03030c800874080c00940b31b4003c08003a1005c1c8012,
  0x8003d7053d9080482f304000e40835d5f00007880e69b7bd4000a080006b055b188008080044f056c68802e061cbc001a089c0bf0000288090081f3bb00069880ee149bbc04980b7d7401920836043000078807a0810b610012a4801608021d70025c8801a080392900a58c802a05018000062204e4003c05968400061698d000220509f4000e03b2f000100800dc90eb59080020915d470000148004647b4400d2025a4000624830f401c81e26b40010080030506b0c4801a1b8938000408021b300c3308018106fe000385b4590004c08033ad03b718802603388403c601a200003c080514900d6b882440800577022500804e0800e4b001e9c800c08006cd003c9c80060e22c0005408006530404888042081badb0005dc80660bb248009c021a50000e080384b005c14802e080fb1b001a588032019ebc01e403513c0120,
  0x8000fb0105b8804e56b474000603a9a0009a080009508003470188f500ce48b83003640802e39006bb8806c180000b5fc49080300803df30024f0800ca7e428002c0801159000da080300800ad902ac8080c0112700001211ab540042081053d00530880540802f75000a7081060821f6500006c80ec080184300166c818008002a51330fc80d6085ea5f000060802408062ad0020b880080800ffb1361a8803001dc68009a5b6674001a0801ff3043300803c0693e8010208002b305132c802808066b900095480240800c250f79bc801e080006108000e3025ef100181af880001e0a35cc0086080157d19e72883ae0480a400244d3ce40016314928005c09f4b2100001080a00805507000f3080140e53880022059ba40144453c3c00bc0ed45400227a8a4000a401ccb80070080026506fd38811c08003a1004c6080040a9758000c08113b70003c0803e0891759000034803a,
  0x802911003eb8800204397c003c028b0400403929dc0042080040703d518802a0859eeb0000fc80381b75a4010e0f90080118080aac50005b8800c082ebb50000f08020300f5001d8141d8000240808e690040388048032508034a4c916c00280800335011ed48038049d2c001e0803229004da88022080be0900a92c801808718ab0000cc804208688f100012080560800409053b4c809a2c46c0001e05f82c008635f918004601b63c004a08004430224d8806408044db00b5b0802012d3900022056ed4009206bbb8004c0801fe700087081b2080227300205c81625d38f80042080124100131c80060803c1f00c508808208009550408e480ae08027c50096d8816e0800dff0f7a1c802008038dd0078748060082cc570000a4802e0800377011e80805a1f5d14001208003ad011298800c080018509a7708050a1ba50001e9167a4006a0d8ae0008c,
  0x8001150b96e8801851b92800900801b2f002808803851f958004c08023e3115d408050076e2000285cf79000bc08001c1080035b039b1900580803b0300bce8824c080878f0132f080cc02f778057808011a716b11880c601c28c0034ace2f4000278781000104f3ad0000c080833300d5788050080050300f06880062ca50c005e080058f12a71080200803e0f0023308018080064901a300807e2e856c0010046cbc0036080beb5001008808c15e8a0007e08003d1596794801e080b9ef000de880180804e35005828800608009ef089ecc8016086340002a0874d6b0000548014080a32b000a0c807e08001bb019ac880b429d920003a0aa37c002005a4240040bd807c00140815bbd0026ec8012676ae000820806929003954800208600b90000b88054050450000c0800a7b001c4880960831b9500094c8076067c800066131c94002a0245a00024,
  0x80cf790028ac8012080007105e59880fa0797c400ba2363d000180801ecb0d36e080320800ae5012104803c0836d9d00005c80705a3144003c041d9c005a037c3801620e5884009608001af0b4be881e20804207000794832e0d79e80006045a74000e04d840002408007136bc5d8800a01f374000e5f4658004c080048b01c6b0802c032cd8002408009a901009080543e0d980162023d2c001e0801db7003118806408000c701686080420801df9060dd4800e754d80001808016eb000c10803c080032b116068803a03d89c00d20801a51008ac080180800c910dc950828801db80011609589f500001481b60335f80024080003d084f20808208002cf03c9848044882b2c026408000831c0234819609786000080801b2300caf0800a0211bc000e0800167293720803a080cdfd004164800e073f90001e46390400123fcf1000ac,
  0x811705001d04801a0225b800840540b000340801d3500ba78801e0800fb50a92848026080032b004a60805261abec00080801d0900baf4801c05a054008636bd5800420804061002b048022387ea000083a5d90003008006fb3f47f0802408088ed00f9b8804c0951f000aa4eefbc003a08003f10041588092080f881001eac8310c3024c02663a3c58003c0b2b80003c0811b800fa7bf18c001a080004709052082585a98b000522fa3b400a20800ef9012af8800c0803ba7001470801e0224c400140804ab1000694801e08006530311b080221d7e4c0048cc593400361e53100042080015d134f3480140802fdd02033c813e0802c5900776883660803eff007a2481ce080dfb500064080a0034f80002a1853f40006080157d0bfe20800c080090507861880200800d69007168802a0810ccd0031ac8072225490005e2df6fc005c,
  0x97116c0092082c2800e20800c830137ac86500800fb30064b48022286ad0001802eec0009227be04007e05122000704bc540000c4d0cb800180800029069f18800e66e5fc0034b0e32c0006080c37100016880020800419483aac801c08020ef010fa48048607bfc005c49dc6c001010c50c00260800f0701d4b8807c08052c900720080380872dab0001108016140eec005aa49610001e080037103c4748014080059f00295480280801dc5001734806c02a87c001e0800e75039df8816803bb080264080010d0199b0806203916c04b40800de51393bc801a080264b0330b0801808001df009140802a65fbb4003065aefc002409c446b00001c803c9b740c0022080153d001c6880083ae8780030080575f005408804808b4691000028801c08006fd0b97f0803c0b6298005c0803d9702d8208076029bec0042473c100012,
  0xc1a2800420809c11001af48014082bccf0003ac80d602cc70005408002f90081a880140343c00052080006b080063d044bed007a1bae08002a06853c00120800bcb0755b0803c22be98006c0803fbf0051e0801808006ad4e2bd0801806d300001e0808fab0001ac804c0964add00000c80060800b112ea5e0800858de3000420820d2b0002248024080089f0102ac801e080067902e978801c06d1d00020156fd00018082226b001160802855e45000920801051001e64814a0f390800481b4a78008a080045d0062fc846004e714008c08009d9009cf4808208000651bdde881b02c7c1800984b19b80018080002b080021d0d9929007208063f5002e9c80120800f31033c70801e080c75700049c801c056c7c00420f10c8005a536b7400ba080026507959080262b25d4000c4edc84003408000530e4aec801208000efb9460080180803835018870804408001e708005810119d90046,
  0x17d1b400ee24a98000f808040430011308036080051b0275148012912400004608021b30011648048081c4a5000dbc801e12eec8001e09dac400cc08000e339930c802a08107c3003480805052fee0008e080134900c414849e080cb3b001db8805608087f7000cbc80a2315898000603ac54002408370df00036480760e45b8021e080d4950040e480720800bc3005698801e15dff40046569790000608020630049ec80320800125862c00806a081809b00189c801e4ea890006e0803a5b0047a4802a08003a1c5b040801208102bf0030d4803aa2db4800c2080024169ba6480461053180048080f3af000d3880780233b800360803b21001044814608497090001a08262080435701b98484d408000490594fc8012526710000205bf04001208027d1063c58801004591800300815bb100031880140804643001fc08006080c25d000694802e3e10a8005008007e1002fd88028,
  0x8015910108c080600800059062700803e048b1400240810d1b0002148004080751f001c2c8002bc2b50000409a6380042031b54006c08009ef0047ac80020869f170000b880221e453c000223f780001c080103f45c858801e08005bf01731c80480806b11003bc4825808095bd000834823a08013ed02c35881d408000df014c708042080e41900048c80080c131c003008027b300062c80760805491001ad0801a08003b3004f6c808a213bd8001e0802ac500287c806649da80000608000e908001c10f5295003608001b7bac4488022d0aba40032080a699001fa0817208767510000e4800c0803805035d5480de088a58002a5190cc002c0f0b6c00060800cb508afb08006080d8a100035c80120cb2c0000a02300400c20432e801aa0802b7b00713c81140807aed0010348268080059300c95481d401f3440006231af8001410b200003608006fd0dc934804808153fd0001048054,
  0x80055706b044803008009a313a0b48018862094006408004c1515eec802a418c980072111894002402451c0044bd805c002a0800e3b3b34a08012080a153000be48096c7e1d0000c1065e800100e8878001e0eb8840044080229f0025c4806008110c300073c80cc0814e49002914805408037070087ac8558032014000a0817cdd0002d08080100cf00010080000d1c97d0801e080014b067104803c037224021c08023ad0014ac80ce6343b800180845d430000f8809a080050b034fa48054080351d000534805cc780c4001003861c002008015d70164d48060369be4007008676b100003c800c416d6c001e08046d3000b708042080017b03be7481ee07361002e289a5e400a80805b790008a4803408037f700065481d00b896400a60800c4123c9b88152080c64100018480a00843a6b00009c80ae0800d85046cc8800808012bf0116488070080025f01e918800c,
  0x8000d305a9b4834208014330a00f8821002a558027008002f5099c4880500911f8006408003f10090f0800808004194c4240806c357de8000a57e964000e0802335000cb88012871c64000c0800b3f0015c4802e08007d3039c60800c0f9a08000208021e90612d4805a0820fef0003b08004045af8000e0b7b3c008408dbcbf00002c807e083437f0000c8803608000df0f57f4803008015c517b694808e08004270984c08030220c20013203999c00740806c650013dc8024140c6c001c08011ef0015fc83de2c494800020801aff00508c83dc9c4854003e0c206000840346d800100abe880032080031d00595c8042080014b08002570128b1004c08000b308006a1019939000809eb6290000088022025a7c004e4639080080364028001e088f047000134800608621ef00004080180802dc500337080429a75dc0010030b4c0026080029300a8a08054043b880012,
  0x800985001b2080342e96c80102080a7ab000174810a827ae000520435e400180c7e54001406cdfc004e5bc46800820402b4003e066548001c08075d1015210800c082ed390009788032b86ad40012315310009408041e70108d880202a01180058b3bc0800440802605000650867e05ce54021609b0d800300f0ec8002a043dec00045630dc002a082dac9000078803e084402300023c80160877b0002608335570001248070083bfb1000324800669dea8001401b490004608000fb1ad90c802608086b3000ea8803c0806b41000d408034080013d00b4788036032274002c09d999b00001c8010080e53f00015c806c080151f000cfc80060545700018080e6e90002a080120bb5e40014080cbff00053c800478c6e401a0080bcb9000a3c801608000df18a860802447f628000c0801d750201c080200bbe8000e2,
  0x1d9ac0048080465d00b1cc800829b7ec00e4222fc40106080001d080006111b021006c06b748000e12205400242b58bc000c01d7a4000c0802c9300388c80b40804e1d001b64825e06c8b0000a7f9b3c003e08003292614c080460b7804000c08001a30159e4810a344768000a0800985ce4f24800c0cf15c0018082d4130000e48032369e48004c043350008c0800047080023b2d48f9007c080263b00486082a20807211000fbc82a4080170f11be24803c081213f000a2c805a0c5fe8000e2d1ce4000c0afe7400360bc2d8003a2a6d14005a0801fe1001da080201a16e0000a09bd60300000c800608000131b7740c0320800c8900571c801609e73000a20a442403d20d76e800325638ac00840483a40030695494001e40fdc003b238ea34003e080c97900316080340800dcd0122b8806c0802f09004ce08020,
  0x8001c1080030100aebd003a08000952d82508014625ef80034080c81d005400801208001eb7933bc808608037ab0419f0801e08003a10a6304806c080061f01286c800a0801e2f055f08800603f1bc00029253d8007c8e716000c608dc489000054801a0980600016080011903d644801812e37c00180801de100336c800c0800a5700c0e480200c050c001c081027d0001a480140899be90000648028084395b0000b480360800d87015de080181447b0000c0a2dc8011c08001fd0134e0800423c778001808004fd229428804867d868000e8254b40034080e8db0009248048100001715b2d4805008029bf0005bc800a07359000148efb88004c0801c8b010ad0800603dcec002608018d91d3ae8800a080125301251c8096080b1bf00628880e60805383005f24800c082a7b70002b4804e0cab88016e0bbc7c02a0080003d080007f2b57b501a87d2d4c0036b76960002a1d3e2c003c,
  0x8005fb01e7c8801406ff50001008202a50010b0801e08aabc003208003050bc7b0802202685c00602e15ec006808000e3557f3c815408002d711d87c8006a1df4800ce019f6c00180808a410049b480840931dd300001480300814d790003dc802a0320000054080069da300d8803008046d50004e880100338b8039046efd802fa07a6dc00660810159002da8800e080095901a06c805407315c0046096b58003806b5e8002e0263340018b274e400720800eed0289f8801402b7e00012081cb3b00008c800a080176313891880ae36e1e400260787c000160ac71c0078d9cf44001e0800751007b7880080800fe906b3688024080004f08001c105c8d1003604b094000a0800ec300225080a2058b5400140803af3062164803a01a7f000480713a0001a080094f6bf56c808a0803173018728821c0264e0064608072e30003b48008,
  0x80156b2d3ca4803a08009435a0828803e08009f756c56c802215f528001a080359b010f4c801008005b36b493c800c08024c50161c4803ed5ec3002f408000df011dc880a86fcb9806900b70c8000a080031d057174801a08000430fa090800408000650b0a7880361c713c004e0803fdd04f1a0800c035268000c080035538e4708008025520000a08013c3004d64805a0803d9700b6288006116664002a084536d00016880320800c2f00265c803618a1d8006c082c11f0000b08016080004f08000c70cbb45001e99b928002408001e7a5e2e080022dbaac005803bed4004a080025f00f818804c080013905c1c0804834cd70000c0802b69000be8807810006c5005718800608000f102529c802a0be008002413ea80003c8425c800062e8c9c00120b6c58002a080636700107480140801e0b00281c804c030534058203cb4000300858b6d000060810a0800a13010024812a,
  0x39828003c080103f00be5080121a225400140652cc0024080035f032d2c8036054e30003408006d90081d881b005b458018c080052700eaf083120802da100183c8210080a7d70005ac802021e944001c080007f044a6c805c0800d0f00329c809c08000bf0e0fec801608129d9003ac8808c08016090018a080fa084ca6900017480483a647c00060802ba3027e7080020800649012ff4801257f328005ebb662c000e08004430ded3080482687c0001208030df0015348028082b12f000084801a0801c2701e15880180a8ca6b00000880f6082de050000bc82ce080618b00312081c805d0f0030c081b09d0000a880f201d3e4005408229630007f4805ecafdd0000c06cd6800cc527f4000140217d80010080095f003e5880200885ac9000158812c4040600012375f8c00040dbcfc0032564f70004002217000741b969800180801c190233788006,
  0x8000d3069d2080302a0240002a08002dd123234802a08001f30188b880420b0754003608406bb0001f88026036a9c0022061db8001e0acfa2500000c800e080006710a6c0805202cb14002c0813f49000a34805e02200800720800a4900555c8002085978f000260801008005fb09c180802016124000100800e710037e080b40803209009138812808014332ec2f8801c25851000b00846bb50000b08028c304800060080388f00b64080540800d0f015fa880ba1758b401c814141400ae080007109c1c88164080006dd29a10812a08075b500e76c801808000bf23fb44802a06ee68000801f35800240801d9f10cf4080420581b40072080a129004bf8803608015970134e4801e080794b00295080ba08083e7000f7480880f1c7403c808004b1011234800c083c8b90001e480b40242140030068b1c00280e990400a8080b3810001a48030630ef400680805c0500eb1c81a2,
  0x47a00000e032efc001c202d1c002608f461500002080660800e170e563c80640899d5b00003c802c08033a3002264802eb5dbc8002008ba26f000038802a080943f003c4480100cbb7400eaaa0f700014303e38016c338250054c08008ef004338815802dba800460800419018cfc802004660400305357440066080017f03421080905068d00090173350005a080769f00670480340ae984000c08028f7009504800832fdd4002a0838d9500009880c40dd4900006084f0c00060802d0704fb78808c066940001e08b30050000148030080032b0b7a9c80160800373179418803608006bb008c4c8012044748007a0800833001b7c80ea080028708002c50147e100d2085dff5000124829a080005908000a30940d90618558c880004080010d085ad080500e8070005e120fcc0002172c700054081d8130005688016cf1aac000c0a17b40012,
  0x3f9a2c001a052f1000368b433c00c608002d7017318844208152a1000fb48032083dfcd0005f0802a0209fc000609dcd550000108040080524b005c1080060800137078aec80780801931009b7c800208015b5003a7081e0080127300b1d08108c2bc4000a608002a10ba2ac8002051050006c08002c521e0a8809008008cbb15f78801054a128000c08013373b0040801a0c050e3000004817e51e910000808014a101bb80801ea994840048080349d003a84800a080004308001151d0a6100480686700006080016700a044800c080496d00056480a40800649153f94812a08009490090908042030a4402f49c58a404a006dd24000607ede80030032108000a080e6d500246c803c1016dc0032034fb800480443c800287e4548003c0df53000c2080291100086c8054080076100514480760800a812c8f08800e0800eb9001fdc802e07eea0002c09ec04d0000088004,
  0x800bc35c99a080320801b7302849c80040802beb002f348008080059906086c81660800101030c78800e08002831f583c8006bc1830001c081ea57000a98802c0800cb52c67e0805a08c8c6b00002c805a08008214817d8800606a3b4016e02d97000d808049e7000aa081921ca52400161fc830000e0a966c001005511c00240802c090034bc80023e0a8800c4082060f000480806005a8400026dc397c0156447f6802980804e1700121880a4143810007e08007c90065d480043a04dc004e106710003011967000a2082eee5000564803ccb8d4c000e04f658002e0800b110fe754804e080dee3004980815e4c4194006008009a907dfbc8172080096b07b420804eb97b64012002001c003e1dedf8002838caa8003219db6c0006d278e8001808020ed002e788066100003537abb4804603648000d86beb300066,
  0x40ce000900828bfd000300803022e720001e080263b07fb24804808011d11e05048014080020900b44481120855a530000a8801808006f10800761002659006c080000d080016f2f9b810030080166d030d208002080bcd1003ee4805408a8ea500001c80b4080016108002e3011d050006080152b06680080220b3e440012080059583a85883b6310bf40052080013904405880780819c87000a98805008013ed0d2658801258d7dc002a34bc80003a0ed00c006c086ba1100003c80da1ed88000700800bb7003a2080c60800b570050c4805408006fba56ffc805c02212c0184086aa4b00002481e808001c102f9cc818408002410cc1ec800e08081df005308804e375dfc001608062d7000ab0803e02fa4c005aae7840006a08176890014dc8036080030104ae80824008001992c3d0080080805afd00f5b080e83ba420000c0803c1f00691880080b76380012073e34002a081380012abfe67403ae0807621004bf08078,
  0x80fc6500048c807e926e80001e0ff48c00020800053080006b048bc100de082c6810008248024042394005e0801549006780814002c300018c18c878000a0224f4002a08004c1003480801202a3540018080100f09416480c8a5ef440028081ce7300066c819a1eef18030a080319f00155481700428840016790ab8001e08196750001a480201e918400461f25d000240844c29000198802008002b3080074b00552900721350dc0030081210f001a3c804e074b58001e03abec000a080351d000e88801e0534e40068b7a2440006324ce000040764b8005a0803d2d0006848024080033b00e22c80140826b57000a3c814a0802c570060e0805a0800239019b7c803c080085920bda4801c086ec4700002480480801253051144804e08002870554708006117a140056092b7bb000028837804662802d072dd68000a4db5e4000e037e08001c,
  0x53298003089a918009e5881c40048049c6400a2398b5800660802c9f0a75b4804219c198003681a6c4003a0800d21024168803808007cf2191b880488b95e800900c0e9801aa080427d006f2c812608043c70083d881440c5ba0009c080003b080003dce3f090108af2b08008e080a0f3002f94800c14862c002a08072170017d08006080006112573c801e0e3c88000c0801d87009cf08006094fb0700000c800e5a9c58002a080059374065c8082080160900111080260800cf102ee2c80340db44400060800053080015b0456f101042756c802b617cc4c0356044ef001b40802c17071b98802608133cd000124802e436800000c08005c9da4af8802c0801ae302dbb080820a21cef00000c8050080836900f46480960221c000100814321000d20802a10a2bc0060080028d05121c801486a424004008002ef04adcc80140801f3901297c800c35c6840094,
  0x86c68f0000e081da0827e5900010c82a03c775c001c0800133048804801283a630000e0802077004bf4802808001d3018abc8006108df8000c02298000bc10989800040803b450126008006080069d0212dc801810fc2c001808000f100fbc48060aa529c00d24a96d000a4080327b008ff880280452280002085439b00010480040ee734004208445b700016880260548cc002808016070038c4802c0a1cbc00940801a870042cc81f408000e512be0c80820800067032a00805c0f0818005241eddc002c02444c008e08001e708001fd028f51018018cd500588080022d69aaa0802008005db068720801008005f386e44080320809ebd000214801e0800515004ca08016027a740020020494001002bc2c001a080325d004fa080b80800329009270801e1f27740002d72a30001207732400ac06f0cc00f0080de3b003b4c8020123c8c0046,
  0x8001190c8dcc80e63d6750006c53e768006001e068004c080001d478b60801a0800493cd24f4801e080133720ae90808e027c6c00780841e730000e480a2082b1a5000060801a081870d001ff4803406c03c070a08001cf0171d08012080022d04399c800a08037030013c880a2080c0ef003564800e081d8550000f8802802ed28002c2d4850001e0800b4744a62c800a081a0cf0022e0800c092f58001e0800335041c64801208161b3000918804e17fcdc000c081cbd90002c48012081dcad000ff0800c08447350001f8805aae21fc00084b36ec001c08001c901245c803608478eb0001b0800602eb3c002403e94c010808005cf8c2fec802408003df00caa480420802a6b0cf8a080265b45c40006080032b18b81880b20804b25000bac801e077e3800120803029005154804e0800a49004e78800e5a0acc00640598ec014c19cb2c005a083c2fb00027880d016549801dc,
  0x9aabc400ba029020001008004c7103d4080860b0f440246896ae804da08005d500f41c802e08013d900be6880243af470000e447934000a080051700c42080cc0d2c48000c08018c70058b0803203187c0010514d340012051dc8001850986800020801b410016dc809c22c8ec001e08005a70ad660802208002ab0d2894801e1b96600036d2fdbc004a0800b233dc0a0801c08001c1d899d8800c080069d029a30801e0806227003eac801e08017950112c880320805a9d00f38c80f6080538f004bb885f238bc7400180811557000354801e1ecf1800b40374d000ce70c894001c08000832353bc800c080599902bdf480184733ac002608d196f0000588082107ea4001e08001f7b61cd8806c082214d0002d080bc5483680036081f139000ca48058287c4c002665a850001802b7c0003a080169302ac24800e0800871026090800a,
  0x2a55c0004080114500252c806e01ccd800880238c80038998c1800102d0078001e08000c7011e2c803209533790000288034999600000c080011b040c08800608007b50ffbf48020090fc0f00001c800a1fba380006080689f00e45480420aa8f800622b1d640046080118d0c1d2880300800a3d02f8c880c2080043f066eec80b2032e200128080c1c3002d10804c0801a7d22e858806009e0e80044042b500090408a10002e63339c00aa020020007cbd838802a8203ea803b2080033b008f1c81268359f80044080068308192080180277300004064308008408010b10b766080323bb65400040800097080017f085dad00120806d93004a7080380806265001be0801828e25000ba082855b0000ac80060800edb005e30802e0800647029f0480e008007db02b324801013b5640008080ab89000dc4810008000250a0d7c801408083ed00a1e481d4,
  0x80037701878883de,
]

theorem S0 : RSFrame.seg 52999893000000 52999893997736 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410111451400504455514550004554400515551440555544514510114114444514451154510515554511545155555555155555555555554414555555555555555555555555555555555555555555455555555555555555555555555555515555555555555555555555551555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999892991808 0x0 D0 7548 = true := by decide +kernel

theorem F : RSFrame.finOK 52999893000000 52999894000000 52999893997736 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410111451400504455514550004554400515551440555544514510114114444514451154510515554511545155555555155555555555554414555555555555555555555555555555555555555555455555555555555555555555555555515555555555555555555555551555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999893 * 1000000 ≤ n → n < 52999894 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999893000000 52999892991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999893 <= b) (hhi : b < 52999894) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999893 52999894 RSData.cov b hb hlo hhi
