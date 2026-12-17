-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065294
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:02.180268+00:00
-- url     : https://prove2.me/submissions/df888ee5-ae31-49c0-a10f-166738509090

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065294. Every even n in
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
  0x67a8001080451d000ac080d2c70011b880123a37dc000808015d7194254803c10bb0c001c08019790e7e7c802c045aac00a20800a39027988803c08017b902236080400680a000022674c40198d13a5c000c1f444c027008004d5a197348540081082f00140c802213c0b00032040d2400be08107ef00405080260999bc0004048a8c000608000830285f0801808054fd000840802606eaf4003a080032936c18080a8041df000060801d7b003684805a4005f0000eacc93c002808003cb06d9ec801803ad34005a080a10b000c60808408172b700010880c203c59c000a0800dab0c9480801a080074b004aa48088080ae4f0003fc8018086e740036080e57500372080c02f2920005c01f5c8001008008cb03e208803e3bf9d4005208002e700e95880240800425381720801e083de5b00009c8014082932100005c8054dba8ec15ee,
  0x795d8009c080335f006ea0805c078568002a6266fc004c2dd7dc0002197a38004c129d2000d2082e41b000774806608068690006908590049c9000180801f01037ee0803c02fbb8001e0b2474000c11326c001c081967b00011480022cca68001c106e60003e08003ad08b5ec80760806f850003a8808c080010f08004eb0111a100a2436124013e08a32000043709f800980801cf90018e880ba080147500134c804e108a580046080d45f001014802a080003b181c08801206bbec003236b810000c080183709ca18800a2b30a400180821aff0000e480121ac5b0000608408b300027c801e1b9738001e4cf9a4036c080011b022224837a080652f022720806402a1c800120388bc003c0803929002e44801201c368003e08018c7002e3c800a080103900c408803c0801ba70bd390803e080341b0185fc80580801f67005c4c8092,
  0x5c481400360800dbd021940805a6116cc004626970000b007aaa000180286d00048da88a000720800977003004850e080040700a0e0804403b768000c083b400070080025f08007c3005e2100240370c8007803dab80126aece7c02ac088748b00009c801a0805e2b0082d080060338ec00369c2a28005a315d3c001808001eb00c694803c08002d701ae6c802a0808699002788805e579ec4002408300490001a480480802fb3001aac80b4080122904ff5c80e6132fa000fc0808e25000628830008001b179ec68809c02579000220283bc00120804a4101ba088008080115f03a28880540801633001b5080dc0800a7bc178688012080010d3986f4809027846c00ea082534500024080143ce90801000803d1902de28823a080092b00d2cc804a08021e9002ff08054285628000608025cf00083c8040080219702fe7480320803fe90509f880641546b0000c,
  0x81bbf900043480369ab340004248eefc00060855e73000050804808000fb377360802e045b04002a080020bdc09b08084211ba80060180000b4df5388230080063d63d29880600ca7980004080002908005d50ae48100a20801bf7006144801e080878f003c00808a7578cc012803e3d401321efe38001607a8a400a808020b100173480ae083b13d000060801808129dd0006308086080008308001bb0843a500b208023c5008ac080a40804b4300d76881500802627005348800acd9a4c00366fe9e800540800d2d0f60308036080ea4300075c803008002ab064adc800c7f2abc0066052e0000a4155c68000405a15000080800abd096aa080640800151013a88819a081d8a90017fc8184d3961400de036f60002a024b0400ce06bb1000640782b8011c0b4110002a080ea2f0044ec817808004ff45d5e4801e08187b7002850802a080708d000b94801e0817b4f000660801a,
  0x80152b001140802c0802e8500cdb880a01279f8001e1259c4009c080b90300060c800e080112d000e4880c6080107b001b948108034b4c006008004a3b1eedc812408000e9044a6c805c35a4c4005a0803a15002528810008000490bbe18802608009430018ac801ea23e80003c06c5d8001e0da42c00460800ceb038ac0809202cffc00720800d1f802858804c05d360003c08001b79f41288284080d4270001a080d60800e712be54c8092055e500024084a24b00003880e2059a24006c11265c00240fc36c00060800fa306ae788032110e7c002a0801073009820826e09e60400123fcae0002008055850024a081680800fd900107080e2080016f0850d4818808001fd080023901e4cd042408114dd000f6c8048053a2400240808ecf000294800e021140003c080468b000508802e0805a0100102c804e6581700002080017b3f5bc480640802a830015cc80120377a0001a,
  0x2904000623121240018027314003c13bbb400964731380024080092f5090208060380da000040804e9b000408801a3b98340024080064100305c803c080a4ef001b1c80641af3c40072026c58011c4f0540023408043ed00050880a0080096b0095b88020080035b361cb8801c045960006c080b647005c58800e088804006a08005fb0072d881c4081da610002908010086578f000030800c080160f075dc880180a0bd80044080015b066160808408031db000e0882b6666a44002c080074f004b9481320a95d000d80801b4700568080180800b111cd350804608016152481fc803c08005ab193524800c08000bf08006d3028975003c1c929c019a01fb080004019980001249566c01e2080474d014608804c080035b483f0080540800a63004ea8804408002a15155f0803405cb380012081a77d002124801a4fff70005408006230426c882382a82f8015c,
  0x802a01004ac4803609104d7000018806e080147100182c801c1d046c00300801ebb01e1a4810e0290b800d2691fa4000e08008bd76a348805808025f9001ae880500eee2800e2080794b011a54817408085cd00021c84a0080003508001391873dd000a533c28003c080fd9700015080560abf2c001818074c0028080003b08001f30f2c3500500800da3002524815c0ed25c000608004a900b620804c44968800180a5588003e2d571c00400806d990008c4804a0722d801300563b8003c0819955001050807a0b227c001e0802bfd056140802e023334005c0327ec0016100033700a38080120a0cf4100000c804846eabc0024081681300012c804e85a448001408c9ac30000408018080158f325bb0818408000b32c54e88152432ee4007c0d9e240288238ee4022e08006231e10808072cd42d4001e08008ad2836208038568d5000ca087f29500003c810e,
  0x718140002080011500d430806408007d339fdc880620800b93401f24846039642c00241e543c00a8080189d02f22c80020800151035588801008023a70609788168080003d13c518813408f5f00130080015b010e9080060854f400ae080ddc5000288800c0804a5702f3108008082123f0002c08070080004f18342080080d99100016080013905a18c80620800cb91dd6e0802ea1130c000208002a103ac00804601b06c000e762c3800b408045530077f0802425fbe8002a025424001e022a78001c23802000020803be10040dc80060a1b93b0000108016072bdc00440800eb9000f948052976d2804f40b51b000c008033fd000f5081b6ba401c01e60845f37000038803a080007108002590c011500082d1144001e096ada9000028803008000bf03561880100800b930015d8803201ea1c000a080555b010f2080240255a800306dcd58007e3086340024,
  0x9913800803964d8004612873c0060080136d000d4480780803e11001ca481b6080e54b000150801a08062510003c480720800e09002b18802a01c7fc00066de958004602b8cc002008001f300bf8c802e0800025160d10806808027530bc3808030085843b0000a080a00803d0d002ee080321151fc019e08072ef00c74081860a2c14036403bae400380803f790036d480341bffe400020800eb7001610803a0821d97001284800e935e00001c08000970c1f08806e080019901ef2c802812288c001a0807735012f8880040800c7775be208032276e6c001201a2e8005a0800cfb0012d48148080028d080047f0089f5002a1acac000122add04006e0388c0020403fd78021c01c300000a5828dc001a088a680004075a50007806f840001208702d700006c80480807a1b000264805a0800aed00bc28802475f03000020809c6500496c804c,
  0x800853046d1880f008001c9013e588016080195b002db480963d49100002044efc001608053fb000ba0803c08009f55929f881d6080094d001b8c8130080082702580c800608009430eac30809e080cfb3000184801c0806e7700d8cc801874abc400381edfac003a0281280110080022d00bb588012082a6910000d48016080011b595d58801804b6d800060d212c0054083f5cb00018c809609a96e3000018808c0830c7f0000d0809a0a18c8700000c81eeccf62000945f0a7801940f83f0000608193310000dc83f00591c400340335f4000207b9c8002e26b02c00200800d2b018bb48030088296300002c802a0354f800ee02409c00b408010e7008a24802c08004a30093f4801690c4200012059d84002003821c003608000c508000ef01ded100104a1c90004e081df1d000234804e082b193000258820008024a1000b9882440810bbf000b1080125fe95c005a,
  0x801915001e88801001c5180006070b9c008c082ac7d0002b480a008002ab00aecc806c08001d308005cb00f09d00c098eaac0038080028103a78c803a095e3800360810187000a448002687778004c080059903741080021c1e3c00820821fbf000a98801a1f1444000a4db38000ae080535d0002dc80d208002b3342780832a08005030dc3148434136634002203dc80000c030a68000e08bd7f300007c8010080019911f4e4800e545c30004c08006a30a60f8809603d53c000e09b83c900001080060c28183000004805a08000a306fd9080940989b41000018807e0808ac700066c808c024c7c005a16c480004611bddc000c02f814000808716b100002c8006085230900004080040801393071f58809207b7c40058080014b03e1cc801a0295f0000a080001f0bcde480240802fc301887c802608052c301389880c0042d5800f008065c500266882d00a947cf0000088180,
  0x8003c70119708008080368f070280802408321190000f8800a0806c5b000aa480201ab1fc00280802ee703339c804e08071ef00235880e67bddfc014e08ae7001e8392ec0052605958c00200801a2308645c80ae095f68014a3b50e4001c4b77f4006234a3c8001660e0ac000c0809f7d0011048014acd98c003610003350d2b508010533c100054080373f000588800c1000067c1c0508036080864100429c80180caac4004a210aa000960800fad023464801c080b0150013ec80a40806bbf002644806c087e4a90000448222031e28003650064405ac08011fb00c0f4805a036520001008000610800223031b01403e21d6b4004e08071f500179880227ef114003808088850002e4801c0de0540066080037705f910801e0a64dc00020cabd0001c17de28002a0816cbb0012e480780804b0b000da4802a07d22000300b66400014,
  0x80003508000430a91a10002c583cc002808035710062f48024083401b00009c801a080b04100319080ba07fb5c03ca08090310125e882880804789006858803c0800ce52433008014080194901a3f8800608006550045dc805e080161b002d90800c16e1f800681eab38001c081a96b000990803862be80002408000fb08001370598b9032e2b281c004864a2bc000c080003b08006490924250012080019198dff08008358f000018a95e30004ed1653c000408004bd1fd8d4805a08041e7000cd8829408008bf005bb0800808096d1000a40842c2a299800160215640048080385701ba8c8026026f60000a06a7040074b8d91400340ac0bc000e7cdba0000408002a13eb218805408054910003908020080028d021ad0800a0802d9d000e7c800e08003df9b0440806653625400a27bc4300012081261900079480460800f2900ac80800c08002ef18e2088020080cd49001628805e0810fd9001d1c816e,
  0x3e264001e028330000a096c0c009610e1b000146c5708009c2fbb7000360c3248d00000481ea029f1004e8adf860000608004cf022c04801608010790fb6e8801a0802921002a7c803c0802a0100297480181391a4001e080345500f430802a0d3fdc0010019f140102072a68007408069b3002890802e38393400d2042db0001808004ff00aec080680800dd30010d08052080016108bf74803608001f301b5a0804a08016bd0010ac801e025e500028019bc00038080118d012ef0808a0800419003af4802a08011d7000f88804c5541f00054ab9a68048608011ef008364815e1128e0005208000c7080015d06b70d001e080033b0082808038645230014a08140210019648078082028100049c80224d3e680032080011952e4f480b8d5f86400ae0844825000228805c0800c4102b4e08030034000006420959800620852e470002bc800a,
  0x8012b50054a080600297e00094080224b030f18801e080092b7aaa8c810a04fbf80018080159b001ac8802a0baa840004080002b3402fc803c08005278352cc80324ed64000281386f0001ed0c11c00de28b5b8004a0800de70ba0dc802ea20738000e31a41c00640801d0903fbf4803c04fb840006896ca0002002b2e00472cef874000805e8ec00342282c4006e89b4080084366b2000060808143001024801004047c001ed2b718003808000d308003ad02285900340838443000060805a0800a7b0079d48026080130d0330e0804601b51c000c080024120c274810a01bc5800fc080038b030d9082146d6998012008002650721c881c2080386f03de3c80a201e300001e02cb5c00260805f650007588022080052903657c801408037ab0006ec808208005d1b0c26880063cb784003203333800120235f400b4,
  0x80161b01e728800c080043f0be0108030262090016615ab6c008602f0180040083bea90000a881fe080063d004af4801a08001e7213b48822e4cc02401c808d1657000034805e1c1940001a0800859049204804216c73800040800eb10a5480800208001b7013d4480b4080840500364c80701dd4bc0048057c3c00080800f950017bc800a8b6f8000301708e0011a0802597035c7c81020800815d48de8800808011a11cb23880f0c19ac801e402d090020a01a01c00080801625008bfc805808007c306930c80020385580088080013902d6788146022d740022082edd100031880f2080050903d48c801808003ad003f94813044d87c00ba0821eab00009080380b95a00040047520000e0801fb5004a8c8060c2d05c00600800199080025101b095012408003d700b214818208037c902945880240eebd0012aa952c4024e080008308001610c028101420883a65000024800e,
  0x8001e7081290801c3913f8006001fea8001404e13000400424b000380883065000080804241e90c007c1a8e3c006e080a4ad00062880b43e0cc00076109464001292fa9000080864a1d000260802a0800a75487664801c10000fb0130bc800608168c10001c88012080202d02b74c800c04eabc000808001f705e7fc805a080a207004798802805cad800800800d790065188022054f84001a0805b7900104080042b15f80042080027705f7e4801803342c004e3f7e18004e0bf07c001e65bad002460800cfb00d044851c08005cb29c82c808a0807f15002808800208022e1003a34804e08f38c5000058800a8a66cc000c08006fd0074048014028ce4000a08d090000e1ac9a4001819bea400287916f4002a080602f00834080e022238001722f98d4004e02a000000c08058c1003c4880561ee344002a,
  0x804031048e6c804e0506c0004e0802d070717dc80460800c5b9b926880020868e1500004c800a06de0000a80800095537c308080085e1000280839b29000420808603fae4002e08003d71f9308804201b92400a40835c5300004480360808d85002a40802a270064017a0aeb073000008804608433c70000cc804e06ad10033e08029ed0d8554812608000d301aca883280959b8001a0639640004100013905dc8480260802531007d508034080130d021d08801211c13c003004d34c002a202a10004a080017501519c80300809b590016fc807608002d7038130800e0803e1d04e664808a2bd7e000880806647002010801a0523c4006a0800509002d7880480841ac1000228803234d09c00340801bc505bbfc809c080149934245c801e9270480036baa59c006e10a8f000d624fd5c01ee0207280558081df2700011880040800a7b545f70806c8c47f80044,
  0xbb2af000220c4fec001a08020ef049c1880945b0fb000623dd7a400043bf4b4039e08cc107000028852002161800327e7cf40094080006d073f8c800218ee28004801c708001c080028d052fb08032080aeb9002704801e080026901d810801e0f00d4001c080033b01476c80481f5dbc00300b778c002007fa5c001c08000e9021bc4806602d5e800020800d0301de64800608007c30e70688028566328003c08007db19749080200806e4500101080283b12400002085bab900019c809c0803a1500251c8012080006108001f3148e21001e05b24400c4081bf230001ec803808173d5000b5481240801ab1002994806c08000650f0e4c80541ae0bc000e10cc88004209f244008a01dd500118d1eb00045e080214907c8948142080125f0818408056080489b000914802a100002f782440800c082d07f0000b8803a142b0c00180d28940014,
  0xf3e70048808000895dc68084a2196014001808009550e6e14800665c100000c0804db10028c8808608010b101e9bc803608009d912e630802a08f85db000014800a0800557879498808c670430007c0bc6b8005a082c52100084c803608015d7036828801e02430c00020609c800304320b8004208515d50003a4804c080f8270006cc80f2080136d0732e880a81781a800cc73c3100120080010d126fd0800a080028102205c86200a9a24003408efb3f0000248048080552b000f9c803c24182400561f252000b80e9f1000300801931131c10800c0817ae90001c8804a072e440028080008908000e504efcd00200be85c00480805d3d0011a4801c0802b2701854c803e40d330004808002cf08005a700fbc1002817cd90004e181ca400960c55380026080280d06a4b480a84298bc00a0081741d0003cc804828a85c000c080173325d8bc802a1901d00050,
  0x31788001a600ee400647b5244003608005a716371080181000017080001d75900100aa387f640010aa2c2c000c08003590ef484802c08004a9005f0c800409534c012804de6c002e065658000e080169305c25480a808009f70031ac802a04ec9800940800c410226808078081dad7000090824e08000e301015c83ac1150ec000808015650ce324823aa8e5a8001254e68c0016080085900e088803097bf180074a98b80009a68a9b4001a95e448001e0b410c009a081a99f0000a880485386f800123df134001807ee7c00482c922c00420801837018330808a094c6c300000c801e080038f366ae08014081d42b000128800ccbf3e0006c0807c49008618801808005ad02a6688024080013902645080520801fb50253148050090d77900001480160805381014ee080c84d85d0001e0db01c001014d45c000c8404a40066,
  0x83215500027c808402d114004e0801f990607c88008080058f00c5f880528e1e14007e08000f1080023b01e2e90084080551b002c10800e080cd570009448274080c34900018c815ebe9ed000a65e935c005041e364001e0800d0315ee2880540800125020aa0803a17cba400123b2788000646a79c003003c804000c2d49a400380832a670003d480520800e7100129080660800a6f0f14f48024d40094001e938fa0003e45e9ec005208000c708004d5041e81004201d22c003c42dbb4001208036e30004e08006080c18d00249c800601b558003e0800eb900f31480ee0800355251610810e0827a570001a480bc01ffb4013c0f906c00ce066508001207820c00422b3de000220a27d400b601f9f004380802c69094e808190080028d02436080084317b000041ca80800a21d2c44000834aadc0010585fe4001e,
  0x800029080028706b301003a080194901a0c4804808002bd007314807236976800c230b56c005e81eb6800385a9ff8000c0801ea1040330801ec012140054094f9c002e1734f001080800061080006d0e2b010072080dc39000d4480720801091003c1880440f1310005a0800463025d8c80ea02ecd80036473fcc00485d0ee400e40800f6b00ae1c8312083ad750000408126080215f00f664804006c3fc0026080b6db00179880041374600018076fb000f0a12e90001808014991c15e0806c08047dd034d2880720806d3900b7248006080132d013b78801e080831b0003fc801818000133569c480120804021020e9880b6078044002803785400245b1f9400da080136901de9082a402c688001208b104000202d860001008083b90003c080260801eef056f24800a0802f510007208002145d84008e08308c3000540800208015cd04c594803c0d120c001c,
  0x81388000120816abd002b7c8058080001f08002e318be7500f022ba14006208001a3080087100c849006a03699c00380831c850008d4801e0826825000de880165facfc001aab6b08001808014cb036668802e0803ebf005754803e080a0f300406080660809bb7001a5c802e0801ad5204fa8805008008bd0047f88046080040f01c5cc80c208d95801982c0fd80520021918000808017b30286b880f4066420002c08225d70009c880240804855000f40804c08006410a2dc8802a2762c4005a663060005608004a904140480ca08136250001e0804808000e913edb080200801c7301c13080b40b3f4df00000880541d78800010d5e8e000bc080b8cd001be88064080024b0334e0801208023f900873c8044029c2c000c0800c9d1a048c802208038050034988486172f740074080392501ada480060fc47800120806f7d0057d4800630c0980036082a9eb000b8c80a60213f000901ecbd00008,
  0x8056170298b0805a081a4dd001af48048080121f00143480120833c0b000078801e08002a51d33dc80480275ac006ec0716000ac1947d8002408006cd002d00800e2540d4002e02c80800020d56f400f0084d89f000274800608000d3192938806ac265a402a8362384043e6105580210d2adc8000a08030d1003aec8090080e2ff000264802408aab4b00006c8006082100d00027080600800fd9002df0802010000177b1030807008018f5003270804412f5f800100800071295e18802a08008f9002bd4802c0800edb5a1a24800408078250004bc8002abe0f0003c08006d300eee8800430e4300012080031301686c801e0243300060080037708f0d080c80c0e20001e6252f4001608000b576b0d88072080281b008904803c08022750383f4804e05a480012c06ca080756080067f115b0c804e137ee0000e38ae9c002881b8ec0038025de40042,
  0x38be340090038a1c004c0801e1704ca94804a081422700031080228bcbfc003e32e9f00012080010d00fc4c83460800a970af8c080ae08014bd09b46c8092469c4000ca044d9c04c2c47c2800fe080048b051434804011ba4c000c0bebcc0002080276d00f490800c0800065051ad88006201ee4002a08042d3019aa8800c5e070000645bca280024300000355c5d0c02a0804eaf0011f4801a1818680054080116f0253408024083a07b00017880a60800a6700762c80fe080091dae239080480808aa300c62080b408000a30b3df8826407fab0003c0f00b8004c08022f70ab06081800800c25042f608200abe260010207ceec001c0801e3d060cfc80664595b800240803ba5005d30806e08012b904b3f48006080160702c4c8803a08008ef038514802a08012cd002fa080121b855c001402170c002e50bb78005402127000260807af900d354800a,
  0x849e010000c08042080024b03174c800e080d14100016080667cfdec01b49184bc03ba08025f706d96880180981a8003c054db0005a0803ad500702c800608001e701e0908014080055d013fa88030080095f001988801e081bfe500019c800a0e21e800205f3b5800ea083319300086c803c08035b7002edc8042426748003c233e70000ad65f3c001a519938000c0806065008cb0814a0800e5d55c15481780804cf3001e2480a208000c70245b8800e2d43ac00ea07c228006608050c90032b48012080fb4d0001888046080004907bd8c82827bb538016a080188f007ff48084080794b0005e4805e1e1200002a082e9670005648086235220011801bc30005a85404c0006080033d2bde5080aa08025ab03d0f480dc07d0dc004a080444b0029308024080002b18e9a8801c01bf90003c08011c3002e08807e080124700be5c801a091d48001205c41c0024,
  0xaa950001e01ad140012d739300018080003d080011b03e901003a12396c0012216c18003e0802309002c3c80641f787400120800b9961ad00800c0800e170076f8806c0386d0000c1c28880066564ef400260726200078080566b029ed080241ec35800e218ad6400ce094aceb000028806608003550e60cc80c40dbe7c001a1de7c0003a0800a5700525c8006080259f0066c0800c08006070054d880da08004433ab41c84c0081d07b0002ac80300832a790003248012049e30000c0803ba7006dc8800c37bb4000540bd6d8007e023afc021288b368000608001756fdb1480400800517c63f6c80b4080575f00ef7c801408065930002d4809c2437f4001605c298003c083c05b00018080800800665013d80807808030d702783080220802a010becd4800e0800c6102c9b080be08000b508001f3048dd5000208142bb000b9081060800d3d01025481e20883f1500002080d0,
  0x8063b30024b8811805b7e80014080006d08001af075df1005e0800af33de78c80b46eb9d4003808228830008d480182fa10400600800209020b0c803a883b1800e606959c00a008dd19500006c80ba8b01e8014436eaf0003801eac0000a080083f05478c800e2ee4900072080232f00381480d014319c0002080285100906881900f98e80006075f3c0036134af0001a08022b707e4ac80240ba563b000004820e080570b016c38836e5aded401381cc3ac015604526000600801e1708e82080f60800a1301332480120800f170030108058080127d0140a0801884663000420ab144000c081918d000e948008047c0c004603af9800020c5c3c0034282744003c08005097be6048030b8a97c00ba0802db5015b4080021bfea4002a0a99dd700000881ec0503b00640080009701f9b0802c036d18001e08bfae900001c8036,
  0x8000a7033aec80500801a1113a5cc802e0802beb0009a880d808080bd012eb8804e1bfe6401f49a794401c079746c0050b9a884001e08002570800713008f49007c02c130003655269c0014bd519400280800a1300266480060800a63b2bfc080060801e0103a1c4804ad324a000b208001a3039a2c8066733cb0004e2324ac00020802cff01e470801c1305780024ca2390004a080048b1af17c804e34efe001560800f250ba994841a0808621000340807e034ebc03ac080092510e4bc80360800059042c008020080028108002ef0119c1001c08002ab013f9880482b5ac8001804c0f8006608054c5004c2c807a2b9598003a047e14000c198324000232cab8009008022030018c8805e0828bc1000984803c0827a370002ac80320809535003c40802a3cd9640022080b3870022988032080512500039480060808ab30028b8804c8ccee0042e0819b23000104801e,
  0x801bd100618c803e0800e75016f30827002197000cc05a4a80046080bbdb000b1c80d20ddc280042080b65700488480501bf4e40076080095500d6c881520800fd1028a8c8040080485b00360c80087bb3ec003c08040eb0060c4801cc65dcc005008017c900aab480ca0801915001b608014083ba250000588034080b22d004050808c080006b05ae08807e080062f96481c803a029e98030e080026919fdd48076080078d02de40806e04af2c000a248cd0001e571f8c0036080526d002d48806c0800829008430803cb0ddf801080803bb700526882240802ba3024f80814201dacc004a29553800960800283018f8c804808002f91a2174807827aa9c002a167b58008e08015290b7c6c8068080013700b6148042080aa710002d8806c0801a23002420801c08000a30800295023b69005a080dbf700012c804e0806e030167b881e2085b60f00017c81ea0802d1d04650080480803b1b003c308014080398000a,
  0x811401003624801208012b9238128801808015910120188044081a70d00113080281568a0001403473800de08010030337b481a21170d8001413f8d0019c34dfb800f2080386f009904823a080138b0029c0824c1b9cb8001c080025f10df10800e09f35c003a165a20008425eb88005a080468b00237c803c0801aa70cd8cc80380c2614001811dafc002229b938000c080aa6b0013b0829627daa4018402817c001408004070c2efc804608001c106de4880129eeefc0074b2648c001c082d7c700005480aa085ef490001d0808a0815a570002bc80ae0802a5f08704080b216e0e4019808003b90b4b7c809808000e91df9bc80161f46d000c608125d100384c8056053698007e080043f19fafc80228f9b08009808013690051b8800a053fac0014c4142c00becfc510005408001bb0085388134081e7430000e0815408046b1002ec88006,
  0x83652300037c803c0801c33000c14801208000ad0a2988804c0800c83001410800201b724001e0800f25033950801694976400f8105d4c0378a374dc00240cd07d7000004800a077478002408006bb087f00805a0ef13c004808013f324105c809602fa90015c080028304120880681707e8000a08005bf8c71a4802c580f240028803fdc00205bd3e4005a08bd31100002880c648677c00d897de04004683de10002408037c90035e880080805243000f68800405f0d0005c88278800100ac3c8005008003f5022e9880120801b8300188c8028c8325c002404c62c001e0804f7500054080d8081a97b0000f08012022dac0446080009509ee60810008007cd01d82083ea083dcaf00003c8026080028708003590290c10060024980006a0801a230390e480680bcb647000004800ace7708003608003050d98e48020080023b0069dc80120802af10010288016,
  0x5339d0001808062e9018a20807a0804c9900125c800c2b975c00a60800dfd254208802007a738021c0801ff314357080760805921000954809808022390141a4818a08f0a000d8080100f3347d0801246ea140146081c6690017808076087b4730000848006a6864800180801273014cb880d8082068300082880149444800016992ba40008027ea4008e08009ad72efe8818805777801cc10000e518fa8080260d217c003a5046c0004a0812c13003b84813e0651d0021c023ac8022602e98c001808002cf00bcdc80321c3448005e0800d8d0ebcd480200801499000c94800401c38c00440800b7b001d1480580800d550e4b4c801802c454004e05c550002008291c700007080880801a8700294080200804aef000700828608341db0005f480483c82140048a4556c02a87c1edc003cc89a0400760800b1517b56080963137c40068,
  0xa17e4000e17380000b808022e5008a9080a81c23c0002a6736740012080074b5a6978804458cac000100800e713d29608026082e303000314803c041d4c001e0801e0b01232080c0080b4f7001420803610fe5c002a5d0ca00072080ff5b0001348006080277f03d6d0800c080013d0931288060084594f0001d881a80800295080031300b5f90300081779d000258807a0ae98c00840800c9d9528948018080383302faf4802a0800c5f776cf8801208c95c0070062cdc012008080c900078c802008036b900116c800a08025bd06d830804802e560001e3d2f9c003e03d318005a082ceab00013c801265d49000e80808e73010bc0808a086438100008481be3bcc300084a8e4b8007cac1b50004a3677ec009c0813d830002a4836408003df202554805c054bec008a6dff30001e06c88c0070081435d0038c4806008002b300899480660800829003c18800c,
  0x8005930258a8819407b9b0005208027b3039bac8002064e68004e082d2890006f4801e0abb3000be08001eb162ccc800c03552c006c08003df04bfb480ae080017b080017f051f49001408000b502c800801e0810d89003c7c801e08924670000b8809a080316108c3c4800ec47998001c432600002c080051b2bee3880060800e3546454c806c0800a8116243c83a802d0d402d00805827004bbc80049c792c003e0810e1d001bd080522b3b0c002a090a28d00001880c208086a700439c8144720d7c0174083992500004c802e01beb80008084d9510002c880880800dff0338b8803011b4e8000c080016f00b430800608026c300cc9c802a0800e1d0029d0800802b7000016b9064c00140802ab90036a4803c080028d60fdfc803008013431499fc805e0802629004ab880541d0cd0002408002f922e0d882700803d850015d88018080011508002cf01ee2901b0080130d011868801a01b1fc00be0800455cd2cd883f6,
  0x2bc29400461f85880044034f700082540654003e080fd99000d7080302c44100162080e56d0034f48052081f8b90003a880060801525036204802c746edc009c08019b500701c83003638a4037e281f50004e082b4470002e480340823c510012b4800208041ab000778801c080871f001ad08020080a021000970804c08486730000788078080002908000f167cfc90032080007f080016f125175001c02649c00200876ae70001048016033ba000d208019790026c4800802680400040801e7100516c800808013ff32e03c813640a388013408001af00d0c08004080e171000b888024080157d1f9050808a045d5c0048080008b01fd4c804413ffb4000a035d300006080044f049e0c8116083389900006880100800c61003c1882400e57e80414087b64300015080020800dd30011448016080122323238080200365c0001008000ad104be08008080014b34777080cc71870800304d76280040,
  0x8007ed003d44803c08002b30062c4801413141c002e05be78006c089984b000030803608132e900075c80300800a971aba1c8012080063d2e8300815e0cf9640022080360700ae0080b4084b0010002e88002080280d09f71c8036753478000a1dc9f4001403d36c0018080145902b21c8052051948004a0831fa30002fc801608010a55102e8800c08004930330c0800207979c0198158ddc00280806703023724800c868a34001808056ad00590480420806a67001a1081204d097000c82d97a00466ca5bc401b07d64b40014085afc00a803e53c00100808cad000864803c10000531a838c802c1802240046019b0000543ac60800060340d4001e080067f7e2a3080360675e40012080015157fa8080141f5298007802bd1800540800257345ec08004a001580056144ecc009a083069d0003a8804a0819de10008248030,
  0x8021e9007f08823c06ded001ae02c1cc00c00800517008ff4800e10f1c800100800cc7002268807408069e3000370811a086864d00004480a8949e04001608003df0247e08014069908007608c1a2900003c80a208197cf000588801401bc20002a0868c4001e8d2e700012080e681000164800c0800b7b79765480646d09a4001a0800101080010d1e9a89003c28000054df8a080be080e48f001a7c830e0806a75000778804c0806673003210804a806e1c00165a47d0008c02af8801f808003294ca84880181f7788001c080028700d5c080620824feb00016480640a1064007461de64005e064bf0005cc1ae58001215404c00400801231000edc80de22bd3800c20807ec0118080033b009c848290080827b003f7480046b5bcc002a0422e800b608010a3019b4c811a0800679004738800a080a5a700135c806c080335f00093c80840802429014bec8078,
  0x8001370d9b84801404126c0004080001f192f848044080039700a24c801e0817a7d0000b88060b9f648002821db48000201cdcc00487cbcc40006825f38017e0806fcd009c54805408009e301ac948024081d95d0003fc801e08571810002d0800808018671448008040080013d064680800c058758009208875c01900f9204011a080119b36da708096861b340026080137b005a2880b208086090063b480560620c80010080326300061880140801fd3000be080780807f13007fd0809008092e700161080ba082a19100008c80ae2683c0043607b1440032080ac5b0003108048080050b00d36080180800b47001c9080100800047b197b0801851aaa0000608005ad582e6480240b63dc00300820d470001ec805031d8cc00280a04ac0078080078d00bb74807a02e6a8014208c2cad00005480ecd76d5c002801dc4c004a080009509f2088064089150700003080e4,
  0x8040b7006af8800608005fb0042cc80200ec8ac006a0801c8b00ca68800cb512b000128e7c34000608003b31666e080308b17c000420800161080026b00bc0500ba09c5cb3000018808c08069df001ed082700802ea50041b0801005f130005aa67424004a01eec8005e08004ff46e96c80d81de224000602e47000063ebfd4001208066cd00f6c0802a25029c00fc08090170012b4806608538c300013880180238f8001877cd18001e0313ec00060801c4b03e880800c0802f81001518806c08001fd010c508108556380004e4f167c008a238470005c061558004008003f1005478801a1002ac00401ff4ac00180afc8c0038059aa40036053c08000608021af0109fc80f60803871000aa0803634dabc001208011d10010f0806a3bbcec002a080073702bae88012081411f00072c86e006f8e4002a02c290000a,
  0x4cfc0001008219650010e080200786a000480803b8900071080e20800071d21be4812c0a7364004e3a8ac8006e0c4814002abcbda80040327fd8001a02d9ec0016080009708003550571090014080586f004ae08030c6e8000072081412f0003dc801e0801a0302e5208012035cfc01363d5cf0018e02eacc03003bb75c018a085fe00056573584000a08002d7036c60802444dbe8001a776c4400d608e25d70000188014080de4d0018708036080150b004ba48024a6942c000a080134901390880121dea940042ccf1e0003c1acbf800980edaa800be080014b080022d01bd15005a0842d9d00016882700b3928003208014b70f622c80184a0ef400820bd1b00056080043f10f2f480d6080154129daf8812e37ce7c017401ba0c0204c69b9c0006081bb810001608132080049d0606bc80840227840016,
  0x8053fb000394801c0800acf10a2a48038161204000a08009ef1ff980804a73ae54002a073178004c23910000c6560ea4000c01a43c00083431ec002e0802225003810801e082a187000c84800e08393350000f8803c08004e100ce6080780802507009e508016080037100f8348032084c6c70000a08040081c98d000660803601989c00b00800f4d00173c818a055a4001bc4e87a8036608001f31f298482820807d1b012f1880960834fa900080480540a47b4002a04ab5000203721900012202eac001e08002a50800355009bf1000c080a0d9000818805839037800140828ac5000640805e082c8730006b480323d9a200036080b37d00098c801608009a9046fc8800e931bdc00180bda19b0000048028080438d005c34800e08001cd2104f0805a080722f0003f4802a93bf0800dc0347d002041801c8033c0865f2900021080c8080003d08000838ffb01002808305510009908038,
  0x8328a900004c8222084def70003b0805e028c1400e6034568002e08020ab00123c8026080848b006700801208099cb0003348058098539b00000c8114080035b006384806c02c2440020080028100805481680a44c400be84d9e000a408002e3021988801e1014440022798c78004e08004bd01d93482060805e210024d08142080f78100201c83980800a7f28150480d208066e300057880b866f85800500800d2b54d1f8802e0801db70029f4800c080eb3900024c80260293d800040802a6d02ca0080142f2d380004080080f6d5b10801e080006b023274807208006f10fbc1080560e0b54000a08056e7002070806808000950800647019ba100b20800059094944802005110c0010023a6c004a4253a805740803dbb0008a080660803551012534802c0800199013bd4803008034d3000814803a080016f01f9c882de080016f08002590ab4350006080026b10f360801808008cb039e30802e0800313109f8c80261261180006,
  0x8027e30008b4803c088e62d00002c800a5d7968001a9c615400660c6a48008e080098f0028748024080322909696c807e0484f80054080052f802f208002080075107f06c803a0812733000228802c08003df018af0800a356994002418495c002008011fb00411480a002a7ec038408008f500a6a4803e080011508001df0e45f10046080387100276c802009389c004e12bcf8003c0800cb3003f10835223cd8400c6080001d07b6608050080015d1e3e80805208009e300366c80c604e390000806b540002a08a1371000064802a0800e570010488088080058f0685f88036476e14009c08005f313a6f48104100002f914804800608012b328abf080ea2dea64013608001f79567908108080099b003a80803208265fd0003ec800c08006a336314c8024080c461000e2480640c52ec003e08002cf81bdc8800a080eb61002c9480b0081c0c3000164801608000d3080035f0511f9014a08020e307d3ac806e0803f3d005bb8817a,
  0x8099e500b7c880ca0474b400266fe3c8000c08002e70242c080480803217005710808e080142f0688ec80420800871050af080140800d03001978801e080f22700085c80369f7340004208009a902371c80540baf4c038a0a0a00061c08008e1002e08803c08011631a00708024080307900a398803ebadf6400580807105000ec4805a080011908002930106f900260203a400160808d9b0060908026d955ec002a080090700ae10804001a7f0000e080085d077a64803609aa08001e03ee9400100806d3f0094bc8036080475d00e1c080600805345032580806e21ce5400640800551006f0c80ae54618000304a11e00086080033d028cf48036080ba7f0013a880469f2484001a0800101080017b038499001205ef8400780800065024e7480d2080134f27b81082a6080085108fda48244a2b304001806d04401a028f8340090080468100c82480221291c8003c0801529008910800e,
  0x82b49500060c801a080017f00e8d0807213ea94000a080160f01a9b881820b29e4020208224f50005d080d2080648d00c504806e4009d0018608026ad06d17480100800119059484806c0800ae50075cc804a29f878012c094640001e081002b000574821cc3443c00302acb14003a2f45e8005044de68002e8bd0dc00120832f9f00031880261c6484001c080020b01b4bc80360935a91000018806008000430986b8808c08094630005308022080008910f47c80de081437b000bd08012a12cec00a8080007f080023302097d051c0801297021dd48056122b28000608062170006a4801e10bc100040081e26b00015080904075b0001808037f7001260800c3625380074080275f01aae0807c0811a4f000888801408039cd00308080a00881d910000c0801e080008308002870a488d0050a675940064080393d0006b4801e0832b030007e080ba0800ae7015324801e711ab00030357e70008c,
  0x4b10a40030080bdb300764480b0080088320f5f480469840a800145920c0001808001cf08002770367d1000c24ca48000a8107a4000e0802263083408806402070000600800c253440408020080195b000e0080420836dcd00004c82f414f4040030084f51d0000a4866611d4d8001c08006b9091650802c2c84d8000c08016930329c0800408007cf0b869880141e6730000403ba180026061bac0054019cc40010080003d0e2194801208a63d5000090801822a5e0002a0811357003abc8056080528101202080b4080010705a938801e0204a4003608002a5006dd0801c080031d00a218803c0818af700012080480803e41000f3080068d327c00320bf36000043374880006080040700ae24800e02a790006a02a9cc000208021c10d78d8805a9fb9fc001008e9bc001a080010d1fe83080406cc090000c059bc800900807e010040f8805a,
  0x37afdc001408042430161fc8034149d3c002010dc840010080445901d40c8032081e17b000e38802a08bc3c500001c837001ac4c000602c748000608122f9002334803808041e702572480302e5704002408016c30019f48126080652f005b48849c2800003c3c090801811c0a0007e1503b4002008001331d4c6480520800907109080801408036af003b688030800f98005a7c9c3c0036080023b088288801e080048100908c806008319f100008c803a115368004815df38001ea60d4c0008080281f0b249c802a0805f950007a8801e38a1e400162f2d7000304632f0008a0800191080024b0b6215009801b544001608046c9000900818207078c014e024120013408abded00002882c808003df00763880a808000c14f2f1880543f4230000e44abd4000408004c7068724801208001c1212a7880807292d800a02d9fa800d808014752681e88042,
  0x8014bd0016508042081ed6d0008ac803c0800d811590b4805408001610f8e74807e0220b0006c4a7348002a070404009e08000f10b6888802a080037308003b300687500ea0802f8304aa80801c029f28000208077f30047e4806a0d4c10003e021404001c080be6f0010a4802a1d1b8800327bc8bc004e1417e800ca0800e7d0016ec85f008fac3900001c80b402e2c40060080029302d724801008058730003b4802c17ddcc00c016097c00be08009c776a1d8803e025c340034392f1c000608006d900778880724751dc0036080118d01ec1881040815cd70002b08040498690003e15721c00880800a810b71748002080587b001f00841808006a1072e7080a80800443059b80818c0800409035f28802602bc6c0048361c9c00180800f2900151c807c4bafd4002a0836b0b0005708044080690d00044880a208004eb00854c807c081721b0000cc80b037d9fc0010,
  0x80060d03570080780800239058a70804e08001337b7164808c0fe74400ac08000d3080010101ec6d005a0803199003930804a0801a7d060b54800a0803f5f009048801e0937bc02d8080a0330028c48100073fbc02ca0800115031ba881680b5638000202d544002208009d91bf930800e088b04b0000a480760801025040e48801e080045503b5ec80500801537000bcc801203d19800180236f800660800ef90167bc8118080052901206c804a0806155003088812408006fbb55900808008004a900740082d408007b5039228802a5bbe3400140800bc301c79c802e08003a926fe808032080358f027a4c807808018d9000ab4800c024df4002a080130d053a4080aecc1444002a0800167086470800a08502ed00003c801e21bc40004ab0a88c000608fde000e808000430dc8f0800608002f94b31bc8038025f64006a0801727010e0084320801e9501b75c82480bc57c00060801ecb0ce300801e08221ef000eb4800a,
  0x8001990800313036e2d003412c7bc0104081d2010009ec84b40802c0f038a2480240c7ac4002a0805b3d004578800639b34c003808008a503038c80060939e0001608098f500d08c802408001a501338c805608006df0874c0802e1c2a14006c587e14019408004c7032c9c802417da24017215697800cc08003012339a0802a08013f300c6b4800ea09390005e080028d09d1f4801a080591b00e540800c03ba3800763866c400320800137080014b00b58900f002525800342283f000480e280000aa1f0954044e08eee4f0000308006080673f0013ec802c080150b08e5d4808814b82400180e7bdc00240800269080055d010d4d00260811fd10009688006083bd2500016480b408003f1010994809c06d18c00cc076b14005a08006a100aee080b421f21800100803d21040d58800c244ec000624da83c000a0806b89001d88803e049b1c00520805ffb0012d88024,
  0x819ab100155480260810c69002528801008c4aa100001880149d3f30001c080029310b858800c0803037006240801a0dd734004608000ef03b100803008002830075608014080a9d9003f28804611055c000c08249fb000294810e08000c5189f488044080d2fb0020f084422437ec0020080049373aa8c80483cd93c004208108170016b8802204cb3c00260800c7302eb0880040522c000322a70e400060807f5b000730803001fb5000660800c2500143c802a08570d7000070805a08007550034cc81860800139222c5082be0204140004126b040018694cbc003c3c11dc0012080058f0083408018020190004a080b8850006ac81308d2f04000608018d9036ff080742500d800c408000e5080023b013ce10104594188015607ee5c005251f7f8000e08001eb081c1c80160800fbb01c9808084081436300082880020819fc900013c800a8416e0006008001c10789608062,
  0x549b2400846046640076080787700052880d46c3730007608000df15dd1c80260803bb902fd688022aacf040026080006d080033d0c1e5900b208052810045cc805608005934cb09881845ed4f005b408074150092c8800aa76acc001408092c3000184802808041590008dc800c08001bb042a4480360809fdf000eb880240b16300042269cc4000e0800a3d005ef08022394d04004a0301e800341467f000320800c116845bc80301044dc00ee0802f27013fb0803e92a76c000c081ac0f001594801843465c005444f75c002e080006504efd880207176b8006469b22001940801d63001ca8818c02b160000a08001af0b4294802a08005cf03fdc8802a9e75c4004a18c2b00042080b2b700032c805a08016af060aa881260c544c000a08147d10003a8800c9f16e00018158a300074060ba80048ce2f580352080059f080071f0028750198,
  0x800dbd292c0080c0084ff9d000080801c081d94500025880720831fc001e081381f0001088006080038b08003a9017f35000208023030006c8801008013372ebd38800c08109c9000d20803e08020ff0013e480307a240c003a6805500312080088300417c8026080155f0a39a0801c20bae80002235144004804e9a400400802291006eac8086080ce8f0005188028aa88d801b6080002f13284c83b4021984002412de6c003242ea08008812b9e8000279337c0066080028d006b9880760814bff0008f480560801273023a80802808006fd020eb0801412f988000a5e343400560804b07004bb880120343ac000c0731b4001804b41c002ab4791800300a8198f0000088054bd908000780288d000660800a6101b34c80182c546c00721c6450016e0806703004514806003d8a400044d07cc0066080011b4833c0804808008cbc51d508062,
  0x8000b308001df1097250034080023900ac74801208010af0133c8800605f79c00f6080035b05400080aa04e5a400281b27fc00ce080c71b000140813608008bfc9174c802cbb06cc050e08341210007208068256c9000521ab68c0030261a5c006008008290079bc814c36c70c000a100004f15522080260651dc00280817c150010bc806e08277370001a8807885f208000a081088b00081c80480800b3f0e400c80020805d5b0056b0801c08003f11db668801893f97800324f66dc005e08085a3001188801a02555c007e080bf710099e8804e080612d000dc4814e0aa8e001200ec220002c34661801da0875dc10000ac84f830c3ac002a0810b7d004990800a082274100006c803008044c90026348116480f70000c080098f009808801c08001df3abea0802c0800d790082e8803a080007f080013d03689500327037300004450fa80054080085f8eaac0801e0376740002,
  0x93ae8008803c9a8000e0c3cf4500000480280802593050934802c022ab40060080036d0546ac803cd6c7ec002a080013936f268802a0800b0300598c806a084090006608010a30dcd34800e08008ad002938804208269bd00035c802a08039830007908024026798000a10c1f4003c6754a4000e55bda0000c08006c521b1b880102a3438003c080f9fd0000f0803e3fb86400283ad1fc01be08005e7870178802a081320b0035d4801216e2500054755db8001c2377b000860804dcf0003c48004022e2400aa08008152964888036a91e3c004214fdc8004216847c01a208012b300291080621be7ac068e1039b00020ab21b0000a08003770800827005245000205d448001e080c51d0028ac8034083204700020480180800035080010f14e26d0006125358007e080283d010af4806801add400060800a7f6f824080720803703008f24806c,
  0x1276b800ea0802ac50b512c800401ac1c01d60d77b004e408007b5014a78812c080055d00c030803608094090004448012080474b002a60801e080d603000ef48008080508302420c80280801f0f003bc4806e080110502b7c8808e08062e9001fec803e080749b0002b08072081454500019c807008534410000b4800e08017270012b0803c5dda48007216df740010cff2ac0134080038f08005b30087f501602de79c01be056d1001b00802afb000670821c080ecc300459881541640100014047f08001e080074f003e2480e8080509f000b348006d27ad0002a080010d08001250160d50038080098f01e0c4800c086abf50000dc800a1b8460001e09531c002cd7c854004008102df000b1c803859b904009008019a905344c800439dc5c008a080018d0286e080126ba624007a64dbd8027408047870288608036082368d000204858e08004b100436880ba02457c000e67a1080018,
  0x1d088007801bfa80072080013703cad4868021f95c0084081645d000eec800a0800185010f6880300857ee3000138802c01d210000c08008f90425a8805e83fab4005408002cf06c81c800608009c7010e48808c099db8b000010800a02570400726c07680002080eadf00079c8012085cddf000110805a0807d75005c8c802804089c00ce08000491005b08082c5292c001803eba400800468ac00d0080034705e13481b220007801ae019af400a20816073000f1880141430b0007c0eaeb800380833ecb0002c8801e0a11140256080011b017b80824e0801c450025348042080116f2307e0801e039f4c003c080188500217c800c08d2851000014803408001a508002dd05ad45000c08000d3090fb4802408005950b4a14800e080127900ae50802218e814002006aa2c00180800b47001e5c80240810e07000a3c8090080b0c001001d664006608006552482088008,
  0x8008bf00444c808c091870500002c804844d14c00ae0575c80022589fec003008002b30c795c815208002a1010d508036086cc7f0000348088080137b1a4a44803657265800120994bc000c13b114008a04882800300800a9f0018a88036065a840026039ee00012cc4564008e0800233120de0804a4d46a4001c134244000c3450b4001e2f49c000307ecae000240800419146d788018080146f0051a8801a0800a4902014c8046136728010e0368dc02167717e0009608005770136a482960cfe9802621eb6dc00aa08003fd5404108040057f90002a2af15c0014080038f13cb1c80de0800fef02246880520aefb40012080111503da1080080416e0003a08043a5000624800208061b5002f0880484b9d28002e08004d530246c803201be08000c0801f51065680803008948ad00002080540800e6b02dbd880d0,
  0x80083303a5d0803a080e963000354800808018d7001144804e032d500034080094f00a488800801b35800240800f0b0037d0803608190c100131c8084080188f0072ec80a20801d6900a358803c08000d308b04081360800e350a6d64817c0800611017bcc857416b0cc000c080243d0313bc80660800b9916677080808bd53000300cb450004203d3fc005e0508b00036080812f000ccc8012080232902bf20800e0f1d44001001d4840032082401f0008c0801208020b905767c800c74113400280802db500083480680800fd9008114808224ab6001529a52bc008e080065b00f42080680806b230179f08036080052700a4548006080183b006f288084080010105fa50801c01b4c8003608033d30006e4809c081d5d50005ac80180800cc71cc2fc800c080015108001e70cb8d50032020c1800220e5f8c005c080707900616c818608004250251c083d218d3e400a008043bd003bdc80060801e490017d0808a,
  0x1d33000643d7a480096080017fb4d23c80a406307c0064142e0c000608000ad3e8e608008080254f000890807208fa16500001c810c080245f06273c81040800d3f012994801c1ae14c002408029f30240e480cc080187d01497c80cc1aa0b402c4080003590090c802608039230064e880180813b8b0010788042d67d0401f60831a7b000348819808005030800727003b2900421fd094008008012bf00ab64802a083527f0000e0802e08008a500e31c804e08246cd00010880560a93240004a5153c001a0df8800054314c38002a0b6fe4003c0800101024a5480dcd17054007a080132d1b902080a804add002624a7b1c01bc0cd0a4004a0807e9d00164080180809c2300067080de0800805be04a4807e080022d08002410195c9018a16a52c027e0802fed023db8806a080169f007cbc8018080028124c2f4800608011450ba64880200bbe680016136404000608b5c00038,
  0x80015b03bf54801208003550e4aa8802a080e383005d74800a08011a1047b2080440802f29005888801008003f1023b98802c14692000885a85b00002080137b1bf724801c0800bdd0406a4804a08092ad000b8080840837f330000688040041f8800e602dc2c00ca5d289800202cb568002e0800883032e44802a085f8310000788048031278000808001eb08004fd015c9900120801345078f1c802a2a535002080817ff900078080da0800dd301153480ae3e345000a2086fc470001e485440800aed002034801201d880005408000ad0276a8801204ae2c0006080017501d95880721160c400140401bc015c080300d00413c8036080a7bf0001888010b59fc8001221f24c002a0800025080046308976100441b3ec800fc036e20006408073e5006e2880180800515687b888060cf9a6800440800eb1004c6080728126a4004c44dda4002a080067f18ef70803608000d30d3cbc801a,
  0x8008f5010308805a080c8ef005874809003a04400060801bd1001de88006084255700032480080892040046080050321cd808030100001708000350b8561001e08004c700b964800e0b19c800460824e650002f4803c082fd5b00017480600895a1900003c821e56363800e20898bc00904a247c00ce7e84c8002814c748001a0801e6d000d54801c5e416c008c070934001c080b0bf00029480140801b370036c48052080015100c0f080ce04aa04002423d7ac00461800011325200802408005d11ffe788300080166d02d828808c03916001c208000c162a4b480540801b4700e93c801c0812a9900021c802c0806ca10009f4807c4f60a4005c08000c707f8dc81f2080010d052390808e0801387066864802c0800eb900ebe480640840f1300026480b008005930b3aec805819d4fc005a0a39b0001e05bee401080a3e3c00d8d38da401ec1189ec006c08005cf1b7df481dc,
  0x806a4b00e2bc805a0800b1b01d70080a2080010115dadc80500801807005da4809a0800f6b089b688024a855e000300800cb3001ec08030129120019e080dfc700423c828e080467b00097881f4093bcf700002080284bdd1002e80801949014e80803c08000b304759880080800287c189c880280800dd500142880540807d530021008062188ac40012239998001808002c5015808801e0573f40010188db4004e1e7a7000841142e8001e53d9b4005008006fb009664800a080008331c8d8800e06871400422452e8003c4db8e0001201ce8c009a0cb118003e0802947001814825e0819b67000370813e0804dd70023bc803c504f34002e0800fa114ac0080500801723010fa0804e0dd7c4022e375938005e080086904d04c80060cb16000cc082aae50002e880240a62c000120bd66c00060813adb0001b08042061e54008a4249680078,
  0x801877019e40809a08015b503126c812e0801d8900a570800a0bd834006232c57800580803983055578805a08607270000b48012080a7c9002b50802a0800c834ce5dc811006fe2c002a0523a8000408005ab026400801e0804be500c5f48072bd7620009e1b9874008a05e5500430080059300e9708018102000008608b4bc001e1600d80036080017f080050900d485003451d17c01dc081a543000104803a08001670346f88032242644006008a421b00007c801c03515400380801a6b009cac80960800ffb1849c0800408032750347b8808a8c9b1400d2080006b02940080780805507000c3080660800269006b4c80660801a7b1d7a9880140759500078080016f01d9e0801008001fd3519c08030381f600056b07eec005808005a703a5248006085d22900004880420801d6300f9fc806c081a27300011480420a69380006080441700066c800e085313b0000b0802a080611b00265c8034,
  0x81abe10003fc806c080048b2af6cc804a742d48008208021e500a3a480c8d1b48400060410d8001e3bb50400280808b0d0019bc802c88198c00060803eef04a818808408b121b000050802837a0a0005a08003970534e480260803b71012ce0842a08027550017648006080079d003840801208063f5002e44800c080004307ac4c8002042100006c081b87500020880ac3a90b00516021fb400600800449a17da480020acde000300825eeb000280806612439c0024080da23007aa48048080098f416fcc802a09a2580078033c68002a01b05c002e184db800680808285011308804e0405a4001e0800bcb08e240802808010f1002190809c080095500f7388036039d2c0006d85dc0003e0800239080026503eabd00540898340082080228707e46880386bb598016208b474057408001c905feec80181ef6240008080112d02a99480160a1f700068,
  0x80013300f2a4802e026958002008001af02f70880422257dc001604c7e801c4691ca000060297740004080018d05000480140813cb50007b480300800be96c46348058080f605000264805c1b96bc0094080bb9700093c80cc6371040422085ba6f0000288300080621d001f2880880800fb311bf38805a08053150006fc80060800161080017f0ac5a9000c0800c77478d708078080050904b300801407e538001c08017f5018420800e13fd3c00400800f472dd6a48032082500900026080040801a6b018dc8806e08001511a5bac802835268c008a0f5028001402ff30002a08009c7006ba4800c657db400820800337008f408026730484001c2cf4fc001e051900005c080048b01d6d8830a2cbcbc001801ff8c003808000250ea2a480c00828927000814800a08072fd00240080785810d000060549cc008604d03800fa08001d308003a90280a501500ac3d40138,
  0x8001a3080022d00b5cd01da0862d7300005880fa09c15c00bc03ff7c000608006b91174d0804c080a10f0030a8803208034c905bbdc802208008f9049fb0800e080068506bb1c853a021200008a433c2400be08010a3073590801e09a11c00200803a03000e74800a026520006c02fc2800360800083045564807e0f0ae0003608003cb03680480080c52c4000a080259d10aa908012d79c4c000e080018d010150801c080a17d000618803c08523570001e080020817ae50001e482c80a4775d00000c80180802f4d002a84803c0800133013c448066075198002c08002e71d5e408040b9bbc0003c080062f038b98800c08071c300af508008081afe7001ca0805208007510022ec83ec0800e3b004ce481f008019b10a63ec803608006bb0a4e6880723d4a6c000c12ddc4002c63bda4001208008e94e8f208030b86000001608038e1018a44809e08028970042b8801e09d364001603cb70003e,
  0x801583105180800e07d7ec00040681cc00b0083f7f10001c482706b19f40064080003d080004f04a37d000e1a97b801680841e7b000058800607c3dc000c08006a307579c800c080026501210480100ee5cc000608005511fda00805a3668c4001e476c70006c8ae0b8001e0fc66c002a16fd580056080bfa100143c80e412c8ec003408003f1005d8485ca080107300139882042236b000a47e170800060817281000184800c0804ac3043364801c01dbec001e432630002008013f3002b70807201f664006008000c510da74803408166a30001bc801a2fa410000a08005ad00753c80660808e01000a5080326046cc00340478d400064a7fa8003e0804609000c448004080013daacb8c804ad8e200003c111f28008808006d90319f8801428d5d000240800f252a8d98801639bdb40074096138700002c80184b4d3c00e4,
  0x80018508001a3013b25003e4634f800128ac0bc0022080109d042e408012080169300495c804e05c700002a08001a501550480b6080008b08003fd08f6c100286b55f0001e0803d1f0031148092703130002a08004cf0034e48016080cc4d0006f0802403db48002a0808a85003e9480721e2eb0018e08281890005d48192080022d041ad0807c17e63803fe0800ddb0033f481b0080a39f0028548010080287501debc806ec65e000004218bc800200f4408000a081c08b00165c803c080010d32e02c801a0800175083a68803a0823225000534801a028b10004c080833300025880323c2f6c00761a31d8005c1687d0005208010fd00131480962485e000121638fc006e0800329191ae080040801bd904f00880500a1578001c0802717080a00803c02fb68006c0800ab50020d080a808010390a7d608518030590002a0801aff06aa0c800a08011d7002e388006066fe4001e,
  0x33210014a085435900005481a408043b50006e48006073188001a080009515674c80403a3fec0030033564005c0a138c0024019ec400280801f9102358c807808128e1000384809008032f3001df4804208001af00b4f08030044c700056c1a554004e2899780042080351d01fb5c806608011ef00615880040802db50901b0801408089cf003a188030ab410800580803161099f48805c07ccc0005a087304000c08000d3080051702488d00540bdc4c00a24663d8012ccbcff0002208005db00a8cc802c080028702b8bc8010b6fb74002608012b30141988006080995300322c80520ba6a807462242e40006a28ea0000a0800ac1073a1c80325191480034080045d165300802a08020b900645c808a08018d70371b880020a343c001c1074e4004e08003f55bbb40800608a177d0000e480120800f4f0419d080800802c2f001310800437bd680072,
  0x6408c004a08047290051a08010080006d7ce0c080840801ebb06e688800612ed2400f2080359b00a528802a08065a5002194801c08000ad080044302ea7d004803dd64002a08011a7004de880320809145002114801006c174008a080065b368640805c0800665002d288022152d240024080093500a71c80a802bfa401d65d970005c4040018004c0664e000780801181012ed0802a088df400480844ae90002ac80500807d8f00457c8028085f74f000054803015eb7400260800679172c30800a08003350076d4804eaa48400060080021d043e0080bc05e7f8000a0811f6f00054c800c0803ee10081e4800608042dd0086108080c7eaf0004808000f10215c080280800cf12ca8d0800213a8ac004608001a502cca0807e08002d7009a8c800c080156b00111c8032080c24d000cf8801c080457f000630803c080eb850015488038080758b005e58801208008f500c4fc80e21be8e004b2080151f001e148076,
  0x8020ef014cfc80641ba80c00500801a2f00907c802e340020007e033a7401fa0264d000666be90c024408005090ab33c800c08007c90d446c804207698001380800fb503fe70803e0886fc008a08005f31b3980819c030678017c28f9d000400800653032790800e0fb38400060809aeb0018c880040800a61021ba08044067b38008a054ee4007007db2c0030ad82cc001a08003290257908018056f2000228e9e840032080205f0a8d888028081828008c5ac6d0029202835c000e085d4330001308010039f30000c080128f002a488026adb1b40084d23bb400160876879000048802402ffd000200de410004c080033b00a998812c91e6600398080011b0ae1d082820800a6f0071d48004024b040014037d3c00122a783800240801949018110805e080c7a50006e4800c0804177005a0c8024,
  0x80052f01a040802c7e6fc8003a70fc5c0038085dd210000bc803c2fc6cc0034080259300a3d4831a04d9b0029e080e0e3000d4480d808017770cfe048008034f9c0046095ffbb0000188002098539300001480d208000711304c0801c08010f12443388014452aa00010224dc0006008006fd007f80802a08162d10001bc806e0c5bd000b208000bf080010d09e8a5003612d98000860299a4000c08b907700001480180945dc0006080004308000530582a10118c9a770013408117d1000878800c08030cb000730818a0808447003e7c80c2081244f000fb880281eaab801be1985ec009c08785c01ce026de8004c080097716ed20801808010254eecd080262441a400cc09bcec013e168c1000460800745005c4c801e5164f8000c03cbd0001a08007cd006f04802202e0980026028c8400e80801a6b067704803c08011ab03426c8042080014b080026b04db21003e,
  0x803ec5038ec8805408017b9023040808008008710370c08034306e58002c0800a8512e00080b408007cd34b928802a0813ea10016e4814a08081a70007d080fc11a818010ec31d0c023a082449f0005d8816e0800e570023248052d9f7880054047d000012080937300039c807e1d1720004202cebc003c0800b2901428c803625144800380807a69012dd8803001eef801360816853002c1c802075975400120809ff5000268801c1e1860000e756ba40004080b939004adc80380bbf519000004806008834bb0000dc80821444980084b892c0000c0802ac5013ae880060820929000c6c803c075fe402100800a1fb73894813208b9e0003c03dcc8029008001f34273b880b808023330d687881a00822fb7000578800a0a925400260806e9f0003f8803c080114508410080244894180006080033b4511a48072080078d2c91b880240802669000c808016080015101a10c808a,
  0xd2d4800f42232f0006208002dd0076b4803060d0c4005a260a9800480407480006080279d0007dc804008695fb0001bc802007549c001208002a5080061700ca19000aaef0fc001e05029800020811629000ea4801c04692c0014080a9bb0001e4802412a8d40022af90c8003e0a95f405aa0812adf0039d8810a1ba33c00160809e5f004b48802408000c5015fc0800201e3ac008a080ff6500026880600800ad93f4928813608005510317c480500bd50bb000004801813f804004c081be17000a5c806808001cf6b4e6c801803f08c001e3bdc680028080043f00718880020800b2d02fda48036089a841000038802808005ad1f30f880fc0800a9703921080300fcf90003e6dd684001256ebb0001e06d88c00be039c4800426c3e04005408021c7000dbc805a506178006e0800239007e3480f408020fb00d5cc800c0800b930043ec80ba,
  0x8001b7080025f027ef500360881c9b0000a8800c080030509fae08024080a6bb000168800808000830280b8805a0800af30438a480340800be900d14c802001c10c000602ae60003c0802975003e988010158c88001a08001a5016d3c800472138c001486e83400d2080035b0980c080600a190000340801f97009528800c08096a700048081260abef40228185d6c002093e2f40256080017b08007510106f9026a56120401da0800581017af0803c5d99a800142240b0004e08001b7080023901d16500040800083080024b0d1605002608050ed006820800c44fa080024080039700938080ca0800191142434801a04368800220811a55001fec8002046010008a06cecc0012080883d0001b880ac08002590086a0803e080385303f784802e080008373d3b880b60ee3ac0016080028d08002d700f571004a4933ac005208001330415c882fc080150b002d4080f40807fcd002a188002034cc400160823e810001088008,
  0x800bcb3d3824805a04f608003804b548000ab845ec0054081ae5100008480021ca7c8005e068f7c006808011a10012a4801804e37400160800aab003510800e08063710002d48040080013906ff3c812208005ab015fd080ba080035f1298fc801801b994006a0bc92801c8082983f000b5880c808146690000f88064342cf0032458f2d8020c08026290be0d0804803a58000780808b0d003d10804083aff0006e080402100038c801010686c002408036310132cc804420857c00220800c61099000800c08058a3000df8802c080d96d000290802808004fda65240803206fc4400720805fa1000b388016026d3c004e0b55f000ba2a9534008c1e1cf400b8087bd51000114858e472f6800067aa24c00180828a47000b1c80c8081b3890004dc80300801fff01d0a481a2038b08008c081ed8d000550802208008210078548036901920001e,
  0x29be9400060800c1102c668806408014cb00b9d08024080058106a998800e08e2f2d00001c8072080510b00bdc8807018433800120703440098080582d01249c80061e0ed8002a080015d00b8548012080049d01f4f0808a080042711e4a48046336ed000f6083d15700006c82120807c49001520804e023e3c00b4170c5c04f277c07800cc05dc2000060809fc1003394800c086410500008c803a44c5980042081193f00275480360820221000138802005d098002808061c7000d98800c0800c41012ab080260807663000f14805402992c002848f9e400260800755015460801240f1b4001c03408c00180803c1700207c8030089e2c004e0809f05002d48801e080085d00ed9c800208001b71972d8804008017f50013c88038d9988800b4080631d001f4083e8080068517e530827602c40c0032b163e0019e0801f39002d3480b2080007f0cf600803801ce70000a,
  0x8025f700c3f0802601d5f40034029d9c00aa080080f002be8801e080aca90009ec804e1375d0001e08016ed19e3c48052080004f047c70800c08007e1007398802a084d2c001e080170f01cab8809e0bd634005a0644a805ec08004a904fbc081e208003017cde54819008000b30800175058e6d00489b028c00480c159c000e0819b350003e0800608024af041c9c802e2735580036080bf87009e04801234fb7800242bef6000242180e8000804d7280012acb37c008a08019b5006890804808024850017c080a22f255c004622b3f00002085918f0000f4802208005f30278e880061d8824002c0878ffb0000a4805408003b3053434807e0800a997f916080ba0801df900361c84d230a2a800fc0800a3d03543082a80806b8700b54080a0080003d8a0c00800c01b348001206974400549efcac00060816f1b0022b0804408021c1000bc88022080018500caa48050,
  0x80011bd101608194a747a800280251b80012180000b4a93f4801e024e2801b62085fc00842a374400200803ed700f9ac8016080309501666880147cc00000420801357010acc8046080020b296df080080800cbb001a608016081028f002904805a6e460000e407606800200801367002648801ea1ffa4000c280bd4001e0804ac5009148808e0800d1302ccc482600256dc00304d489c00181179dc0060080017f14026c817a717148001e080c7e1000be48010081561f000984800605a5a000786b3af0002c04595801000d432800180802b6d003348804e01ca94000608007eb08008050027c1000c3a68a8007208001a500f624802609c9487000008833c08003b36293008442080264b01a52c80360801bbf02df3080180800823c576608038024170005a1233340064080149f000ad4801276545000063eb4ac000e179678001c,
  0x8000a307f80c801a08008db009b00801c080063d0052688060080064905cd18801e0801327025f14810408077ef005a5c805e0800b5d08c4788068080055dbe5e68802e20e9d4034a045088003a081147f000144805c080671902130480280801aa702fbd482b408070f90185e4801e0779c800346ebd4000080800f5300af908024080684500459880ca09a8e4000e263378005a080ac150002ec81369321d80032cf5d340010080048103465c802603b168000408002dd1a64c080440959065000028803a59c04c004827bab4017a083e3b3000240805601c33c016c08e6f1500006c81b0156a44001e0569a0006e08258c016c60d46401fa1d472801741464700052d908e400c80802e5b00158c802e01ef000014072f88003001cf58002a0804a7d001aa4800a0800cc70d22d0800808001af013c00807808018d1012e5080ea081dee7000934802e,
  0x800167080022d00fa6d000a3c562800306e83f800261de96c001203c218002201ed44001e01da7800060811291000b94803c933c5400ae080349101f008802008abe1b00009880880f6a6800180800a495e73e8803c08208e7000f908056d6531c00dc085c3ab0001a480c01000011c14514803c0800ae5003b648066080c917000288802442d1a0003006210000380d2470006c0919780082080139d002154812008006232f090480b608005fb011ae880d804ca7803a220e12400460ebdb800180809b9500067880087641e800229537e4006e0801ad50d007881e67164ac0052080135d1569d8804808003470068588054874f80001a04e76c0090084ee40034080002b08000f1066b3500120805435001320804843a49000f85089a0003608053ab007f3c80f60812143000128800408018d707df4081fa46caa40004080025102a90c8048,
  0x80371b05efbc8008453fdc03ea12b0e0001e08cbcd500001c80220800cf10215a080ba0800481009d5c8012080020b0d9ea8805a08004637d5ac4803c08017e90246b480240763ec00140800a490066dc802e092eb000120815dff0031a4800c08005f3099b948050081944015044eb3400f00802947005c6c809a46ab8000121451ac004e1d7cc00012a0a55c0042080e1d10021a88044080abd30003b080586406e0001808004c1432f3080241df628003008fe3800200800de706c9f88004404dc0003633089400540863af700006c8048080025908005a70067a5008c0cafe79000004809a08e3b00056080a6d5000ebc801208009f53f4700803a54c0cc005a48c948006e0387d402c408003350085e4839c08006170066f4807808025f70050cc80780812faf00030480f60233b0002e044c7c002408008dd3ca26c80b6032ba000100801edd001bc0801a,
  0x76808002e0800c25017e2c80188c466c0048080009503b004804206d30800f8a3574800520803bf5032514805a2f8140002c2eb6c800ba08007eb040ccc807c11e6ec000e08000e547c6208004081d680024292470000608000832a7d34803803c5b4005e080013d0190f88006aa894400ae6a2630001e089ff401b608331b50001c881f2080020900740481160201c8006622e0d4047810caf4009c0510540078a902cc000e082cf17000868810201b1dc00309a246400340801d39026c7c800c080415901c704801a0801999010d60802a0a225c00a812d5f40016080017b1b8bb0801a08027af0005e4803c032df40042a04fe0000408004450047e8808c0802c09001480804608004a36027fc807a080739f00280081a27a7954031a08035dd0794d8809608006a10047fc807e87056000220bc634000c,
  0x8050350002dc801e08001c1454a888014082914d000a30800a1ceb7c003c09c057d00000c8050081cdad00016c80101d24c40020080127103baec801603cd38003c080002f09c4e08024080268100112880540802ccb023c7080f65875a4005c081314d0024a4806c083edb300013c80e20800611060ff085a0080848b002250806c3effb800200b5ad800ae220d2400e20803aa9042ac8808a0800fbb0ef9c480f60804e1d004ea88006094f8c000e080909d00d310808e0800f311db62c80260c71a800100808f23002928806e0805fe700c764801c0af284001a0801d090ea680802a1bbb9c003c0eb334001c08002c5017454801a08022f7003058804c080571f001d1080320800059059a7480360801b25197e60803a22edbc008004be2400c00813d150006dc81d49d51fc0054080549100b584826a0815391001e98806003bc4801ce086f8f5000064804021ac5c004e080009d06def08014,
  0x320e58004641666400c808849bb00001c805a08039bb01f46880e808013d9000dc880180801e71001938801e15be5c00143ac1e400460808699000288814001a5d800fc700c10018608018370010f4805a0801bef001090845608029750b91a4808e0457c8001e05703c007e92f4300048035e80004832f5b0001e0808ad700ed2480ec01cb8c001808003f113f06c805808001d38486f4800208070790139d8800a0802a1d0c59c480f63be3c800240800233008310819e08089ff00045c8006080015100aa88802608313d300040c801e08000c702ff2080464f1ea4001e080044f00ec28808c0801127029b0080425f3a44000c028b2c001201eac00064080146b0010388434080701f00d010804010000833e03d0807a0800cc707c81c81a80800af1514e0c810a080010708004fd0156090018080139f0549f88054860c200006084547b000074801c0736ec005c0800b2301ced48058,
  0x80868700eb80800640bd2c002c080ac7f00025c8034080bef90051b48044081267d00012480280800167db18248048080087100219c800e08001990185f0801e0806c6700040c802e1b9af8006e08017f5003cc48090080356f00268c80960803edb000830807c080017b152568818605d9cc00140801ec10060c480060800a7bb816a880160800049049d7c8050080430f00094c81920803c010034e8804e10d8e4019008005d512555c812e3db470000608017e900c8e480540802d1f002884803a08016eb003138805408000592cb7a080180884395000090807a080843b00085c8030082f62700070c83720801bd9039a58801c08004bd09a440802c08040bd000428800c07b410004c08041ef001428804e3c6cb4005a08199f9001de880720802a4f03bd3c807e0807603001e1880060a6d0400560800377066ad0801208014cb00103c80100402fc003c7a639400120807ca3004d70800c0803263000a68801a0804bf100355c805e0279d80170,
  0x685300022082bf81000a5c80322b6b98003408005773b4480805a24d1dc018e080029300ef3082b61341e401ac0805c7500132480ee03cc9000b408002c51ad19880200801b7f0197088028080003d07ce4880260b26b4007e08000c72cb750800608159c001c08012c100d35c805c0834d3b00024480e808012d10024b4806c08038c9000ec481ce2d4e9000140801517001b88800a0884c4000c08030850080f480120801cb7069cd8801408349930000b0802a2f46d400580834b83000054810a08001d36ca108801e19c4ec001608014b713911080620bc04b700000480781ecd4c005a080132d0346a880f40800ac1171de08038080089f0113b0806010fd3001ae08060e90005c480140df054000a135c480024080026900da708078818ee0036668f394026a08000172abb8080500800e4b1133e08048059dd0007210fd3c0042080da8d000578803008005cf08005db006d790004,
  0xa3517400620b6a523000008801612159c000c080016f0158f480060282480054080075500369080da08179bf0000dc849c080152b00954c824c080079d06b85c811a080fd51003408802a0eb98c0002080835700aba08018021a90003404fa88005002d6b800282b2f7800482acd980114080119b0648608032082fac70002a48096080006b02885080540802597000c98802a08002930989fc8022080062b003270801a0806c2b00122c800607f2b00016c1d394000608002f5d511e8802a02d3fc002008003f500727c82d604002802ca446d7402460801c13010c588102086037300002c803a0800035080075704920100180800fd10010b0803c0802c8700523880240803d1b00e5b08012041bec00360800335041b80805008002650106a0801608002dd010dac804a8055e00022081d43d0001ec80080808ddf0008d48076082929700072080ce1a4acc00360807b8b0004188004080011508002e701a5510020,
  0x809cf1002840805e061b540014081489f0025ac8034082bee3000534801201aaf0003c0804f6d0041588044080004f12b29080460800c25254ff480020821d510011c08024095e280046c860c4007e080038f009990808c913af80006bd8abc0004080ab11000234803808002ef08004eb00a0b5001802426c015c08072c7003ecc811a083cc801120800eb7042a14814002018c061204d47000100800125188070814608079d50004f4801017550c001208000c51e1800800e0726ec0048080194900ff44802e08017410315d88062080079f2eac6c8010080201b010794804e080af75006df880240800ffb020730801408010910014a8804c080065b257c10801a0808cb100e54c800c08009c705c9ec8028080045d0682ec804e080173304012880360856fbf00006c8026080836f000380801c08014990116e8800c19f65000560801343004dfc803c10855c00100800d0300537c802408000970a1b4480365b2be80006,
  0x800133080092300d41500b4054ddc01b0085179700007c80760a366800d20800d790171b4806c08018ad0708b4804408f27bb00002c801e0802a2f00d17880060246c400360803e11022ea080609325a0000ad252d400262059c0002e0852f6d00035480060337f8008c0801e0b0064c081a808002bd0789f0852e0c4e84002c2f549c002208138950030a8802a08001e70155ac812c080062301af9480b00806f65001054801808032c9007f7c80be31b0c0001804593000661fded4006c0231e400480800a3d00288c800e0800a9f0059c0801e08027170acd5480720800c9d27332080361354e40012080b345007d508034083ef2d0000a88038037318001809ab68003c1e37700138080087147212080c608001c900a9fc82a6bdfcb8056e08011a52129c4804a08002772a5c78803c7cf460000408039e5002958802c0801a0300880080281dc850003008007134d2bf08008,
  0x800a9700f6e4805c04836400b25780400024080826f0012a880381cea58001c33399000a27f29fc000808004554ff28c800c1ba594003c08034d300dc64801c239c4c000202c0b00144087261d0001a880220800593105264805a3494100050080ab730015508048c84b000076080078dd136048360865fd402a056193c001e08003d1006a08801408026ad02e990800604c1bc0012699c8000a60800713002f0480800fc37c0154045edc003808c0ffb00005c80a0080064178b88c801a09b768000a11c7b4000e2e1e880018082e62500027880960802c5700753480e2083032f0002e8810a2d20ec043c01ec2400243cd704002608c418700003880060804c61005854811e080015b0c8490804e14fbec0038083c5bd0001e48004085ffdd00009c80300530ac000c02b404000c0264cc003c1d2fd40044,
  0x800e1700fb58801e0807cd50004a480260839e6b000190800408018d71a7a38803205312c003015af6c003408049b5001764803008058d3000b94801a5799680082080097135a6b4801a300790004602397c001808010fd1fd10c803c4ce24c0038043b640094081bc7700011480d4081e3c01de080035b012540830c8cf1d80218081eba7000098823eb78ebc002a1917780042927cb40008080060d0233ec80040aae96500000c80120a4ad800a80802531002e98800208286eb000dfc800a080007118ee80802c0802b4b00065880060866b40016080202700111080260800d3d0296e480540805df10048048010080007f24ca5c805c03379400163db5e8001e080427300b66480861f543000cc0807e2b000f5883fa080055189e20c820608001b10b6ab88160080042d00dae8804ac1c06c0022080650b0019808014088aa80034080001708004270ebd71404a86186c0040,
  0x80033508004630082e1000e0c65a4004802667400a008012410099fc80a20800683026b508078200000751c540802608005a702446480a0059a9c002a080166d22c1a0808c08bfcab000098805808007bb00f9d880200427d8006c04a38000184ece90001e07fb2c0018080bac100055c8028452c7c006e387f2801061c87d401b0099a74066e09cdc690000108060073810001c080399b000a68800242ffac00221000053197010800c080143b0070f8816208b26c004e062e3800200802807000908801e08221a10001c48006184390002a08087710075d4802e0800397115680802c0829d1d000058803410a1c0003803fd90001c0800b93002028800c08000e5bc70008002224044017a080059901a51881c6befd0400500742b401f20813d81000538854408000c70800257015bd1003e5f95ac0042280310002e08008ad2adc8c804a0896800004,
  0x8b198010c0816fc90000f082e2080092f060bac81ce035f700032080673100baa4804e231bb0001e080088306bce48082bf9f1000680806073018680800a080524b0004d4801e08009256b57d080382a9140000650926c002e08013490236b8821c080015b0ad52083182b61700038081e36d000080800c0803ed7002a58803435760000140801e95032bd8800c16dcc0003a049f44001a080393d029878801608010a301476c83860873dad000160800a5b82dc0006081e3590000c080320dd6840034081b64f0000b4802608000b30390288040c11f28003c05c0100020081395d0039508030417d3000420800e2f00154c800a080289f020b38803e08050ed003df4805209babe500001880420800b5d004b6c803208000b5097ed0800c080012508002d701ec09004808010a50061788334080062b005160805099d240034e150634003608008717acf688028cb93e8000c81e9100078,
  0x8002dd02721c80180801a93027534804259e05000900800071080015b04c29100c00535b0000e0cd4a010000048048a28014030001c154000a354270001e08025bd00804c80060803d9d0008b8800e0824d9100023c807834f78c019208001bb080025f00b5190118088e7bd00007880e00e83b80348d6aae8005e763bcc00980835fad00044c8046080723b00438080300805c330016e0802a184584000801df0c0034080068300c6848066080247d000a68808a080051725b9e480020800151074bf080108c913000060800c5b005e5c8054c0d8e40024092e4b900000c80a8088224001a07c070008e0a7f94003c082fec300012c80263d5a1000840800c9592c548812008016132c5eb880ae08003d1010024812008255eb000244800a0802b8d005c588090080011908005d100eb39003c281b20003c0800a810a3488801408000ef080028d02efc100a605166c000c0610ec001a0801b910013788090,
  0x8008bf0633048280107acc015e21d2a00004019e480038054bf8009a98ab640024497e440026080026905b7e080840800cf10012b880ea0809c5f0002cc802a080f4a3000190801c0800509005fe880180a2408002a08008e10803ac805608052610007a8817a080072700801482b226aa90004008d3f0003e080fe4d001294801c08009c7006654807e6d4c4000fc0801159000d98821e0814ec700036481480800ae70021fc81b60812adb0001b080240800f5b01def8801a3f4c4c004e08012970109488010080fcb5005c28801a032bf4008ebc005800243059400024046428001408007db399350803c08099c700d0888024080006708001f3100271004840f580003c582e980288080011500f3e880b247b974017c0802d1d03a9fc803c0814219002aac80100fa9a4004e0acf98004408021a1003f20803c062818005a190fdc002208005d500a4708036,
  0x57d9cc000a08023f90132a880060803b7100102c807808023b10006cc80840831bfd00006c80aa0c3650001e0a957c001608009590094f880ba080024b06b97c801808004190337ec80540c654c002c080561700377c80c4080035f08003a1009925005608006a3005a70804208001df00c224817208001f30152e8830003eb08032601a71c003a1481580042080404500930c80180804d81000ef48020035fec003c2731f4005e250f20001e0800397018a4480141e6524001e08024c5099380800c0807883000938800c031810004804f34000300809ac70005e0804e0802f0b0044fc805208007bb00bee0800204a0bc0054083604300007c804c08006d300f114804a0808af500081880104f65d8005008012cd0029988238095affd000018801a080055d00a1bc81060820429001068823a08003c7730e9c81a6112ce800240800aa912dc30802e080f4af002fac803c080166f00824480140802ec30006d4803c,
  0x82cccb0002cc80420800b290027088142084a9590002948080022db4012402d83400b6080074f015bc0804e080023301ab9480b20801ab10018c080240812319000b88800e0ef1940066083a27f000230809004c0f000d25bf21c00d007382401ec07569c001808006cd02543480b622058800ae107be40004080138700537c821c0496bc0054080038b7359b4804408003cb01895c80401a64fc007e080405d0199b08050080070939c790813e187c7c0204080a9a3001a248004080149f0b66c48024026634000808522e50000ec804e08020c301301080300276d0002408000f10e5ac8803c047cb00028080007f08001cf02b921002c0800c73001e98801012b598006c080058f002cd080320f80bc049e1b4570010e0800ac11378b4804c08001c98deab4800c1f416c006c08003b300dc14802a02cc280008a42298003c0813d0002a1644ac00c0,
  0x810585002940803c080045d041d488018093948004a1d498c00065b39280082080d45f00033c810a4f4b60018a0756240024080000d162024803e02fa3800a2040aa400a803658c03b20800f6b0307b0815607b2dc00680859153000074801208053db000490801c2c323800aa0800599099f3480b20800761089280801a080544100099480121ec2f80078080032b030ec8804c0809ea1000ea08036080090518c2648048080280d01effc802403cb0401580849f8d00037c811824987c0036088bc6700003080aa01de04005e0811ff9001500801a09550402528d6f3801e6080266f0275e481b40804681043674801a08003fd18c7c0805a037c1c0004019a0400122e70a0001ec06b0400f00c7a3400f017c9340012080ba41000b408008438a10000c080115f0ec338801c07fb60001a08006171c434481780800abd0023dc8020,
  0x83874000300844053000420800208098b90017fc80400801a87001944800e08393bf0001c0807e0dfc9c000a080c15b000450800601cb24001e0800cf1004c68802a12b46c001e4fca880024080065b140fd0800261351400640b8d1c003e18e378004608023f302daa4801e08001bb033a80800608109790001148084360894003208000ef08b7188034afc3200084080059f2e0d28801408087850103d0807208033a102fa04809c08003add758a480f0080020b01bcac805a08c85a3000040852c22582800500885073000038828656181c015220f608002a9232c400101ad3e4008c0805deb00777480160800eed001ce08030100001317e800803c035778001e08072cd007c74800e56b2500028080139f0083a080249ed2e8005405eef00006189e1c001e08004490c66d8801e08003b902b2b4802c33f6c4002e0534a8003601e5c40006,
  0x661a800068aff8c009a89a768000cbc1ba000c6080010dcb7d8c812208012b502407084602314b00020080f6790019f08012080009d061dfc801808006d307241c80fc0802d07032984801208533f3000160801c08456c5000438808c0801051007990800c08044ab01d7e880a6082fa1f0001ec806e08858bf0000708042028c7c007804ca0c001008001b10499bc80141b06ac0028081d1bb0010a48020083b9a100016c8034080130d023c34808c082c773000644801208098c3000ee0801e1a44f4001c7ad30c002c080db9100037481180800a931fd3648006080012501f9c8802c04fe400010080000b3ece20801e364a3400900800b93001a348006282af8003001e738000208eb44500001480fc09439c016863ba44060602de800006080037100b0cc801e0afd9800460802cef05cdb48036080e6e9002640801e0802fed03723c810208009a309b40080840800be916f098809c,
  0x805c7700094080420828c8b00051480ae08742f1000020807208005bfc18a94804608018770025b080060800acf0b358c801a0800f4d244af0802208062ad00233480a8079f74002a0804e05000a98801a080064702fd14803c29a02c008403d204017e0498a801ee0820e610002548060080872b0006ec80d0080040f029094803008006c5c5b9bc80120849c5700019880020804273001a2c80a208068030012b08052d8e69400140801c550028c480be03277803260804f2d023104810e080037700b7208154080015d7bd8d88008080028108003b900749900040800d0f001620802a27752400060800239009240808c549548001208018430c2bc4807058ebac000207426000340801a930036488008080903100053882f808001fd02392880b644ecdc002e238110002a3b7bf4001203973800cc080341b00dda0803c0805d1900f1c880b4080002b216300801a0abe14003a2d59b8002c01c6000024,
  0x8b662900001c80180800067080007f0369a5002e080061f002d48800c080028d052530801225b5f4001e685050001431c3a8002e0800805001e848006080295d00a140808608657a300016c800605cfa800e404a720000608003d700de7480ea08001b108002e3017f0100040ea468000c080071f059160800608026650bdeac81267f9758003cd7559001ca36a9cc044e080042701b2a081e6080b40b009984802a08031ed097bc0803c080035f004ff8800c038d90004a080413f002efc800a0801b6500a2188002084409f000064801837d54c005a08021c70020208024c106d8008e58d01c001a0802f45005138801e080013701276c800a63a788003e0ee87c001cb7e24400864f6508002e080fa4300545481220800a9922b088819c08000678dac2081ec08002c5041cb8816e080fb7d000204800e08002a108003fb00de1100460802f57000534804208006d900a5c0803808f4cff00001080b20803a31000e048296,
  0x80045d5185a08022157b3c003c08020e3004ecc800e08067190006888024080176303a10080dc0800283027e88800e05a254009c0809a8b000a84803603ba68004608009ef0e820c803008007c900855c802008016db021c44804c08004a3c0afa4824801e2b401ba080020b027e40827e0b6c5c007eb393d800dc02f7900038a24420003a0800469039eac80127ca8f8001e0230dc0030106adc008404761c01701b8894001608140f3001d88804a0ade5400060800f67004ad88018080153703a0588078965638000aa9e9b400420803119001e008012d786bc002a1cb678000e01c8ec004e4ef2b0002808003a9364f8080380ab37000284c6ec003d408000b308002ab0ae4d9015a27c114008c08008dd00a79c800609254000180304f000820803b4500180c80c23b6c18028e53c34400dc12ce3400b0,
  0x8011c5006be08028080226300b1f0800c0afab8007217718c0024080170f269cdc80421000053a7032880c80800f433bf948816008246410003a880200a64f83000008811202a36c01b20800e9b002810806c080095502ae6880a00800047080004f198f49003c8a8220001e089d9c30000b48018080078d0238a48054667c8c0092084b4df00006880580bc35802cc08109750014e080ba08077ad001994802423eb8c0064072dbc005c08021b5000c34800a0d7070000c08000ad0a3c6880260233bc002a0842480018a1a4e800f40800f0d07704080c608000650b601c801e080040f08007eb0047b9008607c4cc001064eb640062d09d080048081a8f700057880b8354618001255605c028204f7a00438080b47700bc108014080079f01d78880d2080444b02a2fc801e080dee30010d8803a9a54ec0008080059505b93c804607591800504c0108001801a9f800b4,
  0x7875ec029208002f970bb8880ae0832e7500015c8102080954b001c08816e080357700261c80540806e7b00036c800822fcf40030bc4fa40048023834000c0803847001f4c801e080008907a330804c0801b83011f88805014a038000c080043f0057808036080238f004d0c809c01ab1c036408080230015fc807a0801ecb002260802a08007271af27c804208083b10043e88016083bbd30001a4801824c2ac0050080cf3b00506c820223b3f8001808041b7001368806e0cb867b0000048042083cd7b0000f8800408007610158d0800208001e728dcfc8148025a64005c1373d4011e083ff55000078813408023ef022dc080280932323000030800ea2e42c0154080463901e3cc801405126c013c080210d0124a482e4080bb4b0082f480461ed9c800060801d53012cfc801e01a670002c08e9981000038809c08356ad0002208094a69ae8009e08006cd06b7ec8156080116f000e308102266d1c0156,
  0x8021fb02362880c837a72800660802a8b00058c801805eda4002e0800869002b20800c3d51980038080c56f00047880787a0df801aa02f71400ea056bc00186080062f00e2e4831608023e3086568802408f7c000781c6530000608003df00477c804a03b3f000a608241730001a48108084227d00009c803208003f53ef1d0802241ff1c003e08000b3507fd0808e4c93a4003e08006cd00c458803abaf35400060956181000018805008001b11296688004080535d021a50802622bb2c00588b7574033e0800137036b6880241724500208028b60000e18b90c005e08002239361f88024d7f70002f4083cef500004880740601d00090059750003608010bb096944800a08007090039f0800e080002b072ddc801c080051703339c8062080039708004ff0105f900100cd338008acd002c003c0800ae509c09c801e7378b00002031a440030,
  0x800a7509793480b4025f7c00882bb0240030083c17500006c805c050d5c00580801d711b3bc4802403930c0068984ac400066ee2d000049509b800200801c2b00291880b40b37e0000a08002cf082104803c080015b1d8fbc803632db58000606acd4001208008dd03f618801409b467f00001080f00840fc70000b0804c0804627018d6880ba0800a31002f94801223304000363601bc00260b2fe8007008003710206b8800265839c002e080116f01a658805c08033cb001c9080fa0818e8f0001bc804e069f0003382cc650002e08010f1003a5c800e987e78009022b388001810de28038e03d04401d4357dd400320800511284f60801602861400260800b23861118809401e600001a080774b00077c807c0800d3f00aaf4800e02595800340800133ccff9080900801565060390804a0800d1359852c8016080106920a4508054,
  0x8000f1054a088060049728001eb92fbc004e04b630001403d7d8000a4214dc000c080b0530004ec800e02fa20004c080004f02e51880d2080058f38241c804a09cef7d000010804c08049b5000438807a080025101e344844208313150000c08030080008908003050410a1000c082a84d000b288096080667300060c801408023dd000ae4805813430401f419d8f40166816db000061d337c008003d4840010025fec005a0800859006c90800e080037700618480100361ec003e07d9d800160d5e04000c080166d00114c801e0826dc10000a8800e082dfbf0004b4811a0800b294d2ad88036148f0400040801e17107754802c0bd8cc0070084377100014480140832f9f0000ac80a608001eb08003a901498900020800557002b4c8186080af09000c288240c4fbe8007c0ec8800410041ae00058080044501c2f0801e08021a102169c8084979efc004e0397b0000e,
  0x801a0503efac80420801b47001368803208002e74a7bd4803a08003550419a0804e0800f07034cec803e0802a6b001358804c0800481004f508002be2c740012050408011206df8c015c08000e508001d3013e0d047c02d14c001608006bb2ba958807218ef1c00382154bc009608025e103158880180810b550006f882e808005e708007cd0034b90036159cc4002820d00c008c109d24000a08b0d6b000060802a0801aff000d148018080e8a9000eac801e0298e0002c08000bf08003970571790066c49ae4004c08002a108002f902178d001e080919900dcc880c60801d3900612c802008012cd001504804e080006d08001cd02d041001802ad90003a0abaa400c808117ad000bcc8082080018d0ebfc88002062aec070008002092160fc801208009050161a080b4080051b370f98808c4f8be0003c3a8de80006a389040084739ccc00344f740c000c080fb1b001b248042084b4870000f0800e1095bc0046,
  0x2a2100078080077943b2a0800222ed1c004608005ab009870802408182710000d8800c6900f0002c070d3800ba0800277ad9fe480ca08000650254108074021838004019c3f80056083cd370000948066080276b04b7308030080033d0303d080a608021f5016c1484b080d6fc0008040ef4004808000fb3a9ba4801852a50c00160800aab0c352880680811d83001c188036082b47500005c81ae15c510012e15ad24000a08003fd0050a0801e0806ff7000ce4802c0800b659f98ec8006082dff700064080ae0803fdd01f37c80040800035080009513c53d00780a7ae2300000c803839b554006a080014b1fdf88802a084a0e9000144800808029d700062c801c0800dab06b84480560800f6700ac6081b45a25f803d4080010771c5f081440a90e800780807f5b0013a8800408000fb0396f080860800f4f003c34801208072b300046080189c2a1000100805ed90002d0804411d368021408283450001e08012,
  0x8000b30838508002080075500c45480ae0802bf30b89f0817a08000e3071dec84080cd0a0b0000048042b5bc8800040d1be0003c08017e10063a880f84244f8002a080c5c3001354801e1c2068006a0452040086080a2af00180881bc080306700169080160801499067854813e080035b006a988018080023b149a7880b4080f377000e7080268b6b2c004e031f780022117ce40032607a800010129060018c07dc8800da08005db33d9b480c608004e10a368881c0080687100d3988054476ca00008080443b036010810208023ad071e64801601b12000aa13728400340803419062d24801e080b1a90001f8801e080d55f00015c8042080215f000c48802408002094fc56080680808b5d004370807eb5762c00c60802dc50038a8800608016a90c32ec80ae0800b470027a081000806539004aa0804808013ff029e508134080062b10ad08807001d088018808003fb1998c8806a08012290091bc820a,
  0x8002cf18d19880180804c1b0226e8800a080669b00149480265590480066937f8401a21000025611988844c0db89000a2a746f4011e4227f000fe5cab8c0010080029302583c804e06820800140281b0001808fc2000120803f91001b948048080010702e6ac803a01a568004e255a8c011c0802ddf0b10f4810c08022250013748036080059f0a57e08008387730003a08003e50d17cc80660806f9d001f5080080801511001f40801e083bf1d00008c805a08b76d700005080704cd190051c20b4580186074b44006c08d6b400420808189000510800e715f5400360800b110ba7188034cb8320009e03a93c002829ecd4003e08002830571d8800609d7b4d00001480040801a2100116480680aa02c005a0800d3f002240801e0802f510009f48004336cfc00320eff98002e42117c001a481f28007202b6b4000a,
  0x801af301f3ec81d00804cf10008cc809a027ed0000604a7b400080800a5705000c80280800bfb006ce48048080033d0056648024756084011a08161050001f882180804d9500698882e8019ce8001c080004f1368c0801202034c00320b71a8008408001670aaff080460805b87002d3c80684faeb4006c16a6e401020803d9d03f1d8809408092c500213080483c99c0001e0800f0b0205bc804a2e7e10000a877e0c006c0811fff00068480300800529031ca480360800b9347b84880b008018d103fcc8815608004eb20b38482c404f7a400160803e330005b88030080001708007c30fc829002a081092b0005f4802004823c0004353a3c001808000ef4edb3c80a8080021d0d5cb4806201fc2802441782f0007a0801a1102cd94801608003d10126f0804808000c1080078d02040100a8082deff000090809c080317f0127f880de026b74002c462cf40054a9bd7c000c0b6bac001e,
  0x80039733e4dc82260810a75002928816e08003fd034ddc8152080024b0b69d8800c0800065080007159e07100ee08361610000cc805a77a360014c350ae8007c053010006e08011ef00676480e40800053080005908a2cd0082623c88002a0800241080044500735d000e0d9ca80034080033d068970803e0809c01005b94803c357584001e46b320009c0800fa30b0ca880d6080dfa30001d48060080a74d00132c800e3541a0004e37d7140058d45b6c014c080b08d0001cc816c3f0a8c0578082daf300007480040801f1b04907480a408342d900005c80127a774000281e13b000020800043039acc801c057abc002c0e98b400420940deb0000288012080193302271480400614ac00241398e4000c0817693000fb4804e0801a6b007128800208123d30042a4803a0804cf3002f40813a0802e3700ea04805a094da8003a08085ff00506480200bbf95f000004805a03a91000481e3860002e,
  0x814d31000ec480f2085c9150001e88196115efc00560490300006080188f182b1c801c0809af7004194800c087680d00003c801e165cd80002080aa3b000d0480100800a8100b394804208004bd003ab080680816f3900010080f411cec800ce01ab24000404023c001208005e700cb708090085dc8f00027081e849aea000ee0805c33000384806c08006a30253d4805c08002efb1fc74805a080269f0080c0807608023290155ac80ae07882801220a177c0046081fc8700010880320806c050022ac803c084059500055480300805e31002c24805a08017f30288e8803c08004c7037dc080a0081a7a9000780800208023bf0344d480280800c730020dc838c025184000408009d902316c8026090140000a0858fff00006c80086747c4007208155110019e88012083f6c70000448042107950000a08017f50260c4800c17532c00780801fbb0423248152091310000a080391d005d24801a080098f0c4348805a,
  0x80241700c5e880b420721000420d3e84020408002d7005a6c8186081f2cb000108800e84e1f400700802531071034802601a7d00090080013d08001b700f831001608005ad116ba480500846ec005e232d88017403c5a002a20863bb10002248132b089e800a201b9740118080205100159c803c0800a7f005784801a08001c90365f88064080c7a5000270800296bc84007c080ad050004bc803608000e501699880024bc56c00400805b1f02cf64802c0f0704001e01bdd0000c08007bb103358830408057010003f0806c080006b08003cb027a39001e0b96040078080a91b0005648014096a5b1000014800c0801a3f0025c48078080c34f001804808e041b20018e08019c7040bbc82bc080091d06c12c801408507fb0002ec8010087aec000c080787900047480020bd2c8002a0c04599000004801833b11400160800623cc48188062147b44005a080001d07b40081860ccfd40214,
  0x89defd000034801209f26800660cf764001e0806c7d009a40800c19a588003a01e78c000633a00800180800a67067a5880204fcc28007e081c97f00097480360810f19000e308186080bcf3000524824c08047bf030e5c84da057e9800100801e2b006d3880442527d0004c080020b4a7048803c08006413cfcc080060801dd7003da4800c0800dc70136a480128977680012080172300609c80420a7430005a08025010049a480180868e5b00018c805c03d9dc0048d48b5c006604ade80090084f27300008880460800a3d002bec802072ab8c006408281690000b4804885a9dc005a224820002a0800e713215dc8008081a9f9001cc48012092e2800700806c59000e58804214a5c40110805c3c000408003d77fcecc80b007f0e4016801c4440186080413f000370805808019b5147ae0801803add0006e139d8c01aa23fa800004,
  0x8003f10477d4810c9f0294003608020110444f0803208008db003a04800a0803e2f0018488012255abc00fe08009f738b0b883ca082f371000204801e080668900f588800608045f701aa54808a08417650000488072080065b11685c81320801b310013e08294a94aa8007808000ad1332788002080095f9cfc3480221506c0001a8387540030040c2400040800f675b659c80f208f3c000240800971006c98801e08015651b4c84800c08011a5251c0c801008038e100564c800208013d931e200802a08000e90800359014ccd000c16532c0072c94010000c0808a35008458806c8473c000160803121000654801e08003d10124f88014390490001c08005e75178d8869c08042b50003c081e0080044f69d200804408007c319442880042fa6f000260800a2113f13c805208016af06c78080126ad04c002c19b104005e080069d26b338804a080bdbb009b0c801c08001750157d4804e0800d13002a60812c23fb38000e,
  0x529d8002406aa200004080108700f94880148d19100024080017f30323880f00801e2505907880820800a9303bcdc80020802a01001f408016b0097c0098a7c14c007822c4740078080016100b7748198b32e04004c08000df05e6d4800c080069d0306248014080aa4d00510480a0057c2400127d1fd800240809e530003f08068098000007c99c0d8001a086824001052d8a40054062d6c00a2080042700d818800e0801147186a9481780816dc500012c81b6080035b00bbb081ee08484390000348240080099b0069bc8060085903900002c81bc080061f00595c80480804553010bbc80041d02ec002401cd04000c0878af700002480080800133292d2c80120804e370076f0803408005d503496880180801525000f48801a08003b900c224800a08002870179d0803c08010fd005898800c04c1a0002a6a5c3c0014084318100012480b401b734001205e3b80012,
  0x2793f401f6080585b000be8800c0807115000de080080805deb000590801c08b330b0000788054c7c17000560800fb50029a480ea055430000408000835d20b8807408018c7122740800a080052906101480504ce97c00b22104c8001225fd6400da08137e70000d0802e08000ad08005a70147cd007208a9361000030800e08001a301286c80420395f00016cee8840036080046962c14880cc08000e9012e40800c08018e502b81881520802ec10005bc817808014bd002d54834208c4f001b008001d33b94308002080033b015b3c8006023c60002e0c471c001208001b100b2e080980800269c4afb08018084405f00004080100802813001ce080260801a210053cc802a08002c5af9700801808419ef00049080401c50f000aa660cdc001203a40800220800e9502fd0c806e0804b0b02d45880580800c890059e880482f773800740a0870002a066c5c00e8080064d77970c85c4080214900297c803e,
  0x8016f7006e1c8062080be6f001dd8807647e95c009c01cac4001e08009fd002478801402b120004c0801a23003d68806c22a9d0000c08065a1000ac8800e0ca27c00100800e5738edac803608003cb00add0801208003770ed084809c08075d100d80c803608f7a8002401dee0001e0800edb12ffb48024bcb5b4003208000b50800425030cb9001c822480007e0800acf8dc054809008001fd00c9e480bc0eb8ac00ee08002f514d030816e08051890385bc8102080229f000f308078080018d093b40800205310400900815faf0003c482ac08001d308004a900d2d5007008002ab01f86c80320804c4b0009808022080150b073c5c80560251f0001e0bbf4c00c408007ed23f76c80183baa5c003c0800805001cec801a080009508001af026391006c084aecd000038800a08076c30007d4801e480bb8002018daa800667ec90401840800371008e44802a0800e4b01c8608062084092700058c814a080031303e28882b2,
  0x811d67000f4c80a20800125019d7880ae08095b9000454808e08205130001e08014092222500002880ca08006cd002d6c80380813c690008548010080015b01407c8006270ee8000e088fb9f00002c8024080065b0b2534801e08043af020558803a08005ab0699e481be081b761000508865803c6a8027c08003b90056d080060a0f14001402b2dc001e5ad8e0001808017cb0c76d0800408016ed078498800c0810ccd000a508008080015102df40808e47ecbc0066067878001e08001b101599c8044080831b000f6480300e129c0010100003b6524348006080006b080092b028de90014080001d0ecc20804008005b3013fe0806214245c0006100ab0004208036ad00392c8006080044970148080040800f67003df8804a0802cff000704809008039a10681a481d40801d870008fc85a0080009501b1ac802205e2d8000e03359c005418805c001c15b3dc00262e2af000420801ca50739ac80c4080033500f03c800c,
  0x66655c00181115b400460800eb901ec1880060800eef03915c8008080db4300054480467774b000200f1db0006408001c9c307f8800808015970014a8802a081478300033480d208201970000a0819e0802e33051e24801e2f2fb8079e080399b002fb4802e08004d5604f50803013a0700042649014004408030ef0475c4800a0804d0f000390802419927800060800b11008dfc8024079a7c0030080c2d5000c54800e2a9718000604f4ec00340800071080028d047cad0036080683f006948800648d17c005003794c001c1160dc005a0800815550e00804206626400680803091006154809608018f5001a808060080031d00de40802201d064000e0958d9100002081867fdd1401240807e7d00746480ec0808891000604822008000f11f677c8036245988006608000b30814d48012095b69b00001880d8080267b00346881520804a5d00efe48078035324002808d779100006c8014,
  0x4d358007408012793b1f50805805d5400002480a940004255474007801c3ec001a08020ef10ff908004020dd8000658bb6400121153f8000e03b1ac00f019995400641879bc01100b801d30000048178089e9ed00003c8062080035ba9f6c08088026850019a0436dc006c08049e1017d14820e08062ad002fe880de08074e100099c801408068d100125c80960800a7b221d9880520808321006aec80e408009a3003ad4806c080059f01ab2c804a0800301005c208010299580000608001991b747c805601b4b800a20805f33002d1c801208002511505e0805a08000df45b1f4804e08007db3ea470814a3f92cc0034080b8c10004ec800e080402b02f2e8801c08000a3027b40812c080138b003a38810e3418bc03c6080292104d4c0803e054e5c004e081654700243880220a2ce6100000c80f6c195180072080698902130c80380806943010bac801e0800b89016b58802a,
  0x4a9840046080001d08000431287c1018e06bb04005e08002dd09d0c8806208032d1073154815c0305a40072087f151000038800608013070183c4800c100005919df8480280800137080019108889d02000809f950004cc812c08085d3000afc806aa6b528000214c56c002208002830068a0806c08001f7842ce8806208000e90e342c82ca0891543000070801c080071f1dbe7880e4110df0001e055bcc006237813000a03e2a70023c080003d080006b0952b90078080013701b6e8800c0800083502e10809c0808dc50085d880521514f400fe0805a0d028318815a0810bd70004ec801e0800ce5003a98800c045f900042053934004a0801bbf1a0528801e2e9db40124080010702109c801e08151db000468806c034b60006264e95c000c0804c6100052c801606382800e60bdb2c00ae08a5e5f0000b08078080020911bd0086b20a34e4700000c8012052c3800441f1410000c0800f6b0078c88040,
  0xb90d1800060800b2d001eb4800e080325d000e808046081003f001ee4804a080051b57d520806008024a10c57a08012081c73b0006ec80760800ddb001d1080840805197037ae8802a094dadb000024801a08000bf0800269025301012608003df9f13b4802e0304f8006c080010701c3808038707bd0001e08130e100412c80d00800dd300a3bc8038db3c5c013203b4a00076080085d003a7483f25b8eb0022c036e2800c265ed44004209703e300001080f60812973000a34801008061c9019e9c80083f349c002a13844000280801e95000ff0808072d09000341045c800180800e3b01a328800e080046907a89c8016a0e8d0000e082d2c300013480c410a7fc00540baf84003808008a5002d6480ac0f72b400f608030a9000b7081a40866a45000198803e11a2ec01362e932000846380b8019808000c5080010f015f190012080cf6d00296480249dba8c00140415c40024,
  0x4c150001205f33c00820800bcb1dce9880300248880080080092b2d8968809007d6a800240ce080002a0819bb5000334805a199948001c0834aab0000c0803e0800cfb01750c80120804333000ee0801831801000484f30600006080092300193c80180801c270b54bc8054277c1c00480860b95000064805e080004304c650818c021a9801f211cfac002a180420001408122ab0000c8801214fa7c003c08066b5000d1c80183bf7ec0030080149906dbdc8066080625f0004c0802a0800d211ac17c800a690228004e080048100324c80140725e4007008080150004bc80c882d47400820809a6100132081ac0803f910031a880b408000c5080020b1572e100e40c4b58001c088ab7100012080ea0872d8d00006c80b6080110b007e20849c023e68001a08028c108906c801c3a905c0038080300d008324801017981400f008004252c919c80440237f4002e,
  0x800f311e50d08144784398006c08000170e6730804a07b434002e08002230cabc0801803a9b0003224ec8c0004080036d01f50c801a0ef4b000300396b00084080337300594880106cfe5800320807063000b5484bc15a96c047404822c008a0800503258370803408003a90c74b880202366180018058be8000435f2b00030314f7000260805d6d0012c48022080121f00b940800c08b288300004880060812f71000b04802c01f3cc004c08008e9006e6480260806a690014e0800c4d505800641cae800030080026905dba0803c080074b0360a8801e083d57d000144801808000474788fc8080080055d01e7e4800401b204010e0807e73010e1880425cef2c00189c79ec00d23cbc40014a25671c021c0811f5900075c80a808209cf00033c824618bda802ca3e54dc007887cda40032454370004808025d90186a08018,
  0x3c7740128081f63300056c814a1778f800880803e0f04639880022df41c00ee047dd80080631688003408029ed015db0805430e868006e08038d5005f0c800a2b06f80008063188003a0800277007044811609fc17b00000880de0800c2f253154815c0e9c8400881e29dc012806b83c00520807f5b000750803c7f8288000c437ca001dc06dc1800640801d3900276080540800f591e0d388036080032b02a654805c08f3cc00e8080059f413754807a0802a6b01945080780802359025e208064097c1a100001880504b8dc8002e08000c1080017f1e5155008c0800a61038824801c213ccc003c08047c3017ff480062035080038080ddcb0009388246081fbd30008b481ba081cb7100181880140801ac9000dd08082080092300732c81fe0801e17088650814008003a90cac70800602dd340016087814b0001388026080486b0003d4801e08001f75b8830801ca6c2a800b4,
  0x800509075634800c08158ad000134801c08006d3002274800e0828dab0002d8801c080cb710002a08056080820900664c807e098998013e0802351019abc838410ee8c004e12f0e8001e080042708f6ec8016048bd000240f6f4800b427d2c0010a01a59c00040810f7500138c800c01e0b4000e0805aa1010370800608002652aad148004091c8c0012b4bb98005a01a13c003c0802b970294fc80140802a9d02f0b480c05268d400947c040400961ef270024608008f500a02c802416d0dc00020800aa900d8088012034d140070080068302e74c8512059a100070922ad0011608009fd0580ac802a025e700034a3cf08001410696000180801159002f908010080024b119df0801e08002d7006ec48050cec9ec00d615652800141cf2200052198ad4002a0b51e8004208058d50039b4801408040bd0003c48028,
  0xd59c800363ed6dc001c0808423008e44802a08007bb009750809c0800a930093d8800c080062f895da08002080092300227c802e28dc40009008006f779b96080f8020030003008004cf004030829e08034c9057d5c83240801039000edc801201abf8005c080e419004270801c04a44803480801807004e4880020805363000d6c804e072178003608020ed045c1c801e08002b32bf720805e08061f100f204801808023e30145748008080029500ad5c808e08020b1000f48807e04df4c000e5f3fb0001214f3840096080044f004f608036080bcab002d2c8010080024104167c802608049b5002b58802820413800200cf9b8005434cbb00042b495ec024431b3fc0210080055702157c806e0a7b8800e80a0de8002c0459a00058081895500051080f609cc24030816262c002e0800f0b0ba01880300805f65001488800c0800b11006360802608003d7009f5c8048,
  0x80011b043b848012058398003e01a3ec00184277ec005803266400080f18c404780801a51002fc4805a08012370015d8815017fe0800320801e8f011ecc805417263c0030081a53f00145c802802dabc00020ab12800040800b890169b0807808000fb01c620c02a0807d3b0004ec80500c6b2400e4080050b009a5481360800b5d1d1eb8808608000b502c7bc802e081133300111080140803e3302081880160802f0b00c6848012080286100a3c8802c01a000003007706000360bddb4000a01c92000268513fc00701e51e4057202153001180837e7d000060801401fe88004632e374002008001d3080033b00d085007c47c22c00240804d8103e79c803208285530003e8807803c5c8016809644a9000028812a1c8e4c000231e6100012082c75f00011c80044cf41c001208001f710de20800e0803ea100a88c80900800fd1002a04801e,
  0x8016b500ddb88002bcea8c0058526c8c002a09f960005008090c1000440805208007cd01efe4805a0808b210003d8800608006a3bc0e44802a03f7680060080258103dcf8801e09df58500000c806e0d78d0000c080020b032b188396080e7e90004e482761ae90001ce093c5df00001480700800e9507dd54814c06505c001008579ad00003c8014c4741c006608034bb00305880640804bdf005d908026080051501d45c8070080106942dbe4801208002930729c0802c082ad210000688040b61fa8000c02c3d0001e08a9a2d00003c80480800241011d2480300800cf700119480140ffb5400de58384002c201e90c01a64aa970007205c6b40088081f4dd0009248048080214100b66480020848aeb00015880220956da3000024811c0c58ac012008008ad0601e48174031bd401960800581006198803808001b10277a8806a0806553023064802a0fe70000120807e910053348078,
  0x8008bf0077c4818808002c500c17c84e4080a7150002ac801a08001c9007cd8800c0aff900034080fde50033788030077b380006080427d001d1c80484421040098119d2c000a08037c9000c1880440802b27000820802a08004550127e4802a08dc28000a46b5ac000608004a32aa3c880364a996400c232da880070062778003c080004708001250b3011019a081a57900088480720800a2100306880460802047000f84808c080a223000a1c818c1a55a4001e02f30000ea0803215000bb4842c0811ce3000b84802891185c001a935390000a08002b31fb21c8096087193b0001b0801803c7e0006065b5600048080472300717080a20801e71000e048078080035b0b10cc8006080078d001e9080140801ab90048888016081f5410007bc80200267740006376570000408002e300b77880120f1af4001e037cf8003208000e908000fb2d5b550016578ec800240800bb931c4108084,
  0x8007cdc21b88812008001c1d523e880200b2d929000008806c3326600036080dd8900019c80cc42e134000a089976f000018818224e594006c8cedfc000608000b5023f208010565bc0000e0ef944000c079dec003a08043a5031578802c2c84c0001650868c003c0801fa500342c80680806403000574800c08eabc03be08001df007f3881dc03cb80000a99003c006c022c14008a080139f065b80803e08012cd00a33c805a0388900118080049d00f7e080b40424f8000208007270082f4807e0800bfb0386088064385ef00044080aa810079488006080013301abcc8006080109d061f3080180803bb90008e08018082ecc90000d080ba056c44001c08498b900014480300956dc003c0814cff00021c804e0513900068080032b025f00817e08006fd00501c813a08093f7000d108006044d9400301310240012080042560a900800a080217d04473c803c,
  0xc1c8a0001808000f1080020b16a1d100463087cc005042acb400129a33a0000a0800d8b0052448054047e5c00680801d7d01c2a4804208089270002b0808a02488c010e0829db90000e08102080da05002d8c86ea02235800460a6cd4000c07dacc005a08000bf08002510ca651003c08018550167e8800852b1880036547d0c005a08212290000b880360800e270088dc80160802fab008430802a0a836df00000c802a77e2a8002408001e7031740803e0805cc9000a54801608037a900568880b01fe02800a008277cf000168801e6d491c004e08004070d4220801808003fd008fd0801408047a50019e880600883c41000038804608003c701b6b48050096a34001009c984001e080028189088080d808003a101ac70800882f4c00028080125f001890800c08303670001688008080ca0900123880403d02a801740800151080040f03b5e101d40800097080016703a8a9031e080015b3596ac804801df64005a,
  0x803c110014508030080279500cbb080160801c3d02a3b48012094260004239e58c00240803d7b008c6481b208050710008f081021907b40166080007f15072080080800035049fd0815007d1b0001c14998800120801e2f0010a48044056cbc003408026cb00d1c4810408000670256fc80282e2f0c0066080023b0b3640803208006174a6e54800a08166370000d880060801c4b000d2c801e08008c38b41008336be7c4c01c2080484701365080320800679061814801e01a4500016505bfc005001aad400160800de731e078802c0af42000d2080f69b000854803c0800b89021ff480783bd03401900803fbf04268481e608000e9015dc88062087ea5b00001c802a026db0005a0fe384000608006830742708016036d2c002055244c0018084f6bd000074800a116fa0014053d1a000c4080102b0c8718807241c8ec00240e69ac0080084b9e90002a48006,
  0x7c2a4001208006ad1471308024184918001c753270003808099af000e00806602d58c0022a257f000f808028bb09ad008102788c14001c080880300072c824008416b70000fc80445a907c003c0800f7f001754801e56ddd80076080008b02709c803e351fe0005808006f713e7508086080189b0070c480220802ba50044a0801a39f01400302fc83c001008086a7000bac802a0800115049f98808c0811a1f004d80803a0811171002cf480900800223006f0c803e0800191010f7080a808002a14b35e08174080224f00185882fe13f344002a0807271001458801408d3325000040800a19a97c004408000491e00dc80184137a4003a0801e4f001c80812e08022a301f8f48148081705300206480080813df90002e48034080244d00069c809608026ad003a5080600826b00092035834000444ee9c007e0803901066f488062080025f024934808a0832e1900005082987fef000038,
  0x810ec5000258800e2cba5400120801b8300cae8802a082170d0000d480c4045b6401402d709400121b51b800a6080115909444c800808004ff0aa14c80940af0140018037f74000608017ff066378801837c848000e08002a502d28c8096029b4000160806557021804807808008c3498d748314080146b0d1f0c8222256da8001c0800167261780800608012b9014bec8014080477d01f29480460441c00060080008908003cb07b60100747a96a80072bc6014005808041090006fc80480804b6d0241ec8008ab76ac0030081e589000e9c804071e2cc002608005090048c88010080052705a0d880b6080092f9ae73c8022085e825000048805001a188001201c86400d2090c8002bc08000350c2b6880063c34d4000c08000110800773178d4d001808156fb0028d480ba01f2c0005408002ef008e68808a019fd40024088424100002480ea0800335279258834a080588d000a7c8060,
  0x1543f000dc0806e9f01a2f8804401f1b001c00514500002036944003a08002591bd398800208011d70066f48010c7e3fc0042083467b0001508014c8703800180804b49042938802e0804fd9007c8c800685809000681a67a0037e09cebc014aaafbd0002408758d10000e882d0191b780004080098906a7a080149557c800341ce5d0005498332800245ec0e001680800d55001b3080180d6e6000c608c3cb500009c80240b5314006e17e790002e083df2d000054804a08000e304390080240807105010e68801009fc1800c03882a800c8082b0550003b8800a123f3c005614d0c8006408001614dc40080386c9e300030083c08b000430810008857350000908386080251900067c81422ec32002240860dbd0000c880220803c850101ac801eaf5c4800a8094b48003e0800bdd02e5d4801038133c005a,
  0xc6c8bc001e51cd5800be33b0c400143b149400221fbd80001408237c5000998800c08079f30008c0800c043298008ead892c000e07ab10002a080004708001911585c5403408022670371c480b00273ac0052120cf0007a08001850800233079ce500f6080080f0f559084f208005f3073a54812c0800773006ebc8198090a5ff0000348094080106900396c80200cde2c001c0802197095de4802a0800e3501e57080422d171c0018081352f001224807808655c00420806b23004788800610a19c002408058a9001be4801e080002b4a62f880184b2e08001a08024f700cc4c803a080621d0004208020080049357dd20801603d8e40024080069d00999c807e0807ced0003908006080bdd100099c803c8f370c0062528b08003ca954f0032e30b55c01640804d2f001e7c80ca08000b5026688803208005e7112de4801c266fdc0006080026b069ab080f857c6e00048,
  0x80019101430080280802803002eb080140800c4100b5d8806a0487bc000208005db1aba30805acb5f84002808a3e3700003c801809362f100000c80440801efd00115c81ce08003d7a64fd88018082d15d0008f8814e0800989122e4480e408001010174e4808a0210f00038951940008a9d96fc004e0801aad0016d0811808000f10497a081760eff8401ea080017f02c3a0811c08031f703da088090198898002e0800e1d32e4dc805a0806d61000228800c370aa00048081de8d0000908006080186702dfcc803e0cc448003003beb80004080018505bb608014c9edc8000698000c000c08071f5003a0c805852b39c003c08001af00c6b4805a080170f0024d8803c0816cdf001500811004a0600070082a3df00060080bc2034880058147528001e0f58440660047b440032080098f00cf0880040aeff000120361ec002a08011a5011ad880a40803e87001b108006,
  0x8007cd50c4a4800448b634008a03a740003006bee000b4c219d8002008038d700cbc8803408006c500bf70800e08331400c008000c506b56c801e2c5178003a0806629000f54804808004fd00b34c802c04d1440018080614020e08003ad0c1530829c08125d1000788804228525c00720801253014830806408625ff0001088024080abfd0002a08042197484002437a2bc019e122da80056080010102236c8084ac4f8c00301a94740016080050300355880200871a800d20588440010551e14002c08476f9000364805483504c0022080020b080028104d251006e080014b0162bc801632f92801ee080017b0473bc806001ecf4022608009c70059a080320801e95001ae480400812adf00027c809608020e7000750800c4aa948008c08001fd1d83a0808a08018ad04958c80640805cf901842c80f00813c0f000144820a0aaaf001681944c00020,
  0x8153550000cc80080800773449d8c8022080010f01cf388086129944002a08fc4f100002880841ee1d0000c080ae670031a88012080095f00524c80280800cbb90a1048008761ccc008e080166d001db8805c0f4540030a089570d000054823096b26c015421bf7c00f047affc025413ef1c00060fee10001202ff8400166c74400030601020002a02feec002c0b9d14000c85e8b4001808526c900002c803683cb00007e0c0041d00000480280ca6a400360800cc7013a58802a08381070001a480122617b000560987ac0040319d64013a6cffb001489989a0016202ff4c01160800eb70012d0804208083e700263c8010252e0400085b1254001207f5f800040801b31002b50807e04ac04006e0801faf0384c880662d8f74017808016190036cc81be01f4c000ba08372970001048078,
  0x83932f000614801c080008304b174804217cb500054080b05100a608806c0801d950793b0801808007c3244da0806008000c7b77aa080320803d3f001f0485c208052ab00cd9880ec0804fb7028be0800c08244bd000f3880122bf1240016261c48001415f85000a8080009708000df088cc1018408001f3431e68800608019a30285cc8030149c1c00142a697400c4080ecd7001dac81460837bf10000b0801808006551437e0801808005d5002f50800c07fe9800100800cb542b7d880080805435000bc880168ff2140002080c6cb004078801614f37c0030206fc400da0800ce50fcc388082080009704151480fe08000f108003b305fc790150080360706ee8885a4326370001e0271ec00900800161010134806680e0f8003c0800b3f19e510800c0bd25800500b3458001e1f5e6c003cabf1c40076083f8e900007880ae0801675001a1c80184bfb34004a177d2800420802b2700248c8004,
  0x8002e702010c800e08b2637000088802208000e5043e248072aa8a400024080794b005dd8803e0a79cc0066091d7af00001080240802b690204288024282d60003a50e644006008005d102694c813a0800623011c4880b408009d900263080d205f53400fa080082900bc58804408030fb0032f08028080013d04452080140801fe10499a880404c5b2800126d8fcc008c08008590c17a480340803833070d4c802c490b04008e3f85e0023008001670e038081180800059055b908266091b5a300004480281d1fcc00300800d2d05268c805c0801b830229cc801008c291700003c801e025bc0008a0801d4b13abec80aa080cfef000ff8810005941800386f34e801020fbda401a408034bb01d31480d20841cd70000888004079fb000067bcfcc007a080665b012070803a0800a7f006264800201f478001611c4cc000c080017526487c800e08010030014d880040801ac90043508002,
  0xbb51680024382470003208006f73a0f048096032420011e51ce4c039810597c01b60aaeb80030672028003a0800bfb1b645c800e08319db0006c88084080d10300335080cc0800c890084c880220803d6f0298d48026083620b0000c8800408000fb00efa080601ba620009608009d9a8d644801e08133d30007f88026082d57b0002548072384b7800340801ab106bfa0803c54a608001237d85c005001e77c004c0801b9100a9148014081d7ad00010c80040800cc700906c80600234b4000e05374000b208000df934d4c860811017400060800a39049fc081e40802d4d003d0880ec0323200012044cd4001e059a40005e05d15c00800800d1f03850480dc7842cc001e0800853bea550801808020b100bca08024080a0f3007698805c0372a0002e080819b002a0c800208001bb535700801e08051890010cc800408002597d417480061d38500096,
  0x8011f501c94082c208200ef0000cc80d440171c01f60807a690130688336080030510f344802c081dfcb00016c800c08ea4c10000148016081f7c900102080080800463043f30802808000719b2bc0804808126410042f0810a0f5054002e12c240001e080103f0011dc804aca2250008808038410416a080269d98f4002408019fd002804802a08036af01029880b20800cb304c044815e08005bf002cf880b408021490583f08040080570b007110803001eff000021f784c004c0d740c00200383240054639224007201d468002a080833f00599c80c60800239025ad884f880702800ee89016c00c208061ff0079a8800a08008ef0462b4800cc38b4400720800e351c3ed88024080033d1f76a0800608005f357a5e4800801eb44002e081099300022880380801e25009268800a87dd040030080146f0029c480241b67ec00ced24e2000700487800116082380f0002bc808e,
  0xb62010046e080abc5003b0c802e08000890ce7488014198110003003c070002460c26800540830600046073194000611362800960f5e8c001813a79c0054286a340078080177b007e9c80507b7714000a3d0ce000b0081db79000080800a080043f014db4800608005093cd6e08006089f35900003c80020801b2f00b050802e028854015e520b38003408013d9006f90837201bf3c023008006cd55a33c800607a78000040800aed171228804e0821bc50013ec806c08015f701dc1c801808671a50000248002084b90001e08005cf05114c800608021fb0617388082bde73c004e0800089080008b312af9002458302002580827a550000908014081485d003578803608003fb008404801801a24c004c0e9d84000c080008902259c800e08045e302ede0800a05c16c00a4074ca4000c0d9d8c001624c2400060080914500360080e0,
  0x226938015608276b5000684800212ff380036c10abc0036c7de10002e838c8c000208025cf07d2d080520a5f6c00800800427080060d0050b500040abf3c001286688000bc080022d00b60880220802cff00162c801a0803085047090804008052c3000330805008069d30005b0807208ef34008e08011a5026430800e05bba4001c0c0bdc0044059e84002a083b845000040800c67e7580004080016f08001f30f31e100504c1c80000a080098512540c805a053658008635837c007e082a6d10000b0805408008db00f3388012085fbd900008c8004080284902c8d480782e4cc400b0080014b82c454812c78691402b2,
]

theorem S0 : RSFrame.seg 52065294000000 52065294997024 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514514400405515115544105545154555554545555515145145555115555555555545555555544555555555545115555551555544555555555555555155555515515555555555555555555555515555555555555545545555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065293991808 0x0 D0 7533 = true := by decide +kernel

theorem F : RSFrame.finOK 52065294000000 52065295000000 52065294997024 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514514400405515115544105545154555554545555515145145555115555555555545555555544555555555545115555551555544555555555555555155555515515555555555555555555555515555555555555545545555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065294 * 1000000 ≤ n → n < 52065295 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065294000000 52065293991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065294 <= b) (hhi : b < 52065295) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065294 52065295 RSData.cov b hb hlo hhi
