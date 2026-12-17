-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065453
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:19.527845+00:00
-- url     : https://prove2.me/submissions/8fdce5f2-25da-4edb-9c3c-f35dbbbef22a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065453. Every even n in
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
  0x8103270011d0804e0812adb001614802a0230a0006c5c6538001e080217302024480aa02c2e800400801aa700418880a808091c9001c98804e3577a4005408023dd0d689c80240802bf3000594800e08006f1c48f8080280887d0001a0805a2f000e4480c41f4b74009c080067f03cbf4803603549003c608005650d857c8144080037700afec801a2998e8001808008ef14fc388096c04fdc008a0800133ab8dc881d81187e8006c080017b08004ff027c3100080806ac1007a80802a1ee92c000c0be39170000048012080230302a1f080520800049080a548018c4b21c0050080e95f0011148060084d4d900004c806a08008150fc82880140801f67000dc0803002e16000220800c5f11f85c801a03e7e8000c8658d0000c08002ab0089d88006b8faa400700805f27006a2c804808003c71a946c807e76074000320800a3100e3ec805a023cd800482e7408009408001c901b51095fc,
  0x81000f0001a480125d1ea80024051b10004e0803481000d8c808454a824006008000c502f5bc805c08002e70058dc80161f7928002c0805ddd0021b0802e81c5c4005a08005fb017640802408007e1015798803203280c00c6080085d19c1c8804202a07c001259fde0003c080a7c900087880060805d470174c4808e4a5ec000aac6730c057016a99c03f00809d9700d00c801208006df72d268807001fab8002c04a710001e0801c8d002a8c80280800061080009736d0d500240800be101a69480081bc11c001e080006713f4508010080164f015c30801808207a90002a0803c08002231188a88014081e359001840800408009ad09a2d88030afc2d8005c081fcd5000ee0801008003370181808042103e3c000620de10006201e1b40010080067900d35c80080678ec00700801091020ff480a8080023900bc04806c080007f08003f107e9b50090324e94001e08000f1871ae88024,
  0x2324801c81f19980028398b08000c03642000fc080653f012978809c136c50000208000490c2b3cc01c0804783006c24802a0fb9a0000e08016d329f56c805408040f700fb5c84d40824de50000ec801e0b2711f0000088024080035905ec90801608009f5009fcc800c0800a630025d4801208004d50031c880260803d3f000cbc802827b85c0090bb29cc005a08db28700001880ec6755c001088db3b0007c084386d0001f880680801a35000c6880ba080bdeb0002fc8034a1e5b40018080373f022a048054087354900002480021c3e5000300802da101bfb08100030f90001a0805ad30012d4801e08000df018e208046080033d01dd6c802001ebb4009403e5bc0086080091d2086a08004163b480066080015b08002e700c33d0152c320c80100080014b080035503e92901b274d35c032201cd400248724190002404b208001e0800d3d008584800c080064d00430c801c,
  0x801885002df08012080d82300249c8072336a38006208007f71e779c82d008270190008d48162038ec0029aa9e14c000a0c8898004e08001a51375ec80360a2870001408d488003a8a555c000c0800287074bec8050b1d004002e080016100dec080420b9a8400420e7b580050080efad0025a8800408008c301a79080960562140090086e6b70000e480f0083bf7500011480060800b6f0024488006bbf83c003c9b085c0002724270001608030bf02e8e4800e080cf5f0028d88004080010d0bd0008096080403f03a53c803c97218c02420834bd70000c88130080060d021eb8801a0800859001dec803a08000b55d5370800e28b01c002ecc36a8000608051d300482480240800139039b34803208003a9245fe0803a080467b0206c480140e9b04003c0806f2f002aec80b8079ddc002a08001b706dab880da3d351c011e088bf0d000048802c08000f1080015b096b8100b4,
  0x543cb0002208003df009264805047491c00822aaf98009c080050b04173080a84b2880005a02d98400b6081c6bb000be0804808009fd2708f080a82334800022282624004408045ad00653c81ec0806a75000454809408001df063714801208079a300b8b0800c2bffc8004e0800355c8a924800208b4080010072648001e19163400200e6ce4016807c04c00b808000ad08002a1020a25001e08001c12be3c0813216fecc02f6065210028e0809985005914804807b97c00645873c4002666e4b0001008157c10008d0801e080358d00456c8014080bafd0005e48070020544002c08012b51d6e8480ee0854b7b0000a8805a26bb84000c01bda40030031b240006080f6cb00012080560800e2101f444807810001fd02492c80cc02688400cc0800cb900235481d808003d100b55c8006080007126d0188048637218001ec3a9bc004e,
  0x54986403741a2f7c005808003d10288fc80304cad5400320233c8004c0857c8b0000608014080663b011548800a022194018e048688004c3a48b0008c08b138900005880a22d4c54013e1217980202099912f00000c801483cecc001608088000240800a677abea880863afc24003a0b9598001e08059890008648020855644001808014bd004b7c8034087d8c300003c807208043f900054080380afaf00004037ea801be445c6400e868627401a00662cc002e080018d109c20809608001bb0617dc805a080d70b004f8080069255cc0018080010d04cc2cc02c0801c270eecfc800cb9369c00220910f4b000030803605c844002a0800a63046050802c080193311115880040805323023970803c034de80146d7de24039c25a5b40010125eec0024a40484001e69b6d00020064f700030,
  0x8007e100b8b8804219bd7c003608098b10015088042082069900034c80360800f0b0f0da880601bafd803120807d33000884803608002390261f880780890d800120e5b1c00106bed7c000c612984001808017270072fc803c3e86ec001e541a5800180800e0903c1988074080328d006e2081080800d3f0014908130086d93d000090825a0cf484003008003470da2948070094fbf300000c807e0639c0000c08000a3020da8800c080202701cb308006100013720a8dc80140800a13015694809408001910e079c803e0800bf596809880ac91ec6000980801f9700e530807ccdfc98009c080684d01c5008236106a6c00b21a859000e6083073f00004c802a08a8a99000050801206a30c00160378c000180801d9f000e70801239a44c0024b67e7c002419a4e4009ecd53a0006608000a303775c805a806da000aed3d93c00721476a000a6,
  0x8008dd69cc00821285795400dc03132c02a011d9240012080399504bfc0800269e024003c03f37c003408001cf080055d00a14d018208005db0e685880ac2e51800044128de800360ca21c000c089b19700007480300805f5700065c80523eaa50009c3ebae8001e08006d301820480c0080267b00441c80020800355080043f006989003a030e4c003e0807c1b016ac8817208180cb00084c8272a54240003001a3e0002a181424000cb7f36400480801db301c52c805808045770003b482f40800649006bc4803c0831469000054801ec11478006e070e8c0006080017b06995080240800089184c28802808006cd007788804408039cd0053f08054040408005a7f3174002e0c4b7800c00800c6104ee588002080dd1700146c806c080014b38ae3c80ca3627a8038a08000670362c4802406078c005a0814be1001218802c0e870000ae08050b7003bb48006,
  0x8006fd0028a480480800097063894801e0800b6f0738c0803008001c94dcfa0806e4c544c00701a430c001e0800a99003b88804808000d30800397059209009282570c011826469c003e085778014804e1f8014c0380e0005208044fb01bfcc80320318b8001c0811cf90005a0803c5a37c800080806ac9008dc8800a2f33dc0014080047f004594802e0477000090080006527096080a408008db09d4f880940804c8d0031b082c608005ad005294819844cd7c00a60801a7b00f8b8803801f1a800120cab8c0214080303700f744801408029030594348046080a2d70022388054080074b1951b0804a08004cf002dd480ba081561f00044880dc08001cf0e66d0801a03a82c000c089917f000044800a02b290005a2df3e400480800a3d293e14803008046e5003474810e0800b0301f6508074080f9410036e8800a0801d950064d4808602f93800ee4e88ec00bc0c1f24000a,
  0x80004705b704807e0801f91024078800608154ed0000b480440809cfd0068e48022077580004e08057ef002c4c807a08284d7000bb080ca080094f0f917480548a91740032180fd001c812404000cc0a0ce800220800fbb0026f480600816171000c0c809008694c0024084f697000054800e080020900b6e080461f10c400482396ac006001cd04005408022850825e480364aba1000601dc2500024652098006e08134d7000154802a080003508000471405a9002e02142c02ac080015d08003550243b5002a757ef0026004d6b000840ea2c8002e14c904000e0809c4d0004308022083c64002c02b6340052bf5050006838f3e000400217e00080080d8f50038e0803008004fd00df4080de0803d1f0012d480fa08016c3000c3080620800a7b073a6c82f42ad7d4002e08020ed001f68804e021144003850b1fc008a08032d107f168802e,
  0x27df80005022952000de1e293c0052080080f01c68080240801a35028848807807bb8800020259fc002e0802b99003858805408000d30daf4080120815a210004ec802a09f438006608000df07f6ec80181ab3d402160800c9118fde085820800469005184801402866c00240afe0400524fbe88000e0982f400041aac9c0006080020b00f0a880600b66e800980202780034080001f120900801e0800359011dcc80503022b4000405ac9c00020d9eb8000c080004f035600800c08014bd08a21880240801e89072e20801c080130d0615788050095e5800ea080836f00317c80c608037df018448802801aa18001e08429a90001a4808008034810010dc803c228784002a433af0021c08005cf0dd8d88456076d2c016c485a84005008083cb00dd0c8072080469d01cf1080420859b6d0002b480540801a930174048022080049d0775e08006,
  0x801e25001d7c803c94d724000e08079930004a080520800bcf0276fc800e100000b250360800a07184400fc08025d9002094801208167ad000150823c1d328804ea08006653133ec814a24297000560901c400181349b40004019fa4004e080032b01ec30800208000c10ac1e4801e92d6100016080ce51000264804a3eecf0006408008510e818880840837c0006201e05c0010081a0a7000174805a0f4f0800680a1ed8003c1afde0002e080031335c04c801e026748004e0806401008acc8062035408003c04d5d00036080d235000934864814d3ec0006080ee190054f8804c08001a5014a90803214903c00309162bc01500804fd9005da4803608003e500d400800a0805135025a3480080be244000a262fc800500800337578168809a080174111d06c80380652fc001c3cc6e4003cc938dc001811f5ec0012,
  0x712e400280801ce10dc55482c006e76402ce080014b070530803e08017e9000ac48024028b4c0096c5458000ca08004e100b07c8134109814007e080127d014878801c089f3c5000030801206acd4003e080125f003770800c82e5a8000408b0639000090804808018c10087008008047ff0002e0e0e2c00960aa178003608019a905136c80660791d000fe083409d00056c802201c5f000140812a0f0000e8802eaeb0f402660373a002d40800c5b01c6c88014080046908005e7003cb1004e026854003a08345650000c0804816143000cc080007f165108803c0802531003f6081d008b9d5f000080805408019db00152880420cd46c007e182f4800100802753000ac880020819895000274801e0af733d00000880120802a89043bac802a1f4f800016530c0400f05796cc0032cb635000d208085e1006a6c801e08005f3012c70805408112e50000f8800a,
  0x3760e000860869fa70001348012080b2490001f080c40800ce3006378802a08057d10115bc807208006553428708042a65a2c0188db1b4c02b8088a5ef0000d4807e0800be10046d080faa2f9fc003201eb08009a0880e090000cc805a081bf2f0010b0804210e6b400083f0fa4002808121cd001f1480e4353784006e0802c57059c1880a8138c58002208000ef0345fc80a204995000e0080035f0cba10802a165e54005206220800b4080f8b30009f080240803dcf000768803e0e4764012608223d90002e08076080008304eec480420798f000480804a89000d2080200c70a000520810a7100090c80080f2e3c0024752bf4000a16e1b0001e02346c016e08b35550000188062c466dc00060801b550d2c38802e0ae8ac006208005170800679004e89000a038db400249d5eac001a03dbe800d098f47801a46f0b70001a,
  0x810d2d000b4c800624e5f80054bb95000036049d9400020802905001970802808221630005408030080048b097da0803c029d7800d2080121f006ffc80d208013f300b0a085820803b9f00048c80ba080d469000a08805602953c00240825bf5000104801c9766a400920362a80028063888001e0800d2b177684801a0800a210138f880782f2bc8003408cc4000260808225000c44804812fd24006608562800ba080060d003c8c802a08013f92a2bd080420461d4002417bb7c002e08018f5087258800e025afc00601bef2c001c080d709001e6c80689929440034084f1530000fc81084bcbc401e20800b2d007d78806c20a050003c116d28015a08000fb020ab481d005f7ac00e20801d090fe460801e08247ab0011dc80240800b23017124800e080026529698080a62880fc00140800e3b2374f480ae594830004c0cd398003c,
  0x2af30c00426b4960001a080c103001bc480640801511017d9c80726cdc800054d78f080132080eac7002cf484a61a4f8800ac55e51000c2082cf400dc080ce8f00243c801a4499e000300c700001420fa08c0020080538f00063480ac4eb1240092080223101c340801e05a014001e0a0f28000c2598d0003aae0aec000c6dbaec0024038514001402cfb4002a0803a13000fa0800c2663d8001e29aac401060800527405a80803c080041b0119e8804e0814bd300324c815e03e8d002ee0d030c027c03f87401b408000c103075c80921c0b10001c082569f00031880326b0c3c005a418a00002808000c50191108054080a553001de88078098a780066024a8c001a0817233000578801e080585b001b94801c095afd300000c80360801d7d01048880380464980006080023b9c17fc8004,
  0x18721000663b5e640004d2a314002002c63c00302832a40016081c73b0004b080021f00dc004c0d752c0020188fbc025cd90434002c13f3dc006a0210f0010205415c027e05e79000e4080cdf7000778811e72d5cc001408041ab008644803c08647ab00007480280957b3100000c8044471914006407e3cc0014080122900b0b48010080006703c87c808422c194005a0807507015978801402bac00070080036d0ad82080327c9514008e0806f1f000f60803c080bd4f00013880fe0355b401e603c1a00310080016f8eb18080c855c3d001ba0800071080022305d0850104106b5c000416a8bc0006080040f10b8a0802c080160f000da880a6080115f08120480c613f23000020802abb0a1fcc802a09deb1d000008800a080050900b13c80200800b8900e80480240804b850024a4801809ff2c004e08015cd002b108046,
  0x805b4b00a880805807431000ea2f82cc01160803d19008e708030080109d0712f0800c0800089080017f01e729001011c8c80086081dfe1000734806408000ef00f06c80087952d40360bfaf4c03d8080091d00207480040805ffb00258c8078020c94000608040b702f9a0802a02e914003c08007d35e8f6c80840801c550036b4801a040888000a0380c4005408000c11659848020257ec400060800bc3022d3080ac214428002a0712ec008c714484005427feec00a67d12b8003c04b120000e083601900011c80186df21c004c08003cbb58e64801842801c001e0805fc50088b0806c690618008095feb8001001db98004e080128f05039480a218610804be0807be90008a4807001faf401f458b3bc00340800a9f001c2c804e1374f00062080835100047c805e081a353001f50800808000fb0396208046029e140002,
  0x80016151d37480ba080008903e700810e32f31c01e208086d10069a080be30b22c00da080010113327080540c2668000c08002939ff610804c0802eeb0034088002080c1db00052c805a09ed20003a0e4f8400480f8fdc00d20807c81000ee8827210582c01aa1fd50000301793e0004c08116ad001578805c0886b0d0000508004b8e9480030080701f012258800801b8c8003a086645d00002480e008acef700002c8136081b1f30015d881e25e037c000a081b18d0001208026478afc00160981d8013e08a2fa1000024801a03d55800164206e400e0080017f037084820e080233301095080a40803c8500198880123469fc002e6f2808005c08005770151d080c0027130006429c3e8002a051a5c003687feb800180e0598005c043cc0000a08006f716fa4c802c08022e10008ec802e08084770001c880b00800b6f990b38800c,
  0x235c6c016002a6b40050068c6c02bc080263b00de9c82900801dd7003e5c80340b0e8c00120230e8000208001c900e3bc811a0805723000380805808005db778ad0829c080096b080878801802d8c800100b54e8006008017ff03eda8802477b8c0001e08000ef08003fd026afd000804da2c00420801b7f002950801c2437f8002401fad000060838a4d00009c80080a01bc01420811173000b708018080017f0e8ce0800608052430002c480360818e3300046880600806cb300292880cc2a645001041c03d8038a4aa424009c8f479c02200801e2b030fe4800e080387d00b1a0800a08006470028ec800e080763300cb90804208090b900043c80280826819000b3480ea040c380002972e5400a608000a31ee088802c0804e17000f20803c08152b700072880a00323580008030d880028b33298003e08ce59300002c803a080f69b001758807401c8b0005e,
  0x12ae0400f6080229d003d78821a080812f00a8b4831e2ad758008c080014b7aaad081ba04ad54000c080cc190042848006441d08001402d050003c94a048000a102bc4001e080006b27a218801e01fe3c007a8549c800ac02dc60004a028a24005aa1e9580004083e065000150804208012bf001bfc804a08037c9001d1880427ba234000a303ba0004a0ccb7f9000004801e0800e8707171081fe3a066c043e2c3cc801246c9990003c08013bb191568801201a85c001a0ade40000408000c50800449060a99008408008290476d0808c0e099800480801ad51a6728802808082090052c880c8054b08021408023090ed60080720800abd001d94807e2cf0a00014080327700d678801c080004f122ac08096082209100008480080802665002b34803a0800071026490804a0802327006a24800c080769f014a1c800a080edf700111080743d95280096,
  0x8001f302c0d080965c2fa400420800a57048b40806e08016bd00bb8480be08000df0101288134029f80011808058730010b0818c095611f0000188194080e8bd0008508006b3bb74002a0804ed1005c30801808000ad024c8080040800029080024b082969009008008330056e881ac315100020835d45000143c21980016b0d4bc00ce0804f2d03c7008028080006708000ad0be8f1005a081a4ad00162c8032080018d1aacb8800c20eb80000c0801c8d01b218807008de88003008062e9001d28816a0bcecc0226080028d13a6e8800e08080c90016cc80601fe34c00120804e950035d8800a08006df08ace480381b5edc0268c8810400fe08010bb002bd88036178abc0034080201d00399c812063597c0050080b1dd0004fc8208ad0574001a08002931af7408016080a4ed003714801208096ef00d5f080060a89fc0032080009708000e5379001001208006831516c4804c08066b5000c9c803c0804adb0002f48014,
  0xf53600016080a075000b9480300a392c003c6dce2400020c9da8014e08000c5080011b084d45010e08004eb06aaa0806e3c93d40078a22564009a08003d108006f1003d2100e602162c00940802275000fb480f008000970439a481c2080003b08000711e70f9007a08015170dafb480640803ed7000414803208070c3010a08801205729c0058137934003e963ae80004069090002c42a408004808015f70a9538808e0b9ae40026411e00024c0806ff101179880060800295009c1c800a080015b0190f8809c926490041c0a5ed4b00000880a8371ab8007c0800449015030805402a018000c080138b003b10802a080031dbb122c807e08003a199d98080840800a930813a8803208018c1075e2c80ca0800b8900c4808074051cb800721f84240006052e38002235af3c0062083ca9d0000a0800a08042dd002a6c80120479e80006080550d00084c802cd7c1a4000a,
  0x8505400a808aa6c300008c80460825ec5000690806e48d85c002809a61400180804e190023348038085a031000154800402d864001e0802be700ebe0800e049ef400b86b2e240074080d17700014c806001cce400e4080059f2f967481d808ccf4008c0805da900120480180800c8911edcc80a00c8cdc008c086492100011c82be068998029808046390029888014191380001c080181d01b6a880066058bc002a080006d08001017e53890030b305c80024d9dc4000182ff010005a080023300717c801a08156f50007e880060931435000014803a083d57d000048808603ed4c007608000a301a8b080f872a1c0001814b1f00078308620007e3333340178080151f006594833e4d70c802ac0800125014da08016080854f000384803208005f300271080400800029080010106b61100620800c11003c7c80300802ce3002ddc80120800443130378800a0b8794004a,
  0x80b28b0087d4800c0800827001e5c804002b80c003e08001c1bc435080484bc9800028080e14f0009f0800c1f06c8004a08009ad0253cc804c0801945008a6c8576280000357e800807e0802e39006444844c32f38c000a080083f0092588042080007108f5148008089cb400460314880026080006b0a72c4800c080ec4d005b4c80240809ba10056fc80226e36e800060ea0540002080432500048880040805399014fd0802415b148002608002bd008404802e7db44000080800eed00589080ba025114000c0800fd300e524800c03b1ec004808009e30016dc800a08044590472f880062f1da400a20802f450013c8805c080521f000520800a0912cc00260801241024e8080660f0eb400880800d030b2c8c803e34e66801060784d4020c16a77c0018080a4c30003648046083d2d70001f8806c08000ad200670807801c98000300800ffb07c0e080480811f8d0000f08002,
  0xc16044002aa845c00012280fd4005c05b94c02a6080363b06c388805208005a700612c803008002a1095c948002082a109000250803c08003f500a6888004187b90003676ce6c001407af0c002e0801c190007e0803c08000a301d118812e0804d6500141480a2048cb8007e391f640084080474d00439482dc160e7401b0080f93b00047c801c28734c0012080fceb0000f0808a0d5fe4004208c5af7000048802408003d7324330803c0800409034f088012080352d01de14802c298634002e0816f9f00282080380801d71001fd0802834446000e00edce001da01f564005808006bb0279fc806c080c0d300027c805416a5d4001a0800cb92ff948800a080b04b00084c801e0def48004808016330065b8800c57e3d0004808012bf104340801a1d527c001c08124b50020ac80244a4aec004208002a103a4588044080067f0c518080880800595ac5c908026,
  0x912e5500003c800e0520180010223ff8000803ef48008403f25000e815e8e000202f5be000be0ff7d400bc0820ee700148481904f1b14003e080cdf1000130813618c47404d60819bdd000358803c19034000061419a40034080336b004fec802a080048112d848800801c3180022ad35ec006008032b706255c803e1dd938002e080075103c42c805c0800d854cc214803a0b6be000d21226c4003203c1d8001e086b9c0004082214d00009c802618edb8001605225400560802af1000c10817e08001a50697bc80c83746b400224690e0000809d8cc3000010804208000e941f4ac809ca0efac01300800829005844800e085d2a700018880dc08018f505cfa0803e080064903b51c807c080156b003774802a105798000e08059e3001084839408172c0030048a5c0002080062b003f7080480b6f600046,
  0x802e37016e30800617d8dc00360801639001728800c8544c000440373880046081de8500059480a80803dcf0384b4817c080c7fd0003ac859e080189d00109880921342ac004e081d6db000088806a0588240024a9eb34000608001070666c08032089af8700008c8028081f00d0003fc80020800e170041688070080071f0039188044034ae0003a081293b00189c8026080128f00cc20805e08066c500d20c8012080595d002580804e08009a900b3f48096080568000e08001b799304c8076082b11d0000f0800e549b3c0042080123102d5f0806490085800680880280330463e580324027f70021c4f8cf8001c08003596cb8e080d81ab1100042080079f006ccc80560800115080014b0e9981001c2e3458000208014cb0012d4807608042890239e8805aa64a0c002a0803605003ed0802608ce18300001c806608001850219f8801c0d1400000c08005d5098f5880c808001a5021098800a,
  0x8009490431d0801208001333ed4d480560b198000100815ea7001b60801a024d4c004e08001c907a770800408004074888c8800cbf0910005a08002391abac4800e023de0007c1c29480008080c9af007af880040803b9f01479080121e70ec003e10253000540800a615bb4888048080003d0b9bb8804608007b50060cc802001c334000a0800167644a78807e08479650000fc800215128800fa355a3400e00b9b9c06a8080101f00b35c81440800cf70592ac800c9137ec00585ff46c00120801421010c20801e071bec0018080148d001cec801e0ca758000e88d4f4005e0802197035fa0806e08529150001b480c66d4278003a050ff4002c080dc9f0002d48016080448f001380802c2711080070080017b117ee8803c080092301eff0805a88200c00022b76f800105a4878000e2d955400344d12f400060801795000d98800c,
  0x81736f00193880328f6edc0016245b08012608031db000e6482540809aeb00aec4804e0c8788000aa5a7f40006080c4f70057788024080006b024630802c08017e90c08f88058119c880012a2635400b60b59e0300000880be0800e75309d74814032cb6c001208026690f0c08800408025730bb6b080180801949025b6080c001a5e0006e0806c9101e60483d804d63c00ea177c4001aa0f53b4002401c99400649df6d4005408065b900090c805a021a800044080297500086880640800c83123e70803008001b1008d90802c08987530000b8801201b6a400a608011d1010098804245b57400301ec1a40078080341901a3948006080179f013f68806008000b508001610348a900260817945001cf4801604aaf0008a080300d0035dc80ba08006d90078d88014082040014a0800a6301f12c846e6309b0029ac6f95c002808006c50c564c80483fa8540036,
  0x8092c3001ca4804e31696800562a6c0401120802b4f0149b88156052c2c00ba9b953800020810d9b0003a4826209d65001b0080089f057ed08018080020b0513008078da35500014087eccb000148800c080247f04849080720c7f5ed000004804008014d515266480c8080058f00493c800c028eec007008022bd06d284800c08002ab10164c806e1335b000780800373caf000821c0832a9500026880e408001e7328600803a09a344006208003470d1348804c080010746743080060a071c00805177240040080db8f007c5c80ba080201100711082d2080d15900116c81c6080f5f9000c008018080018d0c1d70801401a0d8005e08008270020c4801208001e70ad9588044022340002808167d7000cf080b00800b9b001610809a08011d7005c04802a7c8af800a203381c0152479aa0018408127b70000d8802c0802195018a4081320806e330003f481c82217140006080017f0bdec08094,
  0x8020a1000958804008009250a0f0880081cf958003a0783cc005029497c00040803fe90006e48044080a0fd0060048084038e4c0030080008903a034802a08009ad0061488034042c30003c0800ce5002988804e070f5c007804c5b40014149374007e0801df500c8088036778eac000c35608c0090080b15b0002a480a20804df902332084920812d550019dc83f00800d8b002adc80465826f00006081330f00015c800e01d7c800169be16400360b2b9000300817c6b001170801e08005b303fef4800c0481a4003c04aab4001a080172300131080940985fef000018800ca22010003e1b5bcc003a0800d2113b780805a08005e7002bd4801808477b90000fc801408693fb00002c80e4080085f00b78c80e40800b29044aac80341332cc009c080bfa100014480564adea800e208002878f6c048054080017b0096e480a808054910004bc8062a43e18009a,
  0x8021a1006d88800c0805d050096b08010080148d008af0807e06a44c003608073f30008b8801a080024b2f53fc80d668c86805cc0811f75000fb0805808000d306bd008072080149f14c604801e0692a0000e08a6e8300001c803c024524000c87e8e4008a05bd20003c157f2800060801afb025d5c807e0800a6f01cde080160803fd302ce7480d40804cfd009214804c080038b0242ac803c080187d012084803627c510007403fd1800a008002f50053e880680b4ae8007c0800f95013860801e1096bc002408004250173ac8012088758004408002cf41d4d0800c0805c29003e1880823123fc00560546e8001007171806660a2276f00000c812c14220c0020080399b0356fc806c058a6c001e05fe700052217aac00261b4fa0004e0800599008fd480280800cc701b684803201bcb00040080c3010042f0806208008cb0085c480120806ae10097b88030,
  0x5f21e8003e0804541038974801e29ea80006a0804679005ebc805a09a381500001880180601980014597ca000760800d8b411234801201aeb000180801d41006420805c39833800123a7d44000a42df5000060801795019eb4802a08d630005c0800bb91b9a78806a0816b7d002cf480188a6c9c004208002e335bd708042524274001e03e3d000785ebf60009c026c28025a057c7c002e080079d0062b88014215ad0008208ae11500005480500803b9f01d194808e394d1001440800e0945df6880060800b93001b6c8044085c72f0000a4801e080341901580880460823053001044803e0825e85000190801e0800dab004e34801208002330722308006080768b00028c8004081d0590000fc80c8abf2540006080008b08000c71f828100100800eef007da0801e0806863000ec480c607d47802a00800595101b98800e0bb474001c0803e65000fcc803808001d30678148066,
  0x81d61d000328809c5e1b6000060806d2b014d4c802e085394b0000788014080020908002ab01757101184a33a0002a3d7574008c0801979000f04803408006850079ec803c0b4a2c00e40496a40006080101f176dc0800e080cac90002b4804608230a7000798805c08003f137e020805427a658005a1a80840040732a8c013e08015050252d883500aad82b000008855608005b3007e248032717f38001c374820001e85d91c001e083859700022880960800f53002cdc800608795c50000308024080274d008448800808020b10007b8805a02d614003a0289b0001e3009e40008022294002208008a5d02c6080620800551049ad4800408009fd00321c804408002a50432bc801608001b101f32080e60c152c02e208016b5017290801008003d1172ad081d608135590000bc801608013d9062fe88116381494005e080062b492db08056080238302497c802a080010d1c2370808e02d984004e,
  0x1afaf000142dfba8001e08196490018f4801eb6c45000a608001c101a97c805071c7c400580804ffd0008948014472d140058080014b1d2a7c80360801633004d10816e080029343d604833c080074f05b25481ee0873bf50000808024080010108001f7057ad9002a08396df0002bc801c080089b004734802a0f43f8007a0801ad70013e4804c080003d08000530856d5003201f34800062a4e74000408008ef001c14800e0abebb7000008822e0875991000064804e080025f06d3408010080326300222080180803383042750800208008414b24f480225b64880036d469ac00a208256c7000078805406beb000261fe9f400469d73b800e699354400060692e0002808ae82d000030803c036168000c08005a702d3c08032426cec023408000f101711481300828fcf0007d48596499bc8008808001cd080041b01a179400608002595021ac80620800f4d02198880040800a63017b808008080003506fb30800c,
  0x24ba3c00420800e87192468801408015bb08db30803a1833e4001a0800c5f01103880223592d400200807c19001324802a08005ad005b70801008002f5606db0809802c9200090080500300be4082d0d5a7e0028606c0fc006e01a33800b221fe040006429198001a195e9c000408001a5041a54801412556c00040a7664003e0801e49000e608004958ae80032080041b00610480e20817a590000f080f8580e400022080060d3b511c803801b40c003410a16c013a11eb70002801b1e00032083b603000124802272d458000c080002550172080b60802abb008734803a038040012208000a7caea0482260805e5701bf3080b410141800a229ea1c021e082f1770006f880940800d3f03b3a0806e9465f4002a0800053080006d05e55100360358e4003c08283790002148108080150b000e5c804608003f102ec50802a08000f103dc748036,
  0x80b713003edc80d202356800020801f670bb724801627ccd8000608008050e38d480140266d4004c080033b19f6bc80240d5804002671aa58007e0632b406c00829a530003f48168065a34017408fe4a900004c800425b474002c08003f10e0c9c804208234c10004c08016080762d0038f4800c08018d119efb480080802e97008a3480160801e95001ec0803801c7b0000498e2d8001208002c5081eac801208001cd01f500803607c26c002a08129dd000240809c3d17d80018080b867000dc8806c0801079001200802a08005cf0799bc80ce080006708000e9036291001c1257d8005008049ab00038880a60803a7904e90c804a0b2d480040080040f00a428806e080c6f10002a48046338370023094ad1005c4082cfe30007b88004080002f164e8080060800265222bf4803e08874df00002880361095ac00581eeeec000c02cb440014037e8c006c21be9c0034,
  0x8363a1000090803805ec40001208001c1080033b021be5016023d8f404a03815b40076080033b463470801e08011a50fd9a480e6c3adc8008e01c71c004208010b10071e88030081c7350001c8804a077fcc00600801ab10041248046080b1f50003a8803212ef5400720800e2f001880809c0803b7b0043e8808e18f36c002c08010a3003ac4804608037c904b5b880180623280020080d0c10006b8801c08101f90008a08098ac9e50001e40018c00120800119080034706adf10010080c8db000210805a4ae43400502db38404c028b75c0320085e4e700008c802a0808f9f00cba8802a13114c001c0785c4001220dbb8003e0265dc00a2023828004009e4e77000018800c0800011080016f20f581004e0809faf005b74801a1db610001e08007db001ec4804608008f90b4fd8800e0b77240046c0aec000146e7868001808003c71a91c88012068e84001c,
  0x8029a700489484e62349b801d20803e3300560480143442ac002a174f88002e021dbc00180800c770039548056254fb0004c0805fb30003d88006080016709da1c80320bc408000c080009557c71080820c1a940006021d20001a0815da9000ac48004145b9c004a0809c67000a90801c1034e80044256e7000040804de10308e8808a134034030c08023c900b2d4800e080011901e4c08102233b94015428275c0206080327500be7880160802e7900093c801425d1dc002e0719280038081962d000268803a08a02cd0000cc806e087ed61000038803008002cf006c9880580875d7b000048805c08065a5000370803408000951563188026080041919b89c801e080007f0681a08022080d2e90005ac8132268f6800440800493044e10809c0800125025948803a0800d5500698480d408009f5a1ddc48022080dd690004c880fc08046330010e08068019a90006c0cf6380124,
  0x80089b00a94c8076081b49d000120803807bdd0001e43083400368e4d08013c0801d1b192f9082400802ff903d7708008080009d080010d01f10101600800071080007f5f3341002c07f528000a0800371009fcc8018080599f00c1bc80020800b2d4de72080360805aa9002074801c041f7c003c0802f6f001014805a0853a91000030802002f41000240877537000028802a046ea40060112e8c020a01982000280800ad9012930811609f0bc056808be24003c0800251021ef48026080064103f4d080582a282000240800d8d00b8c8805a080504501976480b00623a40022081bd51000840806e082c0d500023c801e294f680018080004f153ec880340802a2f000ff08084080045d2ccd188008080c3e9009f8880220dbb4c00a8094cb4900000c801210000f10111c0803208001cd0ab7ac81085ada6c0024da5c3c00226e61c0007403da680094087dadf00003080207e7d9001fe,
  0x8007270094ec845e532a000054080028d00b648809c0caee0001c175968004808001f3040998806c080004304458080a40801eef000bd880160a617c0060080098500549c8012080486d004cf8803c8e0770000608043c700444c8182080046901a0e080fc2db2a8002807783800320800751134bdc80280802717007fd480241a14bc001a1073c8001c080044501413080480803c4f0139e08186080026501388480860800e87019ee880240809e0b005c00804c272568001e0802b4f0031ec801e026f70000e0697c4000a7a70c0007212a644032410de2c03c008497450000cc801a0800f4700166080ac0800281048cd8809e039b54001e2c9bd0002a2062b4001862711c00040802fa5012eac80320800089b346a08018080134f000f7080f001f3700030cb1a10000a0c0abc001864f29c006802055400346672540014,
  0x809fc100158880466f8e8c000810eee40066072b80002e08006410eea3480e40801915067a4c801e0635a000020800397037bf48096cce57000180b8dc0001c519e280014d5332000061c18ac0016080095900ead88030952a5801820d0b9401b408194890008348044369f64057008007d30ab5a4801e0800a13005bb8800405f49000265d77fc001208004c742c5c08022458694000e329d20000a081ab330010d480208305f4002a0801741039ec8803c087ccf7000040804c52a298003814fea80010815da800aa342c7c0052a012e0011a0802cff00ef7c8008080608500164c800a0800053054018800608006fd1d1f6c8002080f74f004718801e080080f0081ec81c20800ac11a5748808ea184f4002445534c000e0801145003218803a01dc0400200802821000f74807808bdaaf00001c811ad59a6000b2,
  0x80032900e028806e0847e3d00007c801008013bb03d0a4803208000bf08000f11245f900480800679064b28806a18651c0020085146700008c809027292c004e032a5800160803c43033cb480187c43dc000e2b82b0003c08008e1004f28800a2ca4bc004208b16df00006080360a4b3cf00000c809e0800af3017b888034080038f005c7082fa9205d4001208087a9002118821c080159b00d740806208b2ed900008c832291c398006c07f260017c08037d5007af880120800fd100803c801608001335a7a58801401b170001808007510239c08024080173300377880040800a31091470801e080976f0001bc800808006fd01bb2c803a08000bf073230800808041330004a080a0080008b080033d01d22100140805c0500063880161aca84000208062090002688382086d12f00003c8044080586d00365c80286069b4003208005f3003e38802a025bd4009a5f784001680800e2f006690846408086d700cc288022081a3b9000eac803e,
  0x3e2300042080293f00082480100810f5b00074480302480f4001408099cd01029480660447c8000c0685a0001c080025705d13880a408012233c1ca08148081170d00021080843200e8002c08093b30004d080280679e00054a1d97802a6080010f0102fc83fe04c2d0007008003c70378f08060080676f00087080867e1f0c00120800047080044f0883a1005208008235606dc802c058f4c000a073fb000540295f8000202e63c003c08001c901c0b4801c08031270004d4804407680401429022f8008015fc98000a036ccc000e0800ddb001868803605e0f4000a124488008c080015d16b620806a0801fe70288b482e4704aac0436081e58900136880248f10f0002008328c10005f080f42bf668002c08264e300025080220ab488100000c8008115d3c009609d5d000b81a1ea0000e0662bc00280250ec0006,
  0x48dc4000c1ebfa400a2096fb8001208008e96e2abc802a0846e2f0002c0803c190fe8002e081fe4001819c764004408184e70009748016080026900e1d8807e08000a74f8b7c806e08005e70043f0820a02de74041e08014d505cd6080fe0800c5f1593f4802808001f705b80c80020806673003bb0801608005cf48228c802a88cd70006c080f2f900544880260806443000dfc80be08004fd8f877080b605272c00de0b070930000088010083eeb100034880840822b13000120806e0801ec103adec801e500f9800c40dce000054080100357a3f8801405ee100066080011b63d0cc801c0801d21000bdc802a08178af00082880b408000130ee7708206080056500307483720828ced000380802208004e100483c800e08003dfb56f60801208008530c7a74803a0805e3100b8f88006d984d400060b1d5000800801bbf0021108024021d58015a080238302216481760ad0e590000088064080009508000df01e8410068,
  0x8114eb002634801208001c90179e8802c0800a1368f980800c0819bbf0005a880c408103cd00096080ea08a8c4001a08169d30001b880a002b908013e19374c005a0852a8013204803c00320329e0008a4342e4003a936e58002609a7bcb00001c80b80802e39024204835402408401a0087d2eb00015481383b71ac0060080444b00dbac80527166a0002c08001c900b8e8802e080022300740480180800be1002c1c808a01ad7800080801ead002eb8800c051880000a0481bc001e0321f000b6080a1530067cc80b8a3fddc001a081014b0000e08010080003b080013d040b01000e07585c00420d8c2000280809d0001e080024101926c803c08021a1003c3c807ad7f1f8030a09d4f400d23a7730004e08001eb017c4c80548c04b4019208001b1080032b028bd901a008054190052a8810808085a5008bb8804c028e60001e080007f03933c8008,
  0xb92b400240800bc335e58c8028039cb400148ce064009a10dbb000ea9e15f40138080065310032c84148d91d4001410360c000a0802f5100b86880c80311080124318b7000e003aab001a80801e25117960805408012230499388014479ed0001201daec000c503f24002a080468b0127c0804608004a900414c801e081f69d0004c88008050548001245ff74008a0801d21000fb080be08006df0bac5480a408003d7005cec803c080042501d44c80580800175021174808c02efcc025008000f10f150c80c60800185040380800e0800b231cbdb4800a0801a89034c5080aa187174005a080d65500078880e408000d3038d80811e080074502b6d482720800335d8e4a080780836b390001308058a3a7c0001e59aedc000808b3b1b00001480221e3210006008011a101e4b0815e0b5cac008e08015b502f56880140368f00034080013708005bf0115990006,
  0x80629f000924800c083787d00005480c808010bb04702480e808469c012808001e700e86c81980800853001c6c81c8080cd4900830c824c2541c40016080027700dad08018080bf330024c08068cace1000160800905005cdc80120803b3900bca080060802d3b001e248018086208100006c80200805a85001e4481d20800d8107cb00803ca831f8000e0255ec001e02e2d000220800c4100c45c800cbc77bc033e0802b2709a268815c08183410001a080220f2d84001e0958e0004e080081500b9648018080cfb500591c800e08022f70014f88082080018501cefc803c0800f0b009804801e0a1e80001a092ad400220d3cc8007abc995403d2080033d00c8b08024a1cc6801020cd105500000480100b0f94001a20c2d0002837b480001e0807c81001f8c802c0800199124ab48004081152d00105c80380f90040040080049d008454803008004bd0af26c80a824ea240050,
  0x805c7d0131b4839a0800a7500f0c082a008001991a460080383af9d0000c0801ff3009a488012080050300cbfc803a05bda0001807ec90001a2baa1400180bc1f4001c08082cf0007bc806e080286700f5c8807c08022730006c08012395acc0020111d24000408000ad5634b4801e0b55d8002c9299c000340827ed70001f8801201a0ac0032080d9730002b08030080109100ebf080deb64d3400de309a480012080732b005fd480943b00c401e28a7318028604ce54029008062ad0166e480360d8a70004268fb2400906f5ec400888a02ac000608002691952d08032080a0df0009c48058082c84300027c801abf3348004608003d10a1bec8018080658f00b9ac80240801a4d1260b480060800083099138800830df8800dc376d70002a08025cd00e40c805a08dc12f00007880260803f9102f914802a025eb8002808006bb047928801e,
  0x8016bd2a789c8012080090521b88080cc01ab38003c1623f00042080009701a25c815c0800dfd10cadc80d202d750002c080b629001228804c08cfd9700006080320801d3900388c800608000ad08002f9030311000a0cd4f4002c0bd44c002a034fd00046080013d0c6da480140800a67d3a84c802a0800b150030b88076397e84004a0a71ee3000008806a01ac34002008000a70505e4804c08090af00cf24833608012fd000c308318080045d0167a0802a080387d04aa0c806e0740b00012080ae4d002f54803c107d5c0042080027708002ef015bf1001e0802531003844805a080b5a3000fe080820800b7b2100e48186081ea63000210800e080e96300100c80069712e8009608001b7033a1c805a851a58001805121800120988640016081fc1f0000a880482d7de8002608038e3002464801608008ef043a40805008030370222208018747370000608954c004603a6080270085a4d50001c88002,
  0x3ffc60003010ae80000c0457080018386ef800840825cfd0000f08206081686d0000ac80ea08056f3000790802e05946c000c2ea2d400120e91480056081eb2900073c800a0d7a480008080d69d002a98802a080048b03e7dc800408000670297cc8018080a1350017c48006080bf8d001470801a0816e5b0004b4805e1021e00074029d98003c0800a819bc900802208001df016584807208000a3131d7880023113cc004208018c1002e90807008001b10dd970829a031944037a08003fd0aa198816082291800680800e75223bb880760803ae1003ccc800c08000490800137096205003c0809241000594801e080010d08002a10171010032080570b00f2548018081045d00276480040800be901a22c8006080424302bab8812208621f50000748064a9173c01080800071023acc80323e35d8002408004ff005390800608004492a1454800608002690160a880400800d3d014b98803208936b900001c85ee0800d1f008678800a,
  0x355ac01da09e7681000010804613a364001e08019510091088054080004707efc0800e16f03c004c09025ff000024800c08ed34700003c802a0652e0001a442f54008e08142810000f080140800907cbf5488040083c2c5000048809c0803445007ad0800c0801bc5000df8805002a7a8007008002ab4a96e8805001b63800b85d3318006e081a8e1000394814201c27800300a786803f226d31400ae31e15800f00806c83000ec88124087cbbb0000608012080594b005cdc800c08092030006fc806e0800dc70e3ca880e2041b2c001225f920016208001e72f1dbc802a5e13280042b7fa5c000e021568006a08000f10f0bf48020081c17b0004b480120814d85001450801e08006550074a48078c8dbec001e041848008a080244101adbc828295baf003f4025de80008080013716b6388102080041b186e84802a08007ed034760802a087713d00002c8016,
  0xd68f740022203f40001e2844b4002a08000e319c35081c4b6c9c8033c01973001e00800209056f908030080030109649080240e60a800103a8018005c130d9000121f38bc004008003b914421c8054080083f331f7480aa092d70000c08000a70225388046180003d1e918c804870f3d400246f4a1c00360802d4d004db8804e4b9aec00140468d4003690b94801de09672c004e08004bd04326085b8080048b042870800e0803ae5050e04804605251801aa08000671625f48006028578002a1fa13c001a081636d001760802408090b9000638804c080030500e100800e08109f7000454804e109978013203130c0018081a5f70006ec8028080a9070022a4809608049450013f8805c09878000ee08001190111548030080132d00378c801802c544001a2ff8a00034080051701edc88002d5f3bc00d808d58e900001484b0,
  0x5be1a40044076d8c000608100610023c080be971cdc019430b5b4034808000c70800305011f2501c63c6600000c08008e9002fe8800608001c900d674804e040a40002a08016af000b7c800ea55b30000a0800329009da480500802b4f001aec802e080341304434080c80800abd2b54d08012081157f0000f4802243144800c808000c7080048105801900282abd48005a08001cf010c44811a0800107080010f0183010030061fe00044278c3800ca03b2ec0002046b80005a03e914009c0800515307f3c818a08000fb07578081460a19fc500001480fa08001015c2b0081620827e5900033c805408148130000e4810e1504680074080295d0b0d5080425cbffc00300800679011bf48016080040f0d908080080819729000790801e080060d0499ac80d20802d4901c870800c0868cdd000028801651d9a401880800e3b1cdefc80d00801a351610dc80061db47000d4080634f00ec68805ec94efc0014,
  0x25cd1c009e078ec0041e0f99cc000808042d3000a648018082494d0000ec803a58e15000aa20e12c0138080f8ff0002d4828663d800000808006d9081a30807c2ba4780006082580b00017480cc08007e1013d6480b40869c2300006c807408037f700040c802e081c14b0000d88032080048102089c802e08003cb10f6f8800e0801ca30007f480240800293007724801e1fd1c80058055518004a08087dd002c0c801608223e70001f8806e0812f9b002c5c800608002ef2369f0803a0235a404e808a5a850000ac8012d15a4800340800f250a5f608026080006b08004070b2c850010d3bd44021204cb50017e0c9c0c00aa4568c000480801b6b0023b08046305814003e080018d0800191049499002e0264e400b40802a9d00da3480624d7ee0000408023bf066a38802a020a540006080e42300214880080800551042358806a085ad990001d4801a4e0b6000a208000ad0484e48184,
  0x87d2ab0000fc801427f8d4004c0f6f0c00aa0800fef156778800a8e9e84001e5ab4d8002008010250057f8801c0809505000210801a0459c40072078658001808001df007b0880060800f07006afc807e01a3e0006a08047c30193d480f008000679fb604811a08005d101dd7886b410e51001aa0807e6b00075c80320a57a07000008800608287fb00033480182fd7fc005a0228980030499798001002782800140800565053b0080402b48800014861e4800160819cff0000cc800608000350b5c20800e0800dd30027bc80180b8ba4006608018e5061d78809a86ef74001407e44c00181ed894002a045ad8000a080013d010cd4804422ef440028080243d0e8194803c36768c000e364298000a083acfd000114808c243d9c00286eda14003e1aa9d00012083f04f00016480760805f95022560803208009a9039f9480a0,
  0x80158f0ecde4809267982000480800ceb00fcd08054255388000a020a0c0054080183b0c693c8108081089d0003cc81ce0812547000600848c1f96f800020800c2f0242d4808a082051f0000708010080037316eb708044080152b0013e8800c89a9b000220c0c3c00aa080013d08003df016ee9006608028df05290480c004d4740012093405100002880340800265080060d011161003c080008b0197288008080074b002968800c0802831015a00801016d52000b6770fec001804b76400060800313039f0880e4080019129bb108018082e4000580800119dc32f0803228daac005a08c863500002880400219180032087b0c1000034804c05d26400080458fc0084080037300439480340537cc003e080f00100010080040800cbb1c1958800e837eb400120800bcf059e4880e40a8830073008015b5002430802a08006550148d480200802a9700b68c80584db3a4007808232bd000a8c8048,
  0x573800016032afc00420851e750000f08036080291100063c801808017ff0053f4801e04cf3801040803f6502a3d080360eb27403400cc84c02c001abc402aa080125f006630811008067370003d08024080040f019778800a038f6400241e88ec001808001253f85ec802c02035c004602c328000808e8c8007008005032c776880120493a40012474ba00020083092f0000a08022a6367400300a954dd00000c800c0800ae5001d34800e13afc801140801ef70010608042080016f0724ac82c40800745002ac480880800029080008b6389ad0428080044304b7fc826ea20738001808006ad7595588032602b3400240a904c001c08005d10282248002098f80005804f8900068339400003c021088001608011f5001cbc8042080010f06b6e880260800d8d644aa48004addaec00244bfaec002a0801247007ff88186082f69b00030c800c,
  0x6d22fc004e08002233542308046512ea40006080006d0b0f288026080aba7002f3c800a081b2c50002e8806e080030100e05481de0801a23007bc082be0806b27000264838a0800aab0139b0802c08453d10000688060d53488001008025cf0bd318801a08001a5458b84801c12234c00ea85e318003c08004d5027b40801e13709400080807640022b83fb0000e080036d131d14808804aa84001402354c005e08007f705a12080020ef9d4000c0e7bec00460fb0e800260a2ecc000408010694d5ca4806c1852bc00020834b2b0000588036aee26c03c64f999002d00801021011b3082762edd7c006c1786dc003c084789d000194806a0809ac3002e20803e08004550062d48070123eac002a37cef0002c1428b8003605c3ec000a0814c6f00082880480a873800060800de701c494802a092ed0d000018800c280fb00008,
  0x1a1ac00f058af8c0004080271900912c8056297590006a080089f0e8e6c8062080c149002458832a0a0f940364080097711b8cc808c0325dc005e0813fbd0014b880360261cc001a0508b800240805e69000be0819801aab0006620b0fc000a08004cf0105908044080572300a828801e0801c4b00631c802e4f52d000180800c25336900800608003f17dde4c803609bfb2300001880367b64ec000c08027ef002874805a0491d0000605c01c0018182a840006080078d00ab18802c7168f00082b9d66c00da08005ab045a2880c6bc2fdc054a1e1098000608000890f5ba48230080016100cd3c80280298740002036958003a080012515570c80080355f4004c49ca940054080a83700015c80b04d5a84007608004bd1711f8803e08422590000ac80300800bdd03c304800a02de2800240805ebb000330803206eca400c0,
  0x10f73c00420803167000730801c0800f290345d8802408039950003f080140800409006ae88028030d3800f60804e3d0007bc802c080032b35b8ec817a08000e9080025f03bf010010135c60001e080009d9d590c801e0803551023b088042080031d04a334804e0ed0d8003c08010b1036e1080d8080040f141d20800c0800737626ad8808008006790031488046080016700dfec801408006ad07333c807e0800b7b5950e880126f51340052578d90004224435c002a093fad500001880a208004c101c1f4802c08085db00f8a4818093accc01c8080026b228ebc84b4080042d07863c80c0080165503eacc8074080061100643c803003665c008e08000490713408020080260f002b008064dc3428006c100001f4e372080321eb84c004e1fbfa0002808089ef0018908054052158004412a520000a080c1150003fc8018cedef4004e080033d4884008030080002b0800071150721000829071000180804b1f032920807e,
  0xa2cac000520205bc00547f3134002c0800923001ec480160629d0002c08006230092c880100434b8002a0ea3b400260667d800646355b001b80807c69000aa085861d952c003208015971401d080120931940076080052f01a22080a8080020903ff30804abca6340088061734004a0557d8001009a126900001880200c6c2800289ead6800fc0800a130f0330800208150010002d4802e088fb7b0000f0804808005d5019680806e0801e010038d4801e080035f01559880060800509005c74805204828800084975d80004029820006e080055d0a9334801c0800bcb005ba481da09645c3000018800608018fd003d2c8054082e92b000354806e08ad4f70000388240080345706c868840e0809815007f7c806a1c8948005a13332c004408116f500011c802459ae54001808011450372ec80840307ac0040080147500615c80360804a8f011c70803e,
  0x1075e0003c01c998001408074a7000200801c0800fd1038da880600800011080009d0e4be9002008001911f4398805e080e68d00285c801e08009f7034dd0809cad5cc8005a08016b503ab2483180806b23016b54810208002d702b2f080305fd4b0041a1fb0fc003208549af00006880040810bbb00261080140808ba9011188803002dc0800841605e0001e0801327007874801c080040700c6fc80300803835009294805608042cb0023e0802ec80eec001e083c7e5000258807a089229900010c802408b6579000044802e08000a708003e501ccb1002c0801159018748802a08041b701a1bc801813303c009c080319f0006048018213f4c016203f8f804d40819991000740819e0800d8b001304806608362990000c8801608003fb018a4480660802ab9000fc0801208002d783ec5c80500801a0302adac800a080e56d0005588008080015108002590705f9000a08000530800059119785001809dde5d00000c80180800fef00d7ac81941f1d7c003417133c004a,
  0xd2f708008c40b91000180800679005660802408003df024f68801c01f7a0003c0800029080003510381900b60802d4901372c82dabed2c800c60800ddb01ead48018081b0590002f4807e77cd300014080268307a728805e03afec0026080038f03bf6080300801fd3003b008028769a700098080b32700c08080182cb3d00042080049d05a3ac802a08789d9000058802404c430000c0801139100f188030081eac7000b3880160802b970006cc800c0a4077b00000c800808110d700265c8076099538b00001880500809acf0001a880600802e7904ffb8801c08002830074a0803e0ed19c003c551b9c005490df3400d2080026b011aa08004080160f2fd8288122385b8c013e080c1db002288801c080071f00d62080e6081427f000a0c8036080003b08002d71301a9021011f0f8004809c17ad000008800608032c9013ce480ae080467b03427080e40800e3b002cd88046038e8c002a08022e500a4b8804408333250000a08040,
  0x80007109f5c0817801e4b001e208184c9001cdc801c08057a100d494805008001070279d4806611202800100944f1100001880680813d470003588010080059904f728816e6d4754001e080022d080050300c0c100440283a800a85f0488000c81bdb000d8080016f03022080de0ab02c01bc165dac013219bec80112080011903423c800608039410340f8803015c4c8001808000670a07e8c0b42e926001640527f802700803095001cb88010080405d000dc880600800e6b00a788801e08006b907610480440e4c440070080003d07e7bc804a08085b700c0e0801008001a301170080180801a6b028710801408149530001d88022081eb1500011480080800a8b205cc4800aa27ec0003201acd4003a72d038003e0800eb7325a148040bd1fbc008608002e319c460806a08000ad077214803c8d9e1c00b0080078b01c4e480287e5cac003208004ff20120082bc0801aab123c4880f0,
  0x8014b10c9c00803252daa40016526a70004a02f20c00220805381002ce880200f53480072080d78300178c8024080136d01534c80e4080d95100509c80f0080049d0690bc809c08133bb00034481b408002a500a08c816a0809413001b50819c0609d80014267a100012080018d43dc14804e08037a3000f50800a2d657c006c02e08c00060809a750003d880060800dbd5b65e48050080151f000dac805e080808d00c6f0802c081744f001c2880480802f6f032848805a080222b03c08c8022080023b0d82d08054034fc80060098988006c08cc51100009080380800239053500832a08005cf11a16c80420801fe1003ec88504224f6000340800269008e0880780800089534648800c0802dc7001f5080120800a3d64eb648018042c3c003038409c009cb3db940038b2ee84004e0457e8000a0c7584001208005e71a74808048080017f275f7080501f9a9000160800fd90c2b5c8032,
  0x80da7b001614804408008f95b26448048080010d080062b0160fd007e08050e3033ab8829e08008050087b481880d6f940288080766f0011e482ac0725cc0018081451b0009f48004080015b108834800201bf68000409157ef00003080240824a51000108800808006a1008698806a0802e250a581c8036659bf8001e201fb400120832a6d000078805c39ec000034228708008c2ebe800010080026b080041b0104a1008a08000ef08004250216850056299860000404f668004a03913c00ba1afc9001000e42700014081dc4b000c98801208109c9004964801e0804ecd0222c881de08009ef006a2c80a80804a5d00c8c484e623ed7000e435fef8002c4d31b0001c0a8708001e44174400740801df514c6548024554f0c0072143d38000c0800f670072b08022036624004e08009eb118a70800802828000360800277007b4c80d2beb0d000425b40140076,
  0x8029f30015e8804213cf54000c0805b2b003c448010080346300fc3c800c0984540030019a94002a08038d7008160800c7383a80032320624026208035c3032ee0834e1a604c002a063e7000447c6318001e080040700647c808e03ec10002a08016e1001404805a0800065173d18804e08025cf030b4c828e555ed00014d8da0800040800d8b1a98e0802408002a5224568801a09e330700001480ccda0954006c4f07fc0042aea0d000728d857c00fc594b0c03600802a5502e18c806a059b800054020bc8002c080896300068081f6159c0c0044080766300028c80460818683000180802a080158f00ea6c804a08008690a5358802208003f10a389c80300800233026afc80b4082e9ab00012c8008aeaf3400ba08009ef004b088064054cc000780800115399a50804a081a81b0000c4809a08a76b30000a8803c08011c31e975080060802203000a448024,
  0x1c92c001804131c004236117000320319c4003a0809d15001128801a08031ff00329c8052080134300e6a080960fbb4402ca0804db3004fe082e81456b001105c2330002808009430036608014a0e26800302060c801a80804d80188080607900281880280237d8001e01ecfc01040801dc500a0ac80120800b576f7f0080286c34b00012080013905553c80320295b8000a080078d2395ec8014080279b00175c801208004d5054788800c07ad50002a080020900b54c801e081fef7000160800a08abbe700002481c40498d4009a0800a9f003bd0801a080060713415c808808001a30125ac806c082097b00009c841c08211c100033480523cf978008c0370c000b211f3dc0014808d2402a6028f88001808cd8830000388070080ec1b003678809c0813b950001e080182d4a7000245972e8005015ea28001c83dbd00074,
  0x8018d7000980803608468a3000254800a080004908003f504b60100360642fc0006083c28002a19a15400f00802a73000654808a80fdc0005c080042d004d088064080203303444080c6081858100024c80540802597000ccc808c0801f0f0472b480760801f97002508804e08001cf080038b00858d002c46f444006c080026900616c801607275000840220680038080021d030958818032fcc801fe08000891c301c80420801acf0fad9884b008001c10179088004080021d0090908018080003b080006104e001001808003710800493013351000208efcc0010080a09900317480208a746c00160801a931992c0805a0248ac003c4c9b24018e08046b1001208806608007cd023df480228baf58000cc27450001205c6dc005a080aac50060a880fc0800773b24d00801808133bd0036f080181e92a001320803edb0277d480aa080715d00cc98803c889090008a0800a8b0afad480061e47500090080170f0030b08016,
  0x80042702f8fc804e08012b3016dc880ee08007b521d5fc8164c975a4000a07941000240b1cd8001e08001514189bc80540800a9f006f24806008013d5016ddc80b408016551197fc80cc8f7bac047c01c4fc000c080201d146c9c801817d5ec005e08001f70164e880062ae0ac000208042f10003e88018080010d015268805e23e29c000e18067000640800175950dd881b8025c480042345884005a07718000240800043075278802804f1b800062fb764008a0813b2b000be880249d548000f001a8200038a65590003a08057a9000d74807a08d95050000288030080d4830013288040080161b05bed880140800655094b40803c5baa58003c03be3000ac0804eb30004988056089bac035a0651e800ba08084230078c48090189acc00b419d27c008208055b70114d8803c08005cb111ba08006d1562c00302fa6cc025a,
  0x8090af008044813208462730000708010081a597001050800ea231640178080bd1900414c81146f00cc00500832cef00017c8300081473d00360480be0805e1301f620805609b1640030097ccc00b2b4ab9000a80801c130a1e20801808001af0f5c1080060b03f4000e0894fb5000098806a58880400065dece800082b21a8006008024af02f1b880a0cad958000c080079d0290408080c115400052080013308002bd0184d5005a08004a91227a881e20b7dbc3000004810c080002905fdfc8014092053b000014801c0800239213864801809966c001a08001cd8fb988803416152000200800a61012c2085a608a486300002c800a080020901b3c080f00802635000a20803c08030df01dc88801408000e9012bc0806a0317340032025a38008208002e708003ad010fbd000e0b0131b00000880d818095800465f682c004e0989100002463db4006062ae440016908820006e,
  0x1816d000d8030560002801a2b004fa08005510d1564810e083ecd700008080480800907007a3080d2080092f01174c804608003b9007440802a080227301e1ec80b61800013522d0080240800c0b0235788004080064701a190800e0fb94400cc1b559c002a0804a8f002f1880100ac788001854ddb80042020724000c039804005a19d538002407ca40001e0802077001344803c04e6fc00500cf73c00060802c810695208102081c7d1001ae4804cd3f794003c0829ca1000ad4805a0817407002cb884324080fc008067cab4005e08000950963d8830208b56400b86003fc011c27148c00165eb720000e085eca30002848052ca1ca0008497bd08000808000492e8538803008037c9000458800608380ad00005c806a080026b0c55088026d40bcc00280802cad067d64800cc28b0c002a3fbb80003857617000ae,
  0x80503501d63482b237ddd800a20801d1b0067ec80a8059364002a08004a92a8ac08074084d9870000c880b40dc870001c08291370000a8807293d914002608018b3018358801e0816c99001784800a052c38000208050ef03b05c800608009052e06b880183702e8003c0c6080002a0800dfd021e24800a1a7bb8000e32578c0048081b5bd00017c804808023b1035cbc80060800757267a3080240b7ba800c4080bb3d007800806244655405567b07b000f0184170004201aa5400d2080042700cdc880200800503078538801e080008b07684c802a08192b30015f88018080015103773880040427800020142340000414dd08005c080094d02788080520c2e74009e08280b700082080840836a690001488082080163d230cac801e0800b23071088801408000d30c30d080240801e13003088804c1c5090006202840c00240285ec002208000df1560008038,
  0x402604002e0703800018626490002a08008c3133eb4804208047fb0048a881ac0800647019520813808000b308000b55aa691001c214128057262ed0c001208030ef0032f0803a025f8c001e0802d07000cc08014d28b28001613b12c0054080246b002b448078026f1c001e027e58006e0800fe9000fa4800465ccc40006080073714f868803c0c4f50001208c15f1000084802a080141b098e08807e0692940032020cd8001608002a50266648008080648d00350c804608059e3007cb0801e0adfac0018024a14000808006a1002e1c806a08003cbba6540801a0800be90032bc804c0a26fc0018089923900005480420800e3b0387c0804808007db008910801449d258000a0aee94004808000c101b57c80268596d800644260f000120800757d0d87480140826d610001cc80ae080035f012308803a08016db017db480d208005fb30a17082f4036c48028e,
  0x80c905003c80801228e2440006cee93000246e7cf8013e5c6b7c01d802af9c04a0041ffc007e082ab0b0001a0803c08988bd000038800a080035f22962c808608008c31bbd5880341546e000020801a7d0b9c14807e1eaba00066aa06cc0004080dea700066c800e08016b5000e90802203e37c001e0800061080033d055fb100c60808ee7006edc805a08002ab06d4708080071ab000100807aa10017d0802c080058f080d38803408002cf00d890803c2a082801e27368bc0012080028d01531080540607b8003a07f5cc00e4080c4b70003fc81b2030bf80028023fb8051815aa08003c0d3990005a02e064003602ebb0001e4f1984001022eb3400a208011150422708002080817f000524800a278cb8002a08011a1036234801808011630027e4800c0800a9700cabc804408028030014cc80600800b8d24b4bc802813fadc0044,
  0x40badc00640331bc00b408003370122648206080040f035fd882e8080625f011078801608056ff00051c800e21d2400006087f7ad00011c802e08002573de438803011d13800982154f800e808005db004f08800c081612700042080600803fd30027608068141a10007e714404001608027550050b880420815f0b000dbc803e1b14a8007c4a55f0003808015cd0aa14080360800dd50015bc80581b5cf40044081708700238c800a0803cf1001428800209d69c00940800bc30127148336080031d11cc1085528de61c0006080c9190012c0803008001fd0fde60803608002ab08005290052d5000232bd30010216d5cc004637c6e0004e080027701cc148026097da8004277382400e208218ed000870800821c6a00004080ec51000a3880080800685152188800a94823400140c711400360804087000a60806008006a10077608034080043f004f9880020800481383ffc805a,
  0xc3c8000c046a900019298db8c00f419e0cc0048044cdc000e0804511001d18825c080020b013a70834a080107b003124804e08010e7004120802e0800c6d00e46c804a075f70002e95012400240c105c000e0c8270006c08141f5003ad880ca389d54000808025e1012b5c800a0825165000060803e42be4c004e083348005808000112242c880800323f8015408025f9014490804a077c74001c04f074004e08005ad05452880ae08036bb0019a481ac08041ab001b44810c220eb402ee08952000180818d4500045080140a2ba8002a0802fc300598c80040802f290058bc8086080094921f6e080ca080041b42faec80320dac3801fc121ad0004223835c001434cb7c005e080023b0800469013c9900200802327042a488036080ece7000c2c81b40bcd840026042278001229c0d4000a01c6b00002562a24006c,
  0x800649b351e88048d8d608001208019cf00d3ec801e88e048004e05d1ec00865b4da0002e080652f000a8c800e080539f0020d8805a0802395009e8c801208010250021d080460802ddf000504805a1c86900008080040f03fd4080346a6c6800320860f2b000034805808a534007208009d93a5d2080380800fd90133d0803608026ef01f03c801c08006c503c6fc82643f9084000e09d6369000008875407e8400008031a900030026ed0000a08015bb00fbf4804e0808e730080a0803c142db8000208024bb023f8c8012186b80005a080022d01ff9c805e0807baf000270803c080403f000918801e080170f0312fc800808031c70015a4801208016ed0082d8800c0801e7112f610806602e9340006023bd800160800125065964808a7133e8001a08004454a977480900c3f5c000a08036ad056370800e0801619071f2c80a02f7d74000676e348008c01b9b00048,
  0x4aa12c00360800ffd0a3680800c08000e501bb28800608000439fcb1c8002729c98003002645800527bede40020080467b00047c803a3511e00008080890900055080cc0800e59357e08804610c88400260800233872ba0803c08007d3004738801c02e3b0001844ed4000140801c4b005b4880240800be10884f080a80802011104f808034087306100007884c80c0c4804be1f726c000c25c72c003004b07400360800acf002b88803c74741000a808016cf000e608034080191b0015a8802608001df911cfc800aab9258000cb4a0800024059c28000c080017b04b96080081615f00036142bbc0064080247d002a0c80080801cb7006b44800c045a940016080063d008808808a08770b700006c806c3bf1b40032cad8e80016080c56f003a14803e08004eb00559080e46afe9801e60dabfc01da06a82803d028d6b80018,
  0x80321d0018fc80081ea424001e03782000340866b53000108804891f7e8064e0801ad70239ac816e05fb500026080add1001bac801c080032908005f3007b0d000e026950000408019fd018a988164401b00000a0803847069f9c81140800223010af4800e95d3e8001808000650255c880241b34f000b208009c7019a1c800c080745d0040a480120800dc9001bf0802608011630019b4801e0b99d8000c28f13000580369c0000804ad50002208003d10183fc803e0800347a7489080120803aa9040324803c61e01c000605d2080016098364003e7e48e0006c19c9b8002808004559c6558820008000e919bcc882440441300380080098500d090802a4491ac00300801b830052b480180803145005c848060092dd40046060e4000560cef5c000a65118000361ee6c40042397ef0005008115cf001ed080602cb0f001a2,
  0x80e1bf0003a8802609c14c002e080326300b0d08096043c14001a08010af1df87080300803b1100a8b0800c0805e75006bc8804229b4a4003608066cd0005388030080048b0059a8800a12306c0002066eb0001e080b31100194c803a080010f02a3c080503d7e60002407ac4800640873c55000030800e09fadc007048d9bc007201bcf0000677fab40090c833dc000202cb00007008021e90053a0801408202fd0017088096080362300047c80a8080919d0083cc80720ab9580198080a57700d58880be10cb5401e201acc804a41cf2e00016299e2c00321e4bb00006103c040040bd7fec005008001c936cd6c800608853d3000028808423edb000126faf7c000472b7fc004e48c8e800120bc304000c08080ad0004a480442045a400221d9040000667014c005a0800097182b80802a,
  0x80224f02da608018080015b671750800608006070df574806a08190630020d0803618c834004e08007e1068e38804e08004d500954c8050080189d0eba14803a1295e8012e08001f300e09c8058080065308007c900233500329a8a28003638efcc0094080010d01a78480780800f6b00dd04846a080007f08002ef0a9ab10064080009708004c70253c9000c080023b330f30809c0c8f88004a08004fd0131d4806c080ac57004f9c81660800b1b003cc080d8055890002c885878000c286ea0002a083ada500004480460f8940001a7cf84c000408012cd00126c8024080af4f00026480060801c3300255080560802bbd02ec8480b208038c504e8a0800e09f2bc003c109364002808003b333d4dc80383529540022857418000808000a3062e58801c080002f080017b0c99c100020808003001874804e2929a0005e082cc6500014481741c11e4002408007b500ca44802a080496900b76082ee146c7c0512230aa00004,
  0x80083f0107f480020800b9b00fb208054080028d00ec088036d32044035a080349101277881620805e0d0073e480be082d06100088880183b9a1800660804b13000b7c803e080fca70007a081923e567c012a111648000808000a708001cd062c790004080240b00b2b0801408002f508da88801808006650040e880ac0811a1d0001e0805408017cb299c8880f005fb9800b40803701006d5080801128b0002e9aeabc0056639d7800a008000d308002510257e901700802d61005c188006080549100038c80f60254500012428cb400940806ff100e664801e39e568003c081c1b70000f080a204332c00f004281c0002be3c48000a080035b168e1c801401e55c004c01cf5c0002179d7000a008010e700d410808a080202d112524819403052c0378892e1401240ca9140062080064d039758800a080009705a4bc803c0801343006c24804208298030000a8805a6653f4001a,
  0x8043f90222e480426cee68000c4d1a80003822f4900022199c8c001a08002e300fae880180802405000748800a6807e4001a08023a70225e080701002c00026024c8c004804b794005208000890285c081023e63f4009008101ab004194800608015c100825080621e925c014e0800fd308fa3082b229535c0014080150b00361c868234e8a0005009dc000046080c59f009774800e082198001208589e100024480760800b93077898800e039e6c007e080385f000490800c08001eb080020b01f3d9002a0811ec9000e8c805208001cf04d160801208077cf000234802a08010fd06073880240983a0000e0802ccf01d92c801e08009fd17532880100c29e80054237fc0004242d77c000201b4e800ba0800293010ec4801e0808d010021388078026c48000c0813ea100050080120803f3b0005cc800a0802db5008b0880242c2080000e0800dcd0011748040,
  0x8c6b6b000090801408046c900483880d2081bce30019ac801008325c000e08010e7000d58801c0800611012f3080d808001e73cd9e082ea0407ec016802fb94001c080448300053480121a90a000bc080abd7001ac8800c08005d592207080900b9830037e08002f902fe3c805e0d5b28000c080055700d0e0803c080006d08000bf6cdf99001e0800c7322889480a410a3b4002a080178d004e708076080848b0001bc8002b991a000040802753048ca8800608005cbd3c8cc801208020e30059588036327504007e0255c000d20804c2d000774806818ed5c00769043e00062081db25000094800408299950005c4800c0809e27006b64804208018c701a0b880120a7f4c002c0806f5300025c803008875c00403138240014080b281000194827a094080020a080207d03800485f00800d8101d7f480120ac17800160800833058d04800e0800d8b0013a0800672eaac0016080300d04e4388066,
  0x800a7f1a9a1480ee4a6b8000381e8990008808002875d84008080080900002e0801e950115a48008080149f00365c80342a8e5c004a0570c8042008006fd7f4c3883160c3894008c27754c00360814b4b000368803c0804c61035ad0800408001b10fa5488080baeac8000408002a500a860801808da1c7000030800c733f98014425ac7000120828f610000848012280de8002034148800280800e1d12a2a880500803bc3001a98808a080003d21bd94805808fb2c0002083e893000050800408027e3007de8804a0800821001c4c801605881800b69b6204011e0800a930890a0805a0800095081a5c811c089909500007c8538aeae540032d7efa0005e0d38fc001a084cb65000310802a076fac002a080004f0ad438802e01ecb400144ec81400400811975002f4c801a091adcf000010807e08031d50228ec802e080008b080038b0215e90050c29ae80004,
  0x71855c00540807e71003a5480163255f0005a84a1ac002a0d88e800bc080085f002f30809a08018c100a5fc80180804d6b019a7c802a08018070016f8800c080015b08001fd0510010020b3fcc0001008000130be6e0801808001a31b93f08006100003510b33c80300217a4001a080003d080006506edb1000a08023a700482480420802c390092b88144af91d0001a3573d4002808015d7001f2c8062080115f00b7f8800a4368b4000e0803b89007d18802e0800755008d6c806e958f00003c36bfd8014e080050301023c800c236d3c00440800d2d1e9f648058080008908003a10d52dd008410dc4c03aa1e44c002f84546b0000e031c1c00120804bf70325708048059a80002e2f57c4003c64b8c40008080044f0300048034026a8400680800209069ddc804e08001bb01ebf8800a08333890000cc803e08160090014f8801007a32800c61ba71c006023fc340038,
  0x815be100030c812208000ef0800359010bf9007008423490001f8823a08008dd006264804822872c004a2c12600010056ac00044080015b0bbe08800c04a360007c08001850d894880e60805f11008b3480400a293a500000c816e080004708001f72ca001003e7c1b5400ea0800fb5000f10804603e76c00b037b2fc00126a9de0007008004b17d3340803e0802335005a3480b40800cf7163204809608004fd0eacd084d402a2180046040a1c000c080020b00fc6c80c0019cec001a0d85b0006408023bf000768801a0842d8b000454801e0808b5d0001d8803a08007bb6341ac80de0d858800140801a89000d608042081d44900008c802808000b501c23c80f0080035b0363e480020801a23007b3880100769c8005a08005bf01014c8066080055716ac8880a43ec780013c080058f01e528800c0802cb70016b0802a0886ae300006c802605ca10001e01a3e40106080110b00f288810408000e50800161012b0102ee,
  0x803f3d02b2c8800437a94000301999e0007a458a5c01900801a17011a0c803c0800e1d0e02ec80628a3070001c080bcab0025f8802a2b709400661800053090d3880b408003d703ef70803808029e30824608118082366f0000f081b80805527009ec080160810fd900036c801aa5236001180805aa9001410800e06db04031e10c13800a86d7eb800060b323c002e08001a502d960800c08007510089e88056068c8400220801aab0d3d5880301a803800c6127cd4018608067bd00162080540800059080011525ef49001ebd6d2c002008755150000bc81360802e9d001fb0803208477d300025c80820de1c800260813b79000b3c800c08025070149e4800654cab8001205aecc002217049000e40800a6f00787880f2027dfc018c039f5c0064092706700000c808c01e1ac00a608001c9080025102e02101ac0c92a8002408006f713f54080220800101067e0c8030,
  0x1ba8c005064655c0084080123101192c803408619eb000054800c2a08940006080009702d25880360c18e4008608013bb01778080241e33880006080241900175c8040086c70d00002480180800a75b18c34802a08000a7062a48841008327e5000208823e08012bf015b04806c086c30b000054804408016f71292ec80580800b3f6830c480b60800751009470827a2e8474000e081eeef0001008022080008902c7fc806602109000081274e000c01cc8a0003c069d18000608019991cb7f4802a081ad050016b8800a047154002a0800f9503c72080120812d91000174814c10120c00100800101025d648002080139100e4408058080011b287c10806808074e1008ec08294080015d02246881da0804789000f948036080238f003da8803a024b1c00a28985c000ba080d459000d4482540a595c009c9dae0400160492c000140808ad1003bc880760800871190a64801e1000011080001d0dd1310014,
  0x587000009a0dd10c00c22127e805ec080073700c6308012080241708817c802408001b1016b54803608d727500001880420804b0b009294803808012b529e5ac80180e30cc00a60809d9f008fb8808c0802e9300bf30800a035bd400260197f00042080139f08090c801608006117ecc008030080013908002dd011ca100240800bb9009708800e088da4001008063d9012c9c81341dbf9c001c08003770051cc805a099d680050080038b0800755005439001e31660400400802831001fec81260801a0500e76080020c317c0046080074f0d4a3080360802beb00eb2c800e0800347061798803404db20013408130e10002388228080004908000a30656a904121237bc004e264af80008561b08001608000ad080015b02da15002c080177725f75480c6080458f001ee88024125ec0002e92b6bc00a8b7c3b4002409088330000248038080358f001c7c800a08007cd05632880504826d801de40998c0060,
  0x9b90d8005216d57400320199a0004814683000180802bbd0088608018082d7930000d080520815f7900048c804e044970000608030b9010cec80a43bf1a4002a0800b6f0f5dc8803654539c0016080016101f770806e0806c590008d48018080058100326c801c0a101c001e0800dc7020d9080e402a558007a09828402f873a214003208000c70d74e080ba080038b00caf4802261f848002001eaa8000608085f9003e6c805e080004903a620808a222594004208001c100e9b8804208251e70004d480920802e0d03f16080700804b850006c0804e08003ad0c81cc806212602000180803cd10592d0804205a50c00220293e80044035660004e3feb1c00cc13c88c00167a9d000036383a0c003e080082107e38880281208b8001408049b50033e08162083771500007480be0803029008fa0806c2bda7800023060f40042,
  0x2c93c001c08000c1083f7c804a08007c3576260804c0689e8021e080025707013c80e408202c70001f481ba046e30000208110c3000814804608021d7003e40801404d4f800640816933000150806e2f896c002e5f7468000208009eb0a2d84800a080003d1164008060080be8d000240806656f3c400020800a310682f080160800f2901748480ba03bb50016a2d713c00b40800aed0057c482b008002d7016404800c0832333000684803c08001751c4e14802a08000c108001fd1aa57100c8080035500a7c0803608775cd00004c80160800fd104bf78802c080aa81000d90803c080422902f94880642a447000448e3c18004609b0ac00260803c1100acd08004080d23500013880300d231800b0028778019002170800c806978801420800151024e6484467c9e9800a0af8288009e12035c001c2deb140020080bb0900608c8034081c06d0002f48014beb2ec007e,
  0x80dcd30019ec800e08002e301ce708048084db27000100803a080048b03752480025ba2280012118e94002a08120e90000d08010080044900933080f208003dfbf2b7c800a08e1b80024080206301ecf0800e080028d2943bc801208b046b000050802202559c0042080014b080055d01a1a9000234ccac000c3785cc00240ada340034080d2c70001bc809e8823e0005a2a2fec001e08085d5000230802203f02400063d66200002080009507cae4802a08001010f7568808208084130004a480260894873000038807e08065ad0025f4801e0a9a800004170bc8001aa0735c007201dda0005a3f916c001e08439b5000070814808053e901ad60848208001f3080033d0104e500060800ce5190190800a0b771400140817add00024480048f80bc002c08017f50183ec803c4a961400041a7f9c0006080013d0297d8808408007cf00d3e080020801b4f07477c806a0a89d8000e,
  0x807ebb003048802a01eaec000601c3c8000c507120000291dd44001e0804ed1023de0801c08544f100007880685ec0280022124d34002c39a60403661e30b0040c08003c7020e9881fe0805c090009cc800257e1580046080fde500083480120948a51000018806001a118007e080296906659480508db9cc00663812800024027758002a080d01300044c800a080160f231f908020081510f001670803c0802c2300ec788034068070002602c75c001c08342f70002948026080188f0012e0802a0801709000c1c81a208654fb0000a8804a148d9c00062dd0d8004c1c9c50006008001d306f270803e080030103394c802a119980005e1145dc00d40803d4300049c8072080a0610044d8800a080026b017bd4806c080327700afa48030254f04000e5e42100018080015d1882a080520a29cc004a4126d802a43f9120053a,
  0x523b80000a08000ad0800107017965000808c262100001c80d208021f102c488801c08000171e25808014076b3800d008008f9002d18800622d214001806f69c00360804819000d5080240801c9900aff8802a080226306f1448032080dbb90005f0817a08017b3000aac81ba080b2c70009d880b64774dc0028158334005c0bbbe850000048042080155f036a1080521be64c0012861078002c080a1c5000350804e08065fb002d2c82b808044bd00063482620609c000600801ec7070500805602623c002808125b9000b0480120821bcf00042080241c1688008a0800a7b01ebc4803008bd1c100003c80260911373000038810e085a3c001e080109100368080b415f2f8001808031db0064d8803c0804f2d0012b0800a08494f500005480301fb954006c0800edb04eaa48054080047f044d3c806c56069400cc0801997000ef4800608000a702c10080020e2c4c00480c83bc001e6de530004c,
  0x80269f0219888004080071f00e070800e856f04001c09252c000c0480fc00980aea94004226881000120802a8b05a68c80b809ff5400241370640036080c9cb00037880f8080e0f300011880222b7ae402ee0800233168d088036081fe1300048c81aa02cef8048608589bd000054806c080247d0dfdf48032080039700bf90803618da9c000a41fd900044080177700977880300260980046080136d04149c801e080003508001e7618f01000e18136c004c05b02c002608001a56d6600801809de7000100801d89001d70803e0800313068c54800404107c000e08003370060b08048080019108002a1034a81001e08001c10098bc80305a5c7400700802089032c94802a080221b002af080268badbc0066080259d0113f880e40800da32eb71080a8080429700038082048e1308032e08003fb0f1704806e0860ed500004080040800fef008ec88020080163d21c6e8802e192684000e,
  0x4a8c80014080c8e7004ee0801008005ab05514080ae080c34012614acd8011401c65000e4083488b00004880660b10b4000e0801145002140800608581cb00014c803c08033b9004f7c801c05d48c0084080096b1b04ec801a0810bf5001fb8803608101ff00029c808a54ec980066312cbc003a0801cf3084618835401f560000e08027af006254801805bea4007e175bb8001e08003f101a26c80060ca1b0001e09cf1c000425356c027008003a102d2f4804401fdec02f80805b1900038480301f77e4001e6e4f18005402f7f000b408007cf00b208800810f8880012a176bc002a080103f08e580800408526c90001f8802c0800ef9001f6080340ab108008c8b38a0000c08077d5012ba8803a080235909278481d616e1580018080bacb002d68807c05ed400068081967b0008b080a2080169300223c81c20e25280078,
  0x80591b0006d0804c6a6698002a6affec005008001b108007b500dc5500f6075b7801a8264d9800aa019da400e40a61e40462084088b0000e883b40813a41000460802808003fd18cbd0801ec836c4002a080008319b780800208188270007848018080049d015cec800603b3c0000608074b10095ec800a0800be135a66080362c418c003666a998000c2a4590002650122c000a6c42f0000c080052f057648801e0803a2b024b94803c34a544004a1ca330005a0802da1000cac80ee080961f001e60800c09b76cf000018803603246c002a803a18001e0805a1f000294808608016e115bd40801c9637f8004e143a8400b40802cb70195b480a2080564b00bac08030081dbf30001e080620802eb703803c8088080141b04f62c803c08029830788f4845e01e26800460800c1107c9ec8008057454005e08005a70d5a808006050fdc0032084d7a90000508004,
  0x1da3c005a080096b013c80800c1f9758001408082cf001f40807005cca0000c080263b059f2881526dbde4024a0807f7900a6b0823c9dcee802ce36f174003c0833bb100023480920237200078a8e330000a080d840024176b1400300804555000bdc804204095000120806295018f8480120800e1d0028c880507422c8000a08000b50774fc808c080f7eb000d348012075a8800780824e7500021880180801b3b00de98802a08001bb0080ec804008ee0c006056f8bc0080043f4c00dc0691ec02c608030e5003d0083347b4f98009808009a316d2e8804609af4b300000c8072080038b03bec88014080af570002f080046059b8006c0800cb500c99080180834b550000c080260cae4a1000004803a08002f907620080bc27a8b8000a349e54007401cfe4004015e7fc007204c5a8000c01bcf0001a08713cf0000648036,
  0xccc1c0012080d1950001f0801e04229c001c7e9a14005c05ad7c0042080d4810043a0800ac0654c0024080e53f00174c80060800f6b004d58803602ba7c00a8094a7d900000c800608052730005d080481b35a000800c4d20000c08007cd0020a8801c0551d0003641ec44004e080013d083b08804408005d157304080283025b0005a22e2c40024081bb8300078c808c0801faf000f34800a0220f8009c0801a2d01dd30805a0805c1d0052bc80365e9350007808000c7044a008014080022308dad880100800f594983d880320800a31075d3c815468e1c4001823d1bc07e20800cb360fe18802a080033b00572c8012080041b004040802408017090017f88006080009787cfec801008dedc0084088a9b9000024803876913c001ed9f928000a17c57400140803d9d003e2c8048080023b02d794807885d7d4004e085530900004080401e15c00006,
  0x83491500004480f008011451c70bc8280080ea4d00044480920804b3b000418805e0800aed03252c803850888c0018cd869400acbd606c00727a5a40000224101c0076085f18300003080720805e5700771c80140803055008f1480120846b85000320805e08329ed000084807409c6bdd00001480e46c38cc0142080277700555080440800e9b0bbc78822608277cd00020482000dbc2c02080800293005ab48012a506d80048080683f000708800c08007e1043b0080080671b0002a22448c0042080166901c748800a082b033000324801a2a707000120803b9b000664809c08080ad007f4c80220832cb9000570805c44c0a8004688f05c004ec7d7f0003c08020ed015048802608005ad0290cc807c71a564003808004fd1a10948012080135701ca0080160807c49002364842811d16404326893200096816d94000a08029030511e0800208018fd0490ac801c080049302df548038,
  0x86c57c008a081eb15000328800c0b9d200016080b0e900b55c80660800d790d6248801e0848f91000144802609063c10000208010080187100bd008060c2f1c0012809a5b0013608000bf058764802a0803b7b02d8d0800c0800397080067f009f79007ea2498c001201ba680002080276b0057948018034b94031e082ec1f000538803a08001f301bd148030080440900419480aa93dc6001543d6518000e04c2a4002808002d7017eec803e3982f0010e0801d5d02215c8040080041b008d0c808608607eb000058802808cdba100001880c6ba2e44008608002e30770c0804003f540002a4d763c00840284f400260696b8003a0800059080006d07b21d0002156b2001a80800449af13d08026080074f01ef7c80a6057258019208000ad080013d017afd008c0e09840012774a88013008003c700d15881641b09d0004c08009d9004008803075b6b8000808080230002a88066,
  0x20b34023e0833ff5000048806808003fb0800595003f2900400805b2b0079988030081b6a3000168800e08556df000044802e080002b0800125055b9100180802bf90013e0801208006d900e9f4806279628800a01b352800e4080008308002a50291f1006608005036818ac817c080043f00a85c80120566780022083a7950005f4801a54c410001608007ed1cb72c801e04d5f800b41597800080026780024408107cb000e588020045f880012082baf30001fc8174080092504090c80d608003a108a0008024083d0d9000078802c5c7760003c080496300080882925b4bd4010407d15c00de04ca000004080152b0bd73880420604740006cefb08003c08010731671f0800c8b68780002429aac00240800a5701d27c803408000530484d4800808008e125ef7c80dc08003fd8389d48036a5c690015208040f9015bec812c08009770076f481a2041910008a08285f70004bc80aa0216b802be,
  0x80335b05788c8046080236b0619e080265020cc002a0800fad094ac0806623d334000a45d560000808030010009108030057a9002f8b5c800000c080051700778880200ab9a5f000008803c0800acf0c5c5083a8080043f0a2be0834e3aabac00940272ac001a08080e10088a88072095b95700002c80162ab448003008000a30375a8804e04c4dc0066080156710b930804214c46c0024080112700183c80064cf9c8005c08001df00ad8080d008050d50364208030080059900a98080021b970c00164de3500026087564700017c800a0801529000c30803e0814c630000ec8084583744001008030c700d6748030081cb2300188480140f2ffc0004080bb4f007914808415648c004208032ad005730815c28f8d8009ca257c002421fd8f400600801837002b1c8024232e6400120800e2f0044f080a8295cc0011a0854a4b0000f480de0800607032b10816e,
  0x89869c0010029b44003c084439300003c803e55c250003a08044450049d480500800e5706c19c80540c96ec002e0800611002aa8803c080011b00ca8080180800b5100db30803803aca000a801ed10008208005db1c3614805008074fb003004800408006f7001fbc801e8a66d80084080164f001aa08012081e4550011ac802608135590011308028056d60002a080087179f47c800208000e30116f8803a960804004802838c00740804f3f003ebc8004080157d1ca85c8062080b96300b4108010085cf5100003080ae02193c00840805a4d00105c840e864e1003a2025e3c01d408000e9011e2c8014080006d1238ec80180800cb90542fc801e4fbc70004c0803463000ac8800808006f7004be8800408000a709fc00809c6a879800200819d170002a8801e119194003c25bdf400120800d8d09cc50802408009e305d1e8800402082000680800ffd0078b080104a17500002,
  0x808bdb00160884bc4586a000080804789001630801208045f700be5480242b1f0c00640800185010c7480123936a800120484a4004a06154000300800407027460808208001070706748012080374503c8e880020350ec004c089598f00009c8086081986700035083bea2114c002a095dc000200800047b99f00802408001616debd88018032e58005a022ab40024080577d012b9c800a080026b0fac088066320db4006049257c0192080021d02104881ee0825bdd0000748054080715f0115fc80a008006a344472c80180800be92e128c80b41f64640042caf3f8001a035ac4004008007731807bc80ae080bafd00514880020819eeb0000c4807c04551c00029c1c8800300753e800600800185039bd880060581ec001c18f15c004208153c5000b7081a008079af00091080a81546a005ca0800493005e9c802a10eda800283a5e880002,
  0x80014b08002690b8f75006c0631d4000e1a87f8002e04a7b403c608004a3080094f0036010038080044920d5f0801c08eaedb000018803e080354100049c801c05658c0024080011b37db44804e0e2d40002a66e1b4001208138a7000f48802407d100010e061adc003603dcc8002a0a4a56700000c803c080479904b2c480c80b6eb400125b6298002e03ebbc003c32a57c0056055088003c02480000422f0594000c68e7fc015c0800ae5003c14814a08142b50002a8834808124ab002af880480a167070000088082383e2c001208000c7072150c0122cd5ac0032132308005e080051508005cb003c0d002a08053ef000888809c180000d5f7300800808004eb0038508016080655700fec4806c0805ffb002514808c080b9470016dc805e08015650b5c388026108d940046ae2040000c08028c1003ca8801a08013c301a14c800408000c50330e4803c902c64004e,
  0x803e110165dc80280802807027abc80261309c000340f4c98003c0806a910085e0803008013c3014a00806e25a95400f00800b9b00148c820a08006f7002bf080420c865c000a89edb800380809bb10012b8800a08024d9000d1480721234b0003c08333c100010880180801d690050b88006081001500108c806008019a900c0248026686ad00010062f100096080292105655c804831293c00300800239093da482b40ac10c019808006ad09490c825e0801237003860800a04aff4001ecf7a700008086298900008080060241f4005208010fd0013b08012080121d0e8524806001c254001202a408001218c8c4000808004931494bc80240803c6b000b84807c1fe9b40038080018500eb0480b2080010708dd808066d1e7ac0182080003b1ebb3080ae0800f430012c4804c080ce510005dc8018080281b002ed48012080c2ff002718800c0807aed0018f080305607f0008a,
  0x81a147001fc88002080a8d70007e4805a08000a7018920804e0c5dbc000a080139300603080666cd0a4000e080158f003388801802760800102f944800320969f401aa080394100140082da08006a3009eac800c083a55b0000cc8032a684f000e21592ac03680802b990169cc803608006b901c790800a02145c00440804ded00f9bc8010ad0bbc002a0b52c000360312fc001203e970001401a22800280843d800800802089011198813e12cd9c00103b13b4001e080008308000e32e6c210008080028d0633b08084026df800be081e26300194480420817d47000528822408e480005a08002090473b4804c0800b651df19c804208017b3034ad0803208001f700ad5c801cac314c003e18f5d80096080011525644480468d4aa000e00801337001fa085c8080028308006110095d100620801ac91368a4800608003b3011b408028056490001808039b30017408032,
  0x800a9700619081140abab800180803457014638805e01f3d400a20824f53000078812c080052f003fc0800c08132970001f8806e0c7c4c00060807075004e40804808000d303c7d080360e228c006a1c485000aa080023b9409e4803ad8f618005408007d301db80806c2ce72801940802033003080818a080031300caa480720801c8d0022c8809202cf84002208070c3000720818801a69001a408036610022788060086cd5d000028805a0801ad70074548192dbd1f0002e080009d08001511a175d000c08696010001a48018080456100d6a4804a080d939000508804808018df005f78800a08006fd00f654809e080acf10003c88048080283d00e1c88046043a1c001e02b5c0002a08002950cb484802639206000ac1fb8e8035a17d05401885db41c0262080cd6700024080b0080d32b00026080c4086419900019880c608036cd0319bc804208027c5013c08802c1b947000480800f670a6a208004,
  0x50598004208000ef03222c81ca0806b87011d7080ee6dc554008ca78c1c000a080c4bb0007f881340b7460007208046030008bc810c0800fd11b158480e0035fb402bc080d06f00017480ea020f280024082ebd100081080540800611019158802c11c890004c0802659000648805008002ef0b8798800c0800445024b808004080035f0059b8800e7fefdc00043eb1640014080e0b900010c825808002bd6996448048059a3400540a669c00480800cc70640b4802a01e3e0057608001d3080023902ac4d008289be30000c1c726800202ce118002201bcb4003c08005990341c4803e12c4600022477cfc00b0040484000a080395b003318800e0cb0ec010072f5c400128f40d8002a080392f00102c801e082552f000078800c100044f0159c080240ce6880024081205f0016b0807808008e163e7c0804a08005a70b4e8480460796e00218,
  0x18b6680066080891b00c8ec801e08047e1017ea0803ccb7a5800420806fcd00395c8018081b4250000f4803c111a04001608012bf424fb08074126f8800360cb5f40010080017b0800185038b45007a098228000a0b41bc0026028bb802a008001cd180db8802401ac000042081bc9b000b6c83848c879c00421add300016080074b004b24802a61311000b408009f5003a38802c08011ef00bd70802269795c0042d5ef88000e08004811a14dc801608001850121208144490e48000202ff44000a0636000014085d3dd000028803a02742c000c080273703df2c8018061eb4005a080ae5900220880540841fe70000c0800608080230003cc80180812ec900027c808408001f717fbec800208062db005278802e038c7c0024080acaf0025a4803c057aec000808001cf009cac8082c7d748007e0800089046c5c800e021d3000a0cb55300024,
  0x811d3b001380805a08009a31c58c48006080010f0be440803c080264b01a9588036061f5c002a0800905236bf8801eac88ac0020042b8c0070081c4a7000084822a4467e8010608000fb1327d48026081c7b7000080800a082ddc007a05f848005e080038b110c1c806e08252e9000560806c08eef804020830e2d0003a481560bbaf8000a08003a9012ad4800c0800b6f002f348080080102504270c801c8b550400020816d3900253080700800407032490803c08211bd000288800c0800ae71ed680800e27e384000c08039e50333c48018957ee400180390040040080359b043e6c801208003f544c2f880a239879c0002080030500d90080100807a0f0014a084bc08012df068b38832c8d99d0000a93990c001a080b2f90003e8802808018b3007d28804808003b31c537880240802b990afda080e6080008b080077901fdbd006a080da71000300801e100000ba0d424804408acf55000044804814cf540042,
  0x41f0000660a1cec0016080098500da28804e080dd390068348032080035b9ae7b880d2084d4c001c0802c4100297c8030080a1fb000d8c805a0804625013c988048080594b005c5880120fa98c001e0802285061ba8801a08fb0b1000034800a107220005676bcf4001e08009e3014618803c5d6880035208039230005dc809e080130d1ed4e0c3a2086016d0001fc808e164040005408004e1017568801a0d0d2c0030085986900014c80242e759c00600d120400120800a7f0e95d8803408005a73914d08054329d1800ba0801e6d045024802a0800c41133200800c08b1f59000018801a021d7c0040098280d00000c8050083da2900016c80644c0014001a4b2828003604800400220801bd91be26881560b3de4001408004a906adec8436328ff8015808388390000f880340960300024080535d00ceb88014080009504286080a0393d20002c1064480004,
  0x801e0b0439cc80de23fab800880801c4b002568803c08be969000060801827a0500002313f84009002b0dc01121bec8800ce080035b00631480700806cc7000f3c802008026c30014e480102a9fe4001a15eea800060800137080d048022080bc5d008d7880e4080715f0051c081ac08061930249c8810e08006a14b742c8234080263b002be4801008008f96cc7bc8018080385f0311f4802408003e5003a5c8012080077305ca7880600800f59015678801202c6f400020810d81001c4080100457e000de2e9c140030080010702e8248066080017b19a9b880800800a81562c78801206ba14003608021c7073df8802809e8ddd000018803c05e0e0003008004fd8ffe80803c0801fff133f0880260800c6d0092b48016080191b013830800e08002f50b4664802e0caff8001414fd7002daa4642400300a95cc00b0096be400cc9f03dc0324038f3c00460ab0300008,
  0x804b6d0153d8809808017ff000ce88570d0224801f2112c1c003ca90ad40024080570100115c806a05ce20008c13b8080004080022302bbc0800214120c008e220da0003c0805e130004f88006058044007208020e30559f880742ad810001608000b50aa94c803c080008327bd848018080a1b7009e1c809e23d04000100805beb00bbe0800c0850341000348801e0801c99000ce4802a8a62e8004e08069c1001cd4809e1e45e001180832d0d00015081760815cad00183482d00805e21001cdc83820800b6f18f060802a080e33900015c800c0800aa900327c809c08018070db63c81b2080015d00f3f8802408010c1039350800408003a935d078804419d380000c086bd0d0001788028099be8001208004810a2cfc8020080055100ec14803a44bbc000063d5bf4000208001eb0073f080a80805bc900e2a0816841e4500196abd7dc0012080011904bcc0801e08001eb02643c8170,
  0x800c070c6de08008080093508cfb080360f804400c4107a9c03ba08001a30d7a1881ac08011c53b69b0820808003cb003c0080480800eed0019b08008081f7e90000a0804608238370000b4809e1d37c800180800a310086c880060803d3f00331c807808013930e7044806a0557b8015c072960004208002cf00f324803c072b1c001a0811a95000350801208006410040cc80062a9580007e3408d4000608051cb013628801808000f100fd8880c45f4240005408003290390d880603321d800fe0800bfb400fcc816202f16801aa080037701018c829402d31c00f609f0b000221ea6d4005408001cf00c474801a08008291060f0805e07431c00060800db7062c58808c094a50000415c108004a0811a1300037c80b40803a2b013e4c801c0800bcf2284a4801808006fd93506480380800425771244800c0801ec102f1c48064164db4000c06894c009c0873ce10001a4801e,
  0x87312002540801777101ba88102080413b002e34815c580804017404cffc002e0800a6f001b78804807e10800a4083f600058080090704e7b0800c083a27f00004880124e5d6c00200802e7900092c8022080e6bd0002108054080298703cb888020176f68003c08009430549b08012750d94000a08016e501fb18809e221e24002a0fda78012a08009e3a61f9480301f07f4025a080061f007120803c04ca18056e0251ac003204c748001608775c00240802e6f084bf4801a5b724000b84ceb7000020807f5b00076c804608003b31020c0804e203f940006080775f001578802c0802a01076dc0801008004a97c9fe080263b87bc003c3aa4a4008a0745b8005e167afc00424a48b800660800a1f0071dc8098d7c6ec00780c174400307c85cc0016080030500a35080860577ac0018086fdbd00002c803a,
  0x803db50011e4806c08016390020d480ac080006113d10c802008019cf1bf794807e0800a7523a218805408004e102b730800a080079f0046bc80621f32b8006627d1a4005a0800301062128803007b548000c0c370000483fda30002408025f9001bf88030080036d030268803622a03c0046164bb000060800ae505fb74800c0801945007b0c80200c33fa9000004809c0807051005f248496080cef500013883b40800c2f0547e0801e0800599019f8c806e08002390269f880b208059750026f4801809318c003805fad4005401b6f4000a09c361f0000188080080800f0032788036080a5d90015dc80368a1750004228eb5c0004080020b1859648050080fa51001a7480060828ecb00024880180833f8000608380e100074c809408031450594cc801408003d746b484804808efac00780800fa1009ba480102baf340012080048b091248801abc0164000a08000830a8d20801ed22acc0162,
  0x1abfe0003c080058100544880080801ae3023c7880ba9b85c4004208606e50000e080221b441c0060087a159000024801822649400360800025080031d198001009208016d30869bc80a68b2c900146084d6403160830bb10007f8808c753140017e084297900017481282181ac00420800a6f04da10803c0305c8009608017b901cc94805410711400708589b40002110cc000640800b5d0090488006080332b001764806605ffa0001808020ff03db90803808002092f73808064b447b8002c0807597000620802207115400328efb3800de0800337009fec820808001c1080048b0132cd0072ac0b1800324456cc000608000e920b1d880dc08001bb08001df00ae610162089ade700009c83c0059fdc002c51059c000c5fe40c001208c5da1000038802215eebc00780800ed502d2dc80060806c830004c880681657e8001c745a40001e0cab840050,
  0x690ec028e551f60003008008bd01c840801e04fd6c0046463f98003c08104b3000780801808023c5000f3081c8080006b05064080f0144f60002a0800107b15f64800208002b30055d880180a4bb800041cd1f000081219c0007202cdd400040a1c05b00000c808c08005e70028ac80060830eb30000b0804c053ef80036122f1c00120d7bc80024494f40000c3e09b8003208006cd02aecc809a0816dc5000990804e0800a57001c2c81fa0802bf3001880800608030a3009df4800a6646e000263d469c000c080d0bd001f0c80d6080981500333080920800a1f03164c8046081f2c1000120803809ecf001d80800be1229f80832c0a4ac8008a0366bc001008053f5005a24802408000df080010d084cfd012605f2e0005408001e7049ab88026105e3c010811c56c004ed1eb4000fc0ebb38011e6914dc00260800065080009d02ac410010,
  0x8015b5000b64801a0c0c68010008109d5000108803c0800139041010809c080007f0800293027ee900660a4a6c004e023730005a01b594005c0805c2f0070848244282edc00ce08016cf00f200805a147eb4001608003f5004560809084600000ba02ff1c010e0802d3b002fd0807a18956c00060804b59000e508040080cdfd0033f080240800061080060d0462d9004a25fbdc008a08002c5005f008016373b8400da0802c39054560814e0801ecb00132c83d405553400ba0803e87000398801208025b10043dc80f40647640002971048000a08009f704112480560803dc903dd38805e12dfd400080a5d7c01740808f8d00151c809604c258002e0587dc006c0800647003144803c080131900aaf480020e2fb8009408001190706e0801e5bfac4002a08012df001ef0803c080addb001428803c0800061034260813a01df3c03340802ac508edc480780800745002d9c802c,
  0x524940012080025100756080420800f7f0039fc8084080033d21c294807210359000320801ebb0012ec80c408002f902f79c8258080006d080008b0562d503500801d23000ac4805421544c00340aacb6f00000c81f40816fd90021f480d60867841000030805c3ab35800d696bbd400140322540042082a71b000c80807216f484002203c8b8001808013f9004d288032080016f77078c8012080baaf0008208018080042d08005f300a3310012a551dc0048080076d0082cc802e627960003c0800d2155a898808c08029650450b0803a0800be90017948018080135d09b46c803cc23e14001e080003d08003290ae3790260038d8803f640814c00900d783c00182fcb94008e0826977000060805627ac540004080aa590001bc804211140800c808004630049e881de081595b000114800c259194001808874c000e0807033015e488036a6e55c000a08020ab0277f88048452b3800c6,
  0x896280003608127130005f480300835b6d000654803607c66800540800a49006ba08018080001d0800047705811005025bb3000161aabf400901bd8cc000c02b5840002251b580024830e6000a20806be10008d481f8080049d5ee65c819e0801ecb067fd0814208020ed0150548072361038009e080017f0214b482569859e0001297fa34005c08002d72e20ac805280efe00002080492b041c14801e6820a00040171ae0008608043eb0004ac801c0801bf701b15c80627c0f180016080062b0083f4802c3dedcc001c08001b166a734800c03d29c00d20800425045c6080363fe25c021e08055b700386881920816c450002fc822e08012fd015ce8821066dc480040094698005c08011a70147a08172021c9c00da56e6d8005a0801c27001d8c8006042fc8008e1738ec002c080a74500262c800acbb8c00012080243d05fea4800c,
  0x7167c000808096310001f480120800095157540804804f510000a080388f000a8c8002b96c18004606009c0038080014b0800529015365000c0800e9b1da1dc80522c7d20001e39108c001407567c0010301aac008c0804a8f00034c8054080ef2700662c800c16a30c0046037d8800086d8cb8000c0801163271630801e08068ed0009a480549a378401a82103fc041c859ccc00c631b7b80028041d7800020b6f8c009a0af7100006080e7d7000234800e080033b013118809a039aec004e08089950027d88026076e8c01e6370ac000e408080db000278804203b08c004c08018f5000bac809605c730003c080722f002ec8801a4c714c001c0ac284004a605578001608094670002f482901b9cac034208028130e1d5880048da62000140a2e36500000880360801ead073dcc807e08000ad55c1508028,
  0x21228002c07c8a0000608053e90042a4800c08021dd001e34802e034aa0003c08083b100a1e880320801433001a14806010e99400120802a730232a080ee08003ad0b2ee480f208000bf080056502732100c408e4751000048800209864eb00001480343fb784008a105e2800146a18f0001258615c0054084369100007c801602aee8008001e908014a1a3ecc03780cc8bc022e08004e100a97880240920ae500001080f63920ec0018080232f00083c80881211dc000c29fe74003e080011b07de70803a05b5e40030033a2c0066299d90005a08001cf0159fc8074351d24003448c3e4000808007276c9164800a9da9e8002a3f1d94002608008f500297880880806b93011628805608003970a67fc800a34483803f008009553f439884460503740016080c56f004d40804e127c14004e08003f14ed7e8810208036310006b48108,
  0x8001a5008dbc80060800737002890802e0815c8f0002ac8024080031300675c808408000a302cf1c8044080210d01974481c0053a9c042e08003c702aa60806a08004eb00b0648026080044500d04080c0035bc00010080033d04e660801e080119b001be48084094bfc90000248062062098000c080f8c9004e80800c080042500a0a8802e084f38b00003c80121a6b080048594138003e0b95225000004804808001d302488c814a080013900f7d880121c21fc00d00800b89056bbc801e02a648006e10000659a5efc801c089ad8100006c802c080253d002b4c80100800191080b4480546d6824003808017090035748066080015d014f788004080116f0a464081140db8580008084638064c086b500066080040fd4040c801e683988001499fc40000a0803cf703d0d48020317b9c01aa080008308000e502e1090022ab1f74001e080044500acc8806c0800029a0d7c0809e0b7994000a01d1f0003c,
  0x808bdb000530804808004270c38208046080085300a8fc800e0803a6701ffa8803008014cb1fd5488070d732f801e009fca8028a0cd2b2b000004807e080010f0a755881a208039af003e04801a18cf7000a00800257089f708134081e07f0000e880a80800c2f386be8802808016d92e3128803204ab3c007008001615fc8a48024081852700041480b432d9cc001e08073850105a88032b4fe1400168a9a080018976368006e18ad9c00b4082c09300014c801c0800c410033fc804e10002231eb22080f8080224b005e90803608012530bde8c808a03ccd0001cd2fee8002c080207d01ada0803a0800e57032c948126080c0b50020a084b00801393003780809e60bd4c003a08038a70004b0800876274000460800595370ac4800e080127100479880120800edb5c748480d0080c005000e1c803ca0b18c032008005150149e4802a09ac18000c08001d308007270093b100481fc5a0000a080035934cfa48008,
  0x8048b90034f880023e18b401d402a10c003a0801d390b81e88050080078b0030b881f008001a303802882d608000291997048012ac7388003608008e10318b480420800e350017288068080017f0841b882443e5b90003e080468b00077c80d20801cf30021108004080028108002c500bf8900204095e8006408037f703e76080c8324290001e1b685400a21212d000e4080071f0076e8801c080048b00d830800e080017b0379cc804608140800de080e2ff002124809208287c5000cf8805828a7d800321966b400160804bbb03a27882e406e500043602e50c00ea7cd7c0000808020fb0280f0800c325808003c08006fb013720802e097d3e900000c8006083ffbf0003d88014064930000a5490b40054094b3c000c3ac6a4000e063220002808007130149d0804a0a5a7c007e080003d36e2c080040803835000c18807a01b4f400040d977c0086,
  0x803ae500b928800e045f5c00820215b8004a265c04007ed57a18010c0be92000c852969003ea34fec4005e08000c10372c08024080f93100226880360801b9d01a58c8054089a2ad000024803ca58f4c004419a1a4005e080002f082638813ebf53d4001e290cd00020080d811000950801e08005ad81272c806440c49400b023c68400123563d8001e037124002e080033d005f7080920800b1500db748028080048143b1ec806808005ab02fbb480a0304a64003208003ad05fc788024080015d55f1e081ae049e6c02060aaf47f00000884560800b575a836c802208016bd0463f88026082480f00076c800408124ab001adc800808006ad00476c800cb62d84000405ebfc0048080011500f03c8036d134a80042406a64001e1036c8009e6718b400360800cb304e820800a080051709fb4c80de080332f05ca908012067fec0012,
  0xc9fd2c003644922000aa0802aeb00097c808e080055d0dc4108018080030508664080a408000fb080028d0216f90016080a7b90001a4803e84b5f0002a081a1f100012480124b9b48002a1b2dec0094136d7c02ba32e628015c0800a3103337080100850411000090800808002ab01bb0080d202444c0082080005908000f1065ad900380932a1f00003880b820509800d40800593394f3080181659a000340805f63000618803c080002b08000353fad41003c0807a4b000258805c08080ad00e050810c0801085243c18802c0862ad10001608028064a70001201afdc00b40807033004b8481464f500800520803c35000f3c84080800151080030500eb4500800801fd3000f8c804808c61ff00004c806a08033a3041e2080320a408c023a0e709800900811543000b38802a71d91c0004080062344871c800208000e5118078803a3d6ac400420802a01001170809008004a9003330801e31d46c00540800ae709c6cc8012,
  0x8006795584808002083ded30005d4801e50c9c000520819b6700009c81281d93540084080089b001f6c802a0809dc30003b08358a2d140009e0462a4000a085799b000030801a5a769c005e080006d022500800e03589c002a0808baf002770806a080006108000e50798250030080262708f97c80e00800e5722af3c8006032390004c080079d095b38822abc974400cc0805cd1000a9480b415028c000a080003d044550804204718400205ab194000408067310002648036776b0800b401f4100066080006503447c80620833b590001a080b4080017f01fb88825c0803ec302ebc08134081a0ff000208800a08005ad09b8d480140e5d6c00540801c8b01cb14806a080042d00c4e0813e0a6600300000c807808790c002a1483e00072080229f00261c803808001df007bd480180e8b64007e0800035080004f3354a101d808007c900411082c42ebaf800140806db1000c8080480800071080014b06f9710052,
  0x8f598001e08039830008ac801e08001b70099c0801e0824c4003c29fd2401222c0ee8019269f1840154096350d00000c812e2f70200030080036d0168408078aba1b000060800a8b0249a4802e080335f0038588150082cf800900800617014a1882166c49d4008608076730008f08016080590300627c800810069c000c0637dc002e08000a33e094080120808f650003e4802c1909e400760801ec10053e880140809ba10007d0802208004b128c80c83da0a7c38001e08000a7080075101dc2d004e080b047000860800c53d338000a653e5c0096050208002c0802afb005530802401dc68000408002ab9ec3a0803208395ed00007c806a048af801741014c0003e0805ba3020354806c0801d3f043f848006020920002ada5f0c004608000430d7a00806e080103900d3cc807608008ad205ae880ea080279d0588fc817a0800071043cb08066081b875000c3c8012,
  0x469500036024a5c008c08030c701af4480b80962f4001e0801b250a6f80806c0800c112970488224080074f27e6e0805e08016cf00278485fa080008b02973080500621d000120800355150cac8046080edbb0001e0801208000fb00ed9c801a0827a930000888010080458f02c448802004fb5800660800f5b0654d480360875d51000110804c066048002407797000141835a80018088bfc70000388046080519700039c80180806e0300b97c8042083dec50001c880180800709036af88032080772100d84480a00801ca5064b84801a0806f3d0161f0800408002e3102c18800c0800089080010f2703310032034d1400b208002ef2a388882de0806a4b00d5c4813208259ff0000e881fe26f77c005215295800020c637400b408002a108563c8066027850007e22da94002208039bf00ecd0809008000470346b0802a080317f00396c800c08003550079ec802408018c1018d8c8060097cc7500000c801e080016f00d8008024,
  0x8165b90012f88040119358002002f648001223de5c000a223ec0001808003010172b0803008002e304dfd0805c0805afb012e388066bc2db4001208029a1046a48800a2bba2c008c0802abb014a1c808808028c10164dc804a08002a509a05880f62ef5ac019eb3f770003c3392c800101166e800062e725c00420800ec3078bb8821ecee07c00a80e22d4002808000ad01faf4800c081ff6f00017480380bf98400400804b0700090c80069a6818002a080023908cab480080800d2b03b1ac800a8b8000005c080005304cce8806c7d4a90019c702fd804fe0955401000024809809dbd40018bda804001863b7f40078818ccc0064080006b0bd8c4800caa490c0026080e22b004c108024085cb8000605a2e400040833cef0004448006738138008c08068390005f0805a0201ac007208077ef0009688064,
  0x8007d30040dc80300c35ecf000004802856ccc400020819259000bb0808808007eb027d8080260808c7b0037c48010106f8c0012044490007a01f81c0058b1ba3c00982c402c00361c3b10002a0807aa5005c6c803c080013908001d3130985007215940000220800a490192cc8098080068306502c81020800871022ca88174399220001e313f6c001e08010af0e9db8805e087650d00009c80c80800a75010d2c830c0807faf017a64819e01e18800fc08ed07d000050805268bfbc008c0ac4fc002a0843beb000080802808035510543f080180800d8727d50080420800029080003b198685005a08cb4cd000018801208008db00e3c48012080a86d0007808018a3d7f0001808004ff013b60803601b1bc00b0080073718a2d4801623aca800d20800161627a8c80683fa30c016e5bbf5800e808012971386a880b6084d89900021481300824f890002ac807409d9dc0196080009d08001a31b6a990338,
  0x47f80800140803a27027160800404f488001808208c9001368803c0800137080035505a271006e08076b7000a048048080016103b234800608050530110f88004080048b5d0c3080ce0801ab100b93c80300801d1b04d1bc801008012b9254d6c8050c4e3140012080959f0049f0801e060274009401ef3c00684997e4010c02ddec02c6a4ba6800300b02e800be0807b40152173cd803de08014e700169c80ae08000c527a4e0802808088eb0012f0801a1800011dbdb64806627533000220801c4f002f04809c17d7d4003c052fbc002608005c9004190802203cb34001e056850003e1afe7c00100800ab501881c800c405e94000c080491900066c80c82a514400640800ce30039fc8008085356d000184837c080150b009b04806e06aee8000a0308ac00143a220c00300d8f1c006a55bfa801fe0801369007cbc82be080011b080017f1d60a1000e,
  0x8023c9001c7482f4a5207c006808161230005d483a60801835033618823c080069d0a709080880801df5000d20802a0800c2f00ab9c800208003b90131088042410a1400360845e2900017880120812947000d04803a025080003c08012bf00c918800801b548005ed040f400620807825007e688018541828006c05daf0008201d5bc00068f736000242d538800b40830c7f0001b0805085ff10001c08000ad08000b30e7739045e08008cb001cac826a03b0c8000608059f30063148028080074500b4fc8024093b3400a8080949f000234802a080013d10a40081b008023bf096a20800808170ef0027b080300800fd9003f5080240802dc5001708800608002c501cf8480040808cc50004448014019a2c00184a5dcc003cb3daf4003c073cc4001653fca00018080006106efd080180800e8f052e0080c008002ab00708083060c48cc001275b5b0032a5619b402fa,
  0x81193f000cd880840800d13002850801e080012502bc14805a08035bf037140800c03a218007a0e72b4003c08a447300007c809a0800c830eb038800ebcae2400fc0873b5f00004c804e08057ef0181d880a8081607f0002a8803a298af4000c085e96d0000b4809ed4bdc0001e080c69100313c80782e2f0400100def3c0024069dd4008a187488001a08053ef0032d4809a08010fd02d390802a080027701fdc48036102270006e067c1c059a080011b1ebd2081c80801025002d7080ba08025b10035fc803c08038e1036c2c80fc0bdc6400a6080007f3f8820801e0407ac007a08013c300613080040772c8003608008ef001cec8042361b7800740883bf100005080180804b8500c3208076080283f00b7548006294498002408017cb000ea0800633d2cc000c0814c590001448012080031d1af478802a0603e4002029666c00540822b6d00022c800c080f6670001f4810c,
  0x222cec0016080036d009c9080120800fb500426c802c08047a50095d48052080112d13f110800607998c0062062d80007e143924013c5bc14c006608002699ffb40811008013190825e080048efd8801580c678800fa0800a9f05f124805c080091db515ac80b2080bab500823881227b94fc03a80b012c00220818f49000480802001ae4000100802fa5002b2080140727b8000a08001670daebc8066121fc80006b8be1c003e0805cbf00037080960875547000154805a462cb0007008000490385508134180000d77f4e8808a081abe10005bc80fc080064d003df4801c0800f6b005c4c8066080002b4f62a8808408bd3f50000308062080f5470001cc803a0806c6500b9b8804a2208ac001c080232705f67c806c032a240002081c03d001a908130080016700e73080d808000e9022ce084a608000ef8d476c8054081423300082c801c176064000c095b7c1000024806e3d68400004,
  0x8fcb50003019e8d00002082afd100099480160800bcb0049808006080002908001c9150edd0026080069d015c5880340801b410021c0800c08010f343fa2880480da08800680c8f080028b63418001e0800b8d00552c800ed5a3a0007e083baa900007c80ca08001f70ec4f0808002ed90005a0809241011c6c804c3d350c00060aefd80044080263b058e50803c0c49e8002a61ce34018a08005fb3bfe5082300a1e3000040619f8005602edb4005408043b502900c80361156b8011866ac68001408088ed002b108016020b440030060ec400260382e8003608fcd4001e08008210657b081620800d87412eec82aa614fb80014622eb00078891520000c08002b34f3e988066038134001008000c108001070c5e2d004e0800d55012a80802405563800a80802fdd0427388078080349700085880da08011fb129ea4816802af1c006c,
  0x80003d67cbcc803608014750f21a8801a08000c5080015b0c95a5003c0800fb30584e480400801b550107c4805402766c001e0d0a58000c0815e47001b30800202c74400a6045960000c08005270eb938804a0804c79004f84800a08000b50f1f20803008066310183c0802a90756c006c08005150e037c808a0802239000f00805a048f6c031a0aab7804b41d17b000320bdcec0040033dd40012080006704c608802a08009f505a3b480300800833001fa480844304dc00246b97b4003202a74000244bb8b8000608cc44004846d8fc0006d0b6b000220805bb100d80c801a048598002e244e3c0008544ea4003a0833913000078804e08013ff14e01480b00800a613c7c0482ee23aee0002e0802d8903177c80443544c40042080392f001e0880580ebe18001a3995440004080a2f700027c81320802b27082248805656cfe40256,
  0x71902800800847d1700003881aa08077b9003bfc80c40827d9700006c828a0800c83004a7880d808018370eabc8803608002a10ef774802e1e56400008ad4770000405041801340edbc0005e062d3c000e100c5800100800cb301db688054250ce0001a0807ea70057d4804c080071312f624803c0803d0d009f9c803c01af7c00c0081c24f00153c81ec04bd4402ae6ac4300112028b0c00240801b9d00a5b48126538698000e08008210532fc807c080220f000fcc80120801549051540806c6095e8002008001f72f78f8800c0c75d0001e0800089025b1c80780801387006ea4801c6b9ff400ea080076d0086b8800808003c712f418803410b2a000241c969800500800493004fd8804888f82800c608003350068ec82aa0d885800440800d8d048d00816208167ef000a548306082f8790000b0808484afa80012103694010e08049190077688052,
  0x80080f022ad880ae144ecc02d02c736400120807e9b00ab08800a0802519000bc480a20800c5b1c0bf0802617c164023804c2fc000c01f59c000808699b900006480123a1a68002e0800409504abc8092037ac8000a081cf91001a7c8048bd62f400da080064929f770818008107cb000290820e3b6604003c1c992c007208003b9089568803607cfd4007e080012508001e708643100360800059080007f0da58d00a40cf51400e8a973dc002cd77d9c003408018eb0010a4806e080025736f3d0808adb094c004c081bee7000cb480ec266f2401080398d4001c080026b104a24802a096db000d20dc9a400a4133ed400f408000bf0159e4806208023d500ae88800c0800fa1206a80805808584bf0000f0800e0800161121624824a01ad60000c0800805002808800c1cac100090080096b0e74b0803653f1e400302cbf14004e945b280060,
  0x5d7f40002a08098050033d4812c138d9c010c02e0d4008c03772c012a024450000c7bf8e8000c1bfd2000b0080ca7300370080523f45cc009c44c6ac014a08002b3455cd0813a0330ac00166b0130004a117784001e04ac6000403097e000143a6a0800a60932d0300000c820052a31400280800f4f024edc8062058ee8000a08062950023ac802008052730035fc807808341d5000064836609650eb00002881020bbd4400240328540036080127901e83080640800013080022d0bb5d900180457f800128b34f40044039b2400ca08001e702fd78806601cbb400380750d4006409905400de08011d1006c48802024b66800a203a27c002208011a110395080689b24c000481c70b000be080141b00393c80f6080004f080028d12856902e20808d23001c2c801804afac00b0080091d086cfc8066,
  0x8049e1000960800ca4a7c80038080035f08004cd00e06900e22f532c00060801eef0015188008080098566ca28802e044874001413025c004008004e100adc48072080305b001a70802a021114009208000df084a58801c08006c5011ca081102303c000cc08237e5000098802203f90c003208008f578a88080243944a800c4259590042e080380b001d74807804e58402c404b82c00340ab0cc003cac4004006608273c700021080247dca18000e059974003008d6cf300001480720fb878001c0807a230020708002080119b002c84809c080356f02fd64804e08001a5055798801608006df00fdd480782d3f0c0084814c2c000c0446dc0032c9a67800460800469013eb480800802c23007fac808e08259000420bb9a4000e084f5430000b0809a080061700606c821625b63001280ab3a0002e66f6e40042647d000020,
  0x59fc8005a12a48c00a09a7454012808033c10009ec80040ff39c00128aefb8003081e958004e9ae6fc00fc037f1401a426d0cc000e082d4c30000b0803008020ab01759080ac10cd58000e0790fc000c089d8c000ca6c1e40082080b6d7000a088044080004909e980818409754802b40804633007d50809009937000d0184b90000c2b4e3800080356c8002e5c2bcc002c1d0aa400a808003fb00968c818a068d9000a4080015108003df02cdb9007c034a70003c035ad80020738f380036080cb9f0002b4811e082d9a90006f080cc0800137017118800c080051b02d3c0801e080139d003084801e08030a3002c888020086794b0000e8801209068c0084086d040016bde850002602475400b2080009713dd0080200389c00096080db23006f3481f226ec1003e224612c0006,
  0x80173300165c805c0234ec002a7129f0007e080013974683480180e0644001013f9bc005c03ca3c006603c920017e080195b01413c8146081624f0000c8800c0679000028028470005602e7bc02b20d4ce00352087b7d30000248018027c6c002a080d09f0001988006080052707d76c802a2f70780008080276b00bc488058d116480054080018d011130806c080122334e6a8803e02381c000a08000e50800107010099004408000610292c0800c2431e8002e08006d93e5e3c81b8082071d001124805265e848002a081c8fd000bdc8002080135d0104e0818c08009433b3738804808013c3000e0881b008ac249000058831e0d6fac00460816a77002eb080e608031c7021c2c801001c83c0068080083f119764804c7b0aec002a0439680078080033b080062f0064c9003c080473502760080bc0804c010003f8800a080015d0262bc80907171740030144d44000e,
  0x80187702109880460804d8d01a0f4805028e86c001e080041b0273d0800413d5c800080800cc70323d880480d3f4800821182fc00782210ac002c08034630037ac802209045b700004880c80f89c800300a19c8001e76d6bc006c081f73f000de480460800a216868688356337b940048080d19500025c8042080048b0062488048080095913e4b8816e302c5400eac8d358001c080015b00c3f080780800ab50fee2080080eaf700088080382102520080680a009000345dec88005408025bd006060801a8daa54000408001f700ae3c804a0f9730001008024cd002910806c1f34580026080004908001913a6d6d000408005e70a4244812008000fb00f2f480e60f52e803a0081fe47000258800808007db0071f880100805c4b0091688054025f20005c081439f00089880040800bdd027de08056053ad40046226de8002a081929d0002ac815c0f28140030,
  0x800fd304c87880600c46f800500810edd000e388070a5cee8000c080062f1b3120801a633b5c001202f43800dc75117000a26a5414010208000bf854448807a019bf400d20830b3b000050815c01c3e80040080202d000d0880600e89c8001408039af00059081a8080006b0edd80803e150e2c001008002570f17ac806e0848c6d0004888234080064d96e020819e080476f0016fc81501f243400100b9d840030024594000e080002f08000b343b7a940880800fd901216880380801237050f38800635ff0c001608043eb000e70804408004b10033b8801e080067900f01480580800469165174805c0800371005b0480640800133015054812c19a85c0012080005302dc008018080f2650008d0809e0d02dc00120c30b0005e3e2494023a082a2ad0000c084ac080766f00d5f88028080004f08002a10c75190032225904000c27b1a40058080715900cd5c803e0801b0500edd0803c,
  0x800859095d78805a025e24003208301c7000160813c940db800aa0800905013f4c80280f9aec00a4080146b0021a480060877ac7000050827a080080f4ebe7480e402bc5c005c08007bb4b619c80fa0802527002f288104080377f006940815008000833ff520806c0800b99001d98801608000495ee174807a0805c39000458801c080909b0059108018d317c000080802225000d90800608026ef000df48016167178002a8a3174008408193e10005f4809e1c8ee000160804fa900183c8024084669d00012c8048080903700044480b4662c4c00b00805dd300921484f2080064700335082c4258008000a034fa400500804f6300362c8046023da8000c090b7000420801d3f00af148078082f6db0001a480aa22f26800341bd92000060801efd005394801402f554000a08028d9000798802a08404d700003c803c7aea7c005c0e9a44003009fc50d000014803404bc24002a,
  0x8de98500003c81c40800833004964802a01cd20006c03c81800d2584324018408001df6682bc8026080062b01c370802e3a59fc0104610a7401da080120d000f5880f0336368008802f1a8002666d904000a080092ba08a388020080038f006e1880040801a7d0296a0802a080006d08001d303933d003c5d5afc001892af84007208005b30042008024,
]

theorem S0 : RSFrame.seg 52065453000000 52065453997474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000014514500105505111140145155055114555144544515145545144455145045140445145115045545545555101014145145515105141144145155555115144504155551145154541545105155554145055145144151540055105045105145555505055155540155545555545545555555155555555145504555555115555155155544545155555155555505555545155155145555155555555555555545151555155555555155555155545555115555155555555545555545555555555555544555515155155545555555555145155555555555545545155555151555555555455155555505155555555555555455545155155555555545155555555545555555555555555555555555555555555555555555555555555554555555555555555515555555545555555555555555555555555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065452991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52065453000000 52065454000000 52065453997474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000014514500105505111140145155055114555144544515145545144455145045140445145115045545545555101014145145515105141144145155555115144504155551145154541545105155554145055145144151540055105045105145555505055155540155545555545545555555155555555145504555555115555155155544545155555155555505555545155155145555155555555555555545151555155555555155555155545555115555155555555545555545555555555555544555515155155545555555555145155555555555545545155555151555555555455155555505155555555555555455545155155555555545155555555545555555555555555555555555555555555555555555555555555554555555555555555515555555545555555555555555555555555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065453 * 1000000 ≤ n → n < 52065454 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065453000000 52065452991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065453 <= b) (hhi : b < 52065454) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065453 52065454 RSData.cov b hb hlo hhi
