-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999742
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:45:54.529727+00:00
-- url     : https://prove2.me/submissions/53e5a5ad-f73c-4701-afce-981d3d0b96c5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999742. Every even n in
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
  0x800313014d0c8036081192f0002e880080ae971500000880c4080035b0043b0800c983f28002a055ac400240800355006084803205cd6800841a3a10003a0629f400185096040006b8cf20000e080188501167480340815e47000684801a080ed3d0005c8803008157d300111880100b4228004e0802b2700d734801e0804d41009c3080060834d3b000084805c10000132204fc84aa08d256b000088807c0808447000240805005896000220800f29001d7c800258d008004008002098c53c8805408028ed001e30801a267364001610000350973b080140801e1711645880160839eb10000e4803c0894b4003808052a5000a8480660801bd100a5288004080de0b0006c0801e0800dab265d4c80129e3460000634248c000e59e768000a08003591773e4802a19b3f0001e08003f5143e14801448e134000a08fbfff00004880720804879000504803202bb500028087521b0000c09624,
  0x22d5c0088456c3c000c08008f9006054804e080013701551080b61999ac000ac3d4d000084915a0002ea86c9c0006053868001408032170322308046085368900012c80a208016eb0519c0803209aa66500001c801c0809037005064804a0800223006a7080ea0b44fc043c08d3df500002481f20800329085b60805008006a100dfc0801208068bd000de48036080122b000c7080520acf82700000c80261b53c000a82aca1000046d3578001e056a6c0086036ca0002e0805567003c54808c213c94003c080071f0500e4807221b870002808005e7453c00800c082f44700025880f208006b9018a3c800a08b0f21000030800c057d68000602f724002001fbf4006c0800a9778fe24800c1a416c000a0801091013158802032064801da080495500069481da0810d9b0003e0835a08009eb03f214808408012b9001e1c817e08b5faf000048805a0840a5700006c8060,
  0x22b00000e05a68c0022072360002c080229d00711880667681f400361cb6d0006608037f700058c80b2082a683000120825808005d11f4f708222080083f014e5c804a55dde800ae21394c002a081afdd0008a8801208006d3a3507c80460801a210355c880440d219000480803a27037660801e84d414009c0811f51000124804808317c500033480822d74b800480806ff501dd4881b608003e52c040c80127d9ec800740800c410ee8b0805ec7c6a4005c08196d500071c800c13493c00120800287009ce0803c0800b8d139c2880820800d55001af4802c080240b0e90148022095526f00001880141d61a000420c51c400461bccf0000809904000a0080074501e48081c4025f2802ee08170e900030483948032d40080267a84006a5549a0009208003b306ec44800408136ab002604804a083268d0001a0800c0850fbf00039880222493240008,
  0x80224b05d28880080802417072c3880160a12140006035e8000363245f400300800199ade584821e0801bef000da881e0057c08030c05266000ba08000e31bc7cc801c0d386c002008024b5002e7c801e080ede50009388046080020b675bc4801824396c000e080b58700b4e0808e080134500da34801808003590240e480f00800c7726f814809c22932c00141c447c00220801b371914308060100001338f6d081560800a9f0a5d2c80080837fbd000064803408081df0005ac809e02f170001c7c83d8002c23506000100801a23003f00800e106934002e0b8908014008250a500077882c808030df035ef8806e08000d316f684815c081ebbf001814810e02cb18003427eca000127ffee4000c79c9bc0048080dcb700063c813408011c3037f3c818a0800d1300c6788090883c0800061ea59c00320805b97024f08805e080089f44b41c803c080d7570020dc802a,
  0x80c5fb000238835e023f94000608001eb00e790808a023f4c002a08002bd0715988002052204004627223801f201e03c01c208002e3019d7080620801273006a6c80060800e210036e080120b92291000004802e034fe0008c0313b80006b8208c007e0c1e80002202468400140803517001dcc808a0807e7900530080e8080016708002d706be51013a0809031000464817eac044000080801f0f0021b080f41fed38009e08005bfb3a254813808002ab04807c800a0285d8003c794490000c285fd8003821702800d008006c5008d7883ec08003b9018e30800c920098001808e108005208000c104b4ec800219d7e001000826783000060802a0800281023ba4802cdc483400600eec3c0018082513f000d04803a0804dcf00039080480804c7f01020080140802a73026ab88024080010701a9f08016080a1870036e480ec08033c100547c80d873dadc000a,
  0x5ad6c00060729e802020800c91002c648032041fc001300813c01003960805018d7c0001e08004070067cc800c0d640c02b00805c050002f481880786a40046080121d019050800c0803cdf0012a88014080045526afd08076085d2650000b4804e08004635493d8807e8e83cc000e3146f0012c05b4d8019c08003f14d940080620923a6900003480040ad694001205feb0004a0802c3900ff2c820808016db00bdcc81be0801949000af08022b0817c00369821400032080142133af3c80ba02c18801fc0bec50003e3a87240010080265301c67480a8080003b09378c806008118db00302480060354a8002c0825def0003a0802e08027ef00111c80020a6100004e18761c0004041e140024714774011a08001cd2f9b20801a119b3400420800259268a48805a01a97400820861075000030800e1d113c0090093c2df00001c810e,
  0x80177b03bc0480020bd57803720803091006c648004081325b0005c480869d462001e005c6e00486080d7b10006a4801e0b88080054087a7000100817e4f002850801e080020902bb248050d0654c0046a854a8002a2870ac000c0801ad7000aa4804e03102000380a60d0000c080003d20fc3880540802ccb006490801c0814f5d000d3880243cce100002088362700008c808e0db0f00012080514900092480180800c610471548024083acc006c05031c025e04d8e00158080075720f770807008020fb0b13f080c00800617005a90834e069bdc000c0828e0500012c8044083212f00011c80040803bb904d91c803e092efcf000010801e10e6c400040802627002784807e0800b2d03837080380523a00048587a70006a08001991fd79c80fe027d40000a0804639001aac805a08023e301bac8801a08017bf029a5c803c08314690007348016080148d000d208176,
  0x80010d498d14816404805c04e622ce40020a080062bb40e24809a0809c010021a88012490fbc00069bb2d80048088608008c0806a870038e08018080018d040cf0804c2e25e8000c080009508000c54ca34100020811ccb0007348054080310909facc800c08000e30800241020a45001c01ab8c00560800d032213c8809c08001335574e0801606204c003802963c0010289d4c0018062874007401fc7c00d608005510530a08084080120d0043f8811c080a3e50033a083600801039002aa0848a1b7074000208022750222f8801c0834e290000f08002038b0c0064040dac00427c5e4000b601d9fc001e08002a10139e8800c081f859001600801602ec2c00500426d4001c0812ac100332480423c8b680060080ba0700019880540b7e70000e080658f01ab3c801007fefc00240c61a4000608013d5004380803238be7c007c081a5790006848024,
  0xc579f4002e4b85800024080009d444dc880121548e400540207e40048098b071000024801a1656e8000a08001394b003c80440be2a4001608019db0d3fe0805c0810b9b001bc8800608000ef2e7824802aa486480004080050b0aecc080300804c0f0011a0801225a79c0012080877f011928801808ea61300004880320850abb00021480ee080003508e1e88102080207d0048cc838a101430030018f930009c080101f03e35880a2080020b009b64805008281e100006480045a0cfc0050086288700020c80040807f4b00090c805603a3d800120801e6d003014803c080103f140b0c804c3564cc000230ff20005a0801127012bec801208002410da46880343b46600032080037779507c802a08008710c93c8806c08037ab0118f080120808be10025848022907f9800080803bcb0295b8806c08000f11213408022086c86b00002480740b94a40016096528002cb83ff0005e,
  0x10e1ec003c11f5a400380801e4f000b2480c40813e8b0002c480261a825000b40802c0905ae08803c08050770017b0804c04c66800180801d41001cc880140bbac0006a02940c067e0801df9040290821c08001cf0800223007d29002615c0ec00b402455c000608011fb001988804602598c001e0801183045ff0801a06674c002208008217a2ff8804e080bed900959480240428dc003e08231d9000a28801c8af1e000509e06000004080031d0bfc88800808008ad01ba58802a75a61c002402f90c007e08007f70061f0802828d400000803ba50005a03dc4c0016080096b160830806e0888dc00420255d0003c08608bd000028803c02594000122dec6c0010080d5310034ec80080397ac022c4f154400d4081d4790000dc840e196a50007e2b9084002208c2801000090808c0247780016080950900038480f8,
  0x8011450312c8803c08071050002e080540811a1300369880340258300060080184d00555080c0a79f700026b041cc0022080051b06b040800808180170015d0803008001b10ecbd0802248965400360821607000360801e080060700312c80181207bc002a08000470800557047b21003608013270046ec84ca3c1520001c1681f80420202ed8003801faa800120afd8c001e086da5d000088800c081619b00058080ead2a54c0016080006b0a93808026080006d0fc074803c080468b001ce4802808005fb0800649004aad0084028f14001e08001910123188030203e98001a081fcd3000bfc801c6b52840012080118d2e68788036080109313c7648032ae1768001206e66c006066c67c001008000bf022dc4802458d5a4009e0828f310000e0800a028c14003ecf0350001ed3ef64001e08005cf16c85880700807883015d088024080006d04995080381000c0003a,
  0x1598800022080061100536480060333f0002a06309c005c02e39400340845bbf000444803808003d1080052900a49d0126080008908000bf175a010384450388004c05cee0000827f550004c080aee90030a8800e08013df16b16c80460802e25037e30807231208400780801e3d001494806c01aff40072080001d080003b2fc281007e08000c1079c5c806c0801a2d055944800605af60001a323e1c000c4b1e04003a08002b300636080c008079b1001ce080020530b4003a0944eff000018800608003297811f4800608d9900012080755f00da4c803e076310001210000712be014801e084f4350000d08052078aa400f0080038b04754480f808007790046fc80840804fb7016c34825608003ad0051a88290080051108006a10059090028048d9800560804e0500055c800a17485800069a322400120806a7b00e4a8803c044310000e9a4bac01ec0800071080011959353500c64bb3f0009c,
  0x257a1400102cb35c003e080001f111320800a08029d5000da480a2080026908004fd00a90900381907a800d208009a304d83c83a208006df095ab0800c0872613000188801c0801e4f0754e080120800d8d0e3244802c080b5af0006d4801c04095c005a0800e7105c6e880020f41e4002e0803b5f001f0880241d6610007e081013b005e7480020800cfb002450800a5e328400c0080009d0800199016a7d0036a029f0011a08008690071ac809e02f0e000a00257a0001e080a41d000f24803808036cd05380c804208000e501f4f080300807ebb00ad30804201eebc000a047f58001e080006d080015b387d75005a080727f00082884f20800eed38f2d4800c0876edd00002480200803d7b000f3480c6080031d0da6808024044168005a02cfa40204080050900dd4480d60807bef005250800e0801fbb0ff6bc800606237800249f36e0005e180000b7a3d9c80ec06e3bc002e113eb000e0081d4490019708018,
  0x804327006fd88078080058100394881a0243ff800100802abb0033488044707450001c083365b0000788002080a2470007cc802808266770002648048bef674002608593f5000038838208910390000b481700aa174036a01f65000440807169004c18800408004bd00f420801a0807b5500ccec8048b58fac003409da34003008005db3a8e34801a08016af063b20801eb0d02c00180802681003b54801e080033d055fb880a608428ed0001ec807208002a101072880380800eed008b58801e08052c30024ac801e2f12e000100801cb5067c8080189c01b0004a1fc00400347500cc007208138cd002790870a0803cbf000fdc82341427cc0028080007f031f4480086e546c001c0800f59007cec800294c2c80058080019934ee288012949f2c00140800a633b0d04802e08053fb00090080120808687002e8c80a20801723000dc880260c94b3f00000480100800c83463404800608bae390000608032,
  0x6a262000761bfaec003281f6d000c605440c0076070fc8003c080b1a90003608072080217d00075c815620307000140b59fd1000008801281b96c002a08004e100e690801c5ae74800c6080bb4f00056480440802acd0c280c810802bed402b208010910019108196080065501f1dc801808020fb07677c800210a3f0000a06de9c004a0801e2f041878800c0cd7300040080043f004f5080364bff9c001808001cf43ec548066080061f01093881d6080803f003ea482380800427005acc801a080076d027e38800a0801d35015444805008009ad6fd48c802ea9d92800ba080040f0038f48302080074f10d650807213c0dc00b208007db0168d88024080006508000b303d741014c14570800400801543033cd88038020e18000c08d378700002080600805671000b208042080139f0371fc80240800bdd0082b48118084fe4003e0218080006025c6c0082080038b1c45388018,
  0x8db4480078238c68000c08030bf04dfd0802668713c00360802be70c37b8803a08017c929096480140c0454002a08fd28001e080023305d77c803cd07b1c0016468978004e15d8cc002408018d90051b4800215752000c008a620004c08005e7002ef8800c08022b709fe708018080af33004800802c08f4d65000038802a11ad6402980828caf0000cc80b403b07c001e0800b8d001380801a08033b901c3f4800a08011273b4e58801208001e708003350270fd06ce08009491c80b88054137a10000a3fdc4400320b00d8001008035dd018b288002086b6ef000124800c0812eb30003448054080830b0010dc80162c80f8002053faf80030154a78004e380dac004c083075b0009e4800806d30c003a0595b00026084c90d00013c80160800259009b288014142490005408002a109b73880280221b8004a0800e2100277c80220c67800110,
  0x3e1ff4011e0864000014027a18001037bc480008175e38004049ccc800d80829dcd000588800c0800199301920801e10dc0400a4080015b00d61c81a805340c00e051e4bc011e080120d0e80508038080051545a4e080280949b0002c08001b100a6d8800603c07c0022080065b04e49880b6142ea40018023434020ec2bf5000200807af9000890839608004cd012afc804059cdb4000808b91c0070c634ec006c080035b080040f00abe5003209f7e8000c080137b03f140801008043e70072608008081b6eb00011080288e4640001e08002bd03420c800cc6d37400da080059f0194188178074f58015008005bf0043f8805008006cd83fb58812c0868c47000050800c08029e3002138801c47a3600002080b10500523c801002a81c004a0800c6d0022188084080159b002ce08058063e10014c26583803c01107280040,
  0x800b2d040f64808e084187300025881680800151080028d0aa2f9019a20fe04048608027530009f880100800de700cc1880140800035077a40800a09a0ebb00002480aa086108005a361664002203de60001e082da7b00033c8024080047f0ea3cc800608013d9000ff0803016f11000ce080f42500043c805808858dd00015c803008001df0128048078080753d01ca3480200660dc007e08a4d07000038803c04d320006408014751d7348805008015b505f6988072321ed4021a080002b0fee208156044b440038080045501fe9480d608002770269e8800c08011a12fcac0803008df14b00006080380805855001670801608032770005dc800e0801f750099b8809a0800f310027cc83ea08004a3020760808a0801ec1012594801426351c002a07283000040af0f8000e08008c3063d4c80460801645002d608036080017f0fffcc8110b9296400060892797000028801802df98008a0812ec90003a4803035eabc03b4,
  0x874ad90000248074080042d44f8ac80480800241080025701994d004608046e5018ba0800808002e700673080a224b92c006c080266500088c808208527ed0001b0800e0805f6500034c8046043ea8001a098eb4002808008e90190bc8020080062304b49c802a08268b50000d080340800eb70047e88056072b8c004e0a6640001047dea0001e028a1c00600800089080009704fe0d0162080024b0223e08042d866fc00180801655012384800e0800d2d005cf0812609663401e6022b9802d408c79000c607218c005c08009ef003b3c804c0802c2f000684803208003d70087d08090080b62f00095080a203d274003008079f30005fc804208002c501595880d605f4b400500dab0c001e049640002808006d9004e308048080280701d0a080120804d270172d480020803703001708800408000e31d13f0801808024f500270080ce080206302b4ec802e108a08000e03aef4020e08000d30cc570800e,
  0x38bbc00200847f4b00007c8012c3fa0000a209ec2c001c0ba414006e528988024c0b3d10009608001333ffa3c8004088f9f50000e4800c0800fbb3a37c48062510500003a080522701145480542b9df404a01ae72c01441e6c7400760c4590002c14bef800780d4258002e14a4ec001810000250f7e0c80182149d4001408077b900040480040800115baed9c804402fd64003081d054000408000d303ebbc802008009590295c4806a08000ad08003130225d90036080055106e7cc80ae0bfbb0009c147a68019e055d1c02d2081b227000b6880a8033ad8000684e024001e0cba8000180800b8d1a2c3080880800445011c40804ebf928c0042082189300072080543df5780084080b6e3000330804a664e340052333d08031a080019908002c500d725002866bde4001a0809a1300028080480fc8b00046,
  0x29e9ec000e080474d0148f0803008276b30004f0800c199d78001e080a4c300168480120803cd101fd9880f6159f940072067dc801fc08003d7004470833621e2d4017013ff9c003c22449400346c6b4c00321878200042080ae59000fbc80100801c090373ec80140800d4f02486c800601d3a800040a368000c6080058153fae4803202e51000108a30f0001e08016bd0019ec803608001bb01eb28807e085a64700011481da18eec800e41805100062753484000c08003ad04228480b408044650135c4805408240cd001184801e0830ddf000418809a0a9705900000c84ca0800a75004ee0802e08001bb57eff4811a0802141001d7080140806e950019588006266054003c2efe44006408002e7d647fc8050b83fc400220e01480006081edfd0008648002756ef8000c04ed70001c0c03780026080062b31b2cc800c0800119026a348028,
  0x81088b00070882f608025970219dc802a33cc28002825c038000c08009250037808008029ef0000a7c8d14003c08913a900003c80480804bd900093c80aa183a00000a71349c022208803f300004883ec23e7f000160306b400120808d370004808044048f58000c0814a170000e0807eab397400100b562c003267df20001e080049d005a3480640800ad9007fa4801a2c05880228041c48009c080074b0039a0800a03a4040024080098f0026dc804e206898000c0800ae501fdd080540f65e8006e0a522c00c4080637f00024c84be080440904b38880540805a95001e2080060b46ec0040080030501247480086ffa54001c44769c005cc1726c0028b3883c002a0802cdb016bf080e61b6d24001c081682b000e4c8018741ad400ba67b1c800cc08b2300042080003b08000590c437501920572e8004e,
  0x2752c004032ac9c00060804c01012d5080180801afb1380c0802608001cd145f64808208000530b8fb0801408068ef00039880120800c8944fa8c8018080500300f00480120800be106473080580807a69013860800606b844004e0801e95000888800608006170046d48042080637d00238880260811c3f0001248064861ffc0012080076d0040b081042459c801085cb538043678fccc003c53f724000c08e0a4900002480080846a5100020c802a6a8928001c244b00000c080aa6b000948802c08001991cebb0803437ab68000e15c4b400b80802ce30015b48014076454001e080232700474880046fb25000e408016090641b880300807baf00058882d2026b4c000a5bea5000021e349c004e08a2c1900005080041d683800f60802c77013e0c80080800c731395c480240800779002eac80120a16c000580801381067e3080260802b690098848010080166901aa84807e,
  0x3d3c8004a080580d015ac4805202ff40001ab44ccc005208003350253f8801426be40003a08000531e9f9c814003cdac007608008830110a08020065fe00036080170900edf48040596de4002008000a70872bc804803d67c011a080490d0034108072c178e400480978ec005247980802a808010a50221688070080de3d000c4883f01d1558007a4be044000a1c260000ba579fcc0032080043f0da45880300802773062be8801608038ff012f84808c080041b0126c4800a08015cd000e10803e3e48b4005208005fb09a4d0806886428000521e6cfc00b60802a890083f08060169b7000d610314c001408c864008a0800617134318800431134000420800071050eec80620801e0b062de88018063d48003408004c1045d20801a60e8fc061c262af4007ed436b8003e3f7dcc0096080063d08006f70025f101aa,
  0x8004a902fbe082b22a891c0008080690b005e248028c9b79c0026080c22100061080400802fdb00b3d0821808002c5409820800683b4d400300800c0b007f7c804e08367eb000398801c891c6002360802d4d0326e4834c3d113c00200801ab1119504800428ce8400186feacc0066159f7800680f09e800300805261000368807849c508005a080594d0002cc80120802a73000aa0800a0800dc975d9ec8054048f0c00124a5440007e0800029080049d05801500e008c7a5d0000748154080636700081c8014036214003a080110b001a40800e067fb400542ab114013808f7beb00001480ae1c46f0001852f7000022082494300009c800c0987fc002408001070558fc8048314bd4007a93dcd801962c35440050080179b14bcac809a02c32803920803ebf005b0c81d8027d44002a080281f000f908048080535d01092080303c27c00024,
  0x8005d10a680880ae0805d17000ac481ea2a7f9801b8085387f00012880121cb7cc0018080035f02d5d480129814600030080004f09e2008040073080001a0800e87527a748106080001d36d140803ec4312c00280800e4b00b13c8006104c58004e080017b08001d3032a55030e08003b923389081ba080279500c90c800608008f900f8d0803c124de800380a38b7f000008801c680a30000c0802ec300b2c8801e080513500084c80120be008004e080001f0a3ee480800903b3100002c800a0800815020538808c081143d000430801808004bd005b6081d408016d300246880fc036200018408000e3080035906d4e9006c07cfe00074083d7ef0004288022021bdc00320800a6302c450802e080004908000ef04f3d5000e0800557011618839c02746000280801517175470802a043af4009c080109d00684c80180804ec101ae2c80263c6f580010080059f00d338807e0817d710009fc80600ad82c002c70e014003a,
  0x2b581401c814c05400060802af1000580803604264c001608005e71361b8801236e54400d808008c30287f48032258ef0002e080e1ad000d5c8032080032903bfb080d60808f83003b1c800808057b5000d4c809c0800aab5dd7ec806401acdc00fe53859800120806b4100035c800a08000d3080043f049201001e127e9c007808006f7100cd4800212d3f000ac18cf7800f021445801aa080a22900021c83541a99dc0020d3e434001e08009d90903e08036702c4c000408002c502b524805cc2da04009c044df4003601d690009401c758003809e4e490000088142087bf4015608004ff222a9880203a35f8005802dfd80050081d06b001858803c692780000637a0ec003c0803f8b000784800c3ec3bc0034087dad10000e4809c1a5f5c000608006a300358880065490840020180002f18140c8064080478700cfcc8056,
  0x80ba79003d7c80d008003ad07d0ac803e080026b15cd408012298d3c00be0971a0006e08001cd1f70b480fa11cdf001b247878400f00805ca7000e84801008fda2100005480022bcac8003a3458ac000c08010851d8ddc800e08001eb00a2408028027f30001808143290000c08020129800006c08027ef0bdf288010049068003c08f490037a0800f4709af3c821a30ca08005053f73800be0d2624004e2b31d0000e0822255000a9c80420800be901a3b080460805197000f3c803c0404ac004a3cf68800600806be1000b68802a0800a31066f648012080f01d000140809a0803c6b000d448038080a4ff00044c81c004290c002a0869827000078803c080005908005a7030571000805a440001008000c508001191488610018080720701dbb080720421140002066578000a080115900144c804e01cc680042080337f01371c80ba0800b9324372081b81d1f10026a,
  0x810187000250802408048070027688004082a5770000c0802a08006830040ec803e01ecb000280224a0002a080ab4d0017f4808008020c5003d9c8166b425800032080624003a407b98000c029c700030080160f0434108006a84d04001a0804c7f0345d0801e080013908003b3021b25008a08000a7080071301cd21008408018710846e8802a08004d501a9fc801c261114003208001374380288066080118d0028e4809c080040f080060d005fe5002808002930c5cdc81d008411a70000ec80fc08471470000ac8088312504002a0877380056080594b02096c84500c21f3300000481b009110c00186f974c0004080068508b1ac808a080025f01ad60800c058f080002080b2690003dc80580b2ecc001a08000ef026720807c080582b009738804e082393b0000b480120e9d78005408008bd33a800800808000d30800167079311004608008bf00a3d4801817cf94005a6e2680004208002bd05e434802a40ab080026,
  0x542178000602739c003808162370000d4802e08076550004b0804a0800ac1a3841c800a5961d8002c080134f0492708028080006708000e5048b41000e05a7340066d5245800127a0f8400420800a31007310801808012231919808012080024b0b4d84800a08000bf06fe28804a0803bb701118c80ba08004d50035c08070080198108dba0803803dab00054c1cd080186066cbc07ba29e2a8004a08007c30ce69c800408004a30123b4800608011f500876080300800f2500204080140805aa9001588803a0801655084864801208004c7007b00803202165c001e060ca0006a0b5ecc0006046c8000ae10f9740068032f24002a21bb0000b249f28400140802c7700f64c800450226c00120800185080023306e899002c09f8b0006c08000c1853d9881ce235b9400900804a87001dfc80520800abd0f92b8800c080452b0026a0817c4d62a802bc08181f10028b08290,
  0x6143400120800a9301473080080800841026900801008000a38b1b2080081048f0003a2c9a84004408024850a6b8c800ca4ea5c00164b10b0002008004b10077f0816845d18000040505080018080040f00385880300811ccb000168801e0800527005064809e08072a300089080f00805989001670807008056150002d080323af994005e08119a700129081fa0874c401d40b8e08100000481ba026e80005a080044f01926c8072800ad8001208754f3000024800808884c01361591680018080813100031880561fbddc001e08003a10ae5b0801608123eb000594803e083998f000148803c080a993000590802e0803335002274803e2c1a4800247dbdf0001e19825c0072083203b0001308166116e44006608325db0000488056080137b05b36c80e8030ad40354669e94020a54a80001aa080125f03735c800e37b9d0000608001c9011fe4808e,
  0x80052907ee7080748f7c98001e08057a101114c80960802a1d013d608036080c2ff000284801294acf00016080359b00f1ec80620803fdd000e608016085a713000264803e08566770000688022083d68d000084801e08089ef0035b8806e08001990244fc8006080949f000a30801203b6cc006408000619bbb9c802a1b5910003650f754006e0924b800240800283b7dd0087e008010a500154081bc317e58001208019b50008cc800a01bdb0004408000492c5e988022081a69b00023480241dfc7c002a08030b9003fa8803e03106400764b7ec0001208003970645b4805402bca4000e145d1800100802309027ac88024080e837003570804e0805c89007e84804a5ba44000120bb684002a1ba298002e086e6890000cc8054080748d011de480c00803db503a77c805a0806e0300e7f080ce081ee950006f481ba080042d00d080832c0800b9b2fc2488388291168005608334d300064c801c,
  0x153900007a065e04003a042ee80024082dd0005408033c107c1e8805c08010c90029b0814e0801e710f6a8c80020801307013330805a080253d019eec80040d11e4001ea86e88002c0805e2100200080a008006490327c080020814ae90009ec819006eeec00da080af5d00bb78815408016090015c0801403a52800641681b004640d4cf8006008007e101f7c8805e08272e100069c805c097724009a04ec6000060800c0b00197480086b0474000a080058f0fb43080442609f8002253fab4003608001b7065bc88042080044f064be480320bb97000cc0503d8001e2dde8c02460801d230109f08004080560f0033d8803c0800ef93867f0806c47d228001e0ae8dc000c0544440044586a0c001608021e500e91080b00b5f900070080d9f1003090826a0800a814332e4832a40ff380050701c7800a8030c580004,
  0x24bf4400188a0efc00600b7a8403ca0502f800c808110830041c88018080a5d3008618801c082171f0002a080e608044c90049e48052080011b06ce10806e0801b55000aac81080801a87000e5483360801df900fb18800a0809743000384803620de2800420800f5b004d1c800287c89000600807669000cb08010080700f00d6508042080007103e5448002ab539800a6103c74000e05378000243f9de8000a01b8c4006001f854001a081d00300019080287feea0001e0801105031f74801e080014b08001670a723900723b76cc01b2080201d001be080dc2f94d8017c0853f0001808079af003bc080340800683005958801a05f3d4009608009858d7b88800a0802eb1063b6480140801d6900247c801c08027530747e4805003ee0c00e80ce7fc0014b6fc9c03180539ec01d408008db04ca2c802802b14c0066080e72f00217880260760840016,
  0x72553800320309940094080df01000c24802c4eee6400101088f4000e08000fb080017b0610d9000608006a100877c807802282c0144240b840060054c1400360803833004208800c080d58b007700800a0805539002b14803c66288c001404042400180806c2b00a994805e2a6ea0005a09f722b00000c8008080576d0006a4803a08142c90001f8801a22f2440058084bd63000084808003d66c001e080163901c86880280805347009fd8803e289e140184080181d015fcc80f227eef003900e909000d6116d2402722717e0001e08024af0115b48072023980000c080486b002cd8809a0814f3b0029ac801202e470005a08001390db954805a0801a05004ed8803c080136700bf1080123a71540020428c5c000602dc400028080191b068bb08072c2b0ec0026080027701d9c0800a934d4c000828679c00ac081897d0009248014,
  0x800029080008b0a093900262bd18c005a08133bd0001e8808805c598005408000c5080015b01d3a10074080026b135338800a080555b00bebc805608061550274e880b803877800901c29a800a408230a7000920800a080222b023964801e080047f115050802a1aae940056080085320b610800abcc58c003e03290000fa08008a5004a3484441bf5c4003c06170401620801afb000fd884bc0802291036c90800e6c65fc000677fb28000a1ddd8c00080803cd1017eb480042def34000602d93000140b5da800100d7bf800081213180006083a71b0005fc80244f7b04001e0aa1e80006074f5400160800d2d0c1050801a0815f9700064c801e0801fa511632080f0080006d0278008040080c4910001808056080eac001e08006650038a8803608009e300220c800c0804ed10112e4800a09c60000f808019450057b08028b4534003f0080007f08000bf124da103fc,
  0x201d401260801e4917a7d884c23302bc026a0800029073870c00c0307d8003c0804483007d6080160a8341d00000c8006072678006e083371500060480d60321600036047c040018080132d06360c80027a0200002284f78c00360803bd702cc10803e06319400120800089062f50801c0800be90031388036bf16cc0006029400003010872001740800287012f4880441a8fd000ba0db9bc023808006f70483fc802a08004fdad935880c219a2840010bd0a2c00180805abb00a374820c080c641000614800c206f6c005408013c300755c8004080c34700017480060800f256025c88020100003d2fa008803a03048c00c80eff440004672084016832e8b40458080007f05767c812a0800d3d006fd881700803eef05f07880a82beda80018138cb8001606234c003c0804ea10010bc804a0802f270005808006080184d20fb4c802e,
  0x80051700380c801802465c001028d58c001e0802a730037b0804404b9580016082552f0005c4801e1652a0006e02f554001017ceec0096915258004a081ae5100040c806c0805a01009d048058cf9f5400201e05d4002a08114f5000338800a088436700005480c20807c490002b08016bbb8f4003009b48c100000c806008111fd0003b4800808db89500007c803008009c7004c7c801c08004c108006650032f500182769e40044092a0e1000014800a080003d183990831e080aa5700414c80b608000ad18e9a881de080827b001d1c80c002097c02be080991700405080440800eb7001748803c69e51000ee080009503789c802c080465d04ef148016700470005634caec000a08010251ae23080080800167039a6080b408025190a3a6880281560780014464e40004208000611330ac801e080047f1e3f80801008091670097e08036031dc400082d460c002404c4fc0084,
  0x80180702f5f880505ad68800f405abd0000e0908b4004208078850009d0802e0843b4007a08000f108001990258e100662c6a1c002423f564002a530f78003c080203301ebc0804204fc1c028e0921ab900002081d8080616f00b730807e080024b01dc7c81521cf310000c0801fb50030e8801e080089f007b3480760801f9d001170826c080058f013eb8800c08019a30132e0801608080210050348038080b2a9000394804c054f3c00d208015d71ad558806e0800e7501e74c805e100025900d050802a08005db00f99c80180808c990028bc801a04562800047b5490002c01aa2800400801faf0828d8803029470800f8cfd5680048041d980118080073700c0a880e00801b3100833880460800a930020dc801e17ec800038080366b002cb0814259e6d4004e66b7f0006272802c00460259200042080540d0096fc806208427f10003388628080109332ea288056,
  0x462460002237272c009c33c15c00d44206bc009001ab0400220801e6d005aa88020080103d004498800c080a7d7001dc084ce08087f700e85480240705a400a008000bf080022d0c135d001e08329bd0002a08002d7396c001844234c00040826b93000084804208d8a0019a0803c5300b20480640f40140030080004708000530e29bd004e2ab688001e11243400140921a6300001480fc2169dc00d80801a4d056d8c8078080f2b100395c802e0802443051570802605bc3c002a080026503a33080100800ad9002df08066080015d448e54807e0800593048d08801e04b624001a30c3080064082a3ad000cf0804e087b59500005480600294fc05460d9e7800f00a0ae800cc080041b1624b0802008040f7033bf0801010bb70000808000470a88c0800604d3240022282cf000540898d8300001880f20803aa9038e34806c01e88c001e08010f300e3f0801c,
  0x80005308000611ab4550046031e4800122986a400426142800024b647980012162ce4003e05732800184bbc1800580d50d8006c080177709f06081a608c4297000044800a080109124df80800c05e5a8000e02d4b4002208038a7008c58800208be4c006c08003b3046bc481d20813e910004c8813208007b5005d3c80f0080026b05be24835c0800f7f0fe65c80609ed694005a08008a502f1e8800a22e96c004a080e2d9001c30803a080072703240c80080806475007c9c80366b3f8000300377600010541b00020c04fca8005808003b9557418802a0de7d4001a0bd9b0013603e484005a080c6a10029d0800e03c224004e15ec08001e029324001604bed0006208006cd00436c80161ae98001a0109ac0009a080004308000c72849f50092080005308001cf064d39002e03921c010208171b90001c880502920880024,
  0x238cf80012062de4002005fcb4004004cefc002406669c00bc03b3cc005270e1b0007221135c009208016eb1e0db8802408007130076c080b40796a800040801d21002370806ccfef5800da080121d001b94806406b814003e080011b01c88080060800a7f06d48c802405938c0028023ed400320808be100e6a881cc0298e001ee071abc029e26a9d8015e453f8c0052080623b00d278800c080b893000e70803008369650002d08044373058002408037d50021e080100800043080004f1f2c01001208103e100027c808402565c002c0800685d4798c803c080038f04446480d00800301005cdc8042080fd85000ea080e00800a3d00c1a080060c8fec00188e61440012082a227000dc0800403ffd8009239394c006602e0e8023a1ba0dc02224cff70002a082b295000064802a0800869022d3880f6497e1c0264,
  0x62e1d001d4098d18002a738abc010e0801ab900208880740827859000190800a06b10c008c080166d05fd348012080045d07f600803412ce880008080a4270082b8804808000df044e5880221d49cc000808000e90379cc800608024af000e48800a0821ca30002f480fe01b29800523ec88c008c080023ba0304c802e0807aa50002d081ac08001cd049d48808e080074b01818c80440e776c00cc18f0dc035459872c036008003b901b2fc8018307f940030414bb4007c14ffac000697b12000840820795000fd8801e219f0c001e10b66000487e9750000821a540009405e6c8002a0807ea700041480bcda9c9c00522040a8002408000610d09e080320800b99006ee4800cc5330c00221700a0002664906c00fc033ed40082080095f00448880240b08b0005a5e9d7c02ee08000bf6306008054,
  0x42e678031808009ef00ba5883a00800de700508881fa312e6c00060801a8907a2b88040082ab8d0003d8800608000fb01c89c802c13cce4002e08002f53540788030089748006c0812c710031b0803c080021d8aacc8806c0814a1d0006c08002080038b39a45480280800f291877ac8002080158302ac08804c08001fd0a82d0800e137834005a53fa80001005d5a000140469b8004258c754013c08027c50337d481b80800b8d00391c804608017092cde4081ce02c364024c0805a7700792c829c08059d1000994808e080003508004630ac7890030080005908000a71fb2e9001806313800087f4f68002205c124004a0f3a40001808000f12b5590805217187c00440800bb7052c84800c08eebc000a046ba80026081b9fb00070c8088080241902bc5c802c5c9a44001208021950505a080540801d5d05baf881c603bdfc0182081929b00068880a017128801f802bff80114,
  0x80004905d0d48084080403f00767c800c02e63c000608011ab4990a880940804ecd019770802408008f500cd388044080163902722080480801c4500ed5080422ffd8c000a4d16d8003e08067190007b480280800515005ae4806e08017b9005d5080820a0378300000c80c8080207d0007f4803408148c30006fc806e080045d0385e880b2a588bc01fa067760004878d570004808010b1030c4080820810e7100516c821c08001b16f2b4480fc0d15d4003c2f7bac001a080af75000320802aabcfc400661b6f40004608043b502bbb48024081bacd00083480a40800295110d2c819074febc00800345ac008a0804b7703fbb0800caf35f800dc05c2200048b63a30003c0800b473e41988038080013900e1c8800c0800071080010f04e971001c0224e8006209a6840042080020b0251f080300cb090000a02c2740026080315d0140508082080095f12663c808c080475d0010f480de,
  0x1fa840144080468d019d2c8010dcbe34000668b2a8003246265c001c8b992c0024c5e68c00360800551c4daa8806608012730a80fc8026aef7d000420812deb0042ec80220800a930aa778805a080467b0019a4800e6519f800161b88140024092166700003c807808000610800101112b3d00180803b1102103c80241932b400440800d4f01ea9c800cc4f3240004080150500c744800808088d3000344801628baf800420800bc3330234803c04c5cc008410c5240294027f8403a8080817f00062480a23ca75800960301ec001e08005db00e010800c026e98004e12deb4002c083ee9700005c801208005ad003080800c7c6e28007e0801bd71332c4800a6220c8004a08119e100016c805a0a4ea83000010800608003fd0059748004396fe40080081d7f100063480c411c5a40200080425504748c801e080d5b9000118802a08032cb01f9348030,
  0x324f000cc082ba450009a8805c09acc000dc29a378004208008db20b23c800e08021af0c8e488022078984000ebd87c80046072bac00380572e4007c27365400064333c80114081751300192081be08337a50003d481b6121528037c0801d09009d8080500800259080050300fe61002a080017f080042501e7c500640800cbb00171c8032c91220005208001eb080081500b635007e1359c000deb459dc0020cfcfd40190425574003608004e1d76f2880560eabd4003c080043f006f34803a059d60000c0800869040248800e081bd51000584802808001c90146ac802c084626d00027480d808002dd0133dc80101b8c040036080045d042198803c080055701b270800e062bb400120a573000464e1e8400b64f68b8014205997c00805e949c000608023ad068c78858e080033b00ad0c801c269dfc005a0800101080026903a4410048c7281001b2,
  0xecb580016034d94002037c1a400360814f47000130800a080187f000eac80aa01f918014208000f104b92484c80ecde40074080fff100053c803c0800b990adf0c80582a531c00320800329004f4080400802a6b0c7140800c030b28002608037a9016e14800c080160f040ff4802802cc1c000e08636df00015880220801541014ed4803812718c00180800241029c74801e08013af003f38800a08099f1003fe481880801a9300b4d4803c08026f500d95480100800eed0718a4802a01ac58002408fa60009607ccec00320800ac107501080280801fe100f900802c08004fd00e9d8805ac53444003c0800cf1122c84803a0844df500007882287b2fb801046dc070018c123d58011acd918c018402355c00e0070f3400480800c1100b26c8046080099b06a98080260816a6b0003f48030a60bbc001c0801fbb128a9c80422ab47800ec2e2ac00058,
  0x5c957001cc080786d002688813e029f0400200815145000db4803a140988013a0800061026254801008003a109e6c4804808002e74aba34802a08001eb2bdbb0812215a58c00300807f4005a0df988003a080004908001a555da8500f0184b9c003e080006d331318808808007f7195eb8806eacdbb4005a02f8b8000a0816a750000cc80b4080730300044480020800709008368803c2edab001ce0808a3500398c8334cdf02c02c60800035066c80804c10a058000e51e4f40034053b44000e0800eb1438b38801008008216cb058802c39b8d0000a833544002c08004eb01cc2480ac01dd24002c08008ef26e0b4800408011c3435b64802a0800de500e9288018195be800241b43e0008c080c6b90006588046a9bb4c00680812ca100259c807885a464002e0800c773713a082700801f0d0027c0800e281f740006080006b0b543880180800191a0b7288030,
  0x80092500242480140800d2109f9dc8054080202d00079c802209533f7000018814c040b20005808006a10712b082b808001cd0429c082c6ccb54c011e08058ff0013f880f80801fbb094dd880700809a570044588024bbf9e0005c08045bb001618801c0803e65000690805a19286400127c29d8003e080040f17005c80280831e950001a48014239d94004e080076d00ba28800c0801795247250802a0800a8b0026ec800608c990000c08363790000c8805808001d341a94880cc08090530042f0825801de8001a42361480044080018d0381d0800a05ef74004e08000b5018f008386080016f00cd3c802a080ea4d0002e0802a1544d4005a01b4a800065d875c006c6017a4001e08004810045b88066080664d00242c800a04e5e800028fe4fc00d288b7d0001c0800a21001ba88002034174001c08015cd01b3b48012866ad8004204308c00420803bb9015db08020,
  0x1b15f0002c98e8f800160800d8d0b5be481ac10045401504089bc02100804945000e8c82a6080003b080009d04d919023484188001440804adb00063880900810d210040b8800a02469c00200800a9f01c1bc806a08001a5363b70801208038dd000594800e0800329005630801003f0f00048080001d3708c0802a0800e9b0061a480560800a212f26c0800a023f94000c72180c000c2c0244002008017b9002d74802e08001eb0153608014080e8930032c880be022fec002a0811c3b0001c8814a08005ab0141e48228080835d00054c801808a864004a9dbf4001f00800869a853a0824e3c4454019608022850019988026080132701ca24801e07b5f00120083f6e5000050803c080026901a88880720819841000df4804c08005fb06cd2c8032088210f000028805a45b4ec0054c0c76400e2022c68006c080019903cd808002082d1870006f48052026028004e0818bef00030c8018,
  0x80f7ff00506c804e2881180028044718003c0801445011b50801405646800820800329055e54804e1a0a18004808a1da7000018800c0800c11093ba0803c1bc28800c6ddfe7400500dcdb4005802ef2c0126080083f0921c0804a080189d01091c8018080598900566c8016080142105b8f080387a0c6000407028a0000e08001af283d9c8052025620001208008e1a03adc802009738cd000014808208000c702104884a6080136900238c80520801ad7001188844c08000a70b9ab0802e24edcc0014029c140010390e4c006208003f1005f68800a0804e1d00342c80200803c43000d9c802210fd70002c0798b8005808000e502e7e8808c0800d030131f0802a03e77c007e2d0ec000042e4bf80012033edc001e080004708001d30ab1f9003608002bd15f21c801e5a5d900006080085d1c0fd4800c0801cf300dddc80420468d8003cb067900060,
  0x7fd740001817a710000408055b7001d58802008069b50095a8802e080521500362480ae311970001814bce000360c023400140885fa300005c804cc0c86400c808010212fe4cc801e1a8058002208001fd584f4c8012080033d358680802c03ce48001008027ef0c5c88800e0909d8700002c80540806be1000224807cab0984001a15e49802680800b7b0c5a7880620801de10c13b48226080098900e298802a088ac4002c08003f5008e7c80d6080004f08006fd036c61002053b2200004b25798005408c803f00003080020800283008a2c803c453f04005acff5c0001c2caa980066081b14f000084805408030d10195fc813808075250030fc804a1de0d0025203ff8c002a0801eef18d9b880ac0800095300b40801408043e1000478801c023820001234959c000e08005f30c4c60812c080144d000b7882a6104e24021c0800407069e9c80be08000d308000ef038bf9004a,
  0x80029500d44c803008020ff00ba548008084d3a10000c480100b832c00546c08940048081f3eb00021c806c0801b050147cc801a0f66e80010080021d172938800212dc54001c16c59c008008012d13cd6f4802a080b729000848802a76d4440070c001a4002603d5f8002e08005ad26daec805608003b9164230804c0837b550000788044a98830009008001cd080028d00c55100d00800af301b3f0834a08000e9080025f01f1fd03a0080ddcf0006cc802a02ed58000c0803ebd0006f080cc0806e7b00f558800e0800b57003284803463cf3c006e080c7c1002de88010027c18007a08010510187648012080122b1c98a08030037480005a0820a0100070c808e080006108d090807a08033c10586b4801201c688007c08000b50290a0804256895c000c08004b1004ddc80300801b31007224802c083d2410000448046084fbe90000c0806e09b4bc037e2351a800280406f8005a0809bcb0001748452,
  0x80f0bb0001c88032872a0400400820eb500063c8074041b24000caa48bc00660bc3d800d2139e8c024410713c001e0803841000bd0802a0801d5d0805bc800e079ca000280802c6901d31080380ddce00010080014b77268080440add0800b408003c7158e908084082353d0001b885280809d150046788004114ed00054053148000608013f31f590c8018db0324005a3d3248006e0604340042080263f000928801012cd980090080056502629880f0080cef5006b888042080116f010a7c805c0801a210042ac8030021e4400463095d001c422bd58001c0800ddb6f76b0803201eba40028080035b024b94800c0800139064b24804e31d508000208001850680fc802e0802abb00067880020805897019f3c80361a4ad8001e172b340028080006b103d4c801ea48ef00140282410059e08016d923592c81f4060dac0028,
  0x814ffb00096c8078020a3c00781b2f7c0020418c4c008211b0c801fe08000d30117548038080351d00bf2c80163a0c20009801b05001620804c5502f4bc85860801349022b608056086f91f000044801032919c003821baec001608186d10000a8803e0804e2b002b64804001f9a4008412258c0012080008308000e907d671002016ed1000ee38000037712b4801a080037321fe0080104943a0004a04d02c004c080041b00a0148030197e74001a083f3650000e080220a23b4100000c804a08515ab0000f880760802da90016bc8002080706300140880640801ab900beb0803208023f904d39c810e02f8700214b9c7780416080775d000604807608005cf028bf080b0546890000a08006cd3a5bf48072c538f8002a080013d0685ec8186082758001208000c108001c109f9cd007a08021a100370080b209aaac00060956d0002c42dac8000c0db2e0001c,
  0x8136490001fc80b846b684002a080c4b70026e880020800af118e2fc8064080ff650017c48138aa550c01dc026764005a082e7a1000050816257023c001008000ad05a12c807806a4dc000c5e77540012037c80000208009490e6a04801e080623b00d9c080460806cfd018da48006080091d07324880c82a57b8018003d0a800160a2cfc00501ef82400462ecec000500cffe00666081bf3d00074c802808bf5690000848024052af4001a080059501c768800a0800b5125fb9c80143201bc00f608011e7044f20801c08001bb0154388078080c707000f18800c0817dc10010e080844036f8000814c78800480801ad5114598802e080f67f00036c800c08011152583fc800208000b5080025f028901030a0800bb7002ea4802adcfd8800020801ee301ce8c803a3fdb60002a08034e1000fcc803608003010229e08020025120004e08167930024c4801e042c2800d6,
  0xe342c006c0802429005254803c059d14004669d938004251aa94004a0828fe7000b60805a080164f00122c800a032b38001a11a0ec009a080007f0800463091471002008000951d0650800c0dd1880016a0197c00780715ec002c037e7c01545f8c5c015608063770004b080c6066f0c003e082aaab0009888004080004f08001c90b32810072094c0d700000c80de080076d0041a08036080012508001bb0ba81d00143d40e4000608008dd0eca4080780800c9d45b23080160575ac00300800137080023306c1ed00260b54d8003c49dc0000060876c0700005c801e0a6f0fb000008804e080091d0e26b4808a03ced801ae07fa94029c08003010674d4840c6674c40030081543f000c54806e7e3fe000426e6e04003c0800a1f1d0d64802a080105108fb10802207dfc40008d7f3ec000a080a2310088088030080026501fab88020080335f005db8803c06c710002a,
  0x80883d00a1d0804e080546d025f5c801ac743c000400800935009b40818e038644010c08137510000fc81bc081b61900015c80140e861c001c697404001ea8568800d40806053008f3080a60800043074e2c8002527380041817d4b000a46bbdf8001c0d2690002c08001f3007c58801019f0c8000e0810979004dd4801c0801a89000b4c8026c70cb80054080070920da10802e0805c47007c74809805720c001c080305b001e3c800808003a108008c300405500100800e5943875c80060806ef300177080180801bc500b52080140362d8001263058c002a08000f102024080307d64e0002a0e2ea4007c0275ac000e0806ae701692880ac080032b0055e081f2080101f00264c81a41603bc04100800a7b01819c8124080392300aaf48054080050b00a50c805a05b2f00066080011b03b75480680812ea500011c80040800de500165c8014080433301853c8024c278e40024,
  0x4f45b00014068a6800120800e5700580480be08002830800409006499006208014bd001f7c8004080010d1307ac800e0951400066080007f0ce5f4804001ca94004a0880be500002080186ec870001e0805f7b00127c80100800fd3071cf48054036c240026080229f028fa0800c08158c3000c2880120807d3f0127dc80dc0cc11400f2080531d0245a880fa0464dc0030080018576b81c802602b2980042080234500ad1480100800dc7114dec800c08027a709293480207513b4001812919c0660081a8a30000dc8208091635300003c8068082a451000c7c80220800be922129880140de23000180800a9701aa80802e080059301a22c805c080028d00a99c805e080bc5d004590802c08030850020d8801650c45400200800be14679848048080ab9d00019c805e2122e0001e0811d250008dc803e0806b5f017368801242b4ec00065c3a68003a08ace4005a08002e70800301009bd100560cb3a91000004806a,
  0x852bdd0000c4801c142e54002c0800fd925804c804008008e926991c803c8acef4000c080044f00dc8c801e080061f1315c88018025de8000e51428c0018080174107badc8046081731100246080425113ec00e00cd714003c90262c001c08087dd00a17c80a2080043f004a28800208005e700fe5c801c080128f0e15f4830e031d9004ce374aac01c02a7f2c001a49a54000100800e7d04fc2080060805cd7008994802a28d7c00032080f50300012480248a0fdc002808212e7000e34804201d340006c08017ff007d8880660804e850019ec803c41e0d400060260e80014080403f0016d080160801c0900a494802a02f430002c16413800540800f4f01c510801e08006fb024d6c801008040b100042c8060083257500024c803862938c0028028bcc01d408004c100543c80680806c5900106c872408003cb0044ac803009858270000248032a61e700010,
  0x293bc002a1001f7b000730805808065390007e080500801a11009f8080480ad57000300807e67000490800608011690016cc80c408082250005dc805a0800b29002238825a08009fd00191c83c00804b250029fc80940800a5708a80480140a4c2c0262080018d00f000806801da7000301660f0006a2a89ac000608fc100032080d9f70001b4801e1343300060d916b0002a64106c002a08004491450a8800a09a53c005a021ae00006085770900003c80320800b990d4e908016080023b04df4c80081b6494001e02e388000a08007130bacfc807208066eb010140804a0a79bc000a3cdab8005408001f7009ed0800236efbc00640346bc004e080138708449880022ee04c00100d6ca400180806c97004e5480124d9f700062332df402ee035cf002e808001c1080aa08208043d7001e8086a831000040801c080983b0039a88002,
  0x801fe700087480d80d87ac000c080222b0f784c8082056280003008002b310da60800c3184980080a0dbd800540801655050da0801e080bea90011d4800a13bd5000120800805120ef4802a0801a3f0068588006065f04000c0800f5b04f83c80301f0d4c008c0209a4009403d86c001e0803c2906b838802a0eef5c00542a23f40018080010f08003050166ed009808000830512d4801c0800a4900d8e4827633f19802160801fd309d8e4825402387c032e0801c13000a388014080002908000592aa84100420bcf74002a082de2f000118800a2049b40002091450001e080246702ef84803402f22c00321108d8000645f84400221780c800240240900012130b9c00e6080040f00cec08006112b34000408027c10084cc802c6a1b6c00160802eeb01bf7880080803fdd0470c8802a03b6bc0018080acbd0045f480482012140030,
  0x65ea400140805701012bd4802a0805c09003638803a274c2c003e193e0800160803dc10163d480a81e8fac007a081e2630005088178080081506d81880f0350298003c0800f7f0027c081760800713092f3c81fe30e31802fe56dce4003208008271275b88010097128004a46588c00dc0810a83000dec80240802597001614800e08182c5000238801645e30400aa080023b0ec01880040802a970006608030080def50009c08038080035f1446d0806aa6b65400780a5504003802ce0c01480801273000f248162080149900bd488032354dac00060800503135598802a44cbf400400be4f4001e0921f73000018804a081069f00025c801e080732b003b98802808014e700307880540800295345f008002048c44001008001072971ec80200805747000944800c08099910005a480100800b4700ad34807808003d10745a484b8080909b00022483ba9d94b0006408002410095e8803e,
  0xc889c4004207a0e0041e0a05240110c75b5401a808003f1003a74810e02ce680014080135708c95080820f3894002c01e37c0016383f58006e0800bdd03d8ac80100810b61004524802a024828001a44029c005408044230042c480ee020ee00066021684001a0811d830002608010100000d080003d3912c100560802ce10009ec800a0800eb1699600803266e93c003c14c4a400b829f7e4001408005c90331b480880800dd30694ec839214f82805ce08836930000b480120830cd10003a880186ca4b8002407fce0001e080183b15eacc802008080e70005b4801228fd80002e4f2804004213e2a0003208100010008fc809411d444002c080b17300016c8006b8e010007e080f60700371c80040800a6f7b5ae480240804d81009924802408015650308f48032088e5470000c8800a0800b6f009c548096c325f8003208008051c23d48058,
  0x1d7c9400060df0f0005408018f50d251880060800e950046f4803c2806240042080051b3309a080e808f1627000030808a01ffa4001e32fa00008602cbac017804ed2c017a052fb0007a080580d00141480121bda680070080172701c27880028098fc002a0806a4b0004c081b408244990009d8829408002ef04cef08018300000388d000806e08002dd81a384802e057918006e080085306b06c803a28c4580006080008308003cb073a954008b9a9ac003c14e73c003408021b3009e7c80148c0cfc0018c5fdd4001e30f02800f00803e57000518804618c0e401ee0800e6b00f22080dc13c2d8008a4ecfb4001836aecc001808027350a785c8002080d973000b90800c04559800060806c55003d6c802a080008baadef8803609768c900001c803015356c00160ae900000e080064938636c80a0aa9d3c00b008007b53304248030,
  0x8002cf0319dc83300c72340118080032b051c3c805a08040a300d338802a0800af31adccc805a054ab0000c01b8b8003e08572ef000304819608000490800059040dd1001e08000b308000d323a835000e082274b0005f8801c91b6c000960802e970195e48020082604700007c803a0808e75008760805c08088ed0003b88058139fc8003008002e3c4f2488002920b0400160800829066438819a08003d7005d9481a808001a303315c80c808014d50d2b7480365557d8004e070f94001842ee8400120806da5009608837808113e30001b88018808118002222ba740104049cfc002212e17800de0801c1913785c80126fa2780030a336f8011a0804fcf0006e4809e0802f090748888018093fdb90000388022080101f01fa648006126be80036081dcad00015c8066080585b02ec20817c0807efb0002f88346bad914004208003d119a95880126a0d64007a0273400022080cf610025d48050,
  0x1365ec003001ae4c002e2269f8005c04781000120800dab0de07c800608002930145608022278b8c004a0800593029438806c2dd070002a083410f0004fc802ac635980040085b375000048800227462400160835335000198806e0313f400a00800d2b00cd5c80a809bba4046a05a11800f408001b7221850802c3bc638003608004cf02f4ac80240ec34400522f81400026459a9c00460dc9f8002c01c670008208026d5060ccc804208432bb00013880fc08001bb008bb0815e0472fc00a2083a35100059080126be96400280800abd001a04800c080f23b00645c80245c0a3c0006837a500014077be800240806db1001f408070080008b05952080060acc77700000c80240809d15006fb4803c080007f080009502d57d0036200c58001a085569900004c80a008010af040644807808427c90001448018080564b02ace480740800eb9001c2480a8,
  0x80e46d000eb0801c0410b8002a13a5ec00860459f8001808001250800151013469000408000f14a226080b602c51c004c081f5e30000b4805a080042d629328801808001a500e3b8804204b03c00140de83c0192081531d0008a880ee08015c5007fbc812c08001c1080040901494d01ca082fa1f0000e083ca0803f3d00714c801aa61a38002e08001a500d41c803219872800120803c53006df480186f8b84002e0800373d23af8803608151b5002d0c800825330c000408315d90000fc80c20800ceb0fefe080100803143000a80806209773ef00001c801e1d72800034080013304c908801a0805c7500d19c800a0801271002c1080140b9b18002202e8b4005610d0d80028445098004e08091c10009b4805608006550221208006080003b05e72c808a01b500014a16649c026801e3cc058805d354000c9b47d4002408174290000cc800c080c641004fec802c2f4cc4003c,
  0x8004b1003364810c08000b501f5e4803005a3fc001808002ab038a9c801e080b2c7006690801207a96400061feae0001408005ad03c54880480801d0903e82881081681e8020e080046305c54481e80889cc003c080e653000bb4803608155dd0001788064180e40003e08006a1006e6c804008021f50047dc802c19a68400100800277021bac803608011c3026fa0800c08115090005e8804208049e501db14802c080833f0082348060074cd4014a46c9b8000a0260ac0030042354003e0806c83003ef8810c324cf0002a9ac374000c080062300276c80481666a400145d374c004c41de9400c61a878800720800fa300114c80420800f2903c4e0800e01ea340052080635f019860844a08052eb000414820a0800071078d0880061b1e6c0020081f6f9000cac801e0800f0b01c490805a06812c001e03ff800016590cac000e080bfd5003c888084,
  0xda57c00220801a93088ff88002896c3c00180838e01000094806ca7d9f400060800047c4b640800a3142d400ec084384d0000a480220800371720270801a08033a30007b4807e6816e000280819afb00069083a2081da0500029481feaa0af002c001d41000183207a0002402e3180028076f680018080586f00574880180802e7f001ea8807e08136430028a4803e0800c070226f0800c39df48006008001bb04aac880d60ab954001e6774300098b82ec0004e080660100109c80120801b8301928080700800137074a60806608753d10000e48026080037102a578809c080083f0b4e90800a0800ce50038ac800c1074e4005c02737401c008186590003fc80da080276b0f2b18809008040f700063881d25897f4000e080f4db000bd88058080019108001cf01678900080803fe9000a5880846d55b0041e086a055000054801858689c001404f174000c06836c0018,
  0x800a1f00955c802408006b97605dc804215e810005e0da754027001db7400800800071080029512c7e5017e03f97801161f49ec002a09a31800240820c77000290805208008bd01c3a480186bd3b400620801723032f688058080013d0281b880d206b01c002c32c6240012120f68000c080c3b500689080580807f15000480808c080401b00dbc880f60801b2f001abc80780e0734014208004eb0042188014055fa0007647751c000208010f3070a3080300800119056d70801ed0c97c008208001d32ae43080864c7b0401240804297002a9c848e080010d039b20805e080335b006204804201fc20002a087cd0500002480060d20c000c808004d516e8f0813622c86c00181c9ac400ec043384000c080014b0f959c800408001cd07827c800e6000002a788d6c0340b10a8007208004e12e97f48006221d48006c15c8d0000c080e005003408800e,
  0x807b9b006d54803a080018d021048803c17f250001e34281c006c08060850004bc801e0cd080002c0a6b8800520802c350861848056038d8800ac0800827012180801e0891211000024800208005ab00284080a008008411c680080147c6ee8006008002f968c428804ea6b824007c0800d3f13fe3c805608388bb000328855c080a2830009608186146d9c00f208073e5002b308006089f740066a8fcc8002808003fd160878800e187d44003008031430029d4803c0802b1302750c8088084d5c000c0800623005eec804e080a5e3000330801e78a6bc001a08000b3080048b0652610076080dded0001d4807a080040901ff00803c73536800720802c2305039c802a0800347009650806c01efb800100bcec800420800e352b0584802a23f88000de0721bc000e081714d000478809a08a524b000084827c08021e91144ec816a35315800280800107015888803c08068390023a08002,
  0x26a93000260806ff70044ec80d60800a99002f8880080802b7b0186c8800405dae000ea05f694005a0800cf7002a48803c6f192005d60809ce3000264810e0815e5900082880b005b348002a08084f70002bc801e061b980012084f8730001e4804c0244ec000e02baf00006080079d004064805a027b30003025f570005208041b7057f548026493a800042114adc003c059d040004080041b02a2f4801a0858e8000c086d4510000508058255d8000067d9ae40008080051503e36c801c8c0fdc00260805c87000a60800618d0c4026808c169f00003c8026080080f2b3ca880de0800b6f004e5c800408001671b645c80a8080116902d2dc800c8e875c0014080b64000622085800341109d000f80800509005500800a04d79c001e0804205000690802008013270023b085f80803d4301c98081c404cb28001095af48000e,
  0x4af854002a0803c35012e7880220804307010e8480320624b0000c0800bf5012d18803a0800935006114801801f974001a036940004208008cb0d11bc80ae080fc950010608046080696b000a74805c09139e9000014801e08006ad0022608070080319102658080560800c5b00315480c00803e650008848022c5aab000262cd5a40060080398b005f9c80c00c0e5403de0802ba5086a38828e8eddc4002208000830213d8801808468a30000a88066935d5401320333d800ea080cb3b0065ac804404983400061d20a0002e080074b01080c8042039e40001203891c000c0800d2b16b78c800808015bb01ff8480160801741002f58802a08009d90035dc804208bef00018080065b0a3440800c08a8e7d00001880260800fb3053fb4803cb69dac001c35ae1c00180800565060444804413b6ec00ee0800a8b071778802a0806db7009a2c807802898c00060801d53000918800c,
  0x800515026bc880120800b2903609c802c0801471293764808208007cf001f0880080ace880048057cb800280800c89259548807e080048104b5dc806e08004eb4af740804808012bf3bc4b0807e03add40022176730004e20ebe4001e029bf8001203873c002a094f20004e08217ed00024c800608003f1004848803c081f183000180801208e9ccb000054801e0b47e0008c0855880028080002b0800287125b69000215b5f4003c08000fb26dc948004032a0c003e080027704a7b8807c080043f012b408054080c6cb004248834e02a08406de0a7ac000387f55b0001802dd6000100fba00001a13bac4004c0800a3d12bcf4802c080047f004534802208006f780ccb880020800e59001edc807608004b100dc98801a0396bc000a084fa09000060802c6acf18001014d07800080801d8900117880060821eb90000bc8018080e4a9002c5480520800083080038b01ec490026,
  0xcbc66c0016081ad710003a88018498d98027002683801ec1ecf90001a08009fd03beac82e20802f810012b8801e0801981003ff480160800b89001b30800e52bf64003c08170ab000ee480120800c0703f508801008006852bacb880020800de701e104802808000c13a4ea4803c379fec013a049a18002e0729fc00020620f8001c08000f18fe620805a08118e5000d5c809e080028101037080180826c0b000d40805808000b31612508014049778011808000e30318a8810e080038f04d274803e0e3ea0001003060000484977300078702d80005a08085eb0003fc80fc09bc64004208032f301a3d0807a1cfbc4001c078d14002c3e1db4003a0800ed505c418801e0388ec0002081409900207880281531f800140801b25051ca0810e080128f002eb480060800599008cf884aa08002b3b2a37481980804c0f002fe481b03f76dc00240801aa704133c8022,
  0x802cff000dfc802208000c1080052f042df9000eab0604000c0f01cc000a0339f00012080529d000594809c069d14003248757000400804d95027db080420822c4300024c85820a5318007e03a5fc00020824c4f000bd8805a7a1184004e507328002a027c14005808003fd3ba6b4800c080010721129c801a08212a1000c3880520b19540030080028101035c801e3c2da8000e8077c4003408000a31d715c8038080013d029644803c08fd04004e01b8c0009a080a987000684810a0814bf30001a8839a0bf874000e345c9800220cfb1c00420849483000060802c17cb8800180806779008a28801e0224540012175a48003c08040f900050080ac0817245000b8880060807b17000234802c0811d7700056c800a0e0d90004408629110001b880c6080abfb001474803608165b3001070802808044f900972080500226c00070080033b08005d5006f61036e,
  0x800125050c2880720809f8f001bfc80022e64e0006408000f12e2c78802a5026bc0042080023308be0080f602bbfc007e08001a50108d8822a0256b400360811821001cd88004080010f06d9b0806e0831bf700007c80060803b9f00c178800604e4cc00be08b28a300006080060800d870643d4806e080e423000118800407c3b000503573b0004c13e9a8002608085d30005fc806417798400969b95c8001a082fc0f0008e4803a080018d1bff90855a36c2cc02a608006a3285550801604844400020802c5700f7a0804c082a691000ca8802613240400547626ec002a0800fad1cbac0802e88e924003c035a840008080094302080c808e7f56c0000c08009072dc6d88008c24c28002208001fd01212c808c4c210400186b20cc002e0b1c90001e349104004227c9f00096080b659000ce481742ad50c0168378e040008,
  0x801cb7093ccc8042080059916fa58800e521f24008808017d5048abc8032080060700a528800c0801835001a30804c424038000e04b34400280de4d400260800175030b60812408001d30a4748805031790805da0830f790000b4800808022b705bccc802209cf3000920811bc3001afc800608000b303f28080221f9d9400060801de1004d10803c080023901eb28805ad75fbc00aa0812fa30005b0802202bd1c00c80cfbbc0004080ae8f0002f4800c080006502ae4c806e0800035080032b04d421000a0801ebb001cec803008083a700455480320537580084084ad1900010080600800191075440809a0800959001fec8056080037708eb208036080651100118c8112080022d0800745007111002a0800d6903c1a480540800301718cbc801e0b64a8003c08143c9000a208014246b38001e070484000a19d7a8006e4f1644007608004276a33e08014049c4804c6080013d15ce64801a06abf800b8,
  0x3a0374013202fd6000a403687800240819345000fb0800a080cc4d0002ac8020080108501d25480165c7450005608058b5000a3480400801223001b5480560800233006b18802a0cc1dc00160802c09000918800c0802beb0006608050080008b02c840805a08124cf0007b4804008132ad00039c80b60c152000361f4c5c0112045090000e0800f0700155c803001cbc4002a024940006036760000040800a490dbe2880608adcf800380deae8022e35006c00f6081063100088085f408158b10010a880486512c8000a08013f900ff9c80420800ce518baf0801808001df0ccb4080080802c3900c1d0800c0801915001328802e251214001278acc8003808011c51cd6c8805891d208003c0814c23001500800c118c68001e084166500039c801e0803be3030090801e31a5d4005002657c00ba08002a505eba0814208007cd0052ec806004f8840060,
  0x396cb80388080136904309880380805d13001c8880a8080cd93003658804c0800377947ac080380802f27006ad0801c194fb800320d09ac006c0912fff000014800408006550031a48030080ecb90001bc800843a4f4005ab756b0002a08000670382cc806c23b39c001c08001850130bc800609a140001e08010f300134480f88a445c012a08006490828c080da05ce8400a008052e5003b1c80548b695c00120803b5900168080140803acd000938801208012470011b48046080cb800d8080b46700a3f8801a4b2fe40012082044d0009a080660805ebb00503c8064022bb4003e0e947001861c6bd4008208003370d2a80800226815400421f89e80076080109d0136d48006558600002408009c71297388032080432500436c802808002a5032dfc801408001a35482c4803451759c0288301fec02e45424dc000448f7140036080006d02c1188072,
  0x1f3a401a40804b49000c9c803008086d7006cfc80620802c77000f08800a0800c6d00579c802a0802e190854d0801824c6c0003c0af9680026861a6c0010779ab4000e74d7c00070519ea00038080038b004e7083f64eb654004008215530009b480ba08072d9000b7080262df2a40318815da401fc194b7400560802e330a847080280811d530016e0800e043ebc001e0801d35009f68800c08008db619d50800a0802e7f0156848044115f7c000a080061f078c0080a808000350926d0806608016e10020ac80840805dd700671480d208176e300010880180b55a800ea08006831734fc814c08019a30010dc801e0800fd302b0a080180800805923f50806407f51800060833a0d00051c802c07085c012408000e308001cd0231cd01a408317fb000474802608002f900aa688054045c80004c08150e3003108802408586610002a080ea080a129005c7c801e08000c7080015b0616b1005408b00650000188020,
  0x1b7fec00449c66440240ccc52401500806c310013248036696b000234461cc80024080260502a050804008035d5067a10800c0801951015c48807808001fd069e8880903a5cd80044081794b001520821a01fb6c0054080025900867c801a1af1d0004008030fd00153080966e66040030abeae40060254b5c00200802eb704cbbc802209bc4000120800af301e1bc8006156b10005c01da38002208bda0f00009c806e091037700003880280800af102ec6880128c787c006608b56f90000188032080072700ef6c81aa080139100244080660804c9900081482a60d9cd8017a4b47d4011a080fc79000280802214a36c002404cdc400308ba364007a080b7050071208070267fc00062339f8c009a8b6608000828418800120a3994001c080390103372c8050081fd3f00104c805240ed6800120cbf040018,
  0x8666d1000134802a08009eb585778802a08fcec000602171800d80806553015a788028134f58002408007e1094a70800e0800a8101880c805e080079d3454088060202d88014a080ce8f00011480440801b3100351480a808006bb60fc5c837208036e9001f5882440805ffb0004e08092053cfc0034080093500e6dc8012080aee5003e10803c066b58000608018b9001044803c53355c003c0812fc10013d480140806c7d00325c80101b16ec000e5252980036080095501b3948070080022d00b7848126b06280002c080282102f438805a48d994006a0800257006120806808001910d99d080b4061948001e081e5470000ac80660803055000e60803ccd2238001c08057a9006cf0800e057c44000a08000e303b5808084806238000e1de334003608b5ead0000708034080015108001f700db19000e0ba6a4004008005f301aeec801408008235872c48042538fc00006027c4c0010,
  0x6af35c001e088aa0000e090a97500001c802e080055700442880ae08015650064ec80080804627033f2c802a057a28001e02277400160802527000fc0800638ef8c000c08f742300002480389ab9440018a6a1ac002e080098913c3208098080069d01ccf0803a3c21b40036080f0d30006f0807e081080500036c803801e28c0046bdfeb80038622168009a080260b002754802c084336300028c802a080006b042e7880181674f8004c0801229003c00801801f9b000381144a0000a08002c51ee754805c5cfeb4005a0800aed2a08e08064080076109e3288030043698000c0397e000b40805e730007688044368ad0001e08893c000481ca8c00e406c0b4054e2a34d8026e7561bc001a0802333107be8804c1cb720005408061c9018d38801805fe080024b44d40003c0802a9707192880ce080529701b9448090,
  0x80b0ed000ac880120809f23005cdc801e0367080024080177700288080140800a57001b288010081c38d000168804e080156b005e8c8072080149f00ac98802041721800186cbde800280837780006190524003808021850153c480640808acd005244809803562c05f208000531e5ca080c208003fd22553c8004080002930fb1c801ec776b8005a6cd854001e0804cfd001548808c0726b0008226e20c01a00800d1322646c80360800067c667a0c03a08008a500f6548080042a8400420800da30101c8800408006c5003c6080420d54a4001208011c5001ae880126facd4006808f248900003480109f3774008a6da7f0004a0800dff151d6c800614b250000c082d8db0009388052080393d003d448012080510d031dd0803c698958014408909f100003080e001d45000700801697000c308266082f3b700005c8402aeb5a0005810bb100024080002b08001070a03c90126,
  0xb6632800f2a6abfc0012081918d000530804c08001c128a268809c08007b51d82c0801a0803f8b000adc807808045f50006f482a60801855001e10801e09ba940312c48c1000460803085008c4c806e080032bca73c8800a0802e85000fe480060805dc700b928801e028bcc00a408009350020ec801c0d8c9c002a080010d08002f502c6b900b4d9b090001201ade400200802fdd007ebc8090a0700c01920806c59000a78801602a78c000c1bb7cc001460392c0018080199300300480b8080184d00252c803c0e790c003802bd9c00160809f61000348865c4ce250005209dd640072053bf8001a08000c502310480120baf70003c08029ab001028802a08002330a5c1c800408075770010bc80300abb4c003c03ebec008008000590d447c80ac081a7f50000cc811a0800f0b005088800e39da6c002208077030168d88042080082365400c80183800003cb581c804e,
  0x8013ed11a25880ec866b400022080015104740c803606b310001a0800b2900262c809a080003d0800133157ab90194098480001c08000ef0155b8804e52fc8c00c82967f400a006adac01ee0803dcf0209008334080205f004638801a08002c5108bd480be2b9c0800060800209008ed48014080c3e90012748046274878001e080035f26571c806c0343a400aa081eafd000ec0806c080013d0295b880120816ef10019e4802a080020b014f508046081963d0000b4802608012970227788034080043f005cd080480800599bb362080b40723d800660810bbf000e1c80a8083b8c001a0808d9b0006988064098160001a08021af00604c86dc08000c108001a301863d00480808003000e7c8008084a53100008c803008000ef06a0c48022080becf004f50804e0800cb3017034800e1706f800be08000c7023a9c805a0ddd48004e0800f4d00303c805036f244004601a34001520a18c40102240b380040,
  0x31388005208001010a3b2480080805d6d0005a4800c080103901354c80dc08004a308005770070450026074bd8002a080c8cf0034e480de0801741000a48806411886000da01f75c002208002f943b738802c0fa6f00022080588d0005c4812e4175b001da060974035412203c000a080002f2be6c0801208045bb00752480061c1bb0004202e5cc008a080061100631880180800d3f02b3988012080185503672c81220801c3d000820804e02ea140016080f70f0021488054080d0a3003990804426d6e8017401e100001c03163800080352780022080154100225c80da0c86c002500812521000ae0815e02c1ac001203ab4000b20804bdd0007bc8044d26adc02280802e0100f76c801c080869900663c80b60806251003b60802a09bc0c000a746628004457193000d2086bdf100008c803408098a7009b04801e4d78e8001e14ba1c002a,
  0x20cd4028c0812701001cbc80900801a0500501c8128076234001c02a7bc0006674250000e08141c500010c805204d190001a025f94006c047b0c03600419840256081898b000258800c084694b0002a0801201babc0036240d500096c914640054b7fe64001408010910014448040081755100080480060896abb000018801a1d0054007e080562f00a1688036080ace7000d04803a3e191800027aca64009608031190006c88382080214f0f351c80ba08016b504215080060800cb9455dfc800e080827b0014f880360239440048080cdf10085f480240806871005474805a0572b0052608007c0042082434d00102080380801d3f0018b0803c08016af01e028806608016bd03ed5c80288e4454001a0800469029708800408036d1003d2080626f20d40022091250500004881b60800f4302dabc80380a25540006080058f21c7f0801c0504a80038,
  0x88fedc003c08002092bb5ec800408886c002408000ad08002c5075ef50050087272500008c805208008150a8ba080980800347005350801c73357800380e74e80042080010d09180480d208123e9001d20806c0808bbb0007d8827408000c708003e5017ca1008c0801c7300129880c00801acf03a498801c34d910002a080247d000894800608000b3028290802402c4a800920802e3f0020e480c6147a4800240e9170003a080035f009b3480025a5bd8001c2ad38000240813e31002a4882b206852c009009dd94900000c8038085839d000094805e0800fa723a138808a1b9fcc01ee082a16f000068832e01c8b400600b664c004e08005f338286080480817063000510800e491d340072047ab000121c81940036080264b0196c080ba090371100001480280800dc9054eac80020838825000458802e174bf40014642bb400540d141c002e080063d4c6290803201fffc0108,
  0x801f670009e880a008000e3080019903e749003e0800b7b003494803408001cf08001f701eabd000208032f300188080183d73f0002a809bfc003c01f34c003a080059f09a530800c295c98001243fdf400d808013bb0294fc804204db20000c08186950002e880980822e73000248804e1d80c4010608112210001b081e808020270060a08178115470019208039ef00111c80a208023ad000768800808005ab773b4880a8427cb8002e08002576469bc8030047cf4001e080046308004a900cf91019a1a5a6c000a0800a6f0cb4d8809c6e2c50007408001510632d8807e08002dd0071d4819e0806221010730801e08020a1016e148006080115f1cb448801662e6740006081019f000510802002215000160800493010524801a4265b0000c080131900de08801c3ad3a001d0080085300298080b20800089080010107029d02a0223b24022808064a300035481f80800dd30012548054080a1b700ba9c8014035a940030,
  0x13d5e401260800c9502f708800408098bf0098a0804a44101c001c05678400323f0070001202b57c013608004cf014b20805a03486c000c0800359c4dc7c802a08018ad07d7c0805a02901c006e0803d19004210804c08004e10050e88074082245d001150804e08043af03a02481980800f2504e854827a0801df5001410814608008e10019b482aa0812d9d000b70804291a3c4001a0a5f8800281729f80032022a3c003a08016af17e4d080620802c77000c1c800c0803e87000844809c4137f40004112b2400663100c800d2080496d00069c80180805c1d0004bc809c0ed8f4007208990f1000018800e088981300013c807e080080f0d12c08028080085919035080861b4c54041208638ed0000c08042080221b01e3fc801e081bd31001680802008019b10079c0806c883b28016208004b100a3e4831003e0f4001402df940036080143339ef3080060776fc001e,
  0x290500000a08007450065ac805401a124002c08000a708002930400e5001008007c9004af48122089c9250000b8803c08043c7005290804255043c00041fb12c00503fc2a4006a304ef00050080092b0f40f08466080189b1d63ac802c08079d500235480280a5119500000c80323572d8000a080ff5b00071480120a8360000808005572dd3908012080160900473c800c03e1d4009608008bf4547c884120800269012e7c80aa0802653002510800c08007610035a880180220e80084080023300faa0800c2d6f38003a0801b47003c3c800808033fd009044800a08002a509531080060818c890004a480c2040ea00064081e97f000198800c0802755013b008072080009508493c804a0816d530006f880dc080051b02b83080601d64900038032960005e0803dc1000aa4827208001eb9911008022080029301b57c801e0802b27007380801e4bb91c01c842c1ec0068080c7e10002a4812a4880d0018e,
  0x1eeda0004c0683b800081e9d48003a085e63d0000b4800e080102100d80880640244200014210c8800180800ffd003e78801e0802063001ab480183a102c00300a91b400e408a5aa30000448420080269b000784807c1839e40002080d469004c18801802fab80028235bd800240813c5d002850805a093a7e900003c824223321801b414481000262988c400de367e08001008002f51f321880ae08023ef018ec48018080046301341c80140873b010001648016080002908000496ece6900020634c4003a0878e5f0000f0802a080047f00e67c8008080363b0079548016089b6ed0000c08006047b14000c095c7c004e08001e708004bd00ab0100b608008f959531c826201fd1000320800f5b0043e4817e1a00100014086dffd0001d88028298698002608085db000b5481f208073030067b88160080021d28f848815608006fd8a17c4801e080016701faa080e4072b28002c,
  0x8057b500bf4c801e6cfe40007a0800fad0035148058077eec00780a9dac003e0800a810784d08012085ed7700002c8058082123f00029480783da8ec002c0803c29003064812a080454101314080a8080079fa8e0d08026080326b0032548024081b6d1001474804608009a3006cf08258081fc87000360809e080026508008830077a5008a0800c41008570811808051df02ec2083680803b4500a7b080242f3728001001eb880030080012515bbf880387837e800780b8f78003632dfdc0046082fe550002708012217014001206a0080014064e40001e07c0640048ac58b4005408017e9011bb480e40800d550f523c8046080359b0055988030119a18002a51e13c03f002d83400da080760f0038b0800601b7dc00c408010e70d71cc8102d0a268003601b30c0296c2c480002e03d89c00140dbf74001608066d10015f08014042f980024,
  0x800b650155408002080455503386c8058a139ac0026070ac0000a080e68d000e34802a0250f8000208000d31663948082080003d0480f08056369d0c000a1798b00036028aac003e2f7a78001808000e5104f3881a408051a70142f0810808006fd01ada0823a0840d1500031c80580856cc90001a4801e0800167031ec0802606202c006a08015110174608026080028300d7a480c46ee58400c0083d2790002948104373ffc0168b6fbfc00900813bbf00019c8076a11348005a0a24b0900000c800c01b7440008080387104ef94801c189ffc002a0801b6b0d3b008026080704f002d8c803408001f7019284806608000e395fb80807808002590291908036039d7403b00ff02c000c075484008208024c50011e88044094b8d700002080165865e4002c081e1670007fc80523cc648000c0800d790118208128108d70016e61959400040b8b840018,
  0x18c594001208011ab006de080780803d2105ead08198186b4001380800e1d003c3080ba09e76c0066080bbdb005cd080080801d41085400802e0328bc00ce1800011537e3880fa08002f500f744814c853d3c0012080011b048058807208028db008fb481f2080d17d003b30800c080067902a33880060243ec000a02b188004408002511469308010019e9000ae69512400140822ab700013c80fa0800a75001e48816e7347fc02c40800241018b7c80120800b030015908048080041b19cfe0811608020290009ec808208193090002d08062081790f0000a480f408052ff0003cc815e0800ffb0d0108817e0804dd7005574800e02d59000c0080109d0047908028080080f01a220801e6aebf4000ea73338001e08001a308001d30690c5001008016cf00300c8026094a2e3000020800c08043f100089880048cb980002c1129a800480afac8016814a3e804c6366084006e08008ef042ee080d0,
  0x8003a1d48e10800a91dbec00320802cdb07f8c88016c12e7c00604b5c7c001808080c9003ef480245f0394001e081e9910000d8802a812ff4002a0800b2914a9f0814608008150054bc82040883ac020838ed4c000e0800e21436030802206d974002a08baa87000018809c080083f0027608020040d60003a080179b0b151c800c3197ac00aa03068002280913183000010818008001eb02a59080100800269014fd080060e7c0c0012083ce9f00042080360f72e40050123d7c001c080565f000dd4801e0800337161520800266e74c006c06403c0034080037300f0e4802a080136703b3b88006abd7f4006ed2dca000580804643003db0801e01d334002c31663c01f208002810af438803a0836b47000444801465abfc00a0080066528874480fe0800827008260813e09c01ed00001480221af8e000b008002bd0607c080300876457000020802e,
  0x800b6f003fac808a37f99001180800137018b40808605d9f4011e0e1dc803ce8376f400060803d3f00c430801e080105100335c8016029a1800140800aa9003340801608d107500005480060800679086f2880ba31cc740092985670009a08003010da664806008af0c001808361ed00027c8050127c84001c080079dc3adc4818e08072d900048880480896a80030080061f0024b880b40800ce5070d0080720801d990280f4803c08cdff300002c814a0e5ed000400801393019c5080483b10000062085ec430002848088082f7af0002ac81d008012af0a676c82ac0802947067c24800632e138000a080276d001efc80060800419006618801808001c90756d8805a1736c40006080089f0262388006080013d9b8d7c80440a54b40070080220f13dae4812e25ebc8033c0805f0900d9d080160805527001c44800804e2b4005808002571d6b8c805c0808d0b00aec4801203d288000c,
  0x118b04003408007550893ac8032086b11700003880461a892c0050080312d04a48c805a01b4a8008814f17800540801979005d908008021ac000225b45d4000813712c003c7cfe4c002a08058b50102a08100080009d08002e30682e101c2080370300873c840808055970020ac8006080032b5a7e0080980cb1b000dc23af7800020809f910033bc80282dff84006e12d058002a080560b01258c80d24552f000760804831027e1c80e4080648d003b4c80980803e1d0005e4800c0800e9506af6c801e26fca8000a08027c500fbac8056c98c68000c11c360003c0800e5d0163a880060b006c007e08188950004a08004080bb69003528800e08000c7013e64801e022f0000340801a7d0225a88068080010d07a5b880a60800f59007e9c81d60824c83000170801e0ad21c00760cac98002672b474009608199af000190801c08031390014e8804203cd2c0038,
  0x8012c103fdd88042080215f00d3cc804e080b7ef008ab8802408008510100d080e4036b48040e11a01c00304b6d84002202cc28007a09414c900001c806008006fd00c54482be08003cb3755988048080c0f10090c880400801c8b004c9880780805d4f000ee8800c35b560000e0800b2326886480f6080563f02d0288096080e01700026c80040876c6d000084800808032d1067b648010b2f6a400060801d39129ac8801e23223c0042072d08001e578424004428ba9400464e55f80048177bb8000e08097eb0043f4803a08091f30001f880120800ae50958bc800ca1f4840096150b10003c02d978004882e4380042080174112f00c81b00798b401b6080004734537884400cb3c8002a0800d0f1cfcb4808a0286d0001814ed20007e080c0ef006514805a094067500001080400800f2511f6108042080049d085e9c801e0331500006099f6c0038,
  0xd1a93800060801fa508c11480540980fc002a080020908004e101f1810030157220000a0805683005f4c8066080031d021840801803fdb00038080dfb5001d608018082595d0000d0809a07ade4009c0801591000c548036080472f001728809808004250067e880040800623058aa0806005ad2000b40801aa70016f8802a084abed000054814c08058d5000c64800608008e905f3c0803a08051170003e4809c087c9270000e4833008001cd080091d00981d00260806b27001118804c080240b0049b0800e04f4b400244722a40036089658d00008080e2092a33300000c80320801de101efe881a801c608023c08017ff01da1080360ba29c0054023444004c03a17c0036080044504ea688018214d58006208002e7017584802802e7ac0054080a1ab000c84804a08036f701cd488042080558500358c8010080059506e3ac803008029ab000cfc80740812ac100172c8024080080508032c8028d1b9ec000c0838ce900024c8002,
  0xd681c0030c33d3c005e0800c6100fb88829a5462c4005407b7a40012080b1dd000708800e08187610001848018047c8c00185b0db4004897b8cc03c6080003548f170c2940800067056338801c7a5830001e4585a4002a0800107080089f011d010044080035f004c588004095f1e500003080060980a7f00000c800201bda00004080006503049880547243500038080570700a1c080040800047443208804a0b5244009c05e01c001e080bdcd002c308168c2d5200022080d369000e9480c608002e70fdc5080f0080007f06b2b080c02cf370002408007c9006a3880420990b4003c2a24b40018080121f288bdc80ae08601ff000060802016bee0001801f2100024080091d0941f8801808022030033e880420cca6400a008009ad02ee24819e03caf8044c25f5a00042537184001e0807ced003ce08028113850003826a7a0006c,
  0x893b1c00b4081adf5000134800a03d5f002a002b710000808005990b54c080521108bc0056525350003654166400bad76db0028e051b5402e0080fb8f0003848002080040f053d70809c0fa6d8000c4ec6e000220803e110069cc804208035ef049368802a0800191008f64802058b8740018084d90f0000c4809c080a2bb0003c4802808002870495b4803604dca0003c0807b71010d58801805ef080048081259f0005e8805436d680015e08003fb0225d4802a080001dbe8250800a080b0b100021c80321b09b800760387e4005c08009a3003b74802808008215c51ac80a4112094013269ef380144080250100823082f8051120004edc74fc0056084786d0000688004080065b002a90800c080004f08001b70ca2a9007208000c70d8984804a08008050269008052073be4011602ce3000423218a4000408005c9409c5c802a080028d0246908056,
  0x80042702383c803677ccf8000cdc4a10002a0803d6f001094803c08cee2100004c801e080539f000308809408000df10be40801e0816595000b7c800e080078b003c98800405e620002408032d1000468800808001c90b6548804e08018070586c48054080017f080040903338d006408000b3449dcc8054080102b00282c8042087c417000090806e100f9c00cc080f23b0024ec8088082072f0010bc801e0800313006b1080cc080051b048ee8805408009ad01abb0818c08018f5000b2880480643980464080078d007a208022080095900d2cc801a080cc59000ad8802417dd6000161b13ec00780802b99090ffc8030080006105b464811a0800bcb1044908062349e14006c081d9650004f4802208007ebaa895080500801231000c70801206154400781a4e74000408000ef080031d0126fd0074080ac8b000b54807818ee1c001e0800fb501e140807618d32c002a0801d1b11ee00800c0807e790066d8803e08162b3000cac801808002a50150148018,
  0x15e40c000e08ef78003c08046d500301080286a3b6000080801f6701595080f00804417003c5080b80800059080008906cf01004208005c90038f4804e0801139000de08048070710000c01a6b8001a080149f072cc4809a0805f11005f1080200ab8f000880800d81035e8081ac0801607091328830c08024df0024b0800665a404002208002e30183c08032159fac00100801b4712e0f480800cb0cdd00000480ba48beb8020a53e814017a9ff5c0004c06be0800620801a0517dc14802a02e5d0003a350544001e0800a3d004e60802608056b1017d7c805e08000ef09b4488024080010f04c770804e5b1e1400ec02b33400120a4b485000008801008012d100c108800c0800815206340800e08013571594fc801c0809bb1004104802a080010d0abd9880240802f8301e870801e099cb4000c080b5ed00455480a831bd5c01e208053fb0196288472737ea4005c0801c4b04659481ec,
  0x80679101663881266c4fa400060812cd9001200801a525c5c00222778a8000c380000394e53080b6080696b0016dc801e08003a9042bc880a6165834000237a3480070080553d00ea788066249894000e0813f61001070802e25a154001e089c9bf00004880120801d4b0044c4805c0806e3b0105d48120085b08d00014c809408001eb39b19c80f20a4e94500001082e004e9f0026c246068004c0806ccb006840800e084c30900004c80a6077f580008080d0ab002678802e080024b0118bc804a080d495006e1880a6080336b0057b4807e08003b3191490805a019e840054080064d035d3c80f608028970012d8801408000131a63608018033350000408004190b08688026081d1c0004028044007401cbec0012080122309af58849e3b52040076032e2000180bc8b00030108ab00026435adc001008036bb009b4c80c2080011b0fa6a081f8080025908002a50063510196,
  0x8043af004ee880706fddb800140800871017cc0800c1307d8003c7f3d30004208024f500c274804608482230001e0809e08001e715215c8036089b84b00006882280204380010048af806c20801003070f6c800a21fed00012080d76b00039c800e080006d072d10803c0b050710000088010155e380090a4f868003e08005bf0f4ffc803a123c18002a0cd614001e13c7b8003626b9bc000c0de51c002a080011b2992208012b94d44002612d210001608005d501f0a48012080b9f90002a080389cec90015c080031d0a4b8880240800cb9005150803608016f701c4a48046080bee7001cf88024072390003608040250094ec80d4080002f0622c4844a02e178001e25e2e400b208032990007f880183285a8003c0d164000120d404c006008023f303cffc80d816875c00120800d4f2bf608809805e7980004080159100ea90803c,
  0x8003a90127bc8012627c600030080976f0003c0825808000c5080050b032cd100180800c9d042f6080361ceb1c00023b6410002a0800e09039ed4800608fab000246f7018031e06140c0084080085d284e4c825e0800b1b00624881ec08d530007e2de5b4000a0800107011e20809008b13950000c0802a0b103c0006b9b0e0001408ac55b0000c8800a080058100ab5480300805029000f848014128d1c006408012bf006a74805a277e60001e108f540014c26d7c0028476fdc00420801b9d011928801a425e3c00a8902c2c005e08842090000a8800c08006d9003c9080c8080089b02ce00801cc5d2b8006c0802225005cd081c2080675b01faf4804808004b10dce54829c080275500cc4c804008058f10005ac800e0bdfe8002822ea38002a080009d22eda4803e0828380010542988014a08116ad001f8c8038080060d00731c8022080a49b001080805c,
  0x1eae4c003c080934300eb3c801c0800e870020c480360801e1306ca68806e04825c008ebdbd00003008004c70134a0806293c9d40282080a32b00e458839a241dac01f81d0d3c007a0fc94000220800b23010674800e0b506000a208000b312d43c801c08007cf003c9c803893854c003a08000c50ba60080740652a800641e05d0004a0248cc0066997d30004c0459480084d835d000060800c772250b480980852e2300010480121ae7f00022080138b1dcdfc80628499c8000c08049e500385080ee0800119080023b02f905019a119a4000b411703801021b695c049e370708003408003c708c6d0806c080591700ac088096d74b64004e093570000604ff2c002c02fdbc001e125db0005408090df000218802a0a94cc0012081fca30000d0808808000c1014f40801e08005fb14fd3c805a0ba7b00006,
  0x12e73c002c0800a3d00520c8034080121f0112ec80540805093000d2c80c20820c21000a48807e080160700a9dc806008f7883000014801208086cf003a18806a1d3fac00380808f4500a8ac81b60f54280096081520300094480be09bf4001bc08011c3001ae880060804bf700045c8014107e0c00162dcfa8003c080281b0d46708032082b9d3000064804e049ff00010080087118cc90803818b1e000480a0bbd7000010803a2d9ccc00780800ffd0071ac801408004930c72f48048081edbd000494819c081aac50001bc801225daa8073a08005bf0d047480421a1a60000c02910800460800d4f0549fc800e08805d5000020803002e1c00006080164f08db9c8004080794b00564c802a07b2b800060ad91c004e21ff30005008000c10f74b080220801bbf001d64814c6662e4001008035bf05150480183f55440038103eac00720ccf7000585879a00026,
  0x80050302a78c8108af95540044080016707d97480169daaf0011408501650000a880a40800b5d05798080249ad798002a4a9c8c000c07bf04001608007bb00c2a080120bbd4c016a0f7088001c080014b025f50800c080010f0102d8800e08026ad005bac805a080319f0056a8830621a83400fc18c9ac005a0801c4b025550801008006070726f080620a76b40004098ed9b00000c80300800c0b04f70480e005d97c00f408000a70243e4809808002cf08003050131b500ca0d3698003c08056150082e0800805e6f00030098f8c9000010808e12aee4008a0800655ac4d0080ea08000a3080042505435502c609c6a0001e17f66c00700ce754013ec540780002089b040042b59780000c08012d10027b8801e08366c10006dc8024592c24002408e744021a0805c770016388020080349700c3b881720800d1340db448050373b4400760800b570042d8802a,
  0x802b8d03ec7c83b60858d6f0001d0800c0800b11a4f578804608e2439000054801ab849080030083d98004c51852000320390ec00be389340004e20a714002a0880519000030805402f6b8004a1c7b1c0078080307d0007b4800a080059900405080061fd70c0074080221b049acc805826b8fc00120802ddf00b748800e46772c006408007ed08f4b4807e0b7d68001208000430657b482d208fde00036080dc6f00011c83d002efa400021033f00076080020900774c804a19f330004081e4f00048080091d00960080b40de64800480e8a88001201e92400cc05e6ec002c0bdda890000048036bc91c80034080352d0103e0800e50c494001e141a480004080044f64d4c08006080f12100057c8014082fb0f00004c81060800029080003b29a18100445fccc801440313100226215bbc009c04bb4c021c,
  0xcf9e940198080011b00d794803008072170008ac80200800dd304b52c801618f708001403a3f0005a0b974c003c0800cb305abec807e0f12e80028080017500ab188048080184d15fe888062db6f14001c5406cc01680e96ac00aa1833580036080d99f0036dc8048262a8400360809f050004c08016a86aec0048080033750ae0484e00800107080059f0150550012080150b01e360807a080838f000a648034080010f08001cd0cb485021008000a308000e91d6e75020a085d100062021c14001e08755c9000050803a08004c70095f480980acc24001606e040003810000473f32908024080127d001688802808002f5222f788008545228000c302290001e0398bc0018080006504ecec8004080371b01ce3c8012035e0800140800293014690803608011a701c39c801221bbc0000a0b47d401220ae11c100000880e4d21ea002a6033f640034080142100adac8048,
  0xda70f4006a08009770122d082d208084a9013c548016cc54600066081e8a500069c808008000e50800137018b0d00280ca20c008a08000e3367b30800e080082700ebfc80880678cc000278ebc00028082dd000306b76f0001e080078b20e28480a20800a7f08a0f080f8080069d0037a0807608077e10049ec8038080497300175481968d98e8019a080044f080064700454d00e408182890003bc800402427c00741d6b9400240c217400c4185664003008008531b974481be04d90000b2080004708000650356f50200080984100881c800a0800ceb005328801e0800185080026b00ec1d000e0801c2d00aed0805e080013d27c174803c080050301671c808008043a90297d480160800e0904c350800608000fb0121448068080064d06b26c8006084fff3000058805208006d30bea64807a16b55000d801b020001008698f500018080c2080008908000952fa5550018182f9c001008003ad02d59480a4112d0c00fa081c8c100045082be,
  0x100003d28e33080680868000036081b8650003dc8006ca69780064080019927bc408060c4c200006608000f19e51ac80aa0997cd7000020806019646001d208020ff00108c815c080118100126c80800b3f7400180804bcb001bac80960804cf30005a8806a023ab4007208029e9014a30802401baf8003c15171000181299c00026087022500002c80660819777000428808a08036cd02db44800c080a625000fd4804208606eb000028800a08000490b9ab48008080139f009bfc802a0800f430cd780803a08014b7000da4818890bcbc00040800edb00a614804408000efb1654480c678352004725f1534003203a6b80036084e26b0000ac802808007c93aad24800208003352a8b28802e6260c4007a2f5348006008090fd0021c8800408001e701c8c0803c08c705d000018802a06ce640006049bd80096080722500272480c8026e1c00c0d4135c0046080006b0e1c60806e,
  0x9a418800cc08004cd09794080100800035080016106e821002001a020002e0801efd00207c803e0802f510005c8804e08025ab0068e4801853d0ac003c14e304004c1634dc000c01ef3c006801f424001008000d3080035f01863d0012080cf1900090080200800c613f28c0800c028018000608004cf004e64802201eb2800440c35f0001e08345a10001f480940807dbf000bc48014a5febc006408007b52f1c6c814a0800fe90050588072148cd404a6080a7d1004408803a5b0eb400320800065049de0c084080675b002a68802a2f2fe400240822f49000154807608000a3174690801a045334004c0889cf300003c804e081640f00256880540800fad0530408042b7e934008c39659c00fc052bac00120800199080031d030cb90006080669b0004cc801c9e28e400da92207000700800ae7035130801202f364001808026ef017d9c823411f49c0132752a300060,
  0x490240000a0806367003234805a90b448000e0cc490f000004802808001010776f4800208101110004d880280800aab0c67c880a40984700058080cb9f006fc08026080008b080020b01c78d000a08004ff00546080120818ebd0000fc8060bc39ac009e08078950004c0811a0800fb32d8a7480ae080006b080021d072131053408006534981a8801c08011050014d0800e2ba314000c07dccc001c0d51bc0048080068312189c80240ae3e4003046e1bc001e0802fc300111080844e7fc800180800e1d079578809c08002934c5cc0800c08082930002288060080217d01b9a8801e0803167064f44801a3201e8002e0c9a2c01940802e7f00529c805e02362800b408002d74e3f3080860800dff00aa448042037040007008005171f1ee0800e0ce1c4002e08000c108001c9092ec9001408004090105408040080016708001af00abc10014039c68008812e9b8071408011a10049e080200956e000123fc8740012,
  0xa9aca8004c135c90004e42b3c40018080033d080035b004555000c080ddc50021cc800e0251b000520800f4f61de7480125410f800420aaa24003008012b900618c801e146f8800200869a130000b880e40356e001c0080005304416081800809739003ae0800ebe9d3c00167644180072082af910001d4844608112cf00041881360813d810017c4807a09963800fc13f31000160804c79000534800e1d0c7800420827f3b00020c804ed940f800463c9a14004809a3a4001e08008bd00cdb0801408018c1009f68802e1ce594003e080051b02a410800c08018df0910588060081574900165880820807a59010f2c80a440f28c00580800ce50f1bfc8110082beeb0003bc823e818160000208008690027ec806c080fbc5000e8480186e818c002a10001b700a9008040080098f00dc8082f05d9b2001ea080669700378c8054d8233400260260d8000c,
  0x8029830010a0847a38a0c40016080018d128b80801201c02c003e026a20001208119ad002294804208007cd037c88821c08021f5103400802408162ef001838802a080f281004f94801008059ed0004bc8006020298001208051cb01320c80600803fcd02f3048072023a300024bdcf78003c081f463000150803c0800bb7067de8802a080007f08000b50a20e500ccaa354400360805d5b016c2080060805f7b022fd4804206a1d0008401e768002601d7f40028080040f007a94801e0800281034e90800208003f51826ec801c07515c00b4086a24002008b428700007c800c5aaaa402e2c3dd50037208007b5472ae480ba080152b0030e880520ae4bc003ed39858008a080836f0079ac8006080052f03e278808228dba40060093636f000024804e0803ec9009c48800c0800cb31d18a0801808000b508002e701e6f1007e0803631000594802605055800760800c830015cc802a08381830005888020,
  0x4801c003a32db40000e080735b01aefc804279fc600010080d711000180808c5e106801dac6abd401da080191b240a008034080d65d0058088006087e27700003c803208000df0544e8800410000110800047b1efa1005008011c5003c8080100f5fa0003cc6a638009e08009431f7e348036080403f0004c0802a1ee37400460832dd100012080a4115168000469c330006211cbb400de08006530b3530802e0866b3f0000e48024d2024c001a030ef802ee0810ec02506386c4024e2fafe0001c080008b01c90880541a19c0003028ba2000380801e25004fd0800a080804700303c80140801a03002494819629ed8800142ae5a000129cb2fc000c080040f030cd4800a1cd7f0005008000e9028c90801c876858005a080068500e6c480660808da7000648806c08002bd1162e080140d8ea800ee081314d003bc4802c08001bb0084ec81f2,
  0x3b954c000c0cab277000004804e0815265001be080300838305000280801208165890005cc8072b0a398001c080020b013740840808000b5ad96108008021f20002a08004e14e233c8028cdfa4c001426575400060e7f28000c08027c50515908022080064702fa9c80ae08402e300057080020802573035c3c803017fbcc0450444734006c9996ac00181f2e5c003a71d51000060813b290001bc80a408a991f00001c8042170038005a3a97d40018087eee300004c804803101c001c08222a7000c24801272b898003008bee5f000048802a080585d00ddf4803c133b8400800ea89c00b8b0f8bc01200295a4058e080006d21e910803c059e68024006fa9800020410b40048d90844002a85609000540802501028328802808016eb001458801a080132d0101fc802e0802bcd00aed88002080187f001bf480427845800066,
  0x6d13800067240ac004e0804faf00af60800608006f7dd4e848004081678900273c80c20a57f11000008801c080006b1d9250802c27b3d800ba01a7340046080016f11d34880480449b8023c04b0d00154737a18002c08001614eb030801e2a7c0c0024080017f00f52c80100817b4f000b7c8030055cd40066080079d0032a080500800463085e808076054e4c001aaebb60004cd42038001e16e57c003e022570006412bce80134080130700faa083108ebe40002c080010122c7c8803408000a7361500802008000a367fb408058080da770002d0802630653c00ac08016190f1cd48002080031d01a0388042080427301e32c801808004ff0aaf2c8016c63fd80024080010700ec408522180054002408161fb00021c80120c86d0000e0800ad94ba69c801e085dd8000c111d60003ac19e6c005a0800ffb001b7880268ad07c000c,
  0x1c7dc001207dac000020800eb700134c802a452bb800be284d9c003c04203c005002449c00be0800773014f888014080115900c5908064080819d000c48801e213c9c002a02a1f8005408008c301611080c2080013773ad4c800c1a03440112ab7d7000a20800761038784803001cf2c0674dae06c00482879bc002e06cca8001408065fb0003b0800a08778c0006c09210000627be74000e0808ba900afe8800408000c1016500803601e96c003208010b125b670801caa368800260800359080058100477500d6080493d01ec00802008055f3000bc0806406ab7800568ef6840028080042500cc9c817c080050300a1548018080baf100a634807203afd00144125fc801d20804963002c1c832a0816bd300039081921e35ac003c0892ec001e025e18000c080003b347e80800808001a518ad30803a0800b150029dc801a,
  0x7fff800440549a000480808023000370803c020008004e2ea1f4008408b66d7000064807c928374004e080028306b2e08006189e6400020868ce3000050801602c514004208001df007aa0803808007092c59f086b40803b1106a1f88028081c835000d9880180812eef000558801a324614000a080c3bf000b4080140802fab0005c8801c067ce0007208620dd0000fc803008013d500b874800c080064d00e46c805608c4b80022080164f1199c4806e08003a90070888078080069d002a28800c080a0390017f0808208000893675848078080085101173c804408016092d3f148010081c14b0006e48002080823f000410801c080040900e5f88024081d64d0005708006080009770aae4806c0995e7d00002480e602ffe0000a02ebcc08480801b6b02ef1c802e092ee000120a79c40006081ce97000090800e0801cb5002a2c800c39469c000a08000b302da688014264ec00024080060d002cd8800a,
  0x24d6a4021212a7a8007e0801ca501d59480363528d0000a08736c0018080016f0800335015e4d005c0308d4006411ebcc00540801f490008f4803824f29c01120804f6700ad10825e0f474c02542a4d74005408040b700088c80220800581016ec0802c05bbe8000603c04400185f4f440046080a5cb0017a08056081449500299c8004228ce40060080338307386c805602b580007608c288100008480b608002f901404880940800025557700803020d5a000202264e0013c0800c6d0047288020080079f018f388048b076580024186b50008e08000ad150fcc805c08a8d2100002c80b205845802dc080096b0509a0836c0bae88003e8125040018080259d00818c80dc69ebbc004402da94004c08007376094d4801a08001cd2c11d0803008153b90000b0809428b1f8000e08024a105ac6480420801583023de88048085bf910000688058,
  0x8005c91e2d2c80240802ba9003544803608b466b000040802808020e3077df08032025b74005a080490d001678800619183c000a897bb8003033721800c02418a8010e08090fd0112d480e008009496cec84819c080125305562c82000817383002d7c80160649f800721d6394003c0803199016cd48092080011b08002a1039cb900186306f8002a05206c005e080134500c708801e08002f9019be4800603ac50004a12556402fe1707000002130d8400127fcda800b8272f880054082414b00024080140800a8b0092a880ae0be29a5000004812403576c000e025b88002e080bb9d004f8c806c08012bf421914803c09d286b00000c81280c6246f00000483ae08009ad05398080220950ac0012080041b00cb28801408001cf023b708030080047f069050801e08005cb0b8b14802808001c1058d04805a0c8eb0004e02825400de080017f0800463026fe9008a08148ff000a2c81a4,
  0x120974000a08000c50120f0801a01fbd4003608071e10009d0805801a5e001920800fb520fa9c830e480ca0012c080da15001d08803a08016331d223c80c0080166900174c80e026a5bc005e08218570000d880120815e21002274801e080065300ab1880986bcb18000601d2fc005e0800649410f408008080bf39000b90800408012971e0558800e080a39f000754802a0803229015ab880dc107e800014bd43b8000c080005908004a905764100d20800a99004b5c805a080904f000598806c08002817c28b080408971b000bc25446803642cce5001c209b33400020a45b800300800a392336d880b4c92200003c0807c8b0021e8807608004a917393480c202b2e80060080036d062e288042080051151a94c804e098798006a080011501284c801e0807be9015f788024080959f0052e0801409ed08001e08026050795948076055890007e01a60400140806d39000574803c,
  0x2a34800260cdfdc0070423e94003e3ac310002408001b7016b988004080044f11b800801a026444003610b6e0002e080103f003ffc80540805a77000984803846094c003c08000c508001a5088145000c023114013c0800511002f34804a0801b2f0d4450801c02a738009e96f39405a401eaec01b6341958000e2c587c0024055ec4000a0da9d000e40801273001278806e1c576c00360800511003560801c08000132091a8806c08001eb08003a100aef100020817add0000dc802a080220f0007b8808208001858611d480b402f99400066990c000982b25f000ee08587bf00008480140800b57006994801802205400ba080083f35123880060800a3114a50c8018084704000c0ed8b4002a2bdec000c60802ff5034ef4803a0811b15000540802a08030ef000b7c802c083fab700007c80a60d4aa8011c0801d950a95d0803679dd740090,
  0x800f4f062fb880180e8578004e082014003208004c10121d880121143ac0010087980d00009c80263313a800281c5c18000204c204001e2b61380036080adf50005d4802eb291d0001451e28800060801459000ba480c6080552b003d1080be50d48c049e0803f7d0007f8804a0800151080095900bdad001c5b2d4400800e70a400820412f801d61178bc021c16669c001c0ace0c000c06237c0012080034703531080200f91f000221bed6c001205d078002ab78fac002623645800343075600008080253d059530800615c61c005a0800fe900c2508024027ce801540847e000c80801e070d6f70824a025ddc005c2f8a7401f034f734024008000e51fdd3c824c081034f000324802017e2ac0040080001d17c3dc80a46e1034001008006cd00411c800c08154430032dc802a,
  0x87fa77000044802a080011508002090389f1003c08169f1001d3882260800af1168c6c80e0315c64003a0800151080016f13d839003e16c9b40076b5af700030082a5750000f0805407ae98004a080728f000224807c02483400420f4fc8006e88d134008e081330100276083c20814d41000e2c8016080bac100027080e008025730028d0807c0bb5d800ec0cdca00006080035580a1b4804608000b304f9f880120749040002d9f460005475dcb8000623402c00dc181284006e081964300164880220802c810006fc804808088610002948036080101f0601388054024150009c080022d080095f00766900c2080f3c1000f1c80365bd798001cd29c90024602a5dc018e0801ecb002eb881e090ab28014e0b81ac00ea08000a3136728800c08000950800409049b610008080120d42d5d080a2080011bca7614806c2c4e2c003414445c002005d2d40006080a2f700020082bc,
  0x801d41012a7c822813449404ce086facd00005080160800ae500825c800208004810ad860801c271db8003e08005931f1384803c05742400460800d8705afd8800602583c001e0801d87024ae0801826433000ae0801d99198e3480600805f570009e480d80804d9503125480a80806a3700fabc80cebe9af8005402fa5000060800b93034de4801215e020005204e51c00183a48ec000ebbc27000644e00a800200288c800100c18180108079f98018237498400a81655b40172081152d000c00801e50def40038180000b1b517480c604c768020408079a30034c08118290190000c081342900205880782d61f80068080124101427880405618b800424fbdbc00420800cb34b2a3080080808ebd00a7e08010080002b05d000805a390b04009c0830f4004e52d808000c08017f5005820800c08292030000d88092,
  0x40c3c0034021ec4005a080201b000be88024080061f028d70803c0801e3d0214f8800208083d5002f548010053db4003e080d8110002088040208db8002609089c011809bd4db00000c80420801115002e08804234f8e4001816f67400020800013080003b7fd501001c080cd9f0001f880500816f1300044881123ee3a4013e0ca00800fc0800ddb02b3b08060152eb000903c7fb0005001a3f004600387900060080163d000c908014acf358002a0800493020c9c803c080b58700260c80340802fd100249c8002082fd3500097080184fae0000460801a21001404811c0827b03000d7c801e0f4f00008a163e7400f408001cf00b91c802c05768c00fc08108b30005148030081d14300011c800619fe58001c080b31d000450805a28263c001208006471787e88026173a8c004008036bb0020c48084080030501305c808ad864b000fc3f93a8000e,
  0x76b89401089b0ae403c6282dc800360408b400560805fcf000dc080280dc5f0001408001bb032e888034080017b6890a0806e08030a30031cc806608005ad0b8b8880065f2f9400b2138c78003204bc8c00107edaf4007261a0a0007e0801d9f002eec805608007c30fa5c880400b71f800080800d2122f73880060801ce104118c801e0801da5000fe080160801b910013ec80ae08003a1008748801a08084e3000514854607ee7802e20318ec002808018ad0f366c800602f718009c06edc0001808008ef795ed080260813ae30018f4803026b04c00404ceccc007e0800b9b007f08805a08f90ad00003c806c03c9b4002c11e4bc001c0800025126984801402fef4001c0806e950031a48014080181d0031ac8070d43064001e0800dab1d431880140800313c12c808018402f1000040f96d80006c1efcc00304b74940014,
  0x7cbad4009608005c91e9c7880ae081d81300042c815e036bc00132091883500001c82ca01c5080010814518004e6601ec0024084566d0004148042080012508002f5017f41006c08000c1023838800802a5a8003408445c90003f0801a0e627c0010080035f08003fb01a10d000e08003b900cb008010080006d055da08080081d8a50002208352080048100efdc803e08f140006a01bc9c00ae1bfb100030080285100c330800608018f500bde4805608082150118b88054027e3000dc0f6c78002a088a7c000e08107f90032388004080daf50004e0800612741c00780599c4006e59da880024080033d1ea78083f6080028102855c801808cabcd00001c805446d024000a970668004e080518900030c807802996400a25c9e680104049db0004c08005d50f355880063fe1cc00080802d070284b4802467b9f4001e0a91a80016080296500b70c803c,
  0x1d5a9400500802fab0035ec803c89d0d40024091d649000034802e08007c9002e80806c09829801340801e7100334080fa0801d530eb014804ec28f50007203846c0042051f48005608f5f4012c08023950019e480a00801d390d026c80c80800f47026404804008003b30805bc814608000536222e880d0080e177001c088272082babd00031480100800fef11760c80c61838b80008088b427000028801e27d33c018602b8e0001608031ff02352c801e0314b8002a0970add0000248024080026b72117c80b6386b30010608155930005ac807408266d100008c802a8a3008005a55f82c00fa080350900138080080800b1b00f41080cc0451e800d008106010031988026368d8c005e08007f700ea90802601adac019208002e3c4a0c08136080c8270020ac80180c0c0c001a080254b010cf0807208065a100047c802ed906500044062a38002808006fd005358802a,
  0x419600012080049d0030ec802a9c4708001c225cf000a408036070521c8801c0805fe30042908020091ad0700001083d042d3b0016403a19800fa08204fb000ef4800e0800b479ce318804801f1f8001c0801609000ed080ba08029a700057c807208eba8002a0800b7b090eac800801e1ac002408f2ecf0000448036080098512af4080c002b34001ea6339cc006608025130395a0808a0bd3e4004a06b2a8008a0bfc6c004667d2f8009626dc6c000c08450cb00006c802c15f4ac00960801feb0ca6308006333bfc00ee0ada1800480cc708004e0803637006594818808104bd0005e480361e7b80002a0a558c0022118158001a08004bd08006f70031c500eec06eb801e209ff63700001481ce274a0800520815113001c7481a04c0b1c000a08007cd01248080180800119059c708032080189b05a7cc803c3ed82c001c,
  0x80eb3900021480420800a6708feb880700bf47802a80800119018c68800c057a90000a93c30c00060800959020f10805a0800a390018e4803e02788000400800c4101560081d00ee4e0008416d8e8003a457a4c00240805b6700414c802c080fe7b00467c8004099b1c000608001fd080025f05643100200800e7102459081ae08027c500ecf480140800737047af480280818c7100012c80a4080f47500043c803636ba08000a0285e400c22b41d0004c0802d07000e5880964465d4000c6f3a7400360d25b8001a08000ef04c414835a3e57e002140e896800446f17f0007c0800bc3028278808005b108010c04d160002406af9800080c86d80084080136d009f808040080079d008d00809008008cb0cac20808408fb899000048806c080747b00ea0080140800b0302b9e8801e0853e9d0000ac8066080a3db002810810c080248504c99881a61dcad40006,
  0x8005b300cc6c800e080041900c9e8800608079c90008b4808408013c3001d2480040800071080079d02b0ed0024080188f0026ac800e0ac616700000880100816af900061880780805e2d000bb880f8349f2800880800fad0883988102080524b01875c848608000a30a723881ca0890b401442f71040084080064d01022c800a08002e7034fe08042081202b00317480200a1ec4000c0cd034700000480100801a0500bcac806c080013702a21c802008091330048bc80367952e0005a07ebfc0036080024b02ba00800a0752f4003c0451a4002c0802753010d14800a0800125080031303a1e900263d866402b20800823020e1883240844d0008808001cd080042500b401002a7e0d2c0024080005315528c80420801b4705d4e08018024c900036080067f604e54808c080013303680c804c0800593004d6480240803ab7004f14803008387950005c4804265a7080038993d7800120803d9d0092bc80604a5d5c00163a09f801a6,
  0x1f5ec002e08022730b35b0800221b6bc006a4db398003e0969067000014802a08d291d000058803408000b508001b725368100181d7ff0003608429df0004bc80f608009a90245e881d00800ffd0019a8840c0805a1f001140815801e0d00070080036d0f4890805a08037f10046d480ae08000ef36cd2080240828ca5000a38802611291c0058404214004a01e9e8001e18000130f938c801e1859f00046407c4c001e3111a8003cab0390000e08084af00729480220800dab001e908032c50bcc0042080cc9b007718812408008ad0bb0808026025d5400223a68f0003808001bb018f808018b619b0062408005ab028bf881bc030f10006a0800425040fbc808a08a2a3700004880380ae50800280801b5502b8788024432ea0002408025d901e348801e0800e95064dac803004bfe4002c3cdd7400dc0804801011514802a97a2c800b00802b6f000de880b2,
  0x8018a7027510808a080beb7000e1c80184bc1a4000808258f10001cc80b208665e10001f8801a08005291bdcfc803c32c704004201f2e80004080017f080029503a50100126ab894001a256c880088080045d007ea8828408cff5500007081d808004270085208014071368000a08001250800469019e9d00b60834e9b00045883b83bf8680032083553700023c8004322e240018080085f684a44803016f4f4006e08039250014f0803a0e06f4002a025b4800a81e27a8002c08000a7136d8080100807f430008a08002080c5a10044d480220800c73006e58802613225400340802303023e14800803d6cc0088080c1190002c48032080094d001b2080605172e005a60334b4014a080f5b7000dc08120083d7d50004008022084055f0005f48006067cb000201342f0000a06ef6400ea144ca8006008000df106698805a080244d02d3fc80320800a130021708136b90d84002c,
  0x9233500016080413b050c94809e080b18001008002cf02fef8800e0801f4b001afc8024080038f01cfb4801008016d3000a14804a0800cf102237083fa08000490800151487cd500e60224f0000608010390013e4c04208006bb016a608352080652f00023480420263b800322530b4003063404c010008005c900399c80429132f0009e26f294000a0821965000de0802403e92800246d7c70001406a388007008053870008b8800815f0680004080040904b0908008bf25e0002a08730d500007c80300802da100a184804c08000950dbb1c801e080580d0003a880480800869001d888054080001f08000895f0b2140920b71c4008436bfbc02284318ac030c0d23640310080ce5100024c808c2609540010080748d0027fc80421c935000840807a0f0034c880920801537000b8c8004080033597704c803c02cfdc000c09326e300000c801808008590161f4804a08001fd597178801c,
  0x723438001811d0d8000808182510003e8807c0800923260370801803d080001a093131500002c8010080114706ea3c801e08000fb20ed10803c02b9f801080800e59017928805a081f5d9000264857208006b9014630805a0aefbc0018d3c6fc000a2f68980008085e2eb00002880e823470800a808016eb0b3e98805008017cb00129880ee0800823129624811a722b08000c08157b70007e0802603253c002a080020b007b4080940800301032d488044023510004208000610d664c809402a0cc001208009fd78ec40800808f3721000010800c080010d1a2a48801208024b5001ec48046089bb03000018800e0807f8700641c802a08393d9000088800456c190002c06e69801ba080035f6a21d480447552e401200824a87000424816001ef2403aa3e0eb8009608011d100413c815408008211effb480c008c534d000024801e0802b3d003c1880060882277000024806808013eb21d97c8006,
  0x82c96f0000b4804ad4e7f800580833427000318809608005ab0875f480bc0805f2700049c82ac0819b670005fc802808d88bd000024800e7327f00016082fecf00021c80020801efd02ec0080161de25400ae14a6a8001408001fd14255080400800d2110b9f0801e090550300005480f008016f702ddbc803c080107300234c802408003df086ebc807e08000470800161129a690006080e5210007448062080052f06f358803408004550c8dc08012080916100372c804a258e08001e08009c71fbfd48048180000b304afc805e08017b305088080907550a0002a08011ab003e0482240475b401e026d88c038a0392300192056c0c0072080187d009aa8801e0800c610013ac8046080d3150049e0804a01a59c0006845c800010080004f08000d32387a1002a08013d5000f6c803e057c5000420806fb5010e14801608006f700b46080480ebc500054081928300172880546123000012081bb830015cc813849a8bc0042,
  0x11c188003a0800101058e6c8152202940010608036e30010a480720daf1001320dce24009808020c303472c806a0800209060df880320803091076cfc8060053e0c023e080a87d001fc8818c1080f001d40811381000318800804ab78003686dc14000608b100002804cd1000aa8c22ec001c05322c00020802c230006e0802807a0d0001408000bf02bfe8802208021b300171c8008735314003a08012310ed4e0808c0739d80066883ea403a80d89c4000a08006ad008e988020028898003408021c1003a50802a5cce74002424ca5c004408071050008cc8018087282d000074805a086fa5b000088801e0808ddf0049cc835a08196610009888046080015b08001f703762d001e7a7c9001e80802683020660800a08011a700375c802a08000673233b88044765df0001e058054002807695c000cc8f0dc00360678600042,
  0xe1d3800b6080098f009b14856e0811eff0000f08348080002b080015b1ea141005c082072f0001e8800a080032b184d34803c01f7940002af37480030412f48006c080017b1ce1c0800a080ca930083f4800201d008002e080032900b30480240804b43008184801208049030007e0803c0804e9500490880260800cf71bb8cc801208018490019d880060820b4f00162480120805ae50036e8801e21cbbc00340800e2f02e5fc809c5b4424004a080091d00668880247ebd5000163deaec003208004c10e0e0080c09e6c80001c0802e6f004fc8802a9a371c00e4020f4c01160806d2700280086c6037cb4004608002e71b0b88806c0800d1326235080260344cc002a0804cfd003190806425a088004404d260005208cd9390000548012bf72280096080f0a9002904800e2bbb3000307e43f000420800fd1021bb4801eacac30004667ccd4002408007c305007c8062,
  0x37755c0008080037108005e7009aad002a08006110037a8804c08018b90121b0805008003a929d0b08004896928004e08031c70555e480c80b0e4c002e0802309019b60800245066400b40802d43039db480fa0803d1b014dc080660810f1b0002dc800802c2040028080010f080024b05d1ed0044068be400463dc800009008168d90002a080d808002e30800745007a710066084503700003c84e0084939d00011481ce080034725096880020800db716a80c800c03f5bc006008092cb002d14804e0800fa70f2e1080162c3ea4000e08008a500422880041875c0002008064270005008036192ba400400ab714006e08028f700a2b8804608198af00183c803216c4c800240800185080063d012e01002292ed1c00d410994c004e3284480060102f38002408003b307ee50802808059b101e1e080260a2e140022080024b39513080c85fd400001608013810229ec80a4533b04009c1275ac005e,
  0xa6e6b5000008804c7b25b000a40800115080015d0dee490004080022300eac0800c08000f103f198804208008e10026ac801e6972d8000e022d0c001e0806a070027708036c500ec00641e860401280806bff00089c80d86c53cc01620228c801680802a2501166880103c0528004e0803a4b015aec800c08021c704f8e4800c02478c0042080038b0a4b0880320f102400de0804561015c98806c080247f008ea083480800841054cb0812608072cd00119c813608000e307ebe880025929e4001e04b448000a025be400266e4f680052024ce4001e080f5d10012d8803c0807a59000ae08024080061f0035e8806c464a000068080033500bb10806435737800424e11ac003e1f727800583aea38007806bfe8006e2b34e406780802e9705890c802408000f1080015d08139500661155c8003a01eec4001e0936480032080050308a5848004,
  0x800e2f007f68801814aeb8001a07b6ac002803b6c4002c0807087009af480781dce040010949734004ac2c7b8000c08001f7133e508040c123f0000e5b348c00be080cc610002b8810a087a65f000124806408009770022bc80b608000c108002ab0244f10120080017508001cd0265d102d6080b3870002a480b4626a7c01000837b230001a480724f58b80026421c840070080009d08000c70a230d00360837c390004e0802408003fb0d1478805a080031d0b55b4805608000a3023fc880480709d8000c08002e3005b108046080222b0e77bc80360800167017cb880b00807e41009fb8801c08005276c510080320870c6100002c80060a7a700010124bf0006008012790a1a90802a0801ee3045e7c810a429b9801ea04c88400c208352850001f080c46703380192089364000c083537d00042c80c80800aed00297481f002edf4014ca0b7ac0012085478d00010080b423fd680078,
  0x37b4800182103a8005c081ebf5000260802e02c57401c205e380000c06c97800245c32e0000cd3f518002a082b17700017480563eb078002422abc0001c0800683086aa8801a080603700d844812c080058f02cbac80360800b8d80e9f082680800e590804c081400800ffb2e4fc08190080a40f00c3608212023434002a515ba80096080365901965480541a0abc0004264a5c008c080031d03554c80100803aa50004a48012083b477000090803e08003a9008ce4801c08000f104350c803213fb38004655b5c400064dcac000e034910000160809fdf009954801e3fa96800fe080058100b3b4804208005cb00b85883760fb874037208001eb08ac1880e40800b030016808008065b9000280800af1056520807851d050000e0802f6f0012c4800a04d70000420a5e0f500000c803808006fb61f73c802420860400280800071039fe4804e,
  0x146ae4051c084005d00051c80082a7a2400221a80e000245fa708000e969724007c04145400de08001cd08a6d880141ccd20003c0806809006568801803f788004e080024b08002d701d89d00060a25f0000c08892800640800067063e708050088deb7000050804e0e7f5c00ca0c79200002082fbc70004f4803a01b558004e9c8d84001a0868cab000088801e0803d2100827c803a0800d8100277880f808030850043a8801e080010101becc802a080173306fcb880060c176ef000004802808a70ff000024805002ef840022080b8750004f881b8258db802760802bf300601c8246080020b4bff80800601d45c003608309890000688040081d107000c1880060cdaf4003893803c014202b7b8001208001fd010824801208001bbc4794080780802033000cf0803801e2e0019808001df06e630815008100ab0049f0802208066010003548038532e5c000a,
  0x8f0c91000018831e06e27400080f314c0094478e9c024e080035500ac2880060810e8f00061c804208000c7080015d02762900280800a1f4b74b88020039748005a0817ec3000994803a080048b06e4608086d337fc005808013370063fc8020daf65c001c02c07c00840821d5b00009c80440801bd1008a04801e08206030006a08016080061f0054548012057630007a080095906121c80180c8a8ad00000480cc0a8ea4012006a84c012c0827fbb000064851408021b5006f5480360800061080418802c080078b1f5f5080902e5710003408855650000d8802c1284d00034081e8dd000348800c08006fd03e8b0804e080015d05a30c80620800fb31f573080ae0811953000634803008017b900c094803008b4323000034801e080321d0030f8802809d829b00001880720808fad0004148002080010f01e680800474bc6800ce17b9b400ee080001327de00800c08048310103688006080046902f3dc807a066ef8017e,
  0x8040250015a8818008087710002288122080026921bbac801608003f557a5a8803e085bda700004c8016064fe000320801f0d001c7c809a0ea3480036025ca4008008002f97fc81c801c080226305ff9480140f228400460806193000570809c08113e3002298804a083be330001fc800c08000e508000ef0ac815051c081ec070000a480ea0803f3d008a80821c0800b2d006f0880160805d19002de4800e46c600000a062604001e080622100039080f20800923020e7c80540800d13003b5c80360800071022fe880342000005c840f0802a080006b08007cd02d57d002a0802da900088880060dad5400fc08015b5007d1c801a08078070002f080461656cc000608000c5161b68801e02b13400061176f000300800641006150801e08005292226fc801a16a840001808006a3241e7080820802a13000cb4801808010854e3a8c80664bf8d00038080011b05afa080b80fc2d00014080011902f0c88094080088300f2a0812008004eb08c8208234,
  0xea67c002e08016f90167288030032448001208069a300288c81e80800757736f0c83ee0820a2500010881ee05404400fa0806c59014cb8801a0819e8b0018948046059b68007202d8c4009008002ab01b1bc8008080122300e4ac80e88843dc00300800779003b4c80024fdfe000580801a2d000ff0802a067bcc0032080f3410001d88084080108500115080365447cc0004080035f156204803e080e1970009808006080697100f33480a20802011014a1081a208207530008ac803c0806f9b001f2c807a0802f4d000f808064086621100004880320800ed500377c800a220d40007e08106390007a4800c080431f013614804459102c04b6031dc801b4082274b000e10804e08094c300485480660806db1001d88801808017b9000fd8801808001a30133388018035fb8008c17a640001cab62880026080b32700073c800c022ed4000a08042dd01a4f080369c8ea4001a080e9330032f0807c,
  0x80011508001c908a09501da25f630002e0a296c006014cd6c00b012f5fc0058080088316b0cc800201ce8000040801e8900712880c80801afb029ea8801008018b30294788030080011b0bc1a88006097116f00000c800e0800c7300e6c0803481c1080066069f24004208027b3001578802408000d302124080360920dc00060807bc7017e688014080061f002f60801c08002a502cdd880660800259604fa4801e0cbe20000e,
]

theorem S0 : RSFrame.seg 52999742000000 52999742997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510514400014555144514015554411414511451554545555551455414511510400155545415545510410554500515514555504555555451415555415555115555554455551545555554515555555455555555555555555555555555454555555555555555555555555555555455555555555555555515515555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555551555555555551555555551555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999741991808 0x0 D0 7668 = true := by decide +kernel

theorem F : RSFrame.finOK 52999742000000 52999743000000 52999742997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510514400014555144514015554411414511451554545555551455414511510400155545415545510410554500515514555504555555451415555415555115555554455551545555554515555555455555555555555555555555555454555555555555555555555555555555455555555555555555515515555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555551555555555551555555551555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999742 * 1000000 ≤ n → n < 52999743 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999742000000 52999741991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999742 <= b) (hhi : b < 52999743) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999742 52999743 RSData.cov b hb hlo hhi
