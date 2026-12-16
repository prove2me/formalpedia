-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065097
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:21.797959+00:00
-- url     : https://prove2.me/submissions/8f690e47-2698-4a58-81b2-d928afb5a6c7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065097. Every even n in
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
  0x800409014e6080340807721000738801408000c730b0f0800c0802c93003dd8801c02bb00003802597000240801e4f000bd8806009b9d8000408000533e388080300568e0001208009eb6328ec80542cf8140018080d8ad0001d48036080042d005928801426675000060800bdd00325c80420802a9d0079008006082ad5d0001cc803408072b3008e1487a6080801500f64080640d29d800a4080160f0048b0801021381000862e0d54002408325ab00008c809a4de6c8000e74b1ec001808010af028c0c803a0800067c5b188800e9bd4840012080032b068758801e08025f902b664802827891c000c0823e5500024c801eb1c828001a44ac64005404433c00180676ac00246bf104001008c64e100003c800801b794000408009c78e6d64807e0800c0700c2a08036082c23f00041480021517f00010080004308000890532510014040cb800049d4be01574,
  0x1bf50003c0805c6f0075b880224f1f0400c850c44400a22c0da007f20fb8ac002e309ba0002c483878002e080095900de9c805a080d259001cf8800808024bb0013b8805a7ccffc000a1589a0002408004190b75b8800c12c780006c156d98002a08002cf3a500c801201ac100014080074f00404880460800511017ea480185c6ab4001274dfd80014080008b022600801c0a9818004a4b694c00062616f800160d2d5c002a08036b9016b1880441fc160005a0802e7900a94c809a080032b009bb880320805db9001664803a0831a1d000060801a080ae1300089c830413374c004e080016108001fd0bae8905780403e800dc0800e6b1072e080380806d7300049080040859ccf0000a8800e0802d4907c6f4800a080312100e6b88042080470501104c805a080013958a400804a08000610c2c2480120291f80012049874006a0800c7705dbd08038,
  0x801319007c84807007b594000e0803929053b70802a069f8c001e0804d33000e60803607e4cc001e080263b002048802215b06400186f5c7c01381800013369f3c8062080b65f002c9080a8080091d153ec0834005034000426037740006154890003008879c50000908050080011b032d508006ae442c004608021590007c8808c11fc0000ae4f8974004607aa48004408039a7001130832e25a69400720802a550921908048024540000808002b303b4b0806640586c003608001f308003d700a6490054080095900991080360e56c400884c85dc00849d308c012e0304f0028c081907b002178800608005090679bc80780735b4001e0800bcb0bd060800c14608800840800061080017b22f08100085abc30000a4ea9740026044e3000a29f00ac007e08006d97b4d30804808001070b91408034080396b002ce8803008060f501e6188044,
  0x8007bb004e3c80800804aed00b594801c08006df04c89c801e0800bb7002760805a32d4bc004e08004432b5e70806060459000620854bab000094801208e328000a2de844000c186c3c00f6081c4b3001170800208059170044d48166080007f340c80807407a318022c080041b76d7c081f416f5f8002a0800751002df4806a0806f85000570802a08010c900c60c80bc23c90c01e408101f9000f0c800608002d705463080542b37880008080055d3a1308800c01a14000883ed63000900853c29000030803808006df002f208034048be8006608079ab00093c804208007790515e880140801619210a408006081067500359c80ea2732e000246fe2e801a2029f940102080045d0ba2708224080063d0198b88016050154002008004c700b70480be0800da30bd5a08080080016f00e7e0800c4fd098004c083be15000090814c01a518000a0800a63bcae94806c718fd402c0,
  0x38c94001e5b42b0003808cf6000640804c67001f988002080045d01a41480180800fd1012544803c084acc003c1397cc000a083c84100036080060801f85091884804ad7434000b8080010d0127b083f66618fc011408a9b40060080029305f07c805a08004270a1148809207565c0070044e5c002003fddc0030146f4400d215ce00001208005e7016184800c0808ca700533c8048ce79ec0012052c30006c66807800b804d778018603bae401580e00840034089cc4006208008ef18c320801802dcb0005808000ef080092500ff01000e080552b0180d4801c0841f330001bc803e08088d3003fb0814a475fb4000402820c002a08071ef0102c080200806f9d005b0080c60800db7735ba4848a187320001a080059901222c8036080103d00a6c080109a3aa0012222fc3c0078080016100a4b48016080efdb0003c08036,
  0x71f8c400220803e1d0126908018080006d080010d055ec100320801c090dd5fc801c080263b01584c801406bfbc0070069c9c021c082c383000084820ab64c900060080f1b70002d0800e0806377007324804019ffbc00060801fb500aae8801a03a8a400040800c310250ec805608003c72e400080b40318f8003a080e101000ef481d0080665b005a2c811a0805387000a7080283fd800004e0817317002ab480bc1e6fa400180de3040076047d90005c0886b4900003880600800295080059900ea89012008057d10011d882f88d1cc8000e0846b0700005c805808093b3002274808a5db748006608038410119048048a6fbfc004208000e508002e30154990018d3ed38001208007790115448062080083f021010810e0837dbd00004c803487b0f4001817de9400240bc0ac001e08029e9001158800c795f0000601da3c00020080007f08000ad1aea010040080011b0c6d8081260365dc0054,
  0x81603d00054881c6080048b0c5bec80140e963c004e08020ef0006b880a00227b8002c100009704f94080049cd938002a080121f028014800e3b900800600800137080017b0d5c29005402b0a0001802137000720504a400161021e0009059ce80001802d21000300802b4f001ef08030064e30003602a84c003c080025702388c802008128050010e4806a08001a50bec0880aa19a794005813efb400e607d8b804602dba78016a080013908004b1034775002208396cb0005108032080122b002c84803008007e1024e74804c082957f0004bc80901c5a2c004408058ff0083cc8004061f5c0014085869f00004480cc03d13c00100896407000024803608314510000488018080557900049880060804c0d015654805a0806c97000468801a66baf4000a0800a1f05aae0801802aed000200840f1300005080a00a857000b4080a805006a68803c080026904d850800e,
  0x83f03d0000f080120800773012564800e082a88d000950818c6fce98004c01b420004e08025e100294c802408001cd0095f4800c62703c005a0803be30388b0800c6b8bd80096080004f10860c80a812f8f401b2ca5c08012c0814f57000520817a0804db300137c80420802c1700654880480803173017408803a084d64b0001ec800c0800dfd006cfc809808013af00672480a00801df9000f24810e08011d100e280805010aaa000160809311000ad4807e037fc800200818b990000b8802480c930005abcf3b40054080040700fa4c821c4f44ec003a025f080018080d199005fe881620800241073854803c73b09c006087a944007e080092f001e0080a404ddf8001e06df840018227c5400640cc24c00361409b8000808019cf000de8805e17412c001e0515d00050ae5f30001206f9bc0058597cfc013401e7640546,
  0x24a33c001c08005510ed80481a608043ed0035d8804208079b100db7480f4182b5c017a0265f801d40801d710d04d080f80367a000840800dbd01911880482f22080046082494f0006e48038080b91b004654800608038ff000440802208005650f39848054080103f0028ec812e6f8cd8013c080011908001251c8181016a0805e9f00110c80100803b5f0047348018af1b8c006c0808e0100279c80140e752c0012080033b08003b3007809001e02a8fc001055086c008608000a301d57080280805d4100048081462a7e640334590c1c003808065b90011e48016081d38900075080fc083057d0000d8802c50f660000a080a6bb002dfc8002080015b080026500c69900160338f4004e082494d0003c080360809ac3007d7c8030080009d03cad4806208bf4fd000050810216ae340108080049d004d548192499c58012c2abce0000a03b724000ea98b3000100807e6b009990803074a2d00030,
  0xe8f68004a080715f00982481f608002f5036af881c208010e700e16c802608009551c7f388016080155f006d2c800e01e1c000600ab28000040803ebf033498805a080398b014de4809c080062b0e1ef4801a08544150001b8805405e810001e080368f00112c80100800bc3a5e40c804408005110e92e480dc047d54005c2bcbf4000a0807591000348808011e2b8003c6a4d100046c388bc0074080121f03e26480100893d4500003c816a0800eb9001468802a0800d03003c4c80ea0932c000400c09c005b408066e30055d8802409524310000108118100001108000fb466e61000207efa4003c08024cd014bcc80a8048424004c17c8ec0042080b569000e888018080a5a700031880260806e33000f048030080946d0017fc801c081d7cb0000cc80025820a000160800b6f6a6b3c80122a34b0003208029d5041bf480160ab6000170081920001c080015b1301b8800e8f4ac40138,
  0x294130007808066b9001fc0805408c343f0000588004253bf0001207a9f400ae080156702e2908038338560007c060858009e08000e308000e54e934500c00800935002e9480d6080dea1000540801e41bcbc000e080eae50012688010929d78003208009ad0424e4806408001c1080041b00d1ad000c031e840044020ac4004c0810bbf0038dc80602fda8c005a080875b0002d0808a08018fd00566480a20994f8024e080354105440c815c082b8550000748190022d04008c08007b5001d3c8078081a70500223c80220801db7051df8804205fb8c009c08001cf13290c80b00a4c2c0016080009708001c10b37f10038093691b0000208016623004003e78a148005a081352f0003c4803a0919b0000e08000970d195480121aa290002a16c67c003a01c998001208028810d398c811a038d3000f60370a401da08004090089708228504a8000506641200004,
  0x8000e908002a5030d2d001814a27c0026a2cc70003404d178000608edbf500003c801e08000a7080045505550100360803a8700a9448152080188f13e790816e07d314004608010030742f88042080074f7ebb2c80aa25289000302139b000840a85a800284a08680018670fc8003c0800419008a30804a0802135113b34803406f2940006080006108000d33667090012025794000e101a68004c0810399003c90804a0271940082d779480096083a9b100008480240853a4f00035480380809bb700d57c800a08004fd0196208024080018d33907880360801543000c3c8024437f4c003608007510037f880141cb230003c080098509ee88807c05d7e001320823f7700008480d8080ff5b001914809e01e35001180b5ce000b003a300001c080006b07de0883dea3f04400568f9d200010080181d064bc0802c0802e0107dcd8801e93ed64005201e348002c,
  0x8029750380ac808ac6dfb0008408009f5270798802c08016f70012b0804c0802507011a4880060800b5d01e21c800e08013450f3cb08088080008308001a301e3c1004e4caeec000c0802ccf00918c800c14a114001a08018d1037ac08006cebff40022029010002a08001a500de6c80020b6ab8008a08049df00053c8064040e84048c080016f080025f0291850086051968003c07a1e0001008000b530ae00804e2ba34c000249ea60003a08006cd031674803e080f0a900545080187681c0000a082e1810002c4800208005cf3eae6880280803ed703838880aa08001670800175014add01d403615400600d658c00be080015108004c70137a10036320acc002a080003b50e560800202d76400a809b08c00d60838a1f00006080fe01f30402700800fbb0061cc8174080424300d154801208002f508005bf007b89008e080526d003dbc807e08002cf9d85a080120805cd10009b4802a080069d0026e880180231d80006,
  0x8a71e8002408041ef028aa0801408001eb01d12880185ae108003002bd38004203b65c000c08150c10016e480369150e0003c026218008207656c00fe0800b1b001eb883cc080166d00d1b080720807991003314812a0800773126b888048990a38001a07330c00641d18ac02c608001a505b1808016327f3c0014081f26700061c800a7729080012080013d1c2f3c802608014990896688052080645d0014dc80200821bc001e0d6d98001e05e37c004208174eb0003b8800a06ef34002410000b50273cc8036b8d4000078081e9ef0006f080ae08000e901a8d4818c0800cfb44a18c842e08002ef0100c0802e080081502a87c803c08265af000864808a08005d100e5c8800c0800119034140801881bdf00002080075700b0a48066080015b080038f04994100300801cc90aee2080e40802e79009aa880de080224b003214803c14b16c00360802f090a1ff8800a0253a400f0,
  0x5e13401a008163250012a4802e080052f002be0801a08039bb00175c802218e418003c08007ed009c30801eb2b35400080369440078089f5403de080e1b500050880a6083df5d0001748182080003508000a306d349000a3945e40024080bc83000564800e08e9ab3000010807609327c0008080064908b18c807608020110775f88024080047f654d80802c0801993004208800c5a1630009a1f18bc0018080b8f700138c806020ebfc003008000b30800133293f1d0008080072787259480f00800be1002cec80162f6370000c0800a99003dc8801408002e31373f08042153c7c00280808ad700a4c480120276180078080036d09e2388128054fb800ee089a73300006c802a0207a802340820221000ba080b0080134902ba00807e08130990000dc818a0c093000f60800a13001a04808a12b0d0010816842000127e1044002003a0dc000a08003373e332880307a38980090,
  0x1f18d8044a0800fa1002054801008001d300a314800608053ab0051a8809211f6d4004e0827f3500030881aa08022750882ec806004f394000a08019310dd9a0804e080019101bbf480060806bbd00f3a8805a09c70ad00000c80ae080263b0a270880fc1b63900036088de1100006c80426d5d80003e16d33c0016080f0e3000d6880122fc094001a02db8000660e89cc006408002590112ec81080800f9500255c802608123d90012d0801208076730003ac80400800eb707302c808078fc7c00480801ce106f95c80be0800bf50058e081b60804f2d005ae482d66ecbf8002c759710001e08000f11006f4808a039b2000f07f1fc00016080046900a77c800603db18003203da5c0024ad1bbc000613fab000960800e570011e4803404401c000c7c07ac002601eb08004808085db001448808208030e5012dbc802c0824eef000d6480185b713400a0,
  0x6881d0003e0804cf30005d48202139290003614e23c0050201d6400100475bc000e026618001c080025f015630803c0800c6113a1788054080022d4531508054080393d024438800c1dd5d0000c437b98001a170aec003608054c5006cc8800659890c000abb3a8800e018150800dc08088cf0064e080200800083080019107142102c20800eef0278948210698f1c007a061fa80004080ae9d002340801aa4acf40108080092b012ca4803008128e3000b84805a0807aed002458804e641284007c67ed2c017a303060001a08008690061ac80e203ca38001a080018d009ac4800408001e701f2e480180805d5b00b76c80204c273c001c08002e387516c80320f92600028206f1000200811395001c7080d20848df300008c8004424a1c000620fc880066028df40026080f9b9000dc08072d7e37c0040021f6c010a,
  0x4b6fec004c08000fb17d63c80026f81c800ea08658bb0000f4810001dd6c001408002b300678480d00812a5b000114800e0802a830278f080100800fad001f5080682c8000000c45cf880024080022300a0a08052081c42d000edc824618933000120800595008d6c810a31d078015a0269f40062082821900034082c20804d8d0011f4803208031d5071c08800a0805b1901637480ba08000c70aa67080bc085b05d0000b8806c0800115096500800c080955f000778807808004d5245eb880600800cb90076b8800c29ebe0001e4960c4002a08042b5001930800c61fee8008216682400060800d03214b48803208121f7001234809408005ab19cb9c801e03b3a0003e078c9400ac13127400240803a03000c0c8048a749b40036080038f004c08803208210350010e480cc02faa400a20ddf68000c0b94500076165684042217d200027c0803ffd0008a8801c,
  0x80d171000450804408123e90007d8800acad64c0062080321d003bb08156080067f46a734806a0800257080051500f39100e0080071f294e3081381c87600144bc3a28002e085debd00009c80cc60e1b40002637ea000040850fab00004880420800d3f003e1c80e0432244026a080092b185980802e080024103e4e48018080143300a11c802a0800035074fa0805008024cd025c0080222a1f44001a08095e3003ec8805e302bbc003862ce54001208025b1017798801c05be00008401e828000c17316000060800f7f00279c802089b5dc001e4d588802e01d92f8000208b84e9000014805893b9dc001a3852b0004c0224e8008c0800047066800801608000f1182b74805a02f82000784ca1f001920816cdf0000e483a2080143b0213a8804a0800469015e4480600f10fc0030027374003a024ae0003e08080ad00209c80d20800f59001580801e,
  0x8017230a0c2c8018080aceb0023ac80200800c830bf2ac808419a824004208038d7000a7081149ce97806c6080c7cf000994804283b86800224f398c00a2081c6450004b08098605ec0000c08027c1002ae88004080025908a1e0805c08011c314a1b880460800425080056500434500480a8cceb00000c8012080010f080015100e71900360debf4005a1311780006080013908001eb03da7d002a858af8002a0803afd0025ec802c13406c009a08012710109988026084f5e500008c80340800cb33101ac8024080512300d89c80021dc24800220802ba300108c80360281e8003808004450815c88286080040900657c80d20800a9300322880c6080112701023c800208004ff0377a8801e0800b0300472c805e0802159079fb0801a0806f2f0044848082080632f0106f8800e08005c91ebabc82040809ef5002d648148083a685000084802a0801bbf02eef0806e032bcc008a75dcc000048cbbd8003c08003fbb8fd4080060653640042,
  0x134c7c006e3133b8003001ffb8000404fda00008080bc8f005c50800c74049800cc08021e90868a080161124ac01c47ddb2c0034c57fcc011c0a7ac400960803b8100d8208004086ec8010208025130026ac819a0800515004a608108049af002c424593800348292600054d51a2800600801319001ae880120800eb11ca2d480380be984001e6e71d800400800f253bfa48808408016ed18d4a0806c4902d8007408006f70033208264580d68000403a0b00030078270001408006fb002a8880460804513000f2480241da414002a08030cb003de080363952a4004a0800647012c20800c02343800760804b1f0309b48006266c10009608005cb002ed48030080046324ebec800801e08c0022080c5a7003d5080d808000132b6b008030080059306ab60801808010730012908084080015b2f47c8800e03f6140010,
  0x80136903af7080220800e590ac7ac80125d8c58003c4e59100050080263f00bab0803a080745d0006cc800e08001e7010600805a344fbc007206dce800400801feb1718e8801408005fb00e6c0802e28fd04000c0800335005064803608003df1cc4a0803230d28c00360806d0d0003b0801606057c00aa08005f3020ad0807c0824ba7000318809204cc8400a20801e4d00b4d080be0811041000114811408002510598d4805c06449c001601e5e8026a080018d0800233014ab500ea08000470a3e0081c8080013d032190805a1461e4000215c1180046080127d00a41c80440801d7100ccc48018113bfc001e3d63a8004c0583e000840b7858005c0802b4f002a2080760a6fbc00bc56683c001808000bf3250fc800619ec400012069484007e878d20005a113c0c001ecbe5500054080043f0a2d5880b8081b6d3000198803809e1980022,
  0x9190000b801f350002a084364f00009c805a10f398007e08006110526d481b6b282a0011a3adacc002a0800971017538806008000ef026ad880ec0829baf0001008030094dcbf000020801e1577a400280804091000bac80020800a8b1250f0800608092a100283c801208fa4ad00002080540245d800646831900080bcabb002bc080152900304880bc0805029000580810803d250000a080e37d000234807a080059941e2c8818408842b3000060808c411f8800485c8c28002847bf3800088ee2680058100003d080009d0bac49000e34f9e4003c08031270004b4806408004ff08984480080642d40046065fd0003057b070004a080032902a8448082d655580038114428002a08000e3080010f1170a500640ff114007e08000c7014b50808c1d82c803f408002a508002ab02463102c098e6f0006a08022e10084e4808404a0040038169fdc002a,
  0x80bd170005b482ee1517d80034080017f149bb080060800a6300a164802a0800c0b001b30802c08011c50015f880060808ff900035c80120800ce53d7b488010080c6130019688072084b7130003b480320802513039ca0807c240fd8021e08046c701121c80300369dc00160e70600042091dac001e08000e5c1c3208008a8b8900010080071f178c50801e08964c005407e564001a0263d800105be168006c080038b00a6208150080652f0009c0837805c970006c0805e690223f880621996cc000408010a312e37c80140802795000ac4804c080092f0deffc80322a9d7800160805da902a06c80da30d19800ac23613002a2080013d25fd548042105bf80046080382102817c8036080014b0284d080b00800c3100a550801c080161500df688038080260503da488006100000b54e4bc8066c40490002e072da400e008068b10060dc80120800b2300497081ce0809299001cdc81aa,
  0x6f9fe40038082cecd0000ac80040268bc0030080009708003f102ae7d00440811bc9002bdc80100803a130357fc803c0800a7b0bdb948036bbfde80018080114700b5c880120800f07180f24801e09b6b8002a2a1284000c0849cf90001148044080e76b0036bc80f60801bc5000f6880660a346c0004178dac0120129ce401c8077ae40498093b16f00000c801808028f70022d4800c08077ad00468c80180801613023d6c802601bf1000163b36640036080078d00a1288066080646700be14805008002770d9814805a118258000a08000ef546f3c8080080031d7f3f9c80360805f630009688010082d4390003d8800c288de000aa08006d30086748028080076d00a26c80661a33100026d8bd640012080065b1073c080e803b010010e08002d700981c801205b890005c080001308002a548b45900660802e97003b3c80060802eb1038f60802a0800089080010101d3e5006658b400001e03d4440288,
  0x8046c900da00803a1d112c00261c2f400046288a44007e0800d55104fb880142cd310007601e3cc002a080238301dfd0803008000b30b3c708096035b5c001a082c3a500065081c20802e5b00e9bc8034030264001e01d71800aa080f7690010f480d6081eff700019882c608006f70b942c8328080031300e5bc8002104db800040800aab4c7b8080021d458400280ae894004e08000e9090b70802408014d5021ca880423bf0c4002c08497ad00004c807e2170f0003605d0ec0022080018500eac080c008007bb059c40804e7b7e3c004a0b64d0006001a4d0002a08e7240076095850001e0882bb9000114802008020ab041e4c802203ed90004410b53800ba09378400243788fc026a089377f000038835a080ab9d0001f4819203f620004c03b1d80038b85d18003c0800fd1198be08096080bcd50058c4801c,
  0x8fff67000030807208004eb02e74c81940804261015cc482fa08023a70d975081902eacd0016408d7de90000288058146028000c080001d8b3800c0185bd43000140832255000058800414256000060802f83000f9c8008080109d00103c804608005fb053358801e0230ac0012032898004e0803bff0006fc801818792c00122938080054080197901fb008014300b68000a02f66400c60800515623ad880ce080aac500049480c4093fbfb00000c8050082dddf0003c4800426ce2c00540a33ec001e355c3800082cf4e8002813f21800500803805001298806c9b1c500390a55f5004e60ccc5c0004081520300072c802a0824e1100061880780800f47001518800214dd0c002e080003b85fe78802a04509c002c08007b5cc08b480c408260b9000c6c803eae8f38000a0800119210c0c80380827389000914802e081bfa10003a8802408002570308408020,
  0x2651f0002a0802eb70725ec805a0801a9302da78805208010870073d4802008034af0006dc80360800edb006208802e080501b000534805a057228005a0800a9900258c80180801c9905ae94801408012b9007c64804c08005653b21f4800608002d70800649009679001e08038e1000ce48116080fa7b005fb0801863482000700b76c000ae21303c01a0761194051a08001cda3fe3080202642f0002aa935640010080050904061480440940ca7000034807e6688b8004c8062e000c2098fd6900001c80120800a6100bf78801620b53c003c08092ab00633c80380296bc001e08251db0000c8802208000970c0d2c8006080692900d27880360800281019dc4803c3f2d54001e08000c70800175088d59001ab32fcc00220255c0003c4cc218008046a6a8004eab94c4007809ecf11000014802a1a97e8003045bfc8001c319590001e0800593022d64810e08a03af0000188024,
  0x24bcf0000c12da180052080ae2300017480424b70500074080b30300069880400800ed5017268800c1c20f0004a08001991b7f3480b4224a64005a2c906000300842deb0000408016080011b0194f4807208000b302c9d080d80800af176998083ce0ecb34004c08004cf06026480aa08153fd0002c8802208b194005a410400001a15730c00f008517eb00004c80ae08003fb433390801008005bf050d30801e08003b90bc87480060800d810241f8802047fa58003a0801b550050dc804808807400024c41a0006c03c598008408004fd348d00801808004930158508070080141b0375f08096080045550508c801208013692849a0801a09107c001e0800ffb023e70801802420000160800d0104752c8050080038f014564805e092b38013408037ab018f5081ba03057c00620803acd00389881c2c93a0c033455b9fc0006080094d0251a080062b33bc00c2,
  0x8001af014368803c07bf4000a248b3440078081ffcf0000a4801206d2980094189840000223ff4400660801ead002830801e17c45c005a082575d000100801208004fd007e1c80c0052f5400643b6754005a119e20000e1d7ddc005a1f769000041a4f180026546a3c00185071640006080386f00b1808030059c6000340800727008688808c0800b8d069460801203d124009a53380800a208003470800511006e4d00720800b6f0085e0800e0806db10121f4805808005e7aa58fc806849bcbc07728107e0012e36c8bc00240801d53000efc805a5e4ac80046080061100be448006080c997004b90802c080058100eea8802808039e5000828802a053f340020080685700df9480160397c8004a01b1e40018080835d00d79c8012361fa0002a11b384003402e80c00120807441001f80801e50619c001a,
  0x54c88001603e67c0026244ab0001c08000c5080016707ee290054080028d0800577012091022a0a6ab403ea045ad8001e080064910deac802a2fced8003c08094690001a0800a01d634000c02aeac001e081895b000888801e04260c004208000c708009890133f9006608010fd23ed7c81b00851b330000548014080073700d09c80040800f43001d6480026c83380082080068502f36480360815fa10000a880140800445003d0080d015bd6000060801951001704802c08001d3469b7c8006080049d008f30807c814c08003ca0518000260800607007184803a081b6010009c080d4140c08006c080664d0034c080160800c2f046e9c80124e7a70008415844800680810aff0040a8802205c9dc000e08089cf000598801e080abfb00110c80a6080035f484a10839c389088020463f3f0003c3c5c88001a08001c9053b34806a0800a8b37ff5080140912f800188f42180030,
  0x814f2100109c8244db326400080801f850b460480040800ce50045e4803610c66800b62b47c4003c080069d047aa480a846d314001e0807e710004b8807c0800593005040801208002d70430bc804e04d700004a0803af300412c800668d160006a08007270024fc8044080095f0622cc801e146f48000a0814ca70012b48012080003d06a590804808000971b0000806c08000df1e34f88066080370700fbc48272217aa800720805c2900038c803accc360003c080d945001f688084080650b008d6080322d35b40016434b50002c04c688001602745c00140517ac00042d621c005a081458b001218801ad5661400a03d67c40068081391300011c85221c79e0000a2b65b400189f6f84004e080011903a5c080120800305022e248018086438100023480120800859092a1880146b486000d203866c000c5554cc001c4c6b840002,
  0x8000fb016db881760f80440046080013d0635a0802009bd20000c08006cd165a48801205b004002a080027701c870801c08021490bfa1880b6d5784403e408000c70164fc8262080153719aa6080060552cc007808001eb049314800631a7180030138498003c08071fb000d8080383aafb00036080013901d9b48004080e5cf000864805c0809ff50002ec80100594fc002608440230000b8805408000c708001851cf331000a08002f906b67c80de080023b045c0080440729f800fa0940bc000c0802065019c1480300801afb001a4c804405d37c0082080011500f780804ad2bfe4000608007b5aced60803c08023830ecd8881540387c000489c8af00092080059301c4a4830419bdec002a080123702d1b080209f79700004080016f0150a8802c080137b0ca0f0801c0f4128003c08001eb0139208050080013d0fd8408012b2615c004c3c534c00442f6cd401a4,
  0x8000d302f09480b4080ac5b0001a4801408012cd001e8c8058048474000608001c1080025f011281004a0cf6ec00669da120003042ecc000340800c31002c88815208033ad034b6480f0100002f366bd480a20809bc500109081181b4fe000ea080136900180c8044080251300371c801e09cde8000606f50c003608a8b0001602df0c001a26c410000a057ef40008295e4c005e09104bf00003080240857533000228802c15d370003c0282c8006a08302bf00015c827603ba1803720800eed1381d481f812534c0032a63d00004e08000bf0800101101895001c2675dc000803a6ac00a608020c50117f0801a13216c004608074dd0002d0804408118ed000ce88036170894001e0955a0002a08013ed011a14806008016e10184ac8030061ba40024083ef4003a08008f97128308006080553d0122c480960800977003ee880360800061538e24811a,
  0x19c98000180812ce500057080240809b1d004f68809e081f35d00106c803005fe9c001208001cd02f7b88010080f74f004ff8801a08006fd0acb5c8052c11f7000081aa7c0005a046d0c00ac0801e4d00df8c8174080015d3164ac8008080cdd3006b2c805a0803c53000f3880160813cbb0039848056100037101c750801808005b3006e80800a08075e500bb8c801a08001a502bd68806608004a300fd6c8268090c3c0060082b7170000cc801e8a8520005603127c00700482f40444080e4b5000e6480380801b2f070274801208002f9009ba8801617172c000c27693c00aa08042cb03e4a0809c01afc8009c472510001c08003cb043d588026082e7a100008c805a080067f043c888004080026b047b50802602e00c002a027b900028080f2ef0006c080180800b7b94e4508020020d50001886252000460b2c4403621a94b0000c08317dd0000f8802404a3500052,
  0x37e198003c0216c000262203e40028084e14b0000b480e008000c70800233106eed021a111a500050080018d01d8f080643673f80026080019908b984808a0800095080010f15ba69011a1a398402a00816333001664801e0fab3800100201780002080fe0300033480a891da2c000a4ad15000382872c000dc3da2f8001263651c009601e1f80084c2d2d00018080096b2f68808048080088359e6b0800e0276c40006065b5800f413faa000600800059040560801e052ddc0002080033500b1a080343f1e78005404b090001e08a517300002481580d23dc00dc0801633011cdc802408000c502e71c80aa43ebb0002236a08c016e05a1b0001417c0f80084026fc0005a1439bc00c6080631d011e00838e08407050001d480661520e800120a392f300000c801a080015108004d5022341003aaf71b40066,
  0x6011400080804043000c9481ce20cbd8001008053f5000e28800e08088910034ac801c83a2ac003212acf0000419bd68004a49657c0028824a0c001808246a900027c8152080189d000f508282080887b0096ac80a8080751f0001f4803008069290003ec8034080028104e714800e08046450371c8807209000250000348040040ee4002008000f108004a9015d3d00100a9ca4001e0800f590b84e880182a646800120800841181e848060037554016a080065500299080466b04cc01440be56c015210b718001008008c3002118803ea69eec00160871aeb000090801a035a8c001e1bcd60000408002f9065628809208004c101b5b48042461ed0002e3b79b4037e080c30700049881800ac548005c08001251c02a0803605af4c002208027b3030990801409f054d00000880102ec608009e067244006c09891fd000014803608021d7001f788058,
  0x6eb4c0034081ada300198c8008130034000443620c008c0813a2d00010c808e080103f009f008392c1f184002e64e18000b002c06000f0080e07100064080340802b3f0056588002b069ec002e0242e80026081948f0016dc805208003fb27e1d8800c2594700092080035f08007d3004f35015401d3dc00060803fbf00826880e40800fa300441080da080030100b2fc8070080a37b0047ac80200806be1004c3c80b40808c1d0086548030080e13100028c800a0804cfd002ca08014ab65c8004e020a440004081f0e7000264804e5a10380038110c98004008001b108002f500eec900601898280174080346302ca6082300e34400046b557d400e008013c30ebc7c801008010af01a8ec806e08044ab04a5d880c612df6c01c2080189b0350a881500801147003628800a263db40056b94218002a03cff4002a08011e7194a2080040883a23000138802a0814c450003fc8048,
  0x6d138003c88a7d0001e63ccf4002a080756b0159208004080c5fb0002e880500881e1d000068806a75be2c000e0811dad00072880040800337030e408074080a033003c58802a082571b00058c80180805bd500370480060287f800120824be10004848048020ddc004008011390e01248026080ca8d000d7880100800581a247888054d62600002a080133711bcbc800e080018508001bb06ad31038e10d9f400d2080003d388ef080327f205c002e08ca4e900009080260fe50c000608014210390e8802402867000240ee9a8006c09f530008808009f50057c0804a056624002a34d1b8038e080116f0012fc811c06c08c002e0878727000078801e19cddc00140804bdd003f5c8034034f8c008c080ad81006c2c802a080063d017c30804208008dd076a5c8072087a20f00006881722862cc02700cc0b40014080067908fccc80242aa37c00221c68f0006e,
  0x800359018f388004080006d080021d214e61001ebbb5dc01080807591000204807808000b5cbeaf48090054084001208016550221a0805a080035f3ef5bc80020801df5020fd88058080f8b70017e8808008006cd344d98807036c1f800de153bac00381bbca4001001f884000825b97c007e0541c0003c4d4148004c03b430002c66b79800540c5a100198080000742fe0084c8224ef0009a7b1d04004208e9621000018802608008ad00532480300c5b84003a0acba800140c9370001e39da24003c082ad79000b74801e080059300d8808004045ac80002131cec00120802f4d00215080c00800ddb0d6eb0809a6b7c84000c0803127001284805a0801afb001770801e0802d070aa15480a4122abc002e2c4930001808200ef00054080300803aeb0419a083a208005bf008dfc824c08004490080348186072df8013e12af44004a,
  0x80a693000268808225ddb4010a082656d0005808018080002f08000491f91f1059a0a022c0052080031301c8d8800e2ed2fc00340ba1bc003c08006fd00e844801808004814b5b7480184458fc000608001af054030801a083010700008c80180802fab000ddc8004080ded700063c80020800a49002da0802a7f498400120800c41013d088076080db43000abc800c11df3c00f80800ce5001a3c807c19065c02120aeac17000008802408003c7010cd0800a080021d080028700e4e500b40807051008db480180807217000ccc8020a1877400062102c80040294a98012c0ab3000056080298f0192bc82dc15ba14001c03708c003c60624c001808060cd0019bc80c6080017502edd0805008fbf001560801bef0ced2c811408000a7054b3c807c080042d003f54800e080012502dad880d208006a11241ec802208e740008a0801c1300542480443ba6a4001608001510124f880a411b8100024,
  0x80b21f000c40804c0b6028000871e108004208272c00720800c5f004030801c0800eb700a578800208001e701e194802808000d305655c805613d9c800ac01c3e0013a734fb40172568a2800f661ad3c00f0080007f08000ad041d85009e1258c000400df440001401a57800480843ae100015881a25f4b7c00fc08b68d300006c8018080034705325c80020802a4f00fa78802a08082070007fc803c02644c000a08076c3001848806e1c2574001208015c103ea58803c998cc000ca0270b40404080009708005990196cd007809eca09000014801c0800337354a14800608020e7009e1080366910ec002c080013d15ee94806a0812adb00037880900850c8700022880fc01fbc0000e05decc002a67ae30004e080052f1f5d0c802e10e6a8000eb52b0c000a080a9b10021a88038026768001e080de3b0032ec801e0e9bc0001c080045d0082988038,
  0x815b69000a8080f808043c704967080a0080ffc7002550801e0800059035f0480a208721d900009080c6080722f00db8481a603c218042a0448a4000ebf7b680042707524000a622d70002a0932dcf00002480383f3604001e08dc10002a08012fd0c4cfc805208af65b00001880920823d1f000a1c81620801fa50a6670802407bc58000a08083650002ac800e1f3738004208002330098b480224daa50006205ec54004e080005979c6d080a2d9dadc0030082ca8f00052c806a08018d102e78880300f46f800060800f7f00324c802a08003e503b808802a0804c0f0174fc809c065544002a0800d8d679a58803e0801c8b0119d480ee17e80001080800853308bb0849a08008691b348480a202aab800120805f35004c948084053324002e081c4bf0013b0803c0800fad001158806c75606000aa7fd6d400280800443044f7c8002226f78008e021b0400ce,
  0x18000115b2d808054028128004240e92400680803eff000fc481e604dde8002a08013d51e602c8016257aa80032080024b007ccc8058080485b01d75480320800bb70148c080040800139080038b00cca900500275980082080353300a734807808051df000a5c804a08002c500a5d0800608004ff003b14804624ef5800061800013363684803c08016eb0014dc80020800e2f01c67080460800aa900195c80060801c3d001a28803c06a26003b0559000054c0801b7f0aef98800a080010fd493dc805409a134001a08000e508001330ec3190004080138729b4d080381fe400000a0fd4dc00360801241002e80801e080127100ae54801208146b90014a080080806d6100c590802e02e49400aa0800d852da1608028080003b0595508018080008908003b303a561002a4ac16c002c50abfc00100af08c004a08004cf705880806c08000970ac7f88034062040001808003290045f080ec021a1800b4031d500028,
  0x80469d01220480380803a1301161480060800f43074f608024081d72b0002f880040845f130003f0801e0800de5061f14802c080775f004534806435aa8c002a0803c530005a0801808000c1162cf0800805ebe0010e080044f067fb4800a08002819b349080628f6b3c015659e540005808a750002a080038b34c7ac800c12addc0030085533d0000cc80422da440003e080099b052904826a0282b0032403f1480082024b7c00020800eb1003c20801c36001800141076c0001c0800ab50055c8806c28f590000e08001cd00c17c807e080006708000e3729939001009699b7000018801e08080410027e4800e080031303d2e08054964508010c03c5a0003606f9e400420801ba70bde70803008012fd03a650802407c278005a082649100006c800603b9e80066083112f000144800808031430010548078031a74037e0830f0d00044081da08003fbb91efc80042ec9ec0042,
  0x80358d001278804a0bd0ac000a0800067080016f085261000c0803d91003918801a410744001e5d19e8001e0800eed00418c801e08000c7080010f04be6100340800295011c28800608007616a37948050080015108001a50101fd03b80802813000654801808009490018cc800e0800557007b10802a080082302cf9c8016080079f005c10805c0b657800220a5113700000c804a0800833649f40806c0331a800280809221004218821e080045501bd0c81de08000b330d0e081ca0847839000034801e08032150019d0802a019ab40004082888b0001ec8018080346d000a2c803e082a7fd0004d8806608083dd00034c802e11b5600056be1024001c4e8e2c002603269000de08078d900081480120809deb001c7081620c60f6300000480ae08008f901d27080ac54a218002c0383c000041be0e8005408008e9001fb08078035a6001686c6a5002f60802333002e54807002892c00120cb160001208cf1c0090,
  0x81e1a8000201d074010c081e9400ae0802a1300bdc080065ecd7c0050080091d3e2834800a08002f9016c8080060802285005de48096090fa4d00001880b4080015d6eb9e0804285884c000c0800b9993b67c800c06a5840024080055d052b0c8014080a8a9000794801810003fd0084c4802e13bc3000a8023ca0000208002cf00ddcc8040080067900390c804408324fd000074803a080003599fde081620a1514006e080001d195040813018b2e000a408bd6610000888016080006b08001cd0354250074c65ad4001e08201bf0000c880040801f9d048b40807e025bfc01d00da4f400821f0e600074080d6c70001b8805208004090d9f1480ec28c8ec002a08675790000c88034080422300060080060803b81004cd4807e081714d000138801a08007090080fc801e0803cbf000cf8809a0801fb5001044821208003b9ace61080c408297df00061883181580280020026528008a080037700c6dc802e,
  0x800be1014ce0808808017b9159c3080180803dc1000660808002c6e002289436f001d4080175d02706880160825eb50005f4800608003fb080045d00537100d2ca8fb4005413e2c400ea94ce3000180fd86000081ba21000040525180036081ad5f000f9c802043ba0c004e08005a707ef80800a039b1c002408082cf00f084810a0801c4501f09080f40801181087ee881ac4c78d000460a3824006208000c5195c80814e0801edd00cdec8014080045d0800617006fed004e0800eb90045e080060801b551aacc48016b9e308002a0498e4010a0488800240080013d02fb00802eac614c000e0a3875900000880760800c5f0057cc801226e69800480800cf7145278807a0329cc001e08017bf000ab880185b25a800420807b2b00052c802204af40001408b0580046080013d93b874802a08473c3000078826608004c706dad4807808041150197d4800a09567eb0000188018,
  0xbc78a400be080059300471080e0080f8ff000110800a05cc1c003c0887f5b00009c80443802fc0052080508301549880120801e490142bc80260806ae10106488066082c153000064801603c6f0003e0818679000afc8028080240b0026dc806008149b10004ec80024ca000012008062210053c0805e0807fb500b0ac80ae0800295294b5880020f364c02160b2e28033002e1f8010208003136468d481fe0800c5f002c7880160806fbb000bf480544ab4ac000608000830800107079e79000c55bd20007e0ea294001a02e750001c0800053099078c0060800ce3002fac8006080c3bf0008a08030080055d003cc08014082f29f0004a880247f9c1000280801b37001380802a14ad5c0054080443f00351c80360801357005358827222db7c00100b2e6c0002080c1c3000310800612eaec00420800167018680803a0816abd000234800805b784008208000255b0c98802aa91e2c0002,
  0x806b2300792c813eca8e28033e080894d0009ac80060557200042087984d00017c81a85ea42400182780ac001a080038b1efec8801c08010af1325d0803c08003a908a8288012080006d080022312573d002c068824005e1b05400182065b8400ba082324b000578800c887f5000a608004bd006e1c802a0836d000a8080042d08ff408002080201b00742c80300bd7b400703e925c01e208001915309d881e6a33204005e15b5b00168081dcc5000f60800c080391d001f9880540802d8901aca0806614006400680807e7d00133c80d86985340076661218001e080040701067480660800ae56e00a08008081f6930008f08016290f04000808003df00647c800c0eec3c00763429f0009608004cd0077f4817408001f311d5dc8014082e4e700051481a80805ba30003e4819a6d933000720ccc74003c0800815017cfc80600cb394100000482d40801c270fbfac8050,
  0xf1508000a21912c00320815b330005e0801e05fc9c001008003d701bc9c808c180c2c001c080048b003384803e01e4d80004019d100008080031d5cbae0800608003350b2b7c802e091278000e03be040042324ab800581047d80074080003506da80804201f0e4002808008ef00f0fc81168e7f8001c82d1a30067e080022d4cf874802a0ab0200028bfa390004e080003b3548dc80964ed8d8000e083305f00013c80100801a5100a9ec803049679400561dabc0001002d1e000124ca3f400560824d6d000490802202bd64000cbbb00c004a25fa2000220d23540024080093502a63c802c021824007c08001010516fc802a08005f306dad0804a0800d2b001654800c0813af300026c8028080021d01746c803c08012791fad24805a08004e10d9e1880480b7528000808003b3007418805208001f300f1748030,
  0xa916400020808ba9007588802a7628bc001008002770c6a5c801808201790006e48012180000d080001728ad910032185854008409a3c4003008000ad046bac802a9f80f000100683d0000801f42000280800107080028d0556b1001442d528002208052270087e48282049aa00038080240b002530803608d47c00062816f8004e0cd1fdf000004807cd9b72c04620890785000060807e0802c810024cc80a2080b23f0008a080069934ec001414e084004608004c700c5a0803e253a140030080042d8a39d480240687bc0012039848000c08000ef0c13c0801e088ec6900001c80280fdd9400300801d7d008c3480327cb130004c0800a852c3b68806e0772ac015408006a1992a5482c002f8c400be080033d008d48841a0803d1f028944806c080bd95000ec48072bcd6d8000e02b5bc002a087780f000028801e37030c004008016cf00132c8032,
  0x80033511d594802a18f36000b0143c00001c0b34780066080366d0166d48032080440b00f5c8857c0801e4d042520816e08001b706980c804e5891680028080249b0141d8805a080c22f0014c48002082d4df0006e080400800425046ce080780cb91000180804bb501f380800c080f6370024188020660c2800f6081c4450000f4801608000c70795908018065b20001e01af64008c01fc4c001c1ef3540050037b4c000a080035b0047a0804867a55000240dddd8000c08831bf000030803e080058f0e735c804208020b9008b1080226b8c2c00120800a9700d48880320800a63001b14802ea8ade80074080cbd70003a0811e203b2c037801b27c0492181950003e1630b4003608627a9000188801208617a7000184804808a68a700002c80360836229000068805418bb60001e1e76640042171fa000040845883000048802a1bb7240024,
  0x800fd30204f0822a080016f00b0ec807e0861f550001608048080364d03ff70809408000c519768880020892fe3000064801c3ebcd4000c0871b9d0001a4802602463800660800b2d059fec8018083956f00004c801cb5c5cc0048080a223001d1c80860801237024f9880549f1a900030293c90021a021c8400142842fc00100ae29400f008000294fd0ac804208000e308001f70be2310080082991b000a7080ac6a5b5800fe0c7ae2100000484de0558c0002c2e7dc800224a9eec0020081447f000bcc802a080336b001070802a10f15c00b40800649192c4480281b6c84005a02ea100114d6e8b8000c08011f501d2b080320801655001ab48088080440903903c801a08086cf00749880220829297000084803c801a5c0024080002b0b2bcc8056a5a208000c08058030008e08064080015d0e28a8800608006df00411c800208003d1006a1880483eebc800602e6b280022,
  0x18375c000605c1300018105300001e0802f0b02418c800cb746ec008c08014e703338c807e080a91300abb8805a08000c70800115015be500160800ce501699880b42c7b70028a0921d4018406813c004401a2b4000c0935e40016080546b00df08815008043c700265880421d05bc00a837263c008008194db000c1c808a2163e0005426f88800ac08007f7106f208068065830000a93eb14003608001af021030801401cbf800061675e4000401a1540008020fbc010818262400e48311dc01b6075800005808044510008108002047c84030408011050f444c801e08000e908a8e8801e92538c000c9d329c0012a433d000427bb0040036083c3850002a080b40800dfd001818801e080062b008cc4801e26844000383e8250002e0800d0334fe9c801a0dbc40006c080022339684880dc,
  0x80188f00af5480700802e3f006dec807208521870000488038080393d00165880520818a91000a2c802a080008907563080e00e723000d2080009537aef481c208e7c8010609243c00140631dc000a08000a308001016d4e8100120886e150000cc802c4c7e7c0070080d9250004a4800808007eb069214800c080b2d3000224806458a61c001e11b308001e088045500002480bc080189d07e8bc801e0800f4f62e928840c08004cd1c77f0802a08001c9085b9c803c08c6d3900003c800c08145df00285c80140800b9b014c84807e08000fb018e688052080023301cc14803208000c5080065302c421003c0801b83004e9881620815a1f00304482b8ab83bc0048080b1730003148016040f0800300801db301e6d880c00484f80006085a1ab0000b480440c5374001e0801f01001f88802e08048f700077480960804e8b0009c08012080e4d3000714801208006f710e7f88048063c48002689ca7400283e943c002608006a38eb6808022,
  0x489b1c002c0802ba3000b5c80a0067be400260827767000170832a0ee5a4043e0825c4300016080040800751002b08802a080092f006984809608b3b5b0000188006081619b0000b4801403783400460533b80014160a30002814dde0006c081ca3b000858801497bf20002a082cfa700058c800c02d11c006608005c906738880c408184fd0005a0808a0800a7500aca480420800d810c70f8800e080501d028bd480520800dc9005118800ea6975400463e44e000920d5994001e0801d210b75c080540805e2d000448806a20c9ac001e08048ef02c178803009c378002a08befc00a2d08f30000c08020ab04fa5880300805d41000468804e0800fd1001734803005769c00480aeb6401220802e330664b8805e76e4740132080009708000c10acb49031a02bd5c000a022260003c1f522800300802a4f0101b880087280080046019e240008,
  0x800f6b4d03ec80b4080083f00b43480045a3fe4002008045f503ef9c801208003c70135f8802e08242b70005ac809809cd921000014809608004ff474500805808000e5080017f02f431032cb6f69801d808005fb46f3c8819a080018d0b6ffc80464a104800560c7b4c00a2c3f398001c083fa27000060800e1249ac009c0807ef10005cc800a0eba88005a08bbe4000c080fef3001f2c80180d52ac002408036ad02a60c80083480ec007c080002f080007f062e75013408007c900346c82bc08003770f461480322f51980040aba2780120080014b7db2d880e408005ad9e17e080200800089080009d05c7a100100801885011e8080020807faf000b5480a802578c005a08009f50a1df880640800565003ff0803c21a428007a8a9ecc002a08eff000700800059032c108030080b687002010808001e05000166f1adc000228ee8000a8030f10006017dcd00066080107b0236548028,
  0x819e1d00076880380801655008908805a0cb14c001802a12400765081e800bc08024190006e08072191b7c009408434d500005484e8080325d03ddd4801ea37158003610c454001e08078770020e08010080002508000d31eed0100e6251134002e080040f020808801e080959b000684801e2e5660000601fb6c004a08002658090c0805e2520fc000e32bc8800301ae7f8001e08012373bc504800408383e10000e480b00bc32c001e647be8006c4f5d70002234a0f4002a2368f800ea08001af008f04804808011d702e73484e0081fe59000a74802c08001fd00707c8088080d289002eec801488469c005e0800d2d00997880120804115004fec8008080004308000890a30b50090080824f00581c80f0262b64007610c54800140800e3b1fe280801e08006f7c6dedc80ac08003a1095d54801457cd9c001c01e8ac005cd83314000a1425c0001a,
  0x8088fd005c8c801e0800a990070a08076bd22bc007417011400b406b46400160804fcf022998805001f018001e3d776400360800d03022370806c020998002a084692700038c8040a8444c00187992b4010e080002b080004f080f8900b4080006b085d70802a08012cd0012e4801a1bf418006c986870000c283f48006c08cd80000c031ad8000a080026b00a5b480620cebf000900bab50007e08124b1000664802a11e22000940800a6f0373c884aa023c34000808001cdbf9e4c8058080023905ddd4806e44a1a800b40800f17006be0802a2c923c00040843ba30000fc802c08009fd9e65b4804208050ed0002c880a0120288006808010a5014e58808408004bd1acb108016691c14009c76c0bc00020808e79010e2880040801127020ca080560800f4700b4dc8018989bdc00b408054b301619c800a0814f39000558806808068ef0038488010,
  0x836d9d00006480340801931002b7480ce5a9d88002a28cdb400b2083af9700006081a6080088301a7d481de0800185a9e2e881b2080150b05807c803a1a8b0000aa1b7894002808071210012848018080017b01245c803c0259ec00140808d5f00361480222a1e18017c16c490021613cfe4006008a722500005c802208369d10000608048027ff00006080023b4567bc80f8019e3400040802581055e3c803020268c000e82dc30006408021c1055038801a0800d8b15106c800a0801da703c000804491328800183b63c800340803109000720800607d1cc0066092185b000018806c89f85000186a7d00000619178400320803127017750825c08027a7065ad88306170c1c00f06b312400660800f0d2bb060817a0800191011c1c821608001a324a800803e1dee34000608105f1002288800a0800d8d2418b4805020c27c002a02f7d0002a,
  0x803b530087c08024021888002c2a52a0001c187248000c23d990006e09e194000a0451e000560800d790111c480460801723008e68809603d404001e071f40007e0557c400388857fc003a080018d05a120806e01f424001008002cf497094806008065f3004074803c32efec00320956c8010208085d500102480b80c01140056089f66d0000588084882f2000e4081466b0001e880e20f0dec02d80800c950034dc803a275790006608006530057248012096f00000c179a48001408113570022c0803a08000b508003b302e7ad0078af871400984d7a54007e080115f08abf08082080a7450053f4801a08001eb08002330128d9006c46e76001000f3f6001aa080153d002de4802401e3fc004a288f50001008220670000f0808c0801bf70015b880220903d4d000024803211a5b00036044e4c0054084de40030,
  0x809a0f0001c0800a0800b513a3ac4801e3b2dd000380864def00008081c6b69fac03a8080975b0003548140094de1b00001c80522497800002084e23500032c8012b20ef80076080229103b58c802c080a0570004cc801626278800240f3a20002c0805281001e9880780806a75006028804c01dc40001e080033722d01c804e083ad3f000138806e0867db10000748024080028d008ce480280805b87006f0c800e1f1018000408009c7012a50804e0801327002274806e08046c900101880a008595c300016885040815175000150809c08000470641b8802008000f10754d88096080160f002c6c80120858523000028804e056b34005a8d06980054082ce6d0000d0808208006fd002c7c80120806e29013e48800c08045a301155080380800b3f0013a0802e085c15f0000cc8140083ec990000c4800a1a9130000e086236500004c802269ced0002408013eb02011880c8080a7150001888048080092f9dcbc883ba08031a902f2fc821a,
  0x800f31002274801e08009eb1103a0804a080563f003e9c80362f47a000d20802c09007e448286086ae31000030809e08004b1084d948048090064004c1c7154001408010730297d4807808014cb26e6fc8046082332100016880300802e1f002988804208011c300305481ca080b6830063d0800a081b9400620800c91007148803c01f22000122f729c00040584f4000208074fb0030d080100800199135ab0802a080033d00a7ac8044080b6590054ec804008002650ecfac801a7355000124212da8014608070ed00066482a40802fed02bbfc829c08001a3705cd4800a757ff8001a08004d50045ac8010080154100890480aa01ac90004e08001fd0da734801c7f236c001205b8a8001e081352f001a648018080049d00b76c80382bde8400101ef594002ccdacfc00060847b800044135b000840c84d8008a507dd40032080547100169081380800cb900316081b0,
  0x8006a106918c800c2c76fc003842584c009608000fb08001070dbb01008208000b529d114803e08014d515058081720900b40012080fd55000708808a080064d004e6c8042092160002ca98d480006373f4c000625bd90005418191800e4080163908ce00808408005db0069b8804e0800061080006502603d01ae081297d0003008012080067f0bc5d4801208000c1335ad880b408000fb080013d0126f1021e0800a7b002abc808a083f7a3000200808808062510008d080c202bb64004808097b100161c80d608003050800313025e310032317d2c001c0800fd14538c4801e084abed000138805a08037f3008cac800c4a979c00120802abb01d29880c65dc83400180801e490026948012074e680002037ae400881248b40020207cd4007808ebdfb0000348084080041b0141d4800a0802c23018e58801408020ed0d9a0080060802795099584807c0804e2b001a1c80ba04585800f822c9a8009c03ec2000e2,
  0x81ba130003e480185634b4001a0804717000608802e0da34c00120198a801048d3e8000300d76e000180800773311270803c283298052e08013d900265c809408079ab00090c802408012b500f414802408000c708000d37b429d001e0824eef00034880d422c58001740812763000998800408a0f00002080002908000df07fe7d00be33207000a8082603b000240802408068690217388030bea9b800063bdc0c003204f8880010090dfd7000018802c08000610800139235631001011ed7000180800e5702a5a0801a080128f00829c804c08006d30ba8c48036080006b214ab88074080109d023b40802836cbd0002a0800b9b0ffaa48024080c75700141c80f6a62558004471d0200042a2e8040246024d1001620f877c0040081437d00075c8024d1fe2c009008014752ee68480181af7b4009e08021f5121948802aa549540058080068300f6cc802a74c5e00096,
  0x1099ec018e0803a87057808819e08205550001ac803a0c9018002c5e49c0003a036aa4004e5c2fb0006c080e94b002448803e101fe400580e8f14001a10000c507d15880ee0800d8d322f1480de0808cdd00e5e080064371b4003208001850540b0805a1baf6c000c080041900c494800c048cf400223b63b803ae08020e700d944800e08005e72b24f080a00bead0006008000ef0375f082e2080089b32f994801e082fb1f000210800208003730d5a848012027f9800700801a7b143e08800e08c94d3000044801808005575655bc805a0800ef901a1888084080571f0062c08040081ea97000240805a01ee94009e0800829038c30801214021c00780333c4013874c384001608009f7044fa0801405f548007e0f0334002a0801a5100e6a880460800a9966bacc8084080154300e3c482b8100002577efd4804a0801a170cba5080180760a000782952500082,
  0x80016f0163b08006026ea40066545da800260802e330006d4802807fbcc002c08018c10010fc806c05035c00640801307000e4c8014083d9a3000064803a0800e95294fd8800c08010c905feb0808c08001b108001bb05b979001c02a42000847a33e80044027050042408004cd0095588068039ce8000c0e8ea0002e082512700065480360800f0d2a1e48810801bd9800062a372c03560800de50452f08016080085100c33c801e08004c1006b58801e080551b0007bc803ea5da5000c403e448001809d0f9900001880120800a6f1c4bd4802c081db250001b4803a08000b3022e78804402a44001360800185037e248014080335f03203c80ae0a6c0710000108010080010d00d8908096080335b0784ec803e759728001e076274001003caa4001a9a2d1800cc083f10d0003e0807e4a945c04001005e4000e080199300be888010062bf8001a080014b07dcd48088,
  0x46c0c00100801e2f005334806c2dd7c402d60800071181e0080e608004450760dc803008373970000f4801c080c6b300021c801279d148000e08028c1001e94801c08012df0013ec802a08bbe7f00003080aa02d9f40030080011508002e702b8a5006608013ed001f10802e0804955005874832a2694600024080137b385c6880c62ff85c0014080134900103c8024081c549000db4807e0800b89005060800614f3d400360a55e4d000008801c08024fb037cb080080263e0005e7a5fec001a08023e30040108028085da1f0001e080c8082a385000730802808000c50403808014088dd8001c8bc1a0001409d708003408118bb0004b08110701e7002da0800fef0ce1848014049c1c005808affc0104080480703d52c81980806d3f002d0480fc08009e300404c8004080014b06078c801a0246f8000a0822705000dd480620802ba30bdda080ca89a684004e115290003808149e10002008058,
  0x26ca800240a0fa0008e4322640110b8fab40262080083f002d60810a082d78700006480160800cfb00cf6080a8083a90009013ff5000a4080011b0a7ee8804c23bc5000069a043400320800f250204e0800c75ae88005a92f4ec002486be1c001608005d113e660805a02d8ac003069f81c001404445c00e803f69c0144080109305e794802408000f11c929c803c0800f530ca1348002040a68004e081f49f00015480ee0800139d184108272020b4c0310080011b08005290137ad000e081fa2d0000b08012081c83d0001cc800cbd8174005a01d84000060800c6d058ba48024080157f001bc4802208006c500ff188072020d24003e130dc800e203ebd4000e08028810013588012073a54002463c44c00107f89e4003c0976fc300000c80560783980078080047f24e9d8807c08be43f00003080c60876a2300009c8110,
  0x7a67c0018080928d0060fc8182256510004802b8e00004080195b001488806218e054017a0d94e001666b26a4000601bc78002404470000480803eff00315081b608b12530000b480122633a001580801ef706af1080761409c4009008573a10001bc801402dc14009617a91000120b8c2400462858a000ce0c2f10f0000048040084f03f00026480ec080c1cd00956c801608003f109600080982a14f0004e02bbc4037c104b74007ece7e400036701fdc000606a548002c08065f30011b0804c080ad5f000768801a0800ac1012614804208000e303ade080ca080061700c54c803208004c7007628806c0800e5700bb30803a08c79c0186078db0000e08005816163dc801007c65c005a087f61900006080020829ce1000064807821648400220e85d80060d066c8003008018c100a09880020805419000c1c80ae,
  0x1ad10005a08e8cc70000148064080004910e8ac8008039ebc008237b9c0000e0813843000acc803025b14c000409a7c4006209adc8006008009fd00389880161572b400c24d7c28000608001df06a7d480c608001150211f0804c08505e70001388078970de800c80800d55002858804e0801a69001994813c0817f4b002304801808088eb010a1c80ec085b8e9000184824608039bf0461908324080032b0f6968801c08011ab018ff0808408c7f4900001880380708280022082247100036c80260bd418000a08002f50218348024037fec00020802921039f58801c6c94b0000c082a45d0005288014080004903eb70805e08028d9010c8c80682d0dcc00640800bcbad1174800c08df5400320800233023500807c18694800e0d8431800f68504fc0028083dfd3000324804208007eb00412880bc1194700048080045502dc80800c02cfa80046075dd4009c,
  0x801cb517fd00803c080587b002b688006081300f000d5c803e0c3400001c08000b5080015b01c3690018080001f1cb01880181a9928002a5fe86c028408006cd02497485a60ce2c0005e0aa10c00060801367001428802008002f519e658803c02fd40001208020ed02371c8004087af45000024801808014bd0a40ac80020b82e00058268050000c0bd67800801a283800180803995019798801c080008b04b690804401ffa800220957cd900000c800c080aa5d000174804e37c1100056080017f0f9e6c800a0811a4f000ab0803c0198d8002c0800d8d001de0804608007370387e4808a0802acd00d200801e838efc0054165da40038080015b080079f011fe5002a080044f0036b88160c3eec800367c6e6c000c86e584001208009a99d8390802a08018b90121ec822ec3b64001a008000e5022700809c0801f85012cc880ca08052090007a482e2081aa4d0000f0802a1c97f40026,
  0x80d55f00872480242351c401140e15dc000c08000f10ab06c802408005810db1a4805c01af2c0046080016f024bd0806205186c004c08021c70149f4804e08010f10be008803c0806ccb0155a08014557f3800ac080238f097ce0801a0800c1100b7ac800c080035f0195ec8048c6a5c4008a0431b00016080114700327c80388d1b3400a008009710026ac804a035240001208007130b8184804c5a3414002408016db0c2d0c815e4fc48000e2085acd700003c80e608007f702585084b0080ba53005e1080ea0800a9fb5a684801e226a80001c0801da50118f8800c285f9000260c476c00be0800d856e6fe8801a0803a6301d0cc80220866cef000030803215e7a4001c8ebcb4002009064400280805a01018cb4811a0800b8d0189f08086089c14300003480ca0800083043e90800c032928000c06ec4000623ea8240066d266b000dc7137a8003c,
  0x1aef0000c0816087002188804808fc98003c02d350000a1edaf40044080817f00288480240424fc003401c2b40008cda3b40016095cb800020be25df00000480420580a0000a080068310e6e4801a523a0800540802359000ad080040865ee50000a8801a3ff31400241e30ec00a608003cb08004ff00db6100c63e76e400247205ac0114080052701dcf482ee08055ed00070883fc2efef0000834fd800082233544002079be54001c3e6e5c001432bf6c00d63ef1900026080467f013f4c8004dbe76c001208001330785b880481455a8004a073d4400540c5104001e080089b001cd080600809da5001d90801842cdc000e408088d3000208800a1936ec00264c7d58005208000291a3e5c80200a0cf4004835278c00cc1b98a4007e43b550036028fd900316,
  0x100abc0022136e78001e08000e30944648008082556d0003d4802a08004a3021f28801204810c00180800503587a5c800a2844300026080616f012ac480760802ed30936488102177c9c0096080115f0055f880180803ae101792880120800089022c2c8282080010d081a5084d00975b00028080175d1185c08042234eac003c08591b300003c80720340e000c6305934002a08000fb080010f02b501001808034c90006f08018072c60000cab832800260ddd1c0012088cd13000028800c5914000024094478001e0803fbf0004cc802e08013ed164ee0803c156df800b00297e8000a080d3c9000384800244ed300030080006b0275b0800c01aff8001205b0f4002a2a70400030080130d015c2080580810d11000270803202620c00220812db500028882460a2b07700000c806c430254061808009c722dba480bc575d14004608004690a4f108050,
  0x800259030dbc80901193dc008408b39a1000084801a08000e90800955011a0900580800d1f482f58806e01f3ac002204126800482b8cd8000608000f108eb0c801408139eb0009ec802892a93c0036080281f004a28804208016d9001cd48080084a6a700013c802e08002a1007b1880080a94265000008804c24bc400086559abc004c0bd60c001a08d7ed5000038801c748a70004408001a5018808800c29a410007610d13c004e49d598000608aa1290000848062080906d0010a88010186378002408002570a4fd0801a180000b666854803cd9bd5401560801fd301bf68853a95f72c00de0b15ca700000880820803f91011124801208058df005820806eb8c0f400340800251080044900dadd007e0801d21001ce0800607460400440fe21c0016082f95300036080122aedb4006c024f5400a808005f301026c80140800fa3557d4c802209a068002a31faac002c,
  0x99728004e080089f005c2c8040080176305a504809808001e725c64c8004b202240006080326b079ae8808c57e6500078080098900d720800a024f24002608ebbe3000040806a08009590477cc8036946c80002a2eec0c00380803139033a04801603a05001160a0fb40058abb2a400060220c8001a08033790247fc801c01c34401dc1ae5f401320b3ba00372d5e08400be44e140003c0803cb5034758802a080003d08001151ef685003c08008ddcd2cfc80720807a650184c8801403cbf000400800d030011708060035490003233107c003632a560008208026290240848012121308008c0800565005960807c312918002c3bced000062d98a4004c080062f04752c80200804bd90004948016080102124bac08006080476f02df3c800e0b9548012c080091d089840829a080035514ee5c83caa8f4f800b60eeb94004c,
  0x803f4100254c805a055790008a5369fc000a02104800c8070f58000a080079f1bef7c800c0fa9bc000808084f100cea480400830c3d00024c800e08029a70b45c0805e030204004208008a5103f80802a080aee5005f64800eaba97001721f56840080080074b8d94cc81b6080bc3b00014083a20805147000d84806625b650008408037750032a880122bf9c4001024e99400204a03bc00280802309038e8c806e0801ecb00cd288082032154000c21360c00a80819b6700120c8026153a40002208001b1020e4480020567b8002208004690c40bc801e0807b01000d388060080576d0013c8803008004c74925e880080cb4f8001208002ab030334804c044c94006e164f500072082cea50000bc802812f414002401bd2c0024058f5c000c08002e387077480b40260c4021808096c1001c948070197c4c01680810a4b00297c8302,
  0x52d540048a4d4ac001202baf800521f73dc00123ce8500030260f7000020c17db7000004802e080009d017970801a0bd2bc009a080a8c100703881860800c6d02e3a484fa047bd8001e09f4c400420800d030019a8802a029e3c00160229f800240802b9900bc40800688551c001a08007d302d50080180802ec304a6308010080003b0ef1f08084bcb0c8002a0801d7b00cd74803201fa300036081881b000ecc80660805b1f003ef88018080746b001438801c02faf0001a08ab8d7000034805a1dddd8000408001cf00ac208024afdb68003808457b100018880360830db500005c80480e5b8c007c0801fbb002c94809c080082900f47480261eef90005408005290348e882a42000003bff940c356081f7450000c48150097667500001c80f406a53c001222a9e8001e0800283006c84805a0809ab7001338800802f1b80046031884002c,
  0x81cbaf000150801ace61740004080469d015f24804ab149c000280804417018d5080620801b7301eb2c8016802080007808025f904d130801202772c0014080189b0c2e84809608f0de1000028804607e1440320323f0c04628585d80010300f1801081f891800080888dff0000288012526f94001e080156b05aab880460800269048e6480240803e81001e5480300800af32bfadc800c08000c126e644803c638b1400260800d2d036278800c24364000f00801da70ccb2080280306f00014080b0cb009938807e0ac15c008e33291000120802275047bbc8048ca95fc0002080001708003d10b1e99000415e010005008001a30845f0804608002f5096eac80ec2fa16400464c020000060800b510549fc802c0800af102390c837010d36400aa76f418022c0ce31001ac08008150059a88010080315d0023e88078307c38003864af780066,
  0xaabde80026081b41900047c81362430c0002408001eb1748e880320331340070080010d03f00c803608077f3000f48819a730c4c02ee0801d5300aa6882ac0807e7d0057e080460a2481f00000c800cd2b0f400020bde080016946a0400240801349001be4801408007bb065d4c805a041848001614d4ec0024733cbc000601ae6800320801d710e72bc802e080101f0019c880621bfbcc01ae4dbe1800060800dd50019a480240b949c005a08000bf1cae8080144d2ad800040800eef004e908018080103d002e2080140826b4900009880100e34d800140914d4f00001080060800665011c74807c0250d40026c9cd600304080694900cd6884040546d0001208073930062d4801c2fdad400382cd484004602d0d80050080fa9900083880180b534800700c4c98002a08059b10180b4804204647000d4049e58001c,
  0x262bc003e01cb88000a0801c2b0e63ac8032080c1bd00014080040802a25011b38801808023530147d8802a080058f596424800e0af5df900000880420aa26c0004436a94000608011a1021480801e1c9a1c004404c29400e80807f790141548018084c2ef00008480ec0803d910019b4810e080025901899882ac080e7dd000df080403c7f500018127d400066050acc000e020cf8002e0c096c000e5b41a0000408004090065588044080ad8100aff080660758240016027408005408010f1001e30807a08099f100355c83900802e6f000544804608001c1008e508056080009701888c8046d89b28003c1bc4e0005c080eaeb003f98802855e498000e08004e10d40d480040886ea30000548066395aa8000c0801c8105d3f0800c31d0e80042046cbc002c60cbd400d28856e8002e082438f000294803c080460300335480320804e910181008004,
  0x802e0d00087c8026062fc80046bebd2c011a6848280014080e7530001a0801c0800d0f316428805c08003cb70f01080060800dd500858480ca037fb000600800449235c508126ada60c00141b4c04004e08000e903b9c080720803577020f2480420813b8f0001b8807801d85800540b04400036080528100cf2c80fa080004fba7fe0800e080181300499482aa080026b0867f08170081b4b70001708024080c767000338802a080391d05332c800a0d836000200808a770004a08006384b140046080ded1002cb88048080033b13b70880480801f97000d38802608013f90bc584804608000e50eb5f0808c217ca8003c08016f720990080341a446800c00800af300a1e88012229d64000c083329f000594804202479800c8570238028e0813c690007ac81620800af13e903883c4033c60023c08069df000b78801c080051100a3b080120d668c00144276240040072d2c0018,
  0x800e5d0011bc80280801541001a7c80320801e8f05de3080280808f4b006cc0813e8ab5bc005608aab970000388006080577700d124804e08030910004d0809627ce54003408003ad00daac809608001670788708194080210d0550d880186024e80046091a6f1000024804a080006708001df02d44900ee9a158c01b80806c5f008b248120084079b00032c81c2038cd800a22a0bd400340800ffb05268c8098080105100e2b4805e36d2900018046fe0001408abc800a808080bd0025a880940800989056ac080020800551016274803010c40c003408007c3da8af48030080a05b000f248024080050900525c801a119ab8001e08222df00008c807cb3a75c001e08b00bf0000a88042215e44007a295030000c0804e5f015638800a0801877039474806208003a14f00c080100800b890208208024080034705146880b0080402500921881d84423c801920be59c012643132800326484240010,
  0xd0fb800280800025becd5880e4080007f080009702a66100f80e58d0000c0803e81000f9880480806f1f00a7c883f67467dc00160803f5f00d8908026a839bc00041e4944001a0843edd00009880161ed32c00260944d43000010805e1af10c00020800611123bb08144081c4270008a8803c1e6010000ace5c44000c646af4010801a0c400060800b5d0025f8802608149ef00047c81682d6b2c0042080010f01248880400353280018080121f00706880200800b470079d8809a0800071080008b522d150006100818000608001510137f4802a08c808002008019fd0cf30880a8b3e3d8000a083555d00009c808a0800b9906a680807208316c900020481700823c050006348034560d0c01801f5f0c037e0800c11003e2880020804973000b9c80a60800a9f4f7ec8800e04daec00544000dc004009317400240d3c4400060800af113479080188cc640003e,
  0x85dd5700008c80b4080585b007454835e0337b000621e143c000a088745d00007880205a04b8000a081876f000264800208021a10a9f00807c0800d8b0d1058801a0801345002bdc808206e850004e0803983002fac806e0816f130001e8804e080089f00454c800c08075b5000e5c809c5b98a4000a6257b8001e048f0c000e01b500002e08027b300125480960a54f800865bf1cc037cd81d940014026b3400400208a4001808010930511a48026080028300f370800408000bf08cbf8809c566670001e080413f001644812e081aed30008f880a6086114b00027c8366064920005602ee740012082be050008b0808a0de274004823f3ec001c82bcfc0030248cdc00540800fad00590480560802077020600801e0801f9702e82c802a068290003a0800abd00b274801e080006d02a3c0803e325384003628080800c408193fd0002d0820c,
  0x5f41a800ae0a8274018602e150032a08000b30800133019aed0036587bd0004c080763d003948805a080307107347c800e0661880010080156730eda8806005b1e8001208004450983ac801217dea00048b9e710002a7b49bc002408006fb01f11c802602f0d800220813d0b0001448012080170f0c15c0805030c820000c01ee98000a0800409080046300932501200800293080050b006505000802ea2401783c3774028a080735701baa08046089547100006c81d60c60b8006c080015103c2508078082d65b0000e0803408016f72b993880120800f95009fcc800608002b381dc088050080046300392880482008280018080185500ad088006174a1c00160800043231ff0803c0801ae301a268802608003d13f866c800a080035f0059888066301d7c00ba080075502d588827609b3c400540923d7b00002480800808477000c44800a0800047080bb0800808a53a300002080041358b80062,
  0x8002a54286ac803e161158002ea1601c023405424c00f03af1f400720800af3001e6080242d62b8002c0800035080004f0e6741001e080157d04e424801e080658d00035880d842618800180800167096a48802e02a03c00920aa9d8000c08001d303487080060805123001814801608134290009d8803e343b7400940800035080010f34676500d2b8b2d002880800107011ac0801a1a4a240036080179b0c916080c4080025101a9e880d818a99800202d5678002a0801cf90800148054080016101f244818c1156540204080080514e7cc80ac0a256400560811629001da8800a08001b703f4ec803c04bb4c0048093b34700003c801208b32bb00001880a4159400003008023c9003160805a5c068400be4fcef000669d6a94000c02693400560801021004060817e02271c00264fb6b8025c0800511003ae08006235cbc00260815c730000b880d8,
  0x8003130328a881668869a400cc7559dc000837fcb4004e08001f300b8d8803664e49c001208029e3001ef880d008000a3030318800265c744000c027ea4003608003fb009280804808000111b2a10c03008007f7066a10801602dd5c00140809d3d00053c800401b30c00080886c41000044803a080004903219080441481a80022080840500930c804802868c0086095d2802ca080010110ed3c81b00742e400101f0dc4006608000f101120880a2680b2c0008065344000c0800a3d4847e480100801c81018e3480020cb428000a0502ec001e08025f70014b8803c0800259011e5080480815f91000d80800808008230c9650806008116ab00029080cc01d758046c0800e6b0084c0800ece21a4000a08003d700621080020822e3700094c808208020e30407b880540801445002d608024181488004e08061e10002c4804201d4180072080026b0149ac8018,
  0x8009eb002ce080060810ca9001a54805a0837a210000a08070080011b917ac0801e5dd23c00b408011c302ecec8056080760f0023b0801e8c50e400240d86ec005e080025701893080720a13e0b00000c80240800b93005cc4838ac1e750000818032000a23c4f34020e0800e8f01590080e4075ee800c0034f08009e08040a304d97480720a4a0d900000880463a9b540050021c3400460802a830172208012082892d0007bc802c22d03c00240801981228db4803408017d505b4c48020073774005404f124002208b549f000018803e0800f530c4e7c8006080019102170081020855d3f0002a4801e08003470401c0812c2cc5780018080044305d418800608003f13d604c800608be12d00002080302ca340000a0800cc7009d2c80ba080944b002988812c0801c190035a081aa096047b00002480621f54a800fa082f7d900063c80d808d8b110000848168080393d001ac48002080d5350004108084,
  0x7d616000020966a4000a0813987000348801e65214c00f2133888000c0413f0001e42714400b2080038f00b01080de106b9c00380800329007f6c8048080149f22d50c806002ca8c00521cabb000b408002330073c880080800fa1050bd8802230ba3c009e14b568007605e3a40296080074503bb00809003da20000a6b6d3c0014080a2a900818c806408071ef000804817a080036d2752c8803ed88be4010c2d0624000801c9940004316be40026080156b001eb0804208008510ea76c80600801e4d0007fc8012085bea30000f880a602c4240060080a9d900231c80360800edb02a87080f2080adc300026c81ae12cc30020c0ae2661000008800a7bfe7c025e26bd5800624808740006340b380006080025725ce5c803c0805a6702acc4800c098074006a080786d0199f880ba080c0050013bc803602b5a80074,
  0x90fe8004c081ca470000f080a409d2877000008820483be4000400805189001140801204c68c0020080c919000404806c080121f127db4801e1820f8001028cb18000c08001150101d0819e081230d00054c80bc080349d0698ec80fa207468003204ac6c001c08002bd1b3bf48012080099ba4f658809c080139f2dc570812208018ad2611e4821c0976dc010203545000160801ec1007b2480424afc40006e08010510d53f482820822a2f000b20804602e80c00e6080487900369880424a78d40042068f00004008073c1001c80802a4c721400140fec54000a08000e5011df08102080b2f900339c8048030e9400a80ac9d400660800a310f294080300800df30013e08056080139d00ed5c806a02a4e000624a0ffc01127a8428012208cf9c005a392080003402ecf8012050c808044c08000c70163408006080037761085c800a,
  0x11b25c001eb5ace0000c0802c2303ffe8802a08001b100a64c804e0893e1700002880cc08005998ca800807608000e5055344815e080143b00bfc8802407b050006082c7f000be0885ca3000084804201e4b0006c3c013800e66dcf4c00520807e910068888212080017f03c76c802a080055d01bdd0806008005510338f0800c0db088001208123e9001da4803408000ef08004e102bb25000246a1e8002a77401c002403221c0004080010d71f16c80180802593001d7c803e12c1b800404fa7d800900423a800500df80800ae080cd3f0001fc814a08006070cf838820e1828d400e0080189b00315480ac0992ac01160ac35f100000880f0080010102c27880160548f4006e08009356d3460801008002d701a040800e2d3374004c0800551005ab4803608000a70226208036d271dc001a080010d320f8080be0800095090c84803c36549c001808000fb01308c801a,
  0x1328c4004a08001df010490801008002e30195f080f20800b292ced24803a4eee68007a606ac401d463068c0096105e50001c2300b8001e080355100b64c80d20800a490095e8800c080049d00fb408018080c0d9007b30803008027ef06a9b081aa071ed400200800a9900698c80acd05abc005c080365900078480a608021b30cf6c081760800da300295c8006206db800b40fda20005826211000506e4e500016080277f00300c80260801ca50049b880ca07344c015608006f100e2f88048758868005008002a103e678809a080759d002c9483721b96300072080187f1bf81c801405e594007e0801a2d004538805a046f6400040fd554003001c5b400a80801445310434803008054eb0008c48006080503500057080620826ec700028c80483c7c64003001cf7c001225f0a8003c0804b85006860800c080097701584880de080020b08002f900790d0018,
  0x804291000dd8804c62e9800018a11ff000e6c90b14001608e878001e08039bf040fec8036080008308001cf041b5100ba080027700774c82ca020e38002c2d397000400801139007a1080142cfb480034080026b389c408036080040901fee4803e04d4680096d71cd4013009a94400bca22354000c0800aab00160c8036080595d001570803426a8b8002a0ca9440026a3b9e800123f986c0016080358f000618806e861eec00520a5be8002669cb0c020a603a180012080017b00bc0c807c0800f5b03981c8072121188006002ab580008080655f00776881560801127095b94801e0800137032c20808808097eb000690801e0808db500021c80c097adb4016a08ccfbb00004080cc080103d001f888034080002b0fb04080480800b1b007fb0800c196188003c081d203000c60806823a0b0008208019510112a4804a0801b41003a18803a,
  0x3a327800120a6d05300000c80381709ec000c080d65d00350c803008058ff014f2c8034081e8bf0000b4805028c01c008a0e2be0044808061b50003f0801a12f82c00580800233013494800208018d9007fa8804608095b1005d0c800c081408300177c8020080008b02a824802e080195b032c58801408f0c0016203f01401c60800b8d81d29080060801a11054d1480065db268009e0803119006254802a01ed4800483ecf18004608043e7053ae4801a080041b0046a880b8576d3800080598a8001609d60d500000c801e08003a9080042d009f31007e0800463014a5480065d5f88017c326650018c080049308efa8815c886ac000de08000d3016634805808011fb03fa4483a426267c00280842efb0000b4803c9264cc001e081ad19000708803c08000df18b910802a0805411002994800c08022e500066c80448c006c000c08009a90046fc80120935e00016b8d8bc000e,
  0x224f400020804c1500e650801e38737c0084b0644c00e20800049080006d244cc9009008004930581e880ec1408d000540da5a8004c08045bb00099082c00454d000580800925555d2080500802fdb004c4080040394c8001408094a500083080360cddcc001e02f9c8003c080061f784bd0803408000ad1625888012539ba400660800d8100ef88807208710b70000cc80fe08a434100005882e6932e5c000e734890000a080043f00ce64801e03a8000032080dcdf0004cc800a0800c251a3b38801a060644003408049730021248026080026b00f820804ed0ee5c00220800eb9009fc0802a07ac9400560802fe7005140801e08000e506485c807c080025108002570638ad004e0800ae702fd908242080078d00a1cc80844424bc00a20803cf7023120826a08005b303a054804c781e9c000c88011c0012080021d02b2a8802a0419c4006c0240fc00240800509178014801e,
  0x800ceb00a950801e0810e1700015c8018080066500699c8048080006b080008904c3a5403017741400305664540020211f34001e523eb8000a29955c000c0903e5500002480081dc45c00e808002dd0aef3c803808003010075948018044f2400300800b6501321c809c08002f937965481300817b0f0000fc800c0811389002d54802c025dd4002a0810f61003250806c03506800241ccbd0007e192b5c000a5535c0008c080039700a988803412d44000209e6e00012a1b570c0110080035b014f9c802408001c1047dec80360d4188001206ba7400e820feec00060aa5c8054644235c003e03cb3000480800377009640802e08015050096b4803c46d5d40014082044900010480540f0e5400900800dfd06727c800a0237d800180800137012e28801a64c9e4004c08698230001d4808a05b668000860ecf8003a,
  0x6b1ea4008808019152480c4807808003df01449c800ca903ec0032080050b01cff08016037bfc007808008dd14b38c806e08075fb011c6880780800c2f004f4880120800493096bb4802e080008b2e714880360811ec00847d1bac00bc17d71c001e52f72000de209b240006b19fb800641702500054080f5fb00022880440800b9b0141a08516802c0c028e082b89d00095880600818afd000128800478fdb000ced03924003008060bf00635c8016080170f0cf85880183640f8000c0574e0000c080bd95002da8801204275c003c08033eb000b0480120800137023b988006081afa7001104803015b7840012049cc8002a087e9dd000024800852588c002a0804a450020c080162126940030026334005a080ebed000c0080320bebf51000004804e080055d00eb0080b4025558003608011a13e3c8c82fe030930057808e1c00058,
  0x80aced004fd8809608009070086ec801801e5cc0004080b477000174801e08f0d31000018802c4bfbb0000608012cd1aca1c803c4c346c004802fb8400d60809aeb0086d08032ba149c00cc678104004c087875700009c818208068d1016cd881240c051001f4037dc8001208014bd1073cc80160838e99000108802408011a1007d108050080085900aa30807e080139311acf480dc05655c00a40828c400160ceec80084080149f00696080e6080395b043b1c808e0800301092238812608264f100024c80060800167cce9a080620800f95003dfc800a0801c4511ad08801a0801003008ddc80b87a811c00200991fc001c080024b00b85c804409effc017a0805e490015b08276080730d006ee482866a44180030022cc8001a03784c00900804bcb000efc80dc02a87c00121d7e28002008029a7003b188010096318006e0d3ce4000608018df001820805a,
  0x80011b9426bc8018863c4401483f58a4000c08008e900cf2480027e33e800540801813004a30800c08169d300093881f614c5ec01e808d730300001480760ab3f001dc080061701b488801c080642700264080140a2c980006081126100025c801608000832e2de08012085e2cb000054800e4853e00030080015b461cc080a070da00000c08004078de538806604c6ec0050c7bb44004c08000df0800241045bdd00a8080011501a94c81461fab28002208006559aadb4802c08008a5007b7c80304f836400340801f85000ffc804208001cf080025100a0e1010803603004c209702c0020186454000c086dcdf000044801c07e15c006e153ee0008808048970227d0804a08006d32fddb4801603ef10002c08001a3031fb880220801afb00a29c80a86081b400d20800089024540804403579800189283d8004e080cee300071c801c055be400a413247c0012,
  0x8013bb0699b880400b437800860806b7500069480100667a40098080025708003f5007b35001e08006d3025760800a085129900012c805a051c48000e0803a630178dc80040801369004644805a08000c50978c0800e0809cbb00046480a6080139f139d5880200800161cb91e8807609c6cc0036235ec0000c529b18003c0800d2b056f70801a080156500337c8142080808d000288804808003550957788042142bfc000208003a90ac06080c00800d0102efa0805e0a3b3e100000c800208004490046a081c602012405d608000652d3e28804808000bf03ed78800802b80800241000011cf5e008006080a5cb001a2c8066c010a8005a080025912469c801c0813b2900102c80120894d8001ed01a6c0006081a023001050801a462ae4000a080510d00043880201d68d8001e080489b000404804c083b29900015c80660800007381378800214c95c000c04790c01a408008e102e65480fa4b471001ee,
  0x82f07700036c802408008f9587d8480480bbe3c000608001a3012348808c2fa010000a03a824001806ba9c00788e9fbc0024d788e4002a1851000012086b63b00009c80d45dac6400842d953c002e08002dd45c870803e08029c30155548016658c08000c297990003c0827c6500013880260802ed30005ec8058042e6400de080385f0191a0836832d7d000d80800b93003520804815d390003a0311dc00300a2e3f100000c80244b6204006c0801df5043a0480741586a402262c58d800021dceb400040e1d8c000e0809539004780800402c02800146bc3b0009480da680036ca5f84001a0983efb0000288046909174005408002c5080092f00543d00082598f4001c0800137a57ecc806e1f9a50004008018ad017130800808866001925cae9c05321a584800060800df31afa54804a,
  0x198bbc00b40e5234000a086688004a08081530001fc808801b9fc001408034e1005c54803437c4f4002a08019790016b0801a080446f00d36c816c036924004204428003f80802bf301d2708088080010d7a058080f80dfcd000cc023a580076028c44002072500c00a00800fd1064344804408015491faa04800c1491940082080341b06bdd880084186d8000a0cc2f4003e04bbf8001c0577b000180748200012bb815c001a080130d0158f8804c0809397003c9080cc080006d1872a880aa0813b6b002464803c080032b08004b1004ba5004603510005f6711a94006c08018c700280480580b19cc003c2fb94400080801c550879948124080bcf30006cc800e7e9b6000125f6bac000a080079f028ae8800c271290006008002c508002ef00e791003002b830000c3125b8005008018b305edf880160aa22c00c0,
  0xb257b4003c08001af05e4d4800c143654002e0806e3b000408800c080002f11b020802608004bd1e7414800408fab8300005480380a966c010008007ed002b8c81ca01d45801c2653e1c001c0803f7900693c803208006650f638880ee08000e31b999c803c080149f16da24801411095c010041cb2c001e08018d111241081160785240010080025714ba4c809c0800ae71081ec80420849745000078806821161800a60800859004344805008297b50000dc80340814e4900192c806e0a3e88010218626c0034081a4f1000354803e020c0000040800b932bba9880200898280058080013d03b56880721412040012080002b08ca00819e08000e90117b4816e080005908002771d4229028489ae2000f608002c571c6a4808a080037708006b9004ea100520c6534012031fa7c0006132b10004e66a25400c81dd2b40066ae1a6800100800c951711c8801208026ad0d53e48050,
  0x80285b056210800408001df080026b084859008c1ca1700088080010d014ee08042b4af5c0024d132ec003604b0a8001a080075700538480340800407016b548006084be2f0001808038b6f950002e08003a90106bc8032727f9000168152bc002a04d430004208000a308c60480020859afd00005880460800c2500123c803c08029ab0008f48044080152501fa2c801c4bacec00846afc5c004a081830b00018880ba0852595000104801601f728001e080008b02d0e48026080371b0035c0800a2095a40044080a723000724800a033c300006053c94006c9bc7b4033e08090fd0002b0807608043c703b57480320a582000d008004690cf24081560803b9b04725c8066080041b011c2880061c272c004a0262d80024103120001e280444004606ead800b401aeb002be1a7a5c003e1bfc58000c0f3e2000181091500066,
  0x8b8685000090805a08eae3300006c805416a8d400ba17190000240bf56800980a4db8003c4d9b100028080493d000fc0809cc204d800500800d1300c4488028059a48002a08015d700387c80cc08002391596fc808608023330607a080ae42d12c00060f81e8001803e608012408008ef0033c0801a0800edb00b0548028080004f4a660485cc11e67c001056598c000e01f4a8000401fda0008c1465e800540811c030001a080584efcf00008355ea000221af04c0048047514006e0800d8702c2108040436dd0000602de1c00241f2ad4002a0801e9502a2b88060080c5ef005a188054057f60001e0800949003c6c805a080016108001f304a0d10024080015d0caf68801405c9c0003c3da318002208006d901c7348030080038f91b23480081ebb9c007eb282a8003c1cd2a0048c26094803fc,
  0x80015d08001d3012ccd007e0c7e18007846e0a800560800337b5430c802a0805bd50030088094056d60007a858f4c0096067900003c145928001608027770aa904801414533c007808001f71e497c802210830001403f1480005e053a6c00060819895000a3880680802da90053a8802807f2180026034db4005a0ee13800b8080095901b318808a03192c00da10f3600172080b9630005dc80c2c173c8001c0390c000b608662f90001e481d206bdf000020800133080023b0428e500160812a99000480802c3a9a6800ba0221440150d529740018080c613000374800408000f1080034700ff8500782c8bcc00380800269037e34801e1ff3c0003a88aafc00a80449940002080010714f648803c075500001635ab940018080ffc7000264816e31cfc8037a0800bb900352c8012a989b0003a0800841007f448036,
  0x80a7ab000b40805a06f39c00140a9ccc000408008c30d04c4801e08011fb0058e0801a02a7c4008e08017cb03387080ce080267b0051ac841e08c54670000188024080337f001410800201b38c0078166034002a0a1ac8000c665db000060800abd00b8248004226494001a9e28980028080146f003a98802c41c7e000ba3653bc00ac5992ec00da180000b9e4da0808a080fc9b00011c808e08000473c1d10802003bbd001320800959021f9480183bf30c002e0800107011700800292282c002a080123700399880460804705006e4c802449d9f400482540f400664236a8004802b938009004b138003e780e2401200804a8f00acf4819c685bb40012047bb00018086580002403d0980006080358f02d6e480c81d8c54002e081cbd90003c0821c0801f490e28d881d60800655670f348084a827340010,
  0x100f14041c1951f4002804b5dc000c0800d69007bcc80121748a00054080950500064880cc08f220002c7cfbf8001e0408d40012080821f000208808e0980c400080800eb7001784808408717a90001c4807608019490e4c7880080800eed2426688066080a24300148c800408089db00767480126437400024080d033001218800e080139306a7ec80060800883025150806a08027a700075c8024080075179c32c800e0ae25f9000008807c7fd9a0000c0800e7d012138800c080008302b650803803bf00000608001cf017efc808a3ae320009c0d1c080180080257305475880ee080158f01244481260803c29000480840408006d9b75e488094080b9f90004b0803e0819b3d0005a4802833a5fc000809b9c73000014804808fb1c00161a185800cc908ca0001e062a5400563193e800960366f4004203a2280004080300d000a80803827b0f00028,
  0x8024670078f8801e1c6424001e086db8b000080801e083055300009480d20800c2502326080a8080e545005b9081bc0802069000ba881780ae1c8002c1581d000048224f8000608c067d00002480123c6ac8003202f1a400160802303029268801403eb600010080009d0c648080120800a3945bb1480183462e4001a0802f4d0040b881800ae8113000008811444d850001633e1cc0012026280003c027be80068a1d18800ca0800b5d00a4f4829a081efdf0002d0815608ba8630000248080056eb400180800be90025cc801e0800ac1248f088058080115f2fe6c880480807b9b000948801a08b5cc1000014801208007db430540802408044ad008ed8801c0800a93002f40803002e4a000ea0438e400f8082c3470001e4802a10464800cc0a5719500001080040801169001578804208051a30093848086080042500ec7880ba08080cb00cf4c80c008000b508000fb67c7bd00d0080002b61c13480f0,
  0x1bb444001e0ed6e8005a026fd40036080262909d89880ba08012bf422da480c0314e5400161ce318002c082f4050000b08016080006d08000bf06d68d0012b4eca0005a69d3ec005a0f0378004a54467c004cd29c3c001a0b8198000608446e90001f48016080074b002820801208008e108a87c80300803ca7000714808c082d9f70000f485a6081374b00083881c04db33801522c16a400823808b00020034b50000a083054b000174800c0806ae1000f6c80062bbc18001405537000940804aed0008b880240800257cf1680804402b438001e1f021c003c0805cdd000a1c802402965c0028a2cce4000608008bf0141608056027664003408000fb013bfc8314080010f058ad4800a08029e900069080ae080878f005094806e080136d008f78814855eeb800240615c00014080185500116880540b3170001004c410002c,
  0x9d743c00480800a930b412c8062080d169004460802e08026270051e4803608005f3032e68806633a02c0050060c34000c08020c5000cdc800c02698c0078080036d00b4c4803a6ab618005a6b7804008a0de210006699983401e208003a108004a90065c10672089110300002c8018081d36b0000c4804601a160005a231b340032080336700d8c88054080064d002ae08030080016100b680800a080038b58122c80027a3f18001008091c10040088014080020b4bf8e08028080151f08fc1080680800313009d0080b208013433355a4800c0831fbd000084801208002b3049020801402483800169399e40038a79ad40010133164001a050de8000a083c5db00003c803c080001f0cd2e4800e26c360005e3116ac00a40832a3100030480ca0804751002898801e08039910008dc8062033728013808017770085d8811e08ee4ed00003c80542250cc0288080071f00621c8170,
  0x80022300aec880460807a59000a2c8014926be401260801343007a18802e0809247003fcc8008080048b00d3e48042080637d009bf8800cb313200028080015d08002090101d1002008000e5034f7080062e44ac0066024ce80064892830010208000e3080017b01346504ac08003c7a338048154080042d00510c801a04a85800520801cf3000b4c80021194b0003008006230f6bb0801e0e7b2c00464af598002605d28c00c63977f000361d8e9400a20879517000020804c080010108002590660a9001208001b7080089f00bb2d00142a544c0010080118103966c801855ab5c000e080033dca53d0803c103e3800060800e711525c480220204d800de080024b06ee44808608002c5007100813c0824d550000d8817a02b88402003e78fc024c0806f1f000e5c80b4076a44000a08001cd58248080620804ab1001324801c21018c00c2265300009c0801c190030c8800641fa1c0004,
  0x80010f080022305a371004076cad000080ab260000608412930000bc804c08008330cf4bc807408013d9037d5c80a00800679d5e5bc802c32930c00182d0934002e08004250fa470803c0802b690021d88008325448008e08095cf00174c80260801837038ec08042082655b00005c807e08000830f9ac080180800d011e0fd0802a080089b0073dc805e415e0004f404604802823038cc00a60806485000258804e0bcf9400501b89e4000a08010a503763880380807e6b0004e8802e080005908001d3129ef5003204ab78002a281c74000a88c4a000123cd32c008002f1f4001e0218800016086fbef00003c800c18048c00420a4c88003c080732b001d40802008000f1bd380080360800a3d017ca4808a082b9370000808082083b5df00039c81860803497049230810e1b779404ec08010c11248cc804208002f90495a8801e4553f400c80b3b0c00160800ad9038400802c,
  0x3a55a4048008005d5398c4480e404c0c4005e423840006623c55c00240d44cc00a2808de800260f008c000408009490e4abc8050037f9c004608041e7000b58802c01bcd0003608010030322fc8016080585501c698800618dfbc0020080983b000184801608050770130808012080afb700572480080800e7d00add4802a0811d3b000178805808008c3009768809008020c500ce888008080501b0080d8801008016e1003c48802008003cb35bda880be1048d4003605d0f00090080004f08006b903d7d10060080283104c5f0807e08003011cc4c483cc08005ad0608f481f2080001d08000ef097f690002080160901d71c807e080026901fc1880fc038680010e02e25c003002e56400100864a5d000054800e0801ad50c95f8807cbe5390001a08008f50ccb2480220812dc10001c88012081ad31000dd480b60d0648001606c38400122274d800240825079000990801e0c4dac0002,
  0x800dfd03a7d0804208026b300d67480540449c40042080003b6d9200835a080006708004a903c9e500fc129fe40026082ab3b0000f8804668abf402760800b47234390817418da58005408006bb42480080180800b1b001a10800e0ba01400309398ec0016086bf8003c08143cb00015080620807211002d64802a0a2068001e34d69c00280805aa1008f64807a081531d000368801e080b04b00a2648030c6ad6c00a0a246a4014c084aa6b00003480ba0803e8105b9f080e410f20802c291dd2400680f17ec004c09bbbc006210f618019c08001df009a8080c6080f91d00066c80240800ce5022584803e100310003a0803bad029a6c801a02cd9800540801615007a2080040802813008b68807ed32b04000c08dcfc001408085630001cc802a041e480060080433300d6e880d802ddb8014a2cd2bc0022080016101cb00809c0800aa902ec3880c2,
  0x80175d003fe880e847284800388f5fb8003686e9cc001601c26000143a0f78005406cb3000f60802ba9000a04804e080689f006c28802e080da5f001b8480180801b051c623c805603dd3000b80883e930001208012084e7090000b4805c08004fd0780f4804c080208901061480549c99cc004e080098f0137b880fc080045d021e1080200838f3f00011081ae080028d080031d01a065023624876800a8ad1fc8000c0816c03002440801c080112d011ce8805c0803aa903c2308004080654b0014e8803601d82c00904a1c54016a303508001008008690053e880782ea7480008080035511af388090298258006c083cffd00005080ac214908009c0800d2d022440829008010a51c0b20800612cd8400a207621000c606610c00168f308800260800115030124803608020110029208036dbcecc004c7f8684001427c2b400460800989001f38803c,
  0x8001251d04788018080010d08001f3019549003208000ef0475fc804218aa3000040801a7b00bc5880142fbdc0003c08129070041488004080043f08005570078c1001201b0e40018050544006e4838b0003612ad5c006408161230004d4800204a2b8003abd924c03a4080649f008b24809a7c6128004e081242d000dbc8008080899b000d0c80f0080003b1e404c81ae080001708000250b6d01019e08001dfa963448024080184d018d44800801a654002490d63c0018080317f0011ec807208000bf0191f0800c080064703d3a8801c080092f0042c080d208000533a8a8c807a08011d1007da8800a0e181c001e080068300b95880600801feb025d28806e08231250002bc805e1f398000320802ccf0011b4806013e4e400280d0df40044080074b2fa4948054034754010e08010870039408016080585d00237c8050080002f08005510eabfd006a08000bf08000c10aeba1010e080010d22b99c84281233340024080c775000334805a,
  0x80051bcf6b60800a08199ff000744803e7ccb70000a0803631004e24808a462fa8007208032ad00081c8140080017f4b772c803c080acab0002848090080038f00af0c84e408057a9029cac8012080041b4c8900800c0803fcd0250f8802a08d1cf500002480060800bc30015d8802a249b04003e0804d3300735880120493f400dc08021af03dfa48020080be5d000b0c808a08fc7800be081c3c900012c8252080011b02ed28803808001bb0110a8803c08617b3000280800c0256b8000657287c001808031ed00b96c80120804193000de8803408017d5224ee0806e48ade4004608004c1004cc8801a08015bb143f24804608001d3016c08807808001a3b46a08803c0801723001230805408000c1080010109b44901d40729c000e00800061030b00804e08a8f2900002c812c080082300c46c800a080676f001b48809c5130c0001a1a20e400fa080486d0095e882423c43ac00466b6d78007e08106bd0002f4801a081c2650005a88028,
  0x2db748002a093320500002481b008020fb017bd4818008013570142d48032283b20004614979c0128777ecc00a85503640048204304002815591c00067c14d80018288018000608001a57f5c9c80183fdfd400320800eb7003808806c789fe0004e08064a3014e24802a0800287007e70801014d330008c076dd800880a2e58003208202af00025c808a084840d000490803a08448f100003c84821ca7080268080048b077cb8802a08c249b00009c80125a6f900044082fb63000188807e3362a4000408033a106b484800e08407110001d8800608068c002e0800067367aa0808008735df000020800a126aa4000c383fac000e1d2aa8000408002810d77f08030179670005c0800dc7001a7880343000003855090808006a2500028732d8000f6080901700084c802c0848d670001648028214494001a08027370cd198800c,
  0x8028d901ca1080d801dc40004a09166405ec080131900396c802c0851467000034800408002d73a3c8c805cd634cc001eb08880001e12f19c001c03213c00060801e95001800801208034e100044480b40803d7b00bc648012062250002c0a22067000008811408006a166fdf080c0469a900024081daa3000998800c0879bdd0000508094080154101ad7880240800071080017b022081003008024b500a4a081220bfbae9000004812035008401020800517006a288430080002f080018d333499002086712800940816cc70000f0800e01f2c400060803299059b28803008000b30645e88004080db230063c0800c0805cf9004368803608014e711d5c4809c0801fd300e1fc80900800ae700a89c809c3c9ce40026410360000c081993900027880640800035133200801226994c00260adc5000a80802719011d40802e08008f90019bc8072080bf71007b00800608b57d100009c801a197440005408076c3004c788010,
  0x8556ed000220800c097db27000028805808089cf001a888054038b50004e095664006c07b5c4002006025c001c080397d002d9c805a08001c9bbe7b0803c0800a7b59fce8807a0800907003f3480120801b6b01154080420adf6c0022d9b5280024074610003c0d3fc8002c86cf2000524918bc004806108c00620800161088978817e0807b1700051c82180802f1103b2648310080824300da04804e14eb000036025b24006042e7e400300558b4010808001df03060c801211274000020b894fd000004803c2b166c0070143ff40050082332d00037c800a0800f6732c55080da084f1930000d480060a632d5000010806608001cf87da0c80c01ad964004e083a7a70000c8801208001b108002e7010f25002a0800abd001810805e04cee400901ec3fc00140c44cc00ae234e3000282e76a000a20828f630002ac801a0800e2f06f9c8807c,
  0x60ea140030080135d02526480c00801a870595248186080004f08008330354090018a73588001c0800ceb008850802a026b440018080c0b500060c800c080230b0006cc8008080085d58ad1480060efb88000a08009e32eea5c809c08008533ba27c802c080003d04065480b22cb65003440827abd000098825008050530037c88098082cff50001a8806608001750a1e0c80c608013910029c080fc080e053000d888022215c34000243d50000584d72100060151b9000060801525002db4802a0800a61102330801abdbd64005e0826db9000fc08098081df890001d080100827f35000690803c08003c7241c3881920800c8328fe6c81c42bdd94002208000c50800755018109000ed00684004608006fd15ee20800202093c007c7ee844001e080083f001e488054082c5690009008030080109304362082fc08002a508b048822e01beec001676c3e000060659640062caec1000421fbf340036,
  0x81047b0007848018104d04004659ac7800c0200000d3d1118804401c060006a0fa28402ae0800aa9003ef0823a0815aa5001b048006081805300073081022e0cf4000c080315d00620c8058054834002a40eed0001e47cfac00320802b130009b0805a080007f1e880482260800035050910803c080329f0117d88030799c98003808033a107ede880582e81f8003828671800bea7c0ac00380374bc001c0808a790016a48050bf0fb400580800d790029048018082a3850000e4819e0801b6514ffe88014406b80004c0a8bb801520ce83405380f654c003829a53c0006780a28000a57c0240032080048b00d52080a00843a510001e0801210869c00420800e7d014538803003ba480008080094300831880720691dc005406b894003c026b84003408052db0263f4801404d60c005e05cf88001a,
  0x357e40098078ebc00c620b5c800520807e350036cc81b60829f1700022880501c5cf8002a0593740018080037700a78484780e433c00420800abd0030608018080c27d000450802009a870004e0802755000c64801203949000043d7c8800a42832e0000608003370219ec803c09fddc00222a4548001e0810051003b348006080312700423080ae037fa40018127824010a07add000520802acd005dfc809008002a108002e7007fa5005608003051c4bc080c0084877f00004081563530ec02764d7a5800300230d800066094dc002ecfa86000420800a6773350c800c080016114681480840571ec00264de2b000c408003df003ee8804876cc08005a081893d0024cc802c080177b1de7bc80c6037ac0003408031f702cc8881c8080008b03c8e88032080a5dd00058c8082a9bd200002080026b014ef480161635900086,
  0x801a4d110718802a0c555c0042cc4a7000022f09bc01c0080221b00f294863e0407f000d8080101f00c1a08024080074f0557f88016031e54002006d21c000a08000951e2cb8802608996cb000044801c0801079001cd4804a02354000100809a7f0081608012080025101abec802408015bb264d5c8018085eee5000084804804338c00360fd698000e4624c40084082427b00026c80780742ac0174080303700157480460800097038a00800c4646e800240801a171f69e080180800c7724525080320803437076d0c812a1ab84801d42049f0036608040df01c23c808609eda9f0000088060080058f4032888028b95ed80002103004003a0802135077790801208039cd00762c801808003df1099d4805a0882d8001ebb05b40038080115f014b4c8088080931f0001ec80324d8288007808008cb003b688072080134900ce9c804804a98400180846dc0058,
  0x2d375001100461f000a80800eb7090560816c080890b0027a88078c053b80024c2bf5000e608008bf030e6c802a0805e9f00647080961505fc013237c1e000660faf3c002808003d708005fb004e0d002c08120a9000b14813e0801499105370803408003a10368b88068080051b008be8801e0801ca300145c804c08011a5003564801808214ff00006c808608014710188388034080033503f3c0812002bc80007e080277700faec812c0dcf2c00ae080fa070019b08170bc165000b408007e11f862882e2184774004c080170f000a74802408168490001a48018121284000819de64000c0808d5b00101c800a387c1800440801edd06cb5080d2023edc001e02fc30008e08001071ff47c80ba08008ad002580801808008e1073e90801e080490d009e1c8032080136719b890802408023950e6a288096080080f2611dc8012031b580018049678001c08000a7067c50801208b4640072,
  0x816a5900035881ea085996900027c81520807d390002b081c008010fd0626108032082ef5700008c800c080097701510c801c08002410062ac80020768c80034039bd0000804f7c0001e0c7c4c00300f323c001ed7c37801484c318800147577b000820c522c011c080329f01798c800a080085f005a608098080007f080020917b491004c08012d10134e8800c080002b0800125069301013e82aab400980815fc0094080011b0995ac800e161470005ab22f44005a081482b00017880780803d3700f268809c08000b513c18080760800a21362544805c081e67f000604842405f94c0002080623b000590800c07a12800589aedc8000c08007c3005e5080120a0c1400200fa7ec00f6080010d01ee6080340358980030080983b000ac880261d177c00c40257ac00a80813dc5001b84803c08000df080033d043d7d0080d6fde4002a080072716f7a880700810ba9000408809c,
  0x47d3d8001e1ec0cc0054084814f0000e4803208001d37e0bc0807809a9ec7000010800c08001eb01eb68805a080128f11303c809008009c7001c1c800403de8400180800df316c47c8026080006d08001991d61e1001c080041b04720884ac08110870010f0832a9e9624001236e468006408000ef09159080060800c770023048032cdaf2000360801fe106c8d480b40803e3303effc800c080025902f87c800619610800be121ac4000c08005b3006b04800208030790019d080e2080085104365c800e080150001c08003fb0657a880a8d1062800024d04bc00160802c81012588800808002e3007318801c0801139003ed0800c0817deb000108808a0800191011b5c80441e7c3c001e08006fb002740800c08032cf0139e88028084e91f000078803c02bb6000121d594401b204b1d80070080031d007668824224b86c002e0804e1d0055f8800c080a309000f0080440a5d28006a0809bb1002e8c815e,
  0x81c46f0000a08034a1dac80044080215b0e2630827a080136900dc2c801208004d50125b8803857123800421d738c001c0c6f240006180001327eee0800c54715800fe08006f700653c8028088a85d000024802408116a1000d5c8084080b37d00314481d608024190061c081ceb65ab401a41338bc0028572094009e082fb0d00007080e40800481029a688126c92b34000a0215880018081afc5000a088006099fcc001e0801ff3001c5080f608004ff00459c8030031ddc004816ce84002608023f90077988048078e3800e808000b5080010d0337f9006e0928d5f00002c80ee0ebb9005661cb5bc0006528448002e07566c001a082bc2b00011880c008c108000659bda4000408000974b804c802001c1e4002e08028490065b881400801115014ed880580800e4b0111d8802406a9200030080116f0f8580806e184004001e11d7280070,
  0x5998000160800d03001eb4800e08069bb0006e880040800a9f001e30802c0800443034c58805208024d700aee4805408367570006e4804a69e918002808009ad00b7d8809c8de25000a403e938003a392934002045b48c024a08013ff029a6080420803d43028a04802c08161b30005fc81ea0805b0f00075080c20801da709737c838a280aa800240717d00046080051100caa48006080314b001c988026080015b02f93c80420865585000058806a3d881c001408011c302a404801608013eb098640803c06b178000c0801777003ff080240801c19000d98800e08378d1000784801223dbc800947d7a80002a082738900009c80489278c400780804417000594806e0ad99000be69d77c01820800557023f50819c0856b150001c88006080d603002ebc80860801b23006800800a0803b7104bcfc806e16ff70000c0800b6f003518801e742fc400760e6790005c080b569009b18809c,
  0x8010f3094ac481d008385cf00005c80160809d15000a80805a08005a701a22c801a0800d8d0ad9f8800a3c6054000c0ce724001a0bb678000a08a6fc005a08000ad08000b502fc7100140c4c28004208037070008a48012919b20001c080204d0970688018080045d06cbb8806e21a5dc006a969c18004408012df1cbe00804c0801ad5005478835c0801a2d066ef081008f92b0003214f21c001845e6e4002443187c00480802f2700149c806a081065100015080ae02dbc400120801f51089850805a08178d5000294801e080002f070800805412eb08000603d9140048080e0030026f4834e08004eb005b20800c3801a8000e0817fcb0000bc80361c2680004208233b70007cc804247fba8010e05ef4c04f60801a7b158970801808008f9012e408018080024b007590800201dc54005401cd3c0004080125f103cbc800c01a9dc000c0282240056,
  0x80044f032364804ea27068006623721c001a0821deb000118801c08000c1160290804808027ef001680813e1bef6401740950c4002a027f7800083e6638000408000a3080062f01695100da0817371001664808e0819df90002a080e0080018d0539e080ca0815ffb000d5c80a422583c0012080483d00c560802808002cf06c9f0801e080e915000414800603f978000201ff540070081f3b100024c806c4e04bc002608022bd10df80801608009a365c37c801e0801d390008e8804e090e6df00002480202df71c017e082a97900024080da08011a1001e8c801e42f310001e02bdcc0034062c1c00245369f4007a082e8a9000050803c028168005808005cf5a4cf88018120918006c32c940000208a04d700005c809608007c3004f308058080abb90010e08014080031d055e88800a0802c0f00f924839208014e700880080180763f0004693221401b82bec440244,
  0x80081500620481140c4c5c039c08000fb027264801a08012c1031ba0800c06693800dc08006f7118ef083e00800b99005ab080300c02300012080086900411480520803b0301a6e880660800a6f03b79c80185c8ac4000269ca580036059e54001e046700001c08b16710000a8801208000ad080017501ca35002625b3e8004208003f10bdfac80240805ebb00116c801e0800c5b01b8f0803c080f47f000398806c0800469494000817e22743c009e0816e43000428819608034690200dc8026cf23900058202560001e0801669000c6c80c026888400140801da5022bac8028533994000808000e517375c80a8572c740064080a5a7001ecc834a08010b107e3108162080602300046480a808001510243dc80fc04149400a80bedb7b000004803a080015d017520803c07c998000e03395c004212248800162352cc009697071002301fa710000608034af00070c8010,
  0x7338c0006080f8270001e080840800e7103280880300802ce90959e8800c0800e1d004c20819a2ff00c01cc0810b7d00015c800c08009d90040a48014029594001819a9b4000a229b9000320822ddb0000748028081bfb5000084801a3b5c8800042659e00020080062f020620808201ac34003008007e119740c802a1b4ba8006e080e50700049c811a0802527073a0881920801b4f01217c803c0c82bc1000004811405c3140346083c4310000a880180800a85005568804e0c231c001e38478000180800ffd024cf08162080238f003e7c80a2080040f019a2880440800b47325240806acc88440008080015d0dc2a4802a080079d0191d88076080055d440784803c1000053080007f07994500021341200046080307100eab4807804ff140018080468d006ef48002072830000a1ccb5400544071cc001a06ec80008a4107ac000a2a30d800e008b6a80052,
  0x442540018080016f06688480100228b40012cea468000c022aa0005a93df44046a6024b801d408007f7005a10801601ddfc000608014e7017e08800c050a600042082e1a10002c48084081e61100021c802a0800c890027c08002044bfc003a08e482300001880a8cafa5800d21e42cc0008102c4c007007fb0c00141318fc002a422b1800c40c05a0001a0842ca10001348058064a4c0006063450009608013eb0017048006080007f08000a70212b9000e0800a9f5a2aa4801632a2d000127a6cac000208021a1000a28801208013af001ea4800a0823b000060809fe500c2348056745e28001c0481e0009608102f50046d4804208002b30396f0801202618400de0807a7d00093080620800623008164819808d5ec500001483f0080059f173c448028080010f01a64c80060801073000de080380228d0001c08003e500cfd88006,
  0x81bbef000c08802a10f4540052084eabd000030803c0809cd900055880380800a57001978800a0804d9b01629c803e4b38f80084083480b00083080100211b0004a080b8210013ac80960991f4d000010802408003ad0800805004c1900be07254c001208051f50012a8800206a0040004094af9d00000c8062080024108002dd00a5390070083dc99000108807808077e90043c8800e08093ef000a1c80160907e000f0080004708002e3241801006e08035e700233c8058080042700c264839808083330009dc81321e02e0006401def8002408093e50002d080cc0800065c2fef8809c080044f07e900805c821ee8029a9a12fc000a0801dd70165008002ca5e54001e080080f635740804808061870033b0800c080039702ec28803a29cea400420800035275ca08024aa3ec8004270b9e40068177acc000408a63c001a0e0c080028080e7170001c8803c080044300f4808012643d4c00780297cc0020,
  0x802b330008c080040808b910003a8801408011fb0ba110801c0800ac1c52ea880e6027eec0052036438000e04655c000c080008b08000970256ad005a080e749002f8080b808008a5002f1080cc0e3448001a07b44c004e04d7c8000c0575900006080184d0dd93c801c020a3c00c8080153d0986bc825859b8bc004c081bae5001dac81220219b00168035f60004008005bf0b6220800c08000ef0313f8806c08023ef000d5080240800a1300b23880423012cc0002080276b004460800ac598bc00480800805001efc80724b3bb80014d8f1f00006c2ece4007c0834e9b00063c80ce1a3e90000a0800d4f0014c48132504c1800ae0803c430013d4815021960c00300cdd1c000e08057d1005b60802e03cd74003808005090049948006019f78001c08003b90742508092080061f22b344800a08074ab00463880684a96c805700800bf501475880f0,
  0x943f7b0000208114080098f002488816c080753d002ca0809209bad40004081e42500045c80926126b0001e0fc9dc03fc0ba04400045b9224000c03b8a400500ff5ec00300802159001d0c8012043fa8000a08002590ce52c8036049fc8004409d370012ab555f4002001e9dc0046080166f00693080300ce6d00054080615700d99880185339b8000c0484e0006808093d701177080d22430dc015c10e8bc01de0800757019fc8804ecab5040014301e04000a07542000200800f5313eb6080480801e0701b0108070080096b04653080420807a9f000b7c80f008000a727f3e4835006422c0004080085f1a892c80e4228bac00269d3990009a0800f2901601480140daa8c000c8f31dc0024065c84009a08045770098a083321bd12400b21be0b800440803fad01097080166ff2ac0032,
  0x4432440350080048b005c6c8156a6fcf000160801d39010cbc801207a6a0000642e6c400ae8969e800240800ed54e777080ba080c9bf0011648132a709b800de5439fc00560800287007330801e08004cf007e1c80060a8e24b000008804c080060d00e0108002080002512a99c80342aae0c00128c6ac0009e080cde700076c801e04f7680022b3ef8c006008016930010a48008095e9c500002c805a08001f73fd1008018080170f0a7770800a6cb21400ba086f2ad00004881621124f4041c0801fe70011b480a80c5ec402dc0872d4b000034806060aaa40004080547101653c802403ac8c0014080373f0143fc8030021cac004075f12c002603cfa00046080003d06faa4804408046cf004ffc804808001f3016634800c08024bb0a1534806a080166911b47080060801fe1004ddc80240809a1b00030c804e0800655745f2080d8c7e8d0009604b8040152,
  0x8000c11e866c813c0800823002f7c81f40802e2500ac64823432ab9c0076080087100aa28802008004cf7aea7880240800e4b0c1a6080280800d0f03b070801a0800fa700c11c801c6583a4000608007eb001e48801e7e2f64000e0800347005fc080c00801169133ac0801c0802285017bf8805a1c770c00b0d6528c014e24eb08003c08007e100f12081c4725fa8016c695880001496503800700801763000ac88066367ac402d2334dc8001208015290057d480fa0377100048853aa0001a0800d8500413c80400553a4001a080da1d000b6880400801e0b0735488074080340f00055080c602896c00960800e9b01a27880c0080142f022268800408001f308004b101a7f1001808633eb0001208006097b18d00000c807470dc44000c26b67c00ca28110000240264a8005408040db01cd70808608018550deefc80602a4c5400d8080061f00274c8072032e90003a,
  0x339f74001208033f1007648801c08000ad0630008036080009588f2cc800c37d8bc0150080024b0a1b44801e08197e10005a0801e047b4400aad133f0000c083c3a1000088802a31ad2c001008a24250000b48078059ed4000e080027711d4a88006719d64003608005d107a500803616dbfc005208007cf83883080840802b7b002388810a36dc6c04d8547d04002a080008b01aa90802008016090085f080a8a380400102080a057005f2c801008046c702fe44801e2690a00044087581b00006880940800a313619b080140fcf5800540803be10289a080c608001fd22acfc803c06cfdc001608196ed000090801206132c0078082127700108c80080524cc00f44d3754001803621c007a080045d353e008028a230f0003608005e70e2c8c80900800de53c465c80664ecd98005c024ce000581565d0007813bf00008615c5bc006c,
  0x80006b58a9b880301c1448004a2fcf14008208016f7025680802c1b0608003c0809a6100025083060800eb1001b3480840bbf64003a08000610800233053c590030080103f018df880540802a9d0a2ba080e035bde00034649308003010d56800540bc910001e0d9fa4005602c4380004322b0000120800a211c389c800808016152a8aa4807008dedc002a0800c2f004b18803802141800c0080078d04ddc8805a06bc9c002201fd7000ae08000e9026a6c801e0803aa5014dd8801805b9f8000c964170002c0f4ac80004080748d0019b0802a172614001808001cf025a34800e0906cf900001080641e0b88004e08000491587cc80081b10e4004011fde4004208004430222d8800e03628c00703d3bfc06c008029ed000c0c807a08007e107f2c880100800ceb267708801ed28cdc00620800f4d0019a880340ba7200002,
  0x293700002697db4003c0800e6b00260c80720aa3b00094098a7a50000188078069b2800020878c6b000044806c6ab9bc001202eb58004e377674002a08000710476a880120802c41017e7c8240306c440046a70ec8006c27be2000921105fc005e646800004212b124003e0800449030700800c797018008a1b8cbc01980e143c02ac080e22d001924816e0800455cd871080060b2b94000404620c0054032c34001e02c6e8000808097930001b8800a4b4e84001e01b828002a01eeac005008449830004b480120800833020800804608003b380a35480020985905000010800a081881b0021b48042020ec8000208000c708000fb03442d00282ec0d4007208000650b6460816496e0d802800800029080003b34ea69006c080dae7005100802c0801567012f6880b20803b89049e6c803e080035501adc8801c0804ab101b5d0800c,
  0x35bbc006008009d90a8cb4803608006a12bc980804e0800209084b7c8030d0a64c001e08047c3018948800e08016750dd8348006080001f0800029152b61000a01a34c00302a1254005a023748001e0810bb3000504801802fc94006057daac001a9b89780040878268000e0de49c052e2861600046080009707bc9c80aa0802ac508edc0800624041c002208008db002310804808000ef0479a0804ebf06f4002405982c00060839d750002d0804a6731fc0010080290501c58480543b84c40068080931900db3480900fe8cc002e488bc8001a080aed1000be48012080a7150042b0802e4af73c001e08023d502b7b880aa0804c07001634818c08a144f00003480a0080bea900219c8042080069d04a53882700800ce500eb9880ae53766c034808065b9000b4c803c0800ce3763fec80320639800022162d1400740800fef00311c80341f278c004e,
  0x2588c00280598bc00da08005278c1f20801e08004630071b480161178580014211010003c060158002aaad60400dc0abbb3900000c805a086ce3900019882ee13d93401d6083cd6300007083520800b7b00603c804e082242d000a5080440827571000728801008aeb7b0000188030080051b01387880020819b670003dc80724cb220000c6cdd380028080003b08002cf13945900206d5a18001eb53c84001c0800a3900b5a4805008063d9012d7c801e3980c8001e4b4ed40016033a80002a088c49b000084800808003d7006c44803402f304005617a458000a0a64dc00440800a9302dff48042081b7af001508803698959c004808021d70b3ac48108080006108008db0257fd000a080bf5d009f788012095aabf00002481220802593015620801c080454100034885d241896c00701cc704000608013430062b88036080188f02b29c80021e6e0800604be858005e,
  0x801163001c38803808001cf02a6c880ae4590440066404e3000a8080115f27b44086000889699000040800a04ba5c00b0080023b00b284801c08017f50048548066342df8001e01a07c00123a5378001a080065b00294480280800bcb00b3f4801e7e0ca8001e6d2f3c0008114154001c0801c271cd874800c08006a1081d14800208198bf0002688082081a02d0002c480f80812b8700055c8136060678001a08000d3080018d025afd0004080f463000e648026080eed5000460803a08068d70006b480208c2a6c005e12aa10009c04a8f8011008010af001408843819e418000c17b930004002f730000c08008f50e9d1880a809d81ff00001880320288740040080047f08004a30054cd006c08009350470f480500800a996522148046080012501860080c8053cf0001e2b271c003a080051520d0c0805c080006512da6880168fb40400140821ae50003448028066d2c0080,
  0x595de4002a027e8000580800fe9007530805c080033700e7588606082e51100005c803c08165e50000a4801e0807e55000788801c5e1160006e1d981c002a0a5dfbf00001080ba080ba2b00049c80f40802eeb008ba4800601f6f800723f7a0400060800ec33eb9f88062080fe1d004f1c80220c5b500030080095f02e3b0800e1500740096080033ba272e880183b03480052080002f1dbe24802a081392d0039c0801e0270cc002a35b7d000120810a7500042c80c8267eb4001208001670700a880045a3f30007e38a66c0098cf09bc037008001910c11f4814001c81c00e80800f5904bcb480ae8e70b800860800a39001ce4801c080040700ec04800e0801b9d00239880180ac988000a08023590cf894802a080065b06fea080300800e8f0f48c0805008006bb1212208048080085306e410800c3aeda8000a0b4c54005004e3c40058080ca2500459c81b6,
  0x2758e000120801357002afc801e080017500a6808008080281f002d508012080023901a9cc800a105ee8001e34575c002ab4f8e80008176cd802e60803b03003264806e031010001808008690548c0801c0801cf31c8f48806e080d9b5000164802808dc6c00121d4318002a08004b1005304803e0518a800121d3f5c0010082d56b0001ec801e080215f00202880200800a75008048803008138430007b8800a053c7c014a0800469ad6220806e1699ac00282909f4013a08014e300ce0080de080060d04bb8c808208498d30002408248354d30009a0801915006d4483200812347000574804619ad30007e0805b0100075c801802058c000808001cd2fd5b4802208d4b000602c3670001408057230008988046475e3c004408041bf03b57c804208003553b2b708040287bb0000e20a8d4008a08000df08001fd032f01004008040a30010808030080247d0314a08026,
  0x8021b5140e5c808c08014450f0b7480d20803c970036a0800a0800cb900219c802a0800b930019c88044081c003000b308040080014b04431080020818c07000524805e080016f6b17b0802a080033704b21c807202284800781950a8001a08fd0ab00001481600801bd105532c806c9e0034003c0800b8d06defc80204708ac00c4080443f01bc6c80180807cdb00093c82d80814c1d00292c81fc64a90400fe0800de77a8c8880a29dcbc40004081de1500095480480802e5b000564802c105afc003c121e8c0088080031d61263c802653806000100b97c0002c08043bd007888802e08003b900447c80a8080085d006f0c808c03d82c00a60800d2d19c1b8800c080001308005fb1a25c1000e527b9c0060085bc400720e2a0000280800265085bf08038080169300ab40816208009359ce1ac802e080003d09e8e080b4080b71d00151884c4080009508007cd027fb10036080ec7b0005fc80c40801505005f64805a13f1280054,
  0x80049302de58807201a9340018782fdc006e0472d800820802ce100303c803c1215fc007e08023e3009c00803e0802429009934803c08459b90002bc800a083819500007880680807c81000748806a08020110007448054058254001403130c003c0800805030be48054082acad00007c80e8080005908000ad14ab05066c080397d00221480ec1940ec0016b8159800660b9ebc00500800e7500103c801c080060d54cb6480020b7b90001218364c00427aa098001e08a454300002c80480bb0940018080072700e4ec800a02fad800120802ba303522c80060800287020538807e08002e31626248042123f18007ab5c99c003c02342c0042080c461008348802e08000610c7d64809e080a0b70003a0800a01db5c01a62ac14001bc08088eb00026882f4089c4990000e0804ca2f55800de05dc54001a6010d8002a080056528330480540a77dc0040,
  0x2587d400ba100ba8006c080060d765330802a08075e5001554803e01aba0000a2e0fbc00a208000a72f86c88006080317300a2e4802a08004bd0059b88024a016a0001e290094000e080715f011df8808e0215dc004a02a308000a08088510002f4802c082b3d500005c81060800a310022e082a619ca4c033608003730571388060080bb5b0002588036087252f00015c800e29632000420cd69f900000480120800ce307c0188010031b18001e086ea6b000054804a08008cb06dd18804204712c0006080001d080010751ebd900d804503800040800773003180804402039800f00800d2b00564880b2a26b4c001208002e70077d0801a0807b3700334c800408005b30412a48002039e90003c0800b999738088012601d5401807109ec024a99dda0039e1b91fc0022080009508000b30685e1005c151418000c01acf0000a4d35ec000218efa80028,
  0x8052090008c4802c080c77f003364807e0800581034ed08066080016701381c800c080587b0016348052080022d266658803208f7a4006055120c001e16d43800121aee94000aa347f00086b7a8ec00280800fd901ae448006910548001ebe03ec003c0808c810005c4801408437a500034c80280e6db4001a10536800be297aec000e01f510002205d2c400de0800c9d003bd0810a08018550057bc80cc3b156c061213ab40000abe73c40036080384b0015c0801a080a60d00145c8034aa6ff4000809bef4000a033000000201d6b4003a08005d50040f8800605e3740096043b3000120c9f9c007e080ae61005d90801808001c9026d008044080a5350047188048083ae61000218806008aec6700003880220814f4d00330c800607c638007808c9a3f0000488006be1c4c0068080013385d0b4800608026810079008082,
  0x579a401720802cad0828c0800e03a3240298c909840092123a3000183bdbe0000c0a6ce8003c40ce5000040808e7f0062888030053da8000872ca18000a080071f06d59c807a08043b500509081f6cace9c03241a66f4007e08004ff555720804aa6756400160800043080048b03d861000c019728004e080035511ae048030080133700b5ec809c082d1210000548038081a9750002bc803c415ab4002a0a3e68002a0800e591635d48010080055d01665c805421716400b0080727f00a7e4800a0802add0030488014096320001c08020ab16912880560801e2f004064800a0800107214038833c13d1f000203acc9000540818f6b00009880d66b1fe400380800b9b965a3484080800ae5033ff480941995b4006e0f29c80046352344000211d66800042b7c4000149f9238005a0803979000e0c802e3fbbc80012,
  0x8007790c6ad48020135ab4002a08006fd1ed4c08018083ed00016019bcc001e08806800540803a3100090080c60800a7500a77c809c082f5450006fc827298486800e208006653e0c4c80b6028108035e080011567a85c80060c22e00026296d1c001008026650007d4806008001cf0591b4803c0cb28c0026455e900046080003d1c461c800e09c7280042080253d008fb4803c81e2c40052b0b4b800200270e800420839aaf0004e480400800dbd00332480b497272c001e0803f9103aa4080080801db7040ab080f0085f44f0000508078a05e60012c47c728002a8e078c000a055920005608fb35900001c80700809805000ec480123fc21000140800e750f4b8880241f5580001c0800d1f00706880a8081d1bb000ca880aa02c61400e808e53690000548098a8961c01360804f2d0005e8809008019970d3728802c080006b08000fb679c41004e,
  0xad4aa800160a8c54002a08005650030188006d1e5fc005c080e10100022c8028147fcc001a08007c3165040800c84a148005a29a64400120802ee7001cd080549fe34800782713d800de1ced1c04840f2db4006803b8cc0126080962f0044a8808e07fcec00e608009fd008750800a08000490e937c806808001c10800371008c45002208022e5003468802405c700002c08008bf04ccb88010b3fd7800e034f478004008027c50008288056049f24004c0800071080059302cacd004e6ddd18006608039eb00c3548012639ee80008025cd8003608b00400600804ed700cb5c810e08092ad0015e083a6081ad4f00009c80da7c0ae0003008004271c714080160808483004be4801460fc14006c2eacd4004e0801b73193478809a080045d08a33c80ce0e2148011a4b2864016008002d7024e4c8006238ff8000c0f4650001e,
  0x815a0003624f89400240805261002f4c801e08001bb017eb0801e080bae30051b480624c25b000281dcbe000a21f12d40260697514013608000ef238650810e0800989017fdc836e080035937e128800402b5f00014670cb8002449ca000018083c98900007080a608036590371f480a808070ed0008c480240806ebd00d68c804a106798004608001b10800425019b3d00060800db7002ac0803c3e2fc8001a082905d00015480280802beb00f29480020d63c0009c0802303002cf8802208042b500a23c801a09ea92b0000108046080aa5d00053480569aa9a800820800e9b01cd6481c882a24400540803e77001dac867808000350735b480487d9cdc00383418940016027d8000201483c00030dbe7a0000c080c613000178802a137404004608112eb001188803208008a500942480288abf64002c0553c40016215bb0000cb106180008,
  0x2a194008815113400020800515116810805a09769c00100800d3f06d44c80d8080305b001494801e021c3001040804ac30006c8831e088609b00001c80fa37e5b8003808003a90d3e388046080005908001070af435003c08038b7001c2c8020523dfc0016080402b016ed8801e0800e5d001d6480487684d40036349da000980345d00028d8bee0012c5bb198015c08525c500003080a40800d8b0695d88012aa8b74004e0806a0700dad8806604f664007c03534c00240805e2d0003fc803221801800b408004c7003610801c0b69e800381c778800400825c7b000918800c08016e512ec10801408044a10005c8814a038c8403f008002a501aecc806401fe6c00326772180046080001f28e2dc805008001f72aabec80a00a3be400180802429020d0c80022171a8002e091a8cf00003c80020805a7f017a688076080136d04f254804e300ea00060,
  0x80c1790024a08012076a7400124d96a800b8080010d0952f880800800745006f588292081e7af00120c83860801a3501fdc881ba08003b900d254804a080100313021080a208072fd000244801c080044500699c80c8296efc0004080403100eb2c80140ece24004605bdb800080252880028080477d0117d8801e080051102baac801418ee1c00165a03a800120800cf1196e3c804e057a3800140292d0002e08059e90002f480560820c950004d8803a036f54001408051a100b7748480080238f130fc483f60e4880000a08b3ac100002480180ae69c007e06fb40002408532f300025880900818b29001b7880080800d2101a258803a0800e5902862c80180809f61005034806e0210b8001c080035f0c0330802608005d1014d5c80642c6c94000c081d81f000cb480620800d2b4656e0817408001df07e02880b496e8700012080187f000ab4801c08001e7080040f0109ed002a08009a90916e0800e,
  0x18000112fb174804e07cd68002e080002508002ab07ebf5010211011800380437a800821d5b0c049e0b5ba80086081ec55000d3c800a20a348004e080011b00fe3480960f5d90001a08360d90003f481420804c15000ac8808c180000b1d7400808a6d01e4002e12ec70001e0af6bc007408037070202c4802a0841549000338802a03766c004008038c900063c8006b70d0800060802983002ea48002034528008e0802a8b00269480080800c4101595c80061326700004025a88015693d92c0068315c6400840802cff002abc8084082678300009484ea0800025080006d21e6e9000c01d550001e08005e7051e34802008050ed016ba480280824340012080061f09a680802a06cb3400302e905c002a154a8800e40802921009e10800c080103f050c28805001bdb800940e9a3000380802867075460805208001d315fb1c800c408a140002,
  0x80c27b0001c8802a08001fd1525ec8032080018d0bff00807808173750000d080460d170c006e080315d0883b88004ba4fe000183df4d000200800455028330805a080c99d000314801e08003ad177ec08054080bd95006778802a08069df017d2c80280801231016f44804a08029a7007fa080043bd1c8000c4ffec0005008000ad080041906c021003a8f89ec002c08055fd0032d4804208163db001f10806690c464003464abec0066080149f0056708014037228005403c380000608003550f6704804e0812fe500126881680808a6d00b4988088080008b2f7708802a08000111e2bd481c4c0e1c40246080125f06a5708280080037324201080500247d0014a080017f1d9f14800484a884001e0800ce3028ab88042080022317e7f4803603922800984482e8001c080184d0009c08006338bec0038080073708816c800a080078b069690801208162c700150c806008018c70c09b4804a083029f000068802a,
  0x800a99001c6480420557f0000c080006702a968803c08003cb084f808054084b080024081966f000190803008040210013908048988820019c08001190293288350708f28000a22329c0012082f5bb00009080b008082c7000310801c080a17d007d58803c0800e59007c80805c080099b00fa18801064c1e8004a02305c00060801b5900a258805808005cf4697288428022c48002a0800293014e94807208002f500c190801604941c00260802b3d00063880ba072244001e04a91800e408005930056208016a7f5ec0050080081512a5bcc04c0800047080004f10bb3500320801253002008800c086e4fd000100802a22d0b4001c0800b8d40d73c8096080063d01cff8801a0805f7b00405480820835e310001b0800c080056517e7888098080794b001178802442d18000d608038d50009fc80e60fdb0801240820d11000fc085f6085373d0002bc803a0800c5f001320804808002ef0483f080080bc8c00004,
  0x45f4d00016080854b00020480d22b338000608fb740000e0804e9b0003c48040cbe944000c08003fd00a884800208005db002f48803a34317c002a4a694000128b66a400204b83b40448d54dac01400806d4f00029c8078083c2c90002248114080c0d70008b480ba080004903df4081b6080008310cf94800a01bb4000480800329006db0802a08004fd05a66c8002080085d00b558802e1a4dd4002a06ab4800920588ec000a081a73700183080240773b8003c08007551994d080060545c4004a080ed07003790809a080299b0499a4802a0803bd701033880680803c43004e58811e088581900003c837408039b303b384803a1a7ba0006021ee20000206c82c0046050af0005c080100f16b878811ec88dc4003c080259f10a03480060d486800800803f7900344880340801d21036210831208000977bebd48036080263f078c60800608002770a8f0c8020,
  0x80013701a2fc808e080ba2b000dc88074ac78c0000c08002e3005e88804608002f50052448012257fe800d808018ad0c5358801e08421c004408ce003000044802819f3a40026080035505a118800c,
]

theorem S0 : RSFrame.seg 52065097000000 52065097998374 0x410400000110500114000114100000414411055410104545400450110454410015555450555454414514555545545415550551514555514554551555555541551554554554115511551155555451555551554455555555551551555555555555515555455555555555555515555555555555555555555555555455551555515555555555551555555555555555555555555555555555551455455555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555551555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065096991808 0x0 D0 8097 = true := by decide +kernel

theorem F : RSFrame.finOK 52065097000000 52065098000000 52065097998374 0x410400000110500114000114100000414411055410104545400450110454410015555450555454414514555545545415550551514555514554551555555541551554554554115511551155555451555551554455555555551551555555555555515555455555555555555515555555555555555555555555555455551555515555555555551555555555555555555555555555555555551455455555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555551555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065097 * 1000000 ≤ n → n < 52065098 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065097000000 52065096991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065097 <= b) (hhi : b < 52065098) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065097 52065098 RSData.cov b hb hlo hhi
