-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999618
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:22.345105+00:00
-- url     : https://prove2.me/submissions/8f0f3491-e896-44c3-a721-36afe78e530a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999618. Every even n in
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
  0x80015d029ac080621df81c007619f7700006091a4c0024021714004e080c917001260806e08009fd08df8c806006677c007608314290006d8824e080155f0031ac800632b030000408018e5019e18803808002ef224798803c1ee780007202f494001c08005770042cc802608003050695a88010080080501aaa8808c0801f9d0122208300660f2001cc08026530011b8803004daa800500837b070003e8800c0d31f0001c080c2b30003488068080031d027518803c0ca6f0000a0916ff90000248006080045d004470803cac49280096d5870c00141be50400280813427000744802c6976cc00100801d3516cac480120802d9d0006488020080009d08003b30370790004020430001808002e30f98a0802c1b7be8003a01aff400323e9810001e024e140058b60cf400420800167080032b00d7410072456bc4006633bdf00020daed90156c,
  0xbd9a8000e0800bcb19d20480100800a1f05f1fc8030080016101e75c80020fce78005a03b2840028080047f0099b48060080010f080067f01818d000c08054e901542c800c080062b0819e4801208000d302442080020756a400e2515748014021b9480082080113907821c80da08057d30010a081f8107d7001d408003010b0108801c3ce130000c1277580008061da8004608d09c00360819def001cb080960800bcf409044815008000ad0a48ec800647c8c8006204f79c005a0800071103ea0804208000b3080035b04fba50004396b340002080179f008770801c0806be1000228804268322c021e0801b730010b8800c080006d0259c0803408035d50296b88038080f1af004ad8802a08002d7026fa480340800c89407a6c801222ba98007408002f9004ee080180809d97005590831c2de2f8001e0805f9900075c8014080143b001aec800c080002f0e4afc809608000e30ec3b0809a212fac004e,
  0x34608000e7efddc0006021220000a086034002008028ed00076c8034080d51300018c808a080002b0654f08002080020b080039700dfb5004e65f1d000b208000a3193404808608007e102194080062ac7fc000c9734fc00ae08000a30800223033741014a187f940096080b309004280829e01f674022e087260d00004880e40800d01005be0803008001e7b45f40802008002dd0a078080340b44c800380333980018057ab8004808408a10001288024075b20007608023290485c48036080011b3b0b3880667927a4002402edc4001204c290000c0d450800320850e4b00017c80460800293006108808037be38006406c9c00020080006b06a400803a08008f50035c48086080d7cb000380809607a8ac00d2363bf000fc797f38024024551803a208e3fd700001480ee080071f011e08800c0800b6588e0008036081cc97001b3c801a081bd5d0000a08004,
  0x8184fd000cc08020a96c00003c3ac318000a3dafac002c0800f4f0d021c80642a0a14019208001b1c27090801408011c3001478806610e3f400a0080058f036e1c80a8080273705553c83d8a3c0a4000ea905e00034080bee5000708801e08005ab010f2c80180800bdd00246c806208026c907202880340847e0005a080033b03eb8c801e0db9f000380cb480000c080c9e30011688012080017521f64c803002a6940054065d34003c080312d016414808a058bb00066080289700a2648048081708d0002a4807e080560b0015b880288b7ce8005c0800aed0015d0800c0787e8000a080568300240c81020801951000f608092022ec400c00883e6f00008c809a29ef980294080115f003f6080ec080038f02eb08801208a44b50000d480180950fbb00001c803c080085fbbb374801008088d3000c0c805c08578c005e081133b0015d8800802d0b8004c132840003c,
  0x80085372ab54802a0830ddf00030080440811c0f000658802a01ce8c004608001b7080029300a4b90108159c78000c0800ab501149081a6080293f01b7ac81660452b80408047208003c4279b0003e0d2f04007608fe915000018821e0289cc000a0800869065bc8802c0aa5c0001e028c34000c080f5b1000334803a074ef8003e34682c00181d213c003608107690000e0802e0803761000c9c80240800a9300f8ac80440807ea7000764804c087f35700009c80240802ea500a9ec80260882680088080018508003e503634900aa24008c020208005bf00a0208176b0fe2402808d7134002a080011b86322080060800e87244cbc80140484cc000a0800139149268803c084fe8b0001e0801408005db0b5888809004029800d60800de700333c80aa201fc8006a0e06ac00e004942c00060802f450016e88028080394104eee8808c0c2f50008a0803e330023a480be,
  0x40dcfc00a008148c0012080002b0f8aa8802a0802f7d003d748042080022306cc0080180804a4502c9d08096080023300f60c805a08009d901a85080360800dc9103554802c08106c90005d4803408156070027b4804a2e58f0007c0d20d80026093bd5b000014801c081d84b0000848002080033709f470801c087b88001808018850559c88012080051506a89c80180802f050007ec8006080009d0800359030c7900b4080008908000c10bb081001879b2700068047c80005e0800c6100a74c80325db8a000d0b60940008a0810b8900036c83f2159dd803fc0811a5f0000d0800c080007f073988802a08009550093c48058080033b027f24800c08009f50052a480960800b9901f5308008080023904fba0800a080a97f00d67480322f627800040805fbd00f420800e086340300016c800c09974d9000014800ca3da4400160501d8001802c9580002b66e6c000a080f367002ee08054089254b00004880060803acd025b0c800c,
  0x8d5cc401145ec164007a080334100ae10803c08002ef1d51788124c5f4f0015008001eb0081f080604755300068080119b001060805a08032cf005bdc800a0801039008448802410000b50711f0802c2d36f8001e08002bd00d4fc804809b12b300001480840d7f9c008e29bc6800aa33da3c0012bd0bb000ac082746f0004c8817608003a900dedc8018080f079001b7c804e080007f08000a705104100180800b23002110804c18ca680002055a5c00c645a498004808021350f0b48803a081941b00012c8036390c48005008070f9000268804c08000a31ad9c0803e0c0ef0d00000480ac497d3c0224526874002a8d3250004c0806c3500502880121f49dc001a0809d61000c208094080134519501880060805fc500041480b0081d4530008bc84e6129b8000de08032a700058c800408ad74004a082f3ab0005d880400800dd5002e9880740803095000bc08018325930002a,
  0xa28f47000010800608001fd765a3480040f0edc0018082c77d0006b4803617c4c0005608675530000ec800c0801933032e4c80b208009f50de2b8800e0c175c003008482ef000064809a0800a990020e880566539d401920381880034901dd0001e08041bf001efc80320882f670000b082fe76da54000208089ff000430808a090442f00001480be89df0002481babd000940f0108000c0801993000c90801e08000b308001c101ca65000e106d08003608010913494fc802a080958100047880360877017000164804603f72000245518f8001808241970000a880362b424402d608016751fdbb0802c080011908002330336c900ac08001f745b3a080080948b0003c5a74a8006c0800823247e80801c080ada100448880960dba44006008034d30031148014080ee09001f1c801e0800305019858801e08238fd001244803c0800e8f039254800a01f6b000260eae8c00d208051a1000340800a,
  0x2943c0030098123b00000c800e0801f910029b080340801ec509e088802c0831a0f0000d0800c08000890295b8804608006df9c5a5480120c0e88001e080047f007a7c80360816b7d000900802402656800540956a8d00003080080800097cb2000800adb656400802c64bc00fa10000df0a0128827808003fb4ba52880dc08006bbd4553080180800067aed4a08090080013908005110165014230074de0000c1c7f7801661d0ab400183f633c006c08009555fc634805403420c00140800f532d5a0480540801b730025cc801e08002ef00bf0080280807a6900687080b00800101b7f3108010080013760ecd0803e0c6c267000004803c083a0270004ac801c27b1cc00b608004d5c73a688066ad491400a00806d7b00d344822e05be30010a6e1bec000a08004e12564b8803851ada8006008001cd018a88802808008db1ecbe884febe8b64000602d180000806eb7000a808001c902fda08018,
  0x807c37000548808208030cb000ccc8128752c5c000a7d202000304f1b80006008010793a1f4080b408001b108001f30087d9002c260b00000adadbf4000808014a100da0c803c02c81c003c85e6ac001208cf3490000588150c6bb88038a08005b31001bc81fe08adbe1000028800a01ba44001e0a5bb800bc1cb610001008001c101cb9080723e454c006e08007f7124f90803c08000670edf88808ec09144000e084dfc90000408010373f2000620ce494003c04780400100803d75002c9480120487e00074c9756800460801541005b5c803602574000aa0b0ec40058962ea400540802f4d02f91c826081e654018608120d30045c8829208141550001a4801e0800a75082578804ad00db4006a0800025080002b076201004a081f15900009480cc084ca7100019c8010080015b08547c806c0a9454700000c80f83133dc008a080831b0017c88016,
  0xc9244006a081c5c70001c8803808e678001c152730003018c4500018080100302e7a08014ad9408004c03a7a0005c13d01802465367bc012047aca400c40829f6500078c803ca43bec001a08272350001a8800408000f1079aa08036080314b0044dc801e0ccaf8000c024120007808002bd0d0d10801272c12c000c2832fc00420800ddb00d2f08096081120d001af4807a7d8a900276081606900010c803a666570000c08670f10000d8803293f7e40082100004908001070336f10006080906d0004bc801a0800eb1354bf0806c164d98000c08003fd013e408078164f50002808000bf1af580801408066d10009588040080078d03d4b880b0080037100a8c881d208dc0c031a0759a00022080013956e404803e080534b0019a08046040614009e08002b3014e7880100803659015288806e7810ac001e08d24a30000208088080017fbc40308044,
  0x800c2f007428801a0800c89025ffc803a08026d500ca2080206159a000280800f4308553080602f733000a808303df000a8080380800e35052e10801e58b4940054080010d261124802408041bd0012a480460d2e580054080051b00e6d0812284d9cc00a008006d305e76484280800bcf02b49c80ba080139319e0b8818c32dcb00040023d90006e0834fc300013c800c0801ec501949c800a080040705aac880660806253000aa4800808006bb14530c808a02bd38007008073850091c88072080080f001f14801e03a668002601b82400240eb894001667f548000c08002570c9300800c08023c9005b38805408cc40008401abf8016a02dd7c03c00819e310013f4806a51e0100018080008b0d7ca080c0080109d00756080440a182fd00000880120800107121cf48028080103f28017c80e6987268000a08000294a8044809608031b10378488018bc24b8004a08206f30009348054,
  0xb7b4000a2082ccb700015c803808006fb005654810608002a1149400804207488c002417f904001e0802e390032b880c80c774801a208001010833ac8146080d81100023880c403f87000266615bc004c080e4310001bc80c8083506f0006bc80ac082baf30004ec8332065d20007e084e93b0000348030080addb0023e4801e080090700c9e8801e08021c1001c0480163c89a000180805aa101a43080060800f29005964807e080050ba238e880021145b4000a080026508005030065d1002008019ed003950806c08003fd08c3a880669c221c01fc080013708002a5045e0501b803e19400420803b1b0005c0800408014d5000e58803e1feed4004e08044c900db208042d63d6c002e080015d080049d01344100560564640022080721100765080540800d130d669880240803c65000720801e080160f000ccc8026c8cf18006c0808eab010180807c08010853c4bd880f8080102b007ce882080839113000228804e373df40012,
  0x82341d000ad480de08007551a1f608032a72e2c002208008f500a998800c083d00f0001e0801e0802a9d00a17c8002093b60001c0800e21131c58803c0800097018510805a29429400500803a0305af648004080016f080026900d315002c0c0ac400ac08021f1024dec80620b476000180984a7700001080a00820557000c908060299e50000c1085880068082084300015880a8043ac800de0baf68500000483f0080025f0649dc834e0816513001e8080543ab2c8000a1ec8f4001262f520000e0da45c000a080061f267ed080600cc6f0001e25a274004a08000f1990a60809a03f684001e297150000c080326f0007f880860c3fbc0040080477d0335dc804a2bee08001c0e0100002a08025e1006ffc800c09041fd00005480ec0800a8b012c64806650a8500052080026500c87c803808010a500422c803a024e58001808004e110a988803008000bf091488800c,
  0x39308026808009e3003fa8803e1bcac4028c14e22400120801b31006db08014088e0790000c8801208001b10d7b1c802804e57c0014021ddc009c66f484002408000df080015d01007d014e08010f11d7cf081d6080dea700010c80363f01e800100811d650002e8802404cb30001e38e01400962feba8004e0910bc003208000d308000f11234e9047808011c5019f98808c08011450039e08102080467b00986c8094030b640056023e280010080137b004b78800e04baac0012783e180034971a000036054b3400903f060c001e1ab278000c080220303bca0800e08032cb0076cc80041c02cc0092b47618003c080078b00a420816e054dfc004208002e3018100803a0827043000534800c08001a501b954805a082a18b0003c0804e080e2790000fc80380804f63009f5c816e0802363017bd883ae0c09bc01000e11440006080545f0021f0808a,
  0x82b4e300024c824c0802fb3002274809e01a258009a08005950090e4812008000c50800175053d55001208d68310000308098afc940001ec322c4002a5c7e9000340bdd98005407716000200809ce9002120803a080def5005db480060801051041b2080060ff744003c080004f02e11c800808101230022e4807c9c72cc012006ce1c007a080099b01e5e0808208007550092dc802a08000b501ff98806e08847400220801073004f088296082cdd100008c80360801999010e108022137e2c000605e5c0002c044d08001e34acbc003c50d964016ecaf138023a13b04c004e0b3547700000880be0800a9307f98c804831db2c00680800623005fe481080e3884017208003050058688008085b3f90001b8803c080164f018790800406a2a800380801e4f00e8a8801c0a344000245a02880012080020b21b49c801203bf100036080246b00eea48026,
  0x304d8003a08004190f12b4803808041650083bc803c0801da709d024802a08000e3080028101a88900040430e0000e0801343001a3c8066034918004608002bd009bdc8018823ca4004a041a3800100804b0702e6c880080800df30ca978806403b850000c0805c0b0035588042080116f040ac4809e1c224800240498d0002208000c706bc34808628804007560820309000104804e080178d0aa7288088080aa71001578802c0801021002f9080400802a73006990802a080123700107480440800ce308addc8006087a2db000058800a080328d08c52c80204c318c00301982cc004608d73800360800cfb0012b4801e033240002a09d4c4001e08002410068d0801e060f6c003224ad30002e082b495000474800c0806227003fcc807413edfc004605aa08000e1820d401aa0870e802580800a750647d8802a0808851003c8c803408238c300015c80600800cb50099248018,
  0xff4280016ab0d44001e080850900b970800e045f5c000c2937f40064081189d000ce4802c2b5b8400f408001c12aa62c802c0be504002403b2b40034080047fcf3b04808a08018c1004248802a08024af0e946c800208019cf00e960801208004eb049fac8012085ad63000058803c244ba007680391d000600cba7000b40b65a800b408000c7026480801215af3c0016080080f0915f0804e0802011000ffc80180b0dfc001a114410000a0a2624002a0982380008080042d046a9880160800035080006b18d315005a0801e250acf0880080800b8d002c788010059748006e08005a7013b7c804c0800d790086c4800808006d900464c802e25d62800540863a0000c098c88001209426c000c080bd0d0052bc800c0a1fdc0080080082355cf1c80ac93546c0468080087103da0481a6080062b0029c082aa04dfac003004a4e4007a,
  0x82a667000720814c080065b3de368801002acd8003c080120d063c9080080842f190000e08022080315d001bcc8012057dc8003201f66c002a086ee850000408006577c1c00ae01b4e800120986fc002a080081565ef60802a08046c9002ca4808831b03c008a039618001e7b5bd400c208000676b1a58811a02c6a402e20ddff0002e01de740032080032b05d1d080e2a4ea7c001a0800acf0d89c8808e75327c003c080055d06d13480025a0ca00036067f240016080094300f16880da01fab40232080139f001950806608058f102fcf480140881b9f000044806c03578c0016080025f0fb868800c8191e000f60804a4100209482d208020c511e670811e71d33c0024083281f00009c805009f2840028506a3c000608000b5080028d027511002009d234500001080060270ac000c76fe9400fa08257d5000168809e080395b007f7c8162,
  0x5a0cfc009c2504c400120237780066085be9d000144809e080264b0022d080f0080186700ab70804808287b90001c0801c269688003c08005f30049b0800808002a10075808022082a84d00008480500800f6700778c803a067de8004e9ae17400720811e15000108802c080023b0800737006eb1003c080235300eb488046080cb35000dbc80143c856402d40800565002c3482dc04008c041a08030c7037fb0801e0808ed30017948032391990001808040f700ebc0800a0875c40074080247f002c548004092f4c000c0800133080017f013b3d00327f9cc00004082d2a50001c8800801d8280048082bb6b0007e880060808951004b14801ed9f7b000584898a0007a13cb1c001c08058c1001974805c08013d500238c805e08001372ffa008008080038f066190801e043dcc0042083ddf90001f0801e6691840060080d099005e848130080009508000970391a500fc08008db21cd5c820c02efc40292,
  0x98c28d00000c802a2cacc000a8082d4bb0009f0802011a4f0005808115e7001200800608029050762848036073218009805add80036033df40010080f86300417c80ba2d52f8011602792c01f0080024b006204800608000c108004bd0198c1000208223e70001348030080686b0080fc801204cad800100f58c800140803afd000e308064080191b000df880420801dd700387c810e08010fd0524b88428080973300051880301fbe980010bae298001813b22800b677394400060805d67000cd08018080202d000ca08102087b46f00004c8010081c277000354803c199be400068b01b80054080ab73009f9080aa2c8aa402f2081916b000798802608000c508000e50146a540640801a2100120c80300d0e24005003ed94000c080010d0bbae4808208037010056b880da08014a1000acc82460800af102861880847368e0001c0adef8002a020b2c00060ff5e8005a,
  0x4e3a800540250b0005c08002d7011c6880585fe6680002080c487008ccc80640800abd038f1c806c0801f91000b1c80aa08031d5001b10808ed7f664010a08000710800443021201019c08015250b7ac883080802e9d00f7e882168ca4fc00280805beb00590480260802c87064c308012025e5c00280807aa5000234801a0800955a57df8807208014b70052548024312b24001c080d03d000bc480300801a8702fb5c801e135d08006e08004d5093d64800427e3dc00360859ea50002288024080ec690023d08024323fe80012080abbb00240c80b608a91ab000028808e081047b00011481d6bbe35002ce08d7e8b00003c80029d4fb0012c810d48002818fd38006601bf9c00060836d0001e08002093d0af48048080217d000dec81b0cc3144004408026b3001fb4800c3531ac00120802405026f00800c08011e70246c8803c08001e70f74b08018080dea1000d40802208007b504d91c80b4,
  0xacaac000608002416ffcc080080802ba30254308028080074f031aa08036802fa40066171f78001a14aa640034963f240074123b0c0040706fbc009c0800b4700db8480b608007cf450b0082927e6e940072080684b01b798801208064c70014648012080010702e2908032083f27500007c80060802e7f0046c080dc036378000e244b5c002a0805a67000de8800c08020270c0e0080782cbf30001008030ef0192f080600812fa3002130801a5b36dc00400a49c4001405183c01de030678006e0852a1100023c82562346f001863d548c037a10dab0000c080017508006a100d19900780a3dd79000008800c080ab890006b0809c080016f01e668800a8189f4001451b4f4005808016e5008a9c802401f29c001a08001150223308004080011909a758800808000475d37a8803005e94800160800cf1001d3480200805093005914807c2442cc001e,
  0x8050d5001dc0804808ecbc7000050803c0802ea50066f8809a1de6bc005a9ebb3000240800851705dc8801467e760000408087bb006258802408006c5007ad080020800d81008fec801005627400061c4e2000120804739003f248048dcb084006e08015b5021d108040ac7910006e08004a388f5ac802e024cd801ca080d2fd00059c81607c61ac027208001b104a1a08274080f4c3001a2880ae6ca91400080801aff0177dc80c608015bb001880805a399d7c009604d420003c0a3fb8001612dc5c001e0800de5008ac080180802d9d063e1080320800fef0011ec801c13ec840060155364001808053db00246c8006080824300571880140368900054032c6800f00861b800760803e05005c1c8036080013d06d3b0801438c93800301687180330100001d118e58816208347b70001c482a008001b7018ae4806408007790022a480620801e3d0412888016,
  0x65f34009008000c701251c801a080060dc67948807208008830030a4801612f828005a0800d8d005bbc8024485814010e08000d351c660803e08cf2400dccfa19400c6c6c960003208002a50e6e9c800c562ae4001003d23c003e081239d0017488018080043f05f55880ae1f9bd400ba08024b500648881b4049b60012e9ae614011e0665b803ae1000053a32834803608003715ddd408012a08a8c000814a26c0012266e880010345bb800180800949021978803c080019902e26080680fa0d0006401b49800b008046f900536880821bf9b40020433dfc0004080d4830079d4801408071ef0173bc805822d8bc00c80824c3d000be48028080489b00153c8024080079f00504c808c080146b00322480ba0829b39000070812601a4c4018c0804ffd00087483fa0800d2b006468803c08000350e4000802adb516c00f803178c007e,
  0x341e34007e080026b08003fd0078810054117cc8004c08006fb00d14081400802351004b4080ac08029d700142882660a4ad4021c081260500268c80f00801f51002b54806404719c0092080e2030002a8800a08173170000b4801208001af010aa0803e080022d0163b4800446392c00120804973001d2880120801a2d000b0480143ee87400165ca9c002f401d328002002d98800ae01d15c00120b68b8001c0801ae3006ae0801e080259705166c801e03379800c80ef3f8002a0325340238085d419000294832008014bd0a5bcc801c17412c006e08043ed0149c080100860a0001201dd3c00443e1bec00286f35c4004a039f500042080486d0033f4804849a4ac003a08002e7008778800e01c9b4008808147410001a4807a080041908004c1005be9006c087ed990000508028b35ec001340a698800288ad278005c089f5d7000050803a,
  0x59231c005a0f8a88012c19ced0000408220c10007c88026080446500097480c008015050718948070080098501dd54818004a97c00680349ac009c0c39391000004802a0800191c90a4080161659e40030080059500c24c80026d1530000c08015912bfe8880a003706800c6081d47100062480a208024290f7db8842e08030ef06e98c8030527df4004e0803497003110801808a58000041abc98003e12b254002a0801933001078804e01fa54007801e1cc002201dc280032080009708001b105ad7d00100a6e3c006608940af000108801208019b50525e480149f121c004608003d10431708018080103d1c4b808080080105100188080fc08003b300b4e880282cc4a800fe02c5f40010081e2e3000804806c08002b30cc294806208086e9002a8080400801c2d15d500813408005e701ff78806a01ae2c000e080651101acf8801025d2c8000c08010794cb990807a,
  0x9dc92f00001484440802cc003443a484004e1dae5800302be9180036baa6ec001216eb88006e080692900041c806608007733728308058081fa47000a20800c0804ec1010f98801808032cf003918802008054fd0043a8801e4a55c400040f1d64008608017a5029458801008067cd000558803208000e52545fc80dc1d5f5c007208009252c49488038134af800900201c800ac08000c78dae00822a3f53e400220ab07800900e6e9800260913495000014807010043400060802bf9038df08060080ba5f004110804a0800043080010d038e55003c47f53400060800eb9001168804603ae2400a41ce934008208000c508003590521a10456970014002c080166f000ff48028080001d0ab384802a080089fa6e678803808000b354f538800a080020b05060480020856d070000b0804802a0e0002e97d9340014080290300076c80720801e8f0040b88006080085904a02480a8,
  0xaf4340048080047f011e2c8084080092f0071f4800208c948002408358e10001408022108bf4004408159c1001844801208058ab000af08004230778000e080680900598c80160800aed014a00805a3a50fc002a0b5b18000241b4bc0018080b0ed005554800408120e900032480ce08016b5002720806008000474b446080ae0800b2d0141ec83a208038d5001b4081801afd4003c008005cf003ec0801211e4b4000a08001fd08004c100aed9007202577c0006080028344d6a88050080624100039880165b257c0006080096b178ec080182504100006091bc7f000024801e06ceb8000c0800f470031b0800c08026c3007938801219a244004ab754e00010080009708001d30a53c1002a0801271002a248012080085d333a38806e0800419003b9c80720800a49029348c0040800755117480806e080013d2e2d9c80be09c8113000018823c020cb000ea08006831cdcb4802208a7e07000018806608023c500c42c808c,
  0x848a87000074801832e8a4001e085333300024880064c10b400c413c6ec000e0262e80054080127d02f2d081022ec55c00120808a0b000ec8800a080065500c9b4802008001b12632fc800a08059170012c080200a1c8000240219e8001e88e0a4002806366c0036941dc00024025278007a44f00c01547f8c6c062a08003fd0bff28801a01e5bc004c0800bc32c2fa480080481940004080038f080043f0054cd004850583c006c4fc524001a08001b108006ad013199004c0801dc510b1b080680872cc50000208010080217d057f00805408114eb0011b8801808dc9d9000018803e16eb0c001208016e10e82b88030080055703c208800c136f30004eaee0fc001816d66c00040426b400141d6674001808586ed00023c80603e5cfc002a080071357c1f0876c08001b700868880aa095571d00001480120808909000e80804008000e9093000816e,
  0x841597000230801e0470cc001c0802273010fec80020fe7b800dc080003d080011505136100c076bde0001e080de7d00027c809c0d002c0038080065521892c80d62dcb1001da65e5fc000809e0fc00483d6114002808005cf02af3c80240a7a24003e08d9c80030080081503e368806002dad8002206c3fc02d208026b30803e0818a0805fa1000504815e518090000428fe48007434eb2000040800d210bb9088018031698002a1b5574004e080136d001728807808008e1003588801e0801d39009c84806602c1c0002c0b09d01000008800c02d0500054080013d179638810c2f09d00096080013700d92c800208045110488e0800a0315cc001482a1ec005402e27c000c0816595000244809608067df003368800c080044367cf6080a008005572c5da0853a0331bc004e0807e9b003a508042080184d059d5480f808918c0024,
  0x2d604002208abd8100004880240803325000e108068037240004e22c3e400340801709000e7c801e080036d147d80806c08005cb06bd4880d4080100f03fa00814e0731c4021e6503d803e80829339000078801829c718005602371c00360805551025bd0804c147648000c0830a000b008073e700100080160800d3f08936480020800f4d2802108052080109d03afec802c0800b8d0347cc80700800557002db48014080035f004d44804e057130000a0800aedcd2204801a080066500aec8807c22503000208815300012080bf7b006c7c807e08001750a1170808a0800ae700877c811e06d14000500823f99000260815a080062304d76c80260463a003ea08021350c125c8040080026b008a248018080cb990036fc802607ce7000d6080017f01a2ec807808295c10003e480560800d4f31b48880160800a6100429c80ba08000c705b878800e08009350819bc80e8080035500753c800e08086d700cfa08048,
  0x80079f011134814407354c018a100000740df88804a9ccd1c002a17f6e00042041974011a09e40b1000008841a0bdc52b0000048064080074b003a74802a9778c80072bf1894000c0801fe7006b94801465fe3c003c14431c0052080163301927880126d851c004802955c006c29bd6400e619eb00000a0871d4300003c80720803533006ac8803608004d50b1dec802c080f65b00077c807608018371e4218803208003a100a3ac801e08000ad080015b2138d900340816ecd0007508056082353d00065c804008007eb02a234801a9db050003c6d24480006080013300dcc4802e0804807000870812eb1d78c019808007cf006f2c8520080120d00195c80ce080180700135880040800c310019e08048087e72b000090806cc31548008a080774b005604803008011052707ec8018c5f15400260865d8003014d7b800040800e7501242080200914881000020803008025cd0034c08012,
  0x80023b08002810524f90016b2d6f4004a299db80112083196d0005348062080078d2ee910801c0803fbf000d38801e08002f53a0bcc80a4080add100cb74804208002dd079330804c175f3800380811cdb0005c881c61c380c000e028420003625aedc004e4e1cb80022c3be740008080146f00a24c800ab0823000b0080ea6d000310805a08006df04723c8006033970001008070ab01ec30807a051c4401ec68605c01180800de50032f482f60801af30102c8802a08066c500047c80a608006071172b880360802eb7000684806c0803b890454ec804410b3dc003a081e76d00022880665303f400cc081741d00150c80182c51940090083bf3b0001748042740f10000c7db6080012080082900ce94808c065ddc0100080bfdd0009b480680811407001654809008006a300deec8058080021d0a862480c8031574001c08002a52df7d480b0083d44004e08628df000178808a,
  0x56008002413844000d00271e0001a080058f007f54800a08019ab00c6a88026084166500045480fa0800d8d014f5880487f9848001a08e5bc010208024cb006bf0834809f7c0002410388801ea0800b6f0088d482f408000350635c48030080ecbf00456c802408407c500005480120804be302277080020da80c00060800665010d608012039334002e122a6000360801d7500147c800e3c672800a608004b10424a4800e0800dc70011b08058033cc0000c9b96e800420800fa7234654805601c7f801000801aff0034f88102080637d00d47c80e602bd4800960800577003e3c8006db14300030080952100025080a611ccc401a6175b3800ac0812efb0004e0808c08018d7001cb8817e08251650003248132080210d001608815c08007090d92f0800208b54bf000014800a08002ab6e0988802c24f700009c08021b3058b88802208023b1004464800899a4ec001e,
  0x8067cd01195c80ca080363700403882160803bd1000d8c82240800f3103eaa48168080263f0f40848010076cbc00060805f9500364880ae080a31f000aa4805a23f38800240aa340006819c150000c0818ae100057880220818a490020c480b008007bb0178cc80180808fad007a5c80729382a00064080003b08000594ec1f90020080008b01d3a8800c0f6d000052d0cc8c00140800e21001b2c821a04020000b60801a9302a7cc807e09aad8004008000ad0479b880ba0813735002f1c81f89efa6c004a084aa8b0000e08022c52af4013e082dcef0001e081620a5da400240c2ed4002609ae0800540802d650040a080ca08037a30009e4800e0945927000010803608016f900200c806c0807bc7013204800a082728d000d9880500800c619e74d8800c0800679dab66080dc080357b004e78821890848800180803871000c2880100803497030eb8802008717ef000028801c1fa9d000600800c910749108014,
  0x800aa90049d48102080b9d1005430803208e162300001c80fa0802a7308c4188038a5b1c800040d5ba000e0080235301232083ac083604d0000d88032081264900320c8070080d3b1000f9c801a08010f1039ad0805e0829983000954800e08001c908001d30360f9002a14b34c00524a8200003008005d52abca080507fb700001808127fd0003b0802e035fac00200802a8b004f64813809998c0072083598d0005e080b823dc9000ec0808fe1009d788034168e10003c080424301786880080a23559000008800a9771fc00ae0801fe117a16880300806fbb006798852a4f60f4012c0807e2f00259c800c33f64c00040828e0d00009c80cc08009a9002f648092021f5000220c078c0006080003b046b00802a08007f7018f9c802c0804bdf005464801e08005151d9588800a08000e301781480180800d030017648056080079d0701f88060080735b010d3880640803a31000d208044080ca09003f8881240800115028b9080da,
  0x806d250170bc80a009a271500000c8056381250001e080097152bf8c804e0803701001d18817e08000c5080030501de750210080143b034b9c807e0fe760003e01fcfc004e0800527004b08802aa9f5ec0058080244d00138c80ae0800cf1054cd8807ab8915400364fe8a8001809bae8002803ad5800060c55a400020806f5300c2d88004080377f001470803808000495c7c408096080023b036164803008009855bb554805a0ad18001180809ba1002730800e023abc00640739d400ba080014b00fcd8811a07731c008c03113c001e083330500023080180801ff3006dc080820d3c8c018c080280d0254048050c2ecb402801a75ac00e40800a7542a2e48036343bf000320500a400460802c81004da08012080568d0026ac8020080d35500349c8006081619b00185080060800223080029502c7bd001e0805347000508802e0800233a4444480a411d6bc00062883b80262,
  0x8003f50713f4801e034800000c08003e515a0988008080021d080026b02e5b9002803559800480800407026f8880f20354dc003008000fb01d85480a208000590b82508042082b3d900017c80400807d7700024c80d20800f0b20d0a8808a087ccc1000084805a0531000042708a5c002a033e2801080800043080010f0398e9036c080027705ab4080bc0800f5b57275880640800665003f00811ad10de400b41693ec00480a1b8c000208015d700f1d0807e03ab4c0018029d44001203cf80000aa084140006080036d00a9e0801a1e39dc005a08cb4800069c4924000c0800e3b00628c807e19b4a800b41c517000480815ffb000460804608005a7015054815e080464301a51880580803091043bd88092080380b002644830a08250b1000630800808045a300082081240803275004ff880b61e4b7c00b8098e7400242ebb6400ba0800d8145ccc0803208183f5001c848030,
  0x3fc06002a0080275f067560844008002d700b8a0800c080413b008738809a080052700e51480140801af3004bf480181406bc002e0800cb30071a08042080118d001014803602ac30000c262578008c046b4000180821067000f70805e0801ecb0025ec81680801c5500950480740801d3900394c806c0533740012080015d080042d00fe6100280801e4f02e5908030129630005a24d50c0024080ef9300315c8032ce2ab0011e080d92500029481202ec59c004a086d6c1000200800608264370006c480780801e0b0273d48042080034700b98080dc08007cd0ce7a88062028bbc0076080020b129738812e08007bb198c2c801e22618000280803ba7000450820a516ad400122360280078080022d00db18809e02dba403000800c9d0af214800a080060710e288801408001b701dad0802a08000c704ef5c809008030c7000e3c803602b4b000220803277043254801e20bdd000a80212a000d2,
  0x39108000809e8b800700a3d880014080dac300716080529022ec000e08005770095e0801608b61400507cc0cc003408003057241dc81dc4794f4003608161830001888046080033700ca7480260802d1f03e170801c082a6730003a8801461f81000423a84e400f608007eb038860836abe7b8c00241f2d2c004e08002398eebe8800203c80c001e0f31d80030080091d0d6978800a026de4008406147c000e189a3000300815221000110801c3e974800260800b29011b9c8052323778000c08001af00cf9080485509e000b0ad6740004e080589700763c800c475874007c08026d50eb23c81260800ce342e08880860800223080058f00a6b5002a20583800185da888003408008bf0219308078080abf50050a080309f8b800056080f8d7002c3c8090046afc002e0415980012365c9400d8097e57f00000c8072,
  0x176ce000ae080c4a500486480b20800c830239a08140037b2000a208043ed00915482c408042cb0005248012da9530000a03d374003c0800277008c64803218b14000c602aa9c000608012531386f8804259fac400581263b4000c08119ed0013ec8050081631b0024a48070080013d010c148038091c00900001c8036331280002ec56184021c01acc400fe89f0b0000624c554004c08000df3455dc803026cfac003c9c197400300a1874002a080287501fbc0803c0800b65035aa8801e6f4ecc0084080621d000f5481040802ba505f8248006080614b000910803c06b8780034080068500e2b0802a0808c9f00195c803c04a37c000eac5bd800041d9be00050080103909488080580202b0005c2ba0d80232049f8c007e08007c9028668806e08025cd050fb480a039f59402f60805ad300da30804609c987700000c8036,
  0x804fdb006454804e3979600100080208902cca08038080bcab0004d080760800125012ef480200c382690000048022080098f00ba00801e65b71c000e513e68005a8d703c001208005514141f08030081edeb0003b0800cbf2d68003604afb400e208029d5003d68830008359290006d8801e7096ec0086080f50b004c60801c080002b073398800e02e12c006aa87ed800200800a630ae608801e0452140064080021d0646d4805608001011d88888024a2b680011e080d4b100056482160437b8001e8c51940032080092b0086f8807201a2640042054d70001e079e7c00041449540110083e6b300058c801e0cb89000160800f0d0270fc80b6080033b011908807e0800ad9007c4c803c5684d40030085511500002c806608142250000c880220ac2b4003008002cf01536c80020814b010001d08036080e8e50025548016080056502a46880445debf00048,
  0x8000c5052b00810e065cdc0014080413300824c803471fa6c004a2863c0002e080011b08003ad01f85500305492f4025a7cd23001e0092290027c031858001e41f8ac000adbfc1800180bd7f8009008049e70096488042080033b08003cb0054850024080021d4f070480d208030b90354a88044093b00000c111ea800187fe3b800b80abbe8002a102cb4000808000a308000df0966c5002e1295e8001208001cd08006bb009a8d000c084871b0000e4800e0cb8d0007e08134ef0031cc802e080ed79000ca881bc1666e000320801e49004f0c807c07566c003608002330486d8804e260ebc001208010bb008538803e01eadc005a080d1bd0023c882f2bc093400260800821006028814270e00c01203af56c01ec08013f9032304808a080263b00af38805608003cb0138a4801e0810f7b000520800c044b88005808ec98007808821030000a88056,
  0x3df2bc00820804d27004878802a51fabc012c0fecc40026081280b00376080121113a4004608033a3010950800c08003a100e7a880669a6b3c00560841fe70000a08016080002b080004f47085d006208061c9000f5080dc15862800fe08014b1007dbc807c0802b7b00503480020e9c00001e081d07100071c8066080b5670007e8801c08165470030c0802625dffc002a306a60001c2974380050080dfb5000ad8822801a3d802ac080014b012a6080040801345022ed8802c930a400016080044501563c80262581e800460b394c0012080038f0499f8801e04b0b4006c2f33f4002a08002cf0069f0804e080018d010d9480ceb573f8031c08050ed001a40800c0ca6c8006208010211797ec804803f7fc007e87ed38003c039a60001834ce50000a080285b003edc807e080004f6a1fa08006238af4006008009fd006aa4801e93edd8000c,
  0x8002390258e8827c0839a4b0000a0804601f194004408093b3001484801008001df1c66bc804408113dd0004048046100002bab490880060dc824003c46dbbc009c080198100531c803c0807115000eac801222b18000069eac6c007403455c00960863e000280ca5f00042032154003208269bd000b6880280ac698021e0803b2300145c81fc6194dc00080b7eea5000004805a11d1a0000a028ddc00720801021155f28803eca59ac0030080741b000b6c800c64149401a8080cb590040a4804a28c4f001b40800d69003468800608002ab024024805a0801f9100301881d404c140004e2c3db400140811ca70009ec803c0802cdb027d1c80a04b5514006802cd5c003c2fc06c005416e134029a08006a100c820815a0801a3f04cb6c802608006470030a0800c087652300011880ea0814021001ba480241005a4000c504b6c003c,
  0x82bc9d0001e881b6080043f0038fc810e20e1c000101b85e0005a0800da3068ea4801e080152b034950800e10d9a40030153b8c002a0800ac102c8608058580a70007209f61e700000c8006080097101194080180801b37001110806c098986500001880200494480006080064900463c8076080715900a68080b60810ba900017c80fa04fce00054020fb800a40800bfb005e70817e08001a50751d4840817cd540032080136d0032c08042076e04004c0b187c003c080750700150c80745a995c0034570dbc000c0a33bc007812180c002c080010106c314803c0802441040a5480540253f4007e08000470800067986d210040080359b00a7a080060de93c0068080453100e56c808208008dd1c3800803e4332ec000608bcb31000028800c05b6a001064abc5c0006033b58006208002f55ec1248160241cec00300808d3700573c80861edfa802a0,
  0x801b9103dc748302080034703f2f8805e08003292f666480ba262698003002482800081276b800220800aa9c57e64806c080886700195c805c0800de7027e6c8058081fac50007d4802608001d34d4b08801c08000d301d0a080e622bbec00220e1e700014080092f001ee880060801733106ec48004099f3c00260800371015298803c0802b330a8d90803c080c293000f288078080078b02ba48811208d8571000024802608333fd000178804e08004cd004eac80ee0801aab08c040805c0882e800840abd0000f60803af3002ffc811e0707e8006c0f240001c8080014b0c90f08054082ab3500049880e604618c000c2dd1bc0028081b04009c0800b51011cc4800282b3f80060080023b0082b8802405ed90002803ab00001297de8c00ba040cf800140491c0006a083682d0002ac824ca55cdc007a080da510062e080ea08009ad04924c805a0800eb701d51881c8,
  0x80752500577c80880ed24c044a080336b07377081f8080023300d68080500814ab30000e080061f37bc002a08b88001ae0800397013e0c803208002b3936d4080300e11a000162e13dc000802f0b4000a7bef10003e03b54c002a0803daf0344c0812408003290800427016039001a08001bb035a34803607ae5800041f1250000c08009f7169e78802a0800679025e848074080036d09571c8004080833500c41480aa098a5cb0000208010080010d08004a300dc81004a08705c027c366c34047433a88c00cc09f16c000a080045d04cce0800c08070630015d880247e9f000012087174003208006d301b958804c02e9200044080663b000ff8801208076b7000884805202d81000420800617013e248002080032b27ada8801202d3ec00482fceac0046080022d00a2a8801453e8a000280800a7b0874b080326d3a6c008e283230006e0396bc0214,
  0x800097038b0881b208060d900146c816e2f1db800a847276800ae86b9e4004e7bb0b000520800191080051100d71d00960800d21013f20803c080027738dd38803c0800b2d005fd0803e0800a61005554804c0801cb700f3fc800e080382100080080b80802f11077d90815601cc8c00de163098004808004c70dd1788086080215f00151c800408038d701df1c8032bd2420000601d14c007204c670001c081808b00016881882c688801d82073d802cc080349101b6208046080368f00236480f808064010007c4803c0878af7000034800a083059f0000a880d208012970082ec80383d3c64001e0a44ee50000088004091d40000c0800e7100ddb8800e42ce8c00d20800b990910e880400821ca1000378803863740800360806e9500307c803c08001f352796c800c0956b400ac09c68f700000c8020023114001c0801183022e9c800c0815c19001044802408a2dc008409d608900000c8098,
  0x800b15020dc0828e080030100f1bc819a080218503dcd0809a08141070025ec80321c7b480078ac9c780028161f880012117f9c00b443821c002c0800a670022cc808208021410023d080d80800509246a8081860800af37ab1c4806e08001bb01920880040800bf5002970806008033350413708020031cf00034081f7d500049880060800107080023b0107ad004a0800a3d02aa188078210fb800220800935022a04800608003b303d4b8808608025730e45a480660800d8d0050f080e403b228018608012290062ec819e0804d1b0027a082dc086bb1300003880e408007ed0054a0800a0873e5500005480e408002e73c855c806c08004e1006174801e08003a90083d0803c08016e5000d38802a081c003000294806e5db128006c0ca970001020d990003808a80050000a0800a0803a1f0519b4801e0800679acdaf080140812599000b18805212f6b4000c0848a6d000264808a8edad8000c0803d1b02c58080681ab130019c,
  0x8177c004e0295c000a609521402c408004a302f34c80ba6e3dd8007a08003710ea25481a80269ac009c09dbfc003207ec98000c051700003002486000541e989800900b4f88000a081e7b50000cc804a139af000060a3cac002204032000840802c57069408809e080065b029c2c80643b7654000217c2700036080476f001ba48096c0b4e8008208907e70000848074080020b3f57bc8244080032b271aac80bc081273300029c80b20800025080003d1ad3a900300801ddb0013f880140808acb008320800608021730018dc80100800af10067d4800e0800b8d004bf8801c08006650202e080920fd31c0126080041b7b3e30830a080a85500c8dc800e080221b000ac0806008005cf693980801808bcf000460c78fc00120ea660002a0800b3f005a6c801e08003f10205b080180250e0003809b6f000040286c8007a0802e3706ebf4809a,
  0x2858000580c237001280c718000360805713000dcc802a29e9c00004c8de880014080101f00227080100978300030080993d000450804408005fb056ab8811a0b9c013000004801c08921d900003c807a0739b800341c1940001e07548c009eab1b380088080b795000dc8803c031bc0008c4ca938031c66633003420a1e0e700000c807a01dc68002817af48000c1d4e700012080017f0ae2f4801408029ab00413c80307f37840028be9dac007a08000350ddea0808220a594005409ec1c018c04fefc0020702a3c000a03ceb8005022dde8000c0828af300007080300800199080042d01abf1005808014a10594c0803c080a7e3005208800224131c000c082036b0005cc804208002dd2934e8801e08d88d7000014801208070ab0003c880b80825417000a08818609be5c0042083de8500004880920802d1f08360c8024,
  0x8000c7050080802409d65ed00000880cc0803ec50007a0800c3dabe800600800d691da128810610000d30adab482880a0adc045808005d1155bdc804c0800083080041b051d4500d208017bf0aaac0802a080076d369b4c80124cff38000e08000e507beb4800a08045e3001cf880200803805000d2880241033d00030080276b005dd080ea045f8c005208000fb08002510120d9004e082b6db0006b4801a08135af0017f880520802d07049ee48020919654000c08105f100074c801e08004c78c3ab08022080665b00e97c809208029d701bd888046d04cac00120864d8000808000f112f728805a01cafc00940803aa90006e4806e0800283019d9081184d4d20000c47b1e8005a05cf94008a08073e500ccc080381529900274b20de8043467ea0000106865e0003653f04c00f608034130127688006adf0ac002c0809bdd0005748010c4db14003089430c00061f0998008c,
  0x8053150002f88078b0b238001c493fb0001406936800c408005b31396e0800805fad0005a081881b00027482ce0825000224057bc800a62dd4ac03740800ac19e66d4801616e018004e1458540002179b48000408027c500147080264ad5b4001e083c9350001288048375b98004208001c106aaa4c0ac5cde64003048f3b4000c080189b03539480240800f4701041c801abb4ca8000438cf40000c057a080044080094d05ada08042044abc006a08000fb01a838805c0806f8f002a70804c08032f900358880200801bf70177c8801c080003b37b000805c0b1d28002808010c9030048826c0804091008a2082880c0c50015a03ceac01a40a7292100000c801a080006161a620800c0378f8000a08049df032a6c809e0bf428005e053a5400300800de50690cc801e05586000080800287080042500a87100280801c450783c08020,
  0x818ac70002348096067518005a59213400b0080002b07be6c814416fdec00280bcbbc009c080720700f8ac802a0802d1f005760800c0cec28002c080014b0140308028080eaeb0056a0808c4d7ea8000a2911a400021026b0001c057078001a0b710c000a02d51000240231180012080003508003971f3d3500560802b6d00060880460802ab9003dec80260800a3d0172c080160802a9d00084c8042086c8390000f082280800ffb012cc083c00801795011c4083720508ec0026081aec1000670800c3709780022080297507f3ec8018323fc4000c08c3709000054801804ce6c000ea18360006c08001a55651f8805408009f5121a2080188d8cf0000c08175f9000118800c08000350800059a10ec1002e08011fb0026948074084f2e900010c801276094800780800bcf428e28804208000b508001e705830d001e0c7f48001607290c004a172ee800a84fadc80030,
  0x8009f5007128802c0550d00006080031d080047f010ec50054080094d03bc5c801243c62800900218380018080097700a6e8803c097b27f000010817808011810028e0801808006ad0249908048080025f0aeba080960803ba500111c805408db4850000248026b111000352084e21b00009c80a81d7e640008080a79500b71c801e085d9310000408004318c1800aa0803b450003c480105c0214002a0395d000320f206c006c2f557c00660a4218001c78d3b000546df488010208018e50d99a48116080b7ef0028a8807063fee8002c2e26a000120803aeb000e5c80b2080025725f1e8809e07e22c020a0bd6c80234080067f11fea0809c2fb318001603fb7c00060800119066330802a080058103c21c806808002e3b7699480f01709d400300940cc005a970b68001608000e303587480189ed90c000c08811c000c085944900006c8084,
  0x738e00010080026b731d00804a8194fc00120856adf0000c880220983b0500000c803c02136c00080802be701d9b480ee08000c1080015d02b7a1008a08002ef00f6b4805402067c0008dd011c001c08013df01643480ce027a00010e2d00f4008205ca60005a080027710c2848302174638010c4233f0000208013ed00329c801208000650694a8801601a6ac0008080051b009694801e083876700031080125562d400280530340048080892700089483a40ba6f3700000480302ec72c000a032f1000422a837c00022eed48007808004b1004df880dc06b580006c080fbe900013883a208050d50004bc80e605256800061349d4000a0804e350012d88024410730003e071b64001e0382d8001c080080fc8ab408026080052732eae480e80e400c0110080c42d000314806a210690005008041b70576b0802a080178d14a014803a,
  0x4f0f50001e06e364003225793000160dc26c0018082ce8700006c80063d02480020080146f1469188024a16900003c08028f70ca168809a080fa130058bc82f408009491114748006089f7390000608420080004f03e3a0802033ba2000600714a000606287e0004e028d6c008808002bd08003cb005b15003601d4780002082e41700005c800a0800e3503eaf08026178954001e181a480012080f59900049c800a4ec6900026098af400ba08030df00d510804207a51c003c3fbaec0252080020918fa3080361380140016080011b00df98808a3372e400200802ce30010f4800a08030d700249080200800be909df70804602de0400122da6e0001e0818589002094806817263c00760303d80104343ea00214047c2801dc080341900d0c0806408000b50800355054b2900d40800de7001d90816e08016f9001d1480dc080033b01929c800e,
  0xcac4940032080179f0103788012080007111263480120801bbf03377080caa7472c008006ccdc00660668b00258082069b00070080d02da3200090159cc0001808015970043b0809208015432a7814810208006f704d2488214029940000808011ef267fb080160c5de4004408041590399dc80340801b83004c8c800e0814c45000718802808076df0093d8806e08538bb0000ec80a60800101023700801808011c3000c90802008001af080075500b59100520800199013494800608003294b48608032062ecc0016b65cb000e0a16570003c081298025603819c01c408037f3002ffc80782d60ec00960c5d8800b40805a4d0060a0814a5a18bc016608000d315d200807e4a193c00020803c0100cd0080040802065029ef880682674e8006408000e50191a08002050b04000c3d910c0028080080f0059dc8080080012532a4c4803c1d07f40036057b500040,
  0x80040f694dd0816873aa0000485c39d00002080649f00034480cc65ceac0004080044968b56c806e08494f500007080a6842acc0032080a8b5000340802a09e76400289f9264002605d530005e8b3dac02f608006b90086d881480800097dcb408807e19f4ac0026a36db000345b20d8005a080006d07f26c801a067e8000280841c1d0000f0803e08115a90027bc801e08041bd002d38810008004bd0b8c388002080267b013fc4802a09330f9000020802a080329900e624809c01b1ac007c0773ac000609f3300008080023374ac8080521775dc00c8080049d008084809608015d7241ee0819c08005db0f328880fc0800e5706753080da08794c9000044801e08055a901a000801c0808f1d005d4880020801e3d011c0c8030080132d1b0364801618d7b800ec0817239000b20807208003e500481480ac081fa390001148008061cf400829d527000260a66940004,
  0x8009a900797c801e08067cd0002a8810801e3280004080075100ca20804a3eceb4001608005c9627360800608064f1002454801e080004308a408802a08002e700d7f48042080c0d9009fc0800c0800a7f5487d8808408012412042a08122ba876401200ace2c0192613888024a082d4c70003cc82de0803fd300a7688010041538000c08642bb0000f0802c08006cd00350880e4693c70001c080031d192738801e080018502cfc4800c080147100159c800c0807d4d016164801e0802d89003810804a178b34000601ccd000120ae1c4002408008270020848022050a600060081918d0002a0800608009e39dd3dc801a0800b9b070120800a080146b1e89948026528ac000a0aa5f80006008000130cdbc081e8066d10005a080a97f0002cc80d203795801660480e40002080f89f000508800a143eec002608000e5045bc8c01c080f8d70001b080d88fe980007e0800b291dc694805a,
  0xdef24015e0208b8007c081963d0004e0802a080448f00297c801e130dd0003209340400041b2d0c017c207a54036a032cb802046fc15000f0080009701ab508006080b813003174801808000b30548648042191e500032dba7cc003417625c00328c6740000601cc9c00363417f8000c031db000a801ae60003a080a3e70003fc80a41d2c3c00a80882abd00001c804204f85000041b13f800aa03218c002e10906801a015c2d801a20811291000444809c080006b080028122209d0002397718007001e4c801a02bd308034c185ca000440801e2b01f6a88004041bb0003605ed4c00140920b17000044802a08002933f48c88072025fc4002208002bd08b8008024083cddf00004880129f5dfc006c080042767f05c804428ca3c004808004ff28ef4c81b618926800a2,
  0x868e000ae0445bc060608002a50824e880360810f730003cc805a08001df5bcf38805c0806689004e20804019aee00050082094b0004408060159a000064093be80048080092531a8c88008080080f17699880e8035208003e080c02900013c801004d01c000e081662b0004d0800608001cd04110480160205c8005608005bf0100dc800c1dd2ec000c08171c0012080023305660880a20805ad3002ce4815007648c011208002d7010350803e0419fc00f406e66402a8215fbc036a083a9390001388038024d480010080107b2eeaf88050080064d241ad8801c080899b0002a0800c081a281000a688032080cb9f001e7c804602a6d80006080a105003bc48014080004308000532c65dd000c024fbc004608030e504950080385cc05000162b947c005008000e9dc0b2c814808004559552fc80860803c43000478801c080008b080018d01e2d1004e0b51040002cc87b0005e,
  0x804ac300060c802414823c0032026a200004080244d00388880320ff4fc000a163ce0004a0800043080016f05d25500100800b1500588c801408217ab00007c80060b20e80054c80ed0001c0805347003ac8800213c67c000408013ff22647c806e080313900413080364173d4008aab9eb00004080046900829880540800c0b746700801e08577b700015c804835028c0032080128f046550804608000596b9e148266084e71f0000588072080109116900c802e08d465f0000188044082335f000070856a6f83a4005a13e398000402e020003008008c32cc7c080c608039af00e244801e091a88007a79769c005e11ee18002c08001a5020c90801e07ab6c00100803277000684800612fa98002049547800280af3c800300a0de800502cd6e8000c0d486001000bdc6000f6c6012c005003010c0006ae43b80094,
  0x834b3c01d411281c00300802f5101f3048070080671f003e1c802a0800b6f160020802ab16ce4005a085099b0000488030080184900ae78800c08fe2000543000003a38908c006100006d05514c801823cb2c001e0800e8f392f40801e080393d00d314804a080690b003730803a020454000c0649bc0050083b935000274800c035c2c00220800175080030502c479003c0801ad700111080060d5e3400300828bc50000cc8002080109d00188083f0080295d07ca2081980801145007d5080d008000b53555f08014178e68001608000a308000bf1c20b500ae038a6000c202539c00480800337016d3c80048e82f400506fc9ec000a080098906a5f08036080059307be3480180800bfb288b6480420800ddb21c7b0802a1aa39c00d2081244b000618806c080521f02df60800e1035dc000a080008306549080240fa6f8001a08004fd08af7480f6be2f5804a80801b3b018e588308a5a8b8002e,
  0x78518004e08002e7004eac800a0802813004b78802a0800da30010bc803008083b900263480da080051102ced0803c119588001002e758005a0800b6573d49c80320803263002980801c08014cb0024a8802a0800e95002dcc80ba080a4ff001680804a0246a400047b79a4005a0781500006083612500054c80b0040a9c00cc080b31d004334803a08009f50270a8812e1e00a40100080006503b754833225e3c800f009eaf3100000880ae08003fd20ab4481f20800359aeedb8801c0f2e20005a082abdd0000848014392ad4005a080037118b03080040800dab47ad98807a08072a3001fac803a0801885000ea080060805f7b00939c80740802c39061b1480fa0800089025ae880240801de1136230805408039eb03aa5880144ec5e000100801393003480800ca8688800d849cea8001808000fb01a20880200805975006578803a56e1340110080050900ec9c83d803e1f401b00854c9700008c8084,
  0x578c2c001208004ff0516f8801c0816eaf00279080180801445162f00801208001e70a81748044080008308001a3093efd0042a75bb0012a080345507c374801202d43800500811435004da8800a06c804002008532cf00028480282bb684006664e5e8001a08002092a605c8058083cb110002ac8032080112d03ee0080de1b1084023208003470047a081fa20ab240130086afc01ec0801499190fec801a080040f031880800406c528007408c8273000050801e080100f004c7c80160800b15082638801401a800007001e2a000e408154ed0002b8803c1445a0001a08029650055e480720817153000188801e8c744c00244af08c001009a397d00000c803c0805cbd000a748060080014b40f704804a054bd800a80801edd0064e8811a01e1dc008808004cd08006a100461501ac0bbde4009a08000df08006650123a90164091249f000010820e08014e300c81c818e0dd648005882c0f80020,
  0xd2264001e08003cb02826080200804c2d0187a0805e08031ed001b24805a0800bcf038fd0801a080151700e5dc802e08001cd03ab608026080925700d20480043d821c00a808001c90123548036080c29f00027080080800e092cfc0080a614cc940096d58b38000608024d7038034808a08003f126d07880060800a81025074807408001fd080023b017255003608001af009778800c0812ea700019080280801733000d208002081044500050c80b22243b8005a34bc3c00443428140028081079500024c800c080a0c001202f250004808fca000ae080049302f40c804e08003730762d880140800b8d02bc4080822748b400200e8a84004c02621403b02993b4035208002f5091c208006080016100f30c80140df4440022080594b0078d880540800107080023909da4100a408000a301ce988006080405d02c26c804808faac002208002230c81a88132080994100e22c80840814c630004d48038080092f31fcac8018,
  0x80007103ee2c807808002e301aa54800208046810009808006084149500014c80360cb2e80028043a28003e05f624001c099b0400260534f8000a4dcd6c003e0266f800b203258c000230ca40001c08012fd1afce8805c768d30009c17a75800042ea1f0006c080010703d1588072080e83700039c81aa2ed88002ac976758033c25923000260800dc908839c800a1dc13000080b2dc0000ab0edf40056080058f2a2c80801808008a509005080700800745083a90802c886ad8003c08017bf00dbe0807e5847740066d96088001003fbe800cc4f27e0007a18c04c003603cec0002a576aac002a0323780010081510f0000d880200800fb50016a8800c54e6e0000a0800ce30ac3448014080015d02fc8c8132080296909be008660085570f000140801e03ad2c000a0800329194790802a,
  0x801307107c14800c4b4f3c0016173fd0003c0800eb101a9e8801e3ebe9c0018021aec000cd790c400961a605800120825cc70000cc803c050bd4011c42642402ee0a43e27000008813c0802fe7008fa0802a2da104001201b8b80042036cb4001a08038330054b0803a0804165000dbc802a080102b00b0b880960af794009e08169a5000940807e0801df50030948022080b54b0013808006088424100006c8006080009708000a706817900180801597001cc880420814bff001af48032082f9a5000190800a1835940032080028d006e78802a6b347c00100694a400aa0e6750002208013f300d3ec80741992dc004c080122320c49c803c02237400240802f4502117480aa02393801da0b44f405f8022ee4005c082cb6f00013480060805123002f3080f4080018d01dc88801e28c014003c08087dd0009e48008030efc000608012b9010c888052,
  0xb29978004c0461a00120080229f0917a080f61e05f40002175b10000a077cf4010e0800083877f80801405bec80054dd7e9000c67aaf5c01d40c001c015c08030b9003f64819e08011fb007f28801008284ad0000a8802a08030370487ec801e70564800120a626c0060080004f0b3f64801808000b5013bfc80ce0a2e3bb000008801c049dd0001416ecc8000a34ac9400aa08003ad0062e082b8505cf00016a26cb400a4721454025e097040000a08002d71f935c80120f2cb80036080042d40beac802450c52c001e025d880014081984f0002508010080132d004f50801408030e500257880600319e800640b23e0002a0290c4001e080035f0cef7081640cf7a802b808011d700803880040814b850010b080d80817abf000420809e081545d0001c4807e4db1c800d2084530b00046c8024bb5df40024,
  0x808369001c9080f01da2f00136039b6401462f613800300800137080015d022409007208003b3014ccc808a08000970a38e0837e4a3e6c003a09359ef000030801e01da0c005a08000a70800167030601404e08018c113a8bc8048082140100015c8032d5ab500046184464004208007790040e0812208e72ad000034812408011450042cc802a319080003e021424003005a6ac001c0800f0b004704800e037090002e0800d215fd80480140800871004f9c8090106a2400600800b7b074b94804608001fd0ab7208066095f33500000c81d61788e8001c080004f0310b08036055c5c00b008005270702ec81020824c590001a080b81bc2d0037a080021d0800251034b0500340809e81000d2c8018068bd4000e080010708004c101b3b9008401eec0005e03c8f4001e08003ad1e145880020800a6f860024801c08029e90061a4803e080f1b7000b9080460538a40066080015d55eb8880b618d14400ea,
  0x805ae501d6c4805008030290013b480240bfd2410000048034080016708ae9480080802fdd00997c80102c307c00244e609c006c0b16e400180820fef0000cc801e0800685014040800208002c501c8d48096080021d08002bd0213d1004e080033d004ec48030020c2400223313b000360800f0715a29c8002084964f0000a0803a714ce4006805707c0082080007f06130881fa8639b4005e080010f823f6880e40809df10005a0800c070758006e01e43400104960140032080b8270003f88118b1b988021c08009072e6ec081be1ce254001e0800a21006218801eb36234001824367c000c06aacc0046080001708000290ecdd9009808041110061b8800cb38150002408412310003e880400f5a18003c080c253001050809c080c42d002508801408121b1001a9080a23c3524001c080049308004d500461500681620f4000406a6a40020c35bcc00340800af102c5bc8002,
  0x8415c007a43f36000b20800259017c6483f016dafc00140394b4001e1e080800665332fc00160809ab7003d8080300800b29002ee08012028374003808000f1080041b02363d00063da18000ca086be33000024800c11abf4009002aad4001414e214000c08008ad8462148030080f6070007b480180804813002c44809433c354006803f19402881e7f9c00f0049dd401c008d866d00003c81c4080c95300031c813e0800ce50d47388064a36bf0000c0800f5b0da028800208001eb00938c800a100015b0259808090566e20001a0804ee9002bcc80102a26640062328288000c0c9b30005ad5c6a400160f5250001e2dd95c00061678680020083cb0b0003e8802a0808eeb00397c8034082e25b0001d48036080f04300012080a20801549226c44801201abc80114453a5004104a7bf002380800641b5cc80805a,
  0x8000df10dfe880840ce1f000560d17f4000a06a1d0000c34bfa800842a2cd000b008001017e865080304bd3f0008408005297930d8800c0811933002cf0801223a8fc00460800a67114720806627fb7c001a08156950002208108080080f003790845c08030c7001fd8831208000df022d2c80220c74d0000c080b6870019c8802a080892d004944800c023b440030ba8d2400120fccd8002c08270230002b0800427b9b80036080087101cfa48012100004705ed58801e080039704df1c806c080555b001b9c807a603f100016bccc340020084054f0002cc801855843400ac08030e5002454801208021fb0e6a18803e0800df3008b4c8082d81b48001e1bce34009e2d7ea000041dec08002a080074f3567b48008c98b94001c7bcbf400e0080037308237c80fa08036d1001f98815c08000a3080017f031c5100bc080346901439880666caf9c001c,
  0x37bf400522cc970004808000a716cb60803c27859800360801253004f44801a08005fb6bc4888030080251900594880b40fc500001c058ae800180800251012fd8803cbc78a00018080017500d0b0800e19f2ac0030081ddfb00044c803435879400120801069008958803c0258f00002080195110d04480ca1649b800442d7db0000c080112d0030c8802e08000ef0e8f4480180b43e4000e0676300052024edc001e066f30001808003cb173280818e0f2f8c021c080022d066c7c8010bfd7ec0006080075100f30080300801c99042d208024080298f004008808c6c254003c00801ddb081bc081ced0a3cc005808010a517ace4803c0ec40c005c083a20d00008c80460800335005208804808000fb08002390d7f890024080049d0043e080200245e0003c08000c106dd08803008020fb002818800604673c00280805d55006954800606d9200084,
  0x80061f00e41080840800cb50025e880100801cc909f678801e08003d75cced4806617754000e40801f7501e8e8802660140c002e08000a30800347026cd100260c58e21000004801e08217d90001788028a0f7280026c7a1dc00a008013df007224802a1d5f9800a20809299004be48260569c8c01d225b27001a6080b50d001d7480ea166ab0007c08004fdc63e58803608020c3005184807408000e501eafc800a08058970141f0801e26ff04001a1b4480006a0816009000294806c0804e0503daac803e080003b08001910c9ec90022080075501eaa4804e0804ce7027468800808025130088b880300800259012ff880402a98e8003e080166d00fed48022080030108003a1014ce90002080067f01f004801804c1cc00040808a8500207c80b6080111500e7e0800a493be4000e080023b05be108094080f8590010f88188c0bc080042080016f181b7c8522080cfef0012b080b810000170d158080208b1140002a0281e4006c,
  0x806bef001018805808000c508000e3014389003613c5b4001a040f28005a0804e850017a480a20800f4700979080484e7a800138079f70006c29b4780100078108002a523974001e083b4af000078801e08017b900e6dc80300800a9900180c801e08096fd00abf0801808031a90657608056036554014a080058103586083fc1a51d8001644118c0012082f9800240f9db0001e4c8c6c003803d66c0040080653900167480ce08003b9214e6880662ff80400880800e1d3bcae480740848cad0001b4804c0803991074f7c80360399c0006261e584002e0800b5100222080183517b0000808003a900622080943c3df8000608001bb009da4805a080095f0176e881280800a752f9d88811a02c97400e408002cf4d0954828e08006a100563081020819d65000c4c80280f5afc004e200ee0003008420d90000c0800eb5256c000a2dc9f00050,
  0x8021af00734c80183002840048080fcfb00086c803a08023350236a080020806409001a148076080201b0066f081aa083655d00068480f20800c0797b0f8802208009773575348128417b5c02641042f4003a08041cb01b9188020269e2800700754080206024bfc00a80803ad501f32480721693e800360e323c00a28d56a8000a08551c900003c801208929f900006080180800cf7005070800806fd6000180808a410001d0800a0800551db8bec80ba0802a730064c8800e0800f7f00567480f402ab4c0024080203307dbec80900800241080035b011a85002c080091d35a59c802809156c05d85dc1e400160800ce3065298805a0809ded000654804e0805f77001cc8801845c498000c0801bd901faa0803603c3cc001a08003ad498d40805a0811eff001abc8028080082715c48c80c608000652fa81080200337100040080043f00501080ba09d6ac700000c80240800107080011901584d001e1536780050,
  0x955227000024804e0848ba1000078805c3f6e8000780a623bd00001080580800acf03516080e6080658f000cbc80486616cc0150080081579a23c8324083529300004c82f41332a40016080151f11b638805c080611b00f530801008016db05a7b08006086420700009c80380800b47003674804e0800aa942d74880662c1e7400ca080943f0010088026080086909e2dc807c080045500de54801e69de4800180800b570923b8800252e4dc005e09bd18001a0861d29000064801c37395c00ae080229d003600801e080003b171ffc802008058d500f184804e08006fb003fc880ee080006d07577482e8080015104f98c80ba01bbe8035aa1d8ac003c08035ef01ef84800e3a3480007001c260001a39f56c003c08009c708aee4805e2762b8002c0cbce00096080872f0013cc80104eab840008021af400061092b80024081bd510000d0807e9c18dc001c080037339a77c8014,
  0x9aeb940008080775f00023c802a0800d3d01f4c08054028498003c080152b00fda080b80803871007890809213ee8c002acde628003cd1d44000a0080ee19000f0081b2051a84036a080aa59004f98801e080389900063c800208027b9003098800c4c0e10001e03b7bc00580800065069c6c8068086959900019c800401aba4001e080031d0652b080243d9b780030080771d000fd8803861c748009688aac400d608031ed004f80804e30c12c004a081afa50000d0810c98779800d4045fd000fad3d7fc015c082132900033c807e08016d901f84880020ab25c005a08024dd028cd080ac0f8988036249a39c001008000e90b6b448050080a04f00629c804603ac380008080368f00051880100812a0f000108800689fa240068071834001e054b80000602e204009a0807a1b00264080065522940018080030124fb648018,
  0xa2135f000014805808005bf07224c80b403f2ac001e08395800660800935084bac801e08063c101d2e080b608302030002d4821a0801bc5000b4080de08093dd000354802601ffb8000408005150152d080361dc75400925caf2000460807edf000234800e15962800288e60f8001a1dd2bc00c60800c314a2118801e080510d0046f480940b7a5c001208027770020a0805a080139d0ac41c807881de8400320d5938007233b164020808000a33521dc814008077a70038fc807608016e10025f88428b617880006257894001c0800f5900185480320800049039b00802e06bed4005479902c00184f0464008a0800cb50066a8800e080543500188c80226d13b800320812761001c3c8078081e26500110c80286344dc0090080289f028df48006080016715f7f8803658026c00380808c890015ec80702f252400085c255c000608003553ab4d08046,
  0x28f530009c080157d024b58801205267402e40803707000b3c80600e182c002e4616d0001e08026150b28cc80680815589001e74801c08d2c4002408004fd056f1c8050636674000c19639c003035315c004c023ae40078adfa5400122939a000bc0895a8003c49fcf000220800a49003a4482a63478e000564ecd9c0100083df1500009c8284b8840c009a127908002608007e149aee4802a08004ff003bf8803c0816c4f00016080300802653019000808204527c005a080013901a5688002c0997c002ab1839000540800b11002db88034080a475000960801408005a7002d288052055f2c002a080669b0135c080e0945e00010802497000480800101801320807c08007c300f888808404ea2000500801edd0094c0803c086ad530000c880c008005ab372188807008042730033d88012022c5c00240a08ce100000c8020,
  0x6ebcc00280800445080049300d945001e08005f365d9c0804ed1472c00060cec880060089e53d000078804a080086927797c80120809949000220802a0815d45001de480220800a7b287bc88002231a7c00360238b800242410d0006c080016f03395880060804b0b00089c815a0816e4100052882c40800c5b008d30816e02e8b400e62191a80024080009d080051b019641003008273f10002e0800604fd5c0010082642f0000b480660968dc9000018801e080269b02d90c808c081f0930000ac813e0f390800b808036070023b8802608000d301783c808e032340004a08035b70684dc80601c90640088080008bb161ec80c2c6344801b64ffbc4005a04547800162c6fc4005008008e1001c7c8004080065301a64c807e23dc4800681d8c48000408271c9000750803c0812cf1000b28808c0803c29040c00808e080ab4d00203480f80c8d4c0102080b2c30014f080160814c9b001c14802a,
  0x802c410005ac80f20801115023af8802408005ab25747080703284700014abd3b8004e0801ca300d3f481360fbf4001080803d7500ec10810208001251ca3ac805a04c128005c42cc4000760801b730638ac8026081dc4b0006b8805808fe01700001880544602f000b4081f907000dc880420b96dc001e01d508000e945c74002e26c970006e028cdc006008018770fb23c8064080ff8b000984808c0802c8100ec5c81de08006b9011a1880080826b8004008011d1008c58802654108400060809ca300a3f08066d25dd4021c7470340424100002f1fc7dc800e0800199031e38803c0802f83009130807c0295c8003c08005c907d9a0802445b568004208008db0465b480260f7b280006c83eac001c0801a0500315c8024080011908001df16f9ed00200804b070033a48016080050b01f9b0800802378000de96e654028c1ab62c00300803e05028c748080,
  0x61dfa4005a083797b0000b08016080d3c9000294804a136d300058080092502820080bc08030cb018cb88076b46ec4002a08131cb00070880623a87dc011a08004fd3920b081ae08009a30281f4804808000ef00ef7c801e0846780008c08c0801080839329000688805408017a5017260809a2cd71400d408005570136848036183e48006a7b42e400140c8dbc004e083fbcf000080804c10f0c8010a08014d500d784801c06ac44001208001670146b8803602a98400b408101ed0000e480ae839a48006e08012310a4a7c806a08029ed00370880da0808acb0006d481ba08011d723b0b080620da09c00fc142dd4004608000e3010758c012330ad4000c080010106bba4800e0833ded0005b0809c080011596fe4880240802753016210805ad097740016080281b064110803c081008d0019988012080041949578c81b20800c250013908006088f0400040762540030,
  0x3ee9c800120804e3d007914801a08007090057e0804c0800745010248807a12f0ec01f6492cd8022e08200dd0001bc803e080125300191080240802849007e68805e056d8402d608004c12941e080140857ee70000c8806c08041150531a0802e080068302bb0c805408003fb0a01dc8068369f2c00125235c8004008000e5022548807e080035502673c802a08002391e7b78800232852c00120a699000c00f6dd0001203bd040030b474a4000c5fde5c002403ba2c000c0800dd51ae3ac80825059b000c00226b002d208032ed00caf48030080050b309d4c80240487ac00460861ebf00013880200804d330021e880840800b2d003b30800a01a94c0066081d369001050800e080392500485c809686759801f60384b401221d1f2800700c0b28006c0803565004740805a080020915075c80aa0836479000118805e03eacc00120800277015498801a,
  0x800a6104a2e880d808002cfa323e8803a080e0b700057c801a08000b3269db0806a0634d400020803ebd015988820408014590cbc9081140a9a58700000881149c572003543332d8004c1832a000060800dc700225c801408225b900007c802869a20c001a08032e90005788058442ae8000608709c0056080707500a000800c080093505a448802e0eac0c000610000250800059094381003c0803b530012a8802c1b0730004c0801cf90dfa588018035b08003612bb44001201b378005402b4700050080bd35000530803a080044f00d104803c08083ed0075b4803008005cb006144801e080595d015a68817c08e0d002100abd30019e500da4000c0ec6a40028badc5c003c5c2cbc0030044acc000208009ef004b10801c080180701f878806016c78800680810bb300413880d0080002bc5d618804404af0000b80808249004ad0804808000ad08002950639010024,
  0xcb10d4008a08002e704593880b20c9b94002c0801e25005e7c8498025f1c00480801e7100086c80a010b75c0044082d341000244800c01e574000a0801c5504add88014080004308001c9055cc1008e080275f0007748030080004f73b8dc810a03b9900024089563f0000b8804e080157f06aa24804c0801387002d6c80b6688508003c0613f00048080474b04d7408084056558000a0a0ecc001e08012410264d880240ff960003eb2d02400e208005d100426080240800971355e48807e0827b450000b480da08064930269d880a67c96d40030080026900e70c80242e0b0c002a5431200044270898040028add801f205e0ec000e0b45c1700000880281d03e8002604e064002a10000bf0cb3388058080351d0023b8805608003970375c48010081df7500194480301870ec0032034ec80010081895b001cf880360801223002a5480506a12cc002a,
  0x83d7e4000a5c3ec8007e080325d000a1480023abe18003a0804ea1009dbc804e080028108003c700646902ea0803095023c0c817a081855f0000b0806007e890000c080078d12f2c88034090a893000030801e086f6d30001d48060400104002a08110bd003660803c2a91080020080e0d5000fe8804e0800313137fa4801608007cd03a1a0804e080014b2275a4800c0f3e4c003002ad8c001e14e0b000540801849002868804e187ecc01fa8e3a3800ba1b5b2400580800239ad1b0481a008010250206e4829a08032ad002d8080f00800a6704e460802e0801229472944803e1e93e8003a0ced240036105d080038080ced7004d08801c4d1e4000240a9008007e08000e90ee2b48026096c4ff00001080520802cff045d44801808003ad29658c80081f1294001e28bdd0002e08064c9006eac8020100003b1b2524803a03888000900872c2b00012080322029dc0048,
  0x297084005408004c701af94806c080066501d8ec8044080b893000604801e0612880012025984006608004c17a74e8801c0800175015b7082cc03ebb8016e520abc013e0800bdd6c9f208090080238f000c408046080099b0119dc807a024440000408085510069a8807a2f317c000a03d770005c2715680210065ab800f0224c7800220800e87001c148042080001315eaf0801208009f70f1764801a04b0f8001c061ce0001a0eb3b4000a08000a30b7918802a1f7afc005a081101d001b3080a204e2c4000608020e3000c00803c0804045042408802a08000f105df0c803c05dcb4004a2eddc80144080017f011ae081e60801bd9004ebc80123ba4d000160801f970120b48014585b5c000a083c949000588804e082487d000fe4804e36e250006608024af0b17a4802a0e0a90002408012531047a8800c08016af00183080121ba0bc0068,
  0x802e19001ba081844d680800a2080052f0051b480060b8998007808000670b7f488002080016102625480601dfee400524f119000c803f520004608001a30d9224801872954c01aa28bf9000080800dcd00ef0080361dcabc011808048ef00033c8156c3a5d80042bbeedc0032081053d0019f08030100008929c59080160802635023ab4804a0b713000a804f0a000487fa2f00006080158f0091dc805a667e7001bca60618008a0800b47001b7c80600b3054002e45d6f800da10a7c4002a087180d0000e0804c08041e70214f8803c0a43d0002cc4e4e8003002fe58001008085d5000378802a12ad7c002608018e50ba3e880880801d7b00f82883b635bab4020e08100b70003c0800203c2cc0046029a30006608077710066cc802408001150a28dc805a6c70c8007a2b628c000a02f5e00012,
  0x1cb27402dc080023b00dfac808e08010bb0b41c880560c67540022081ea43000a9880241564b0001a08af26500002c800a08014e303aab88072080005912f894801eca6518000e08002c50601fc8016123f60001294635c003008004c10aedbc8302080794b00b9c88004b1645000080df8800010087f4530000608038080079d0053b08024365998009a11ea340072036a500516081452b000fb480aa0800df3412df0800c1346a8001008003df0052c880e00800de72a61b8800c437200003a07ea8c00485a4aac000e0ef620003408003d108f9588008087d905000098801e0567f4001e080534b0224308048080bafd008020805e080264b07baa4801a080007f1a12b08144020998027a0b0f94018212b9f000961aefac00224dad80000c115b4800201000013c21da8801e0801387002714804e1419500106080036d0ddd8480f2,
  0x800617006f4080280801cf307c0b0802034d1d0002806ae60003812b4b0001608023dd04b0b48012a64ca000e629b1a4000a1c02c0000208054530017848034080023b015e048002dd66b0002e08006df034bfc800c08034e1000984802a08013870952c8800ec022b4001e091c719000010808808000c1080085101d8e1005608044510003d4800a080044904b96080e446765800de08005270ae3e4815e0803703003b6080640800059322e18800c08000970b55c0809218c274003608014210eb970802e049dc400200800f17006a7c808208003b90096f0801279815c000c0503340012080149f25f89080840800dab05f1188200080132d001bb88372024ee4001c080514703419480421a69880020080189b0080988034de10e0000c32c8f8000e081e14300036480042f17440044090c7c0004aed584006c93690c00200db50c0046100008b0a6530804a,
  0x86098900002c810607d460013a08004c738c81c806a080002f08000e5655519008a08333350002dc80500a3f7c007801f03c002233d770001a2bb134007038fb44000c080e6210002ac804408b48400181124bc001c0821d5500011481140800821012ccc8038080011903d31c80761f4c1001340802f4100188885b2bb28b4002e0852835000108802408004fd1071608012080043f06827480240800ec333cc24810214da50002008003a110faf08018849580001808017950cffb080e202d624006809c1ac000c1cc55c005e080017b030c488066519bf4002a0802fe7000eb880240808e150046808006088ab7b000114803808042f103ffac80160567780060a99c98006608003cb14c88c803608000c504ed20806808019cf05bcd0803608016d9024d1c82be14edc805c40e7c20006c0801b59000e7880280800089080010105d5b9000c084c3610001e08018080160f0275708038,
  0x80df670001a480f20803209001528802437d90000101c8420000620af6c004a08020c307ffc0801c080610900094882b870a4a80326159d6400d00666b4013408013d9094ffc80042b5e04005603e8f0000c492a480016080faab000894800e567fb000ea37dc6c003011b5d400124cc8f8001808007130184d88010080090702851880680800af1002608802e4ef7d4000e081cf85000740802a1154e40006082deff00082080820800577962a6c8018d3b1a402d60800065a6860081d4207318019208000a3080035f0b9a3d01940c348400580826d6100018c801e0800175080018d09792100263cc31400be080024118e1d880085a8a28002a0851c2b0000dc801c0800455080055d003925002c0824be1000ea4804e037d98001e10e794002a2a33f8002416d930003c08080ad000818803c080006b080036d0c520100280800089197790810887036001fa,
  0x822f870002ec801e08059b30082908028080545f02cac0805a07a7cc0002031678007c0814f530002108018080004308000711e38a100b0080113901730080760800f5903e7e485e8c2d45c00b00802f27004aec80544fb89c00067c0b5000342020080026c4b56c00120802f6f000bd8800c40d6c0000404ecd8003808002bd00ed08802208000b5048384800e0cce38005408010790013c08058098fd0009004e3f000f80e0e00010008057a101380080ae1bab6c003e326b2800b2026d0c00020800971bc21c080723f2d440018089a0e50000d4804e08020650014f0807c09a0dcb00001882ae080beb10097f481c0080044f0ce97c80180800eb10176648038ae0bfc001e089864b00002080880801051001290809e1784e400d008024dd000b7c80180804555004404801433431c004e0803d6f00e680804208011c34d9d8c80065726b0006a08519b50000b48078,
  0x2862440010080038f007644805a0800dfd032bf8800ecd417c00160800047080008b032a01003cc7c9c800200931d800460810271000b64801202a468003c0800bfb014820801e1b1584003c01e4ec002a035f880012081b9dd00012c8048083559f0000cc80ec080158302200480fc0946189000014801608006530800853002b09000c9793b0001a07108400042868fc0042080079d0289b082ca0804a4500116480420408a80012063864001a08003e50044e08012081b09d00085480240800cb32e447c801604e7c8004408003b3337a00802e0804d81000f24809e0807a1500218881ae06faec0134080136930e1ac823a1a7c5001bc0a0171b000008804e081a46500101c8066621cd0001803e020000a080f0770001ec80481ac8a4002c77d2e4000a091608f000030809cc435d8000c0801d210c57c0806c0801ca31579f8809e08001c10130fc80e808089fb0016bc8008,
  0xcd248004808003a94e52c8803202ba0c004e080a0570063b881fe7d3bf4037208012bf003f98830014b538001008166c1002e08801a033ff400160a49280024080049d00c4b0803208038d50005a4802a08019150089a8801608037ab0030e480d208082fd0014588006093fc7300000c808c02dd4c0016083a73f000348803008000b5019338800e080458f00098c800c4a2ebc003008079cf00110c807008006550b57f481fa0801393011210800408006fb00c528811408238370012c08014080011b01790880161eaa4c00a801ee4c0030081bd3f00066c802a080021d00d9f8803e0800ddb21e68c83360800a211fab0082709319600042080d74d00077c801802d91c005eba1c50001a24aed4002e08000595a0ea080263a18b4002e08005cf37a83880980ee6d8005207ffd4003c08014e3001ecc805c01fc4c027008011591ac104802e09c56b3000018800660732c0008,
  0x9c4d8001e08012370fe554800402d8dc010e08000fb37d7188020041888009408007bb00d9b0815233a7fc032e08007ed06a7d08182080aa4d00058c801608002bdb9c2208042080107b10a01c8014364f4c0052080004f1db230808626731c00d00e3cdc010e0801d3f0dfd2880200244b8004208010f1003dcc802203e10000748a18f8003408062db00411080120806713003f0c803e0c1510006601e82c004e0800871031dc8800c0a61cd7000010807c080bb9d008328803e0805f3500bd748028c4c0d400c2080193101d9f883b2081e50b0003fc805008d20df000014817a080349d000a3082b826dfa00022114f9c002c08052a5003d4c800c0cb374005ed8747000200800859237490803a08002a10495cc804208175330003d8808a0802dd3031dac803046c29c00500258dc000c1e34b4003408020650544bc802408266450000b480360802e7f0a1c108054,
  0xdbbdc001433223c005a080096b24f9c8816c081d0b70001b085b4041188007242ffec007c2ad23c0080023f14001e117bf0004608026270007bc802a079a10003008008210656d0800e1ef3dc00641c827c0030080016f011c348014080834d000e5c80c60b6dc8000c0826dd90004c0801c08010f3001428803c059f10003c087c96f000168803606a44c001e8285d0001209a793d00000c80128acca800d20818e710001a4816a08b99000ee66bd54002a080024b88f80080060678e400140804223021b84800a0800c6100bf8880420822d110001bc80380957a401421830c0004401f3d8008208004c703906c812e080247f024a5880be08042dd006abc812008023e30335f480800cbedc00100a68fc00422184780002080094f0e8f24800a0a0020005c021f580024080049d2bcd2080361e659c00ae,
  0x80a70f00093c8006081bc43000510801808063b30252c0807a0803cc7030314813c0800397a799dc8002042d300016080040703ac5c801a39b570000a020ea400b60800377006890803c02be28002a70732400d8099854003c3bd79c00a808000c116c2bc82f458defc00100801d41002d3c806e084894900011880702f6e980012080032b0d5804800285b5c00052592ddc03d431ff1c01c6080648d00094880061e6f8400260800925001c30802e086da93000024800e0810ad700195880340e24700024286e780008081ba0700018880340838ba50002d0801208000ef0655448014080143b13f78c80042f046c00240b0f4c00060803577002598804210000672831c4806e021188002aa7aaac009c0802e25027a6c800a080109d0017588036081af170000fc802608010870127f0807806f860005a081183d00085c805408292e50004ac804c03d98c00b4,
  0x80b65700031c803a0801d5d001ab8805a058b9c004a04d290001208002f5011c6c802809a503900000c80060413d0001e080a07900054c80ae080007f080015b23530900d40804a230044f080be102414056a080010708003e5012de100f0080040900bb808012080162500351c8014274594007e031d4800300679b8000c0801093072440801e080b5d50007ac803a080037111d6f080a8137f4000fc03c3a8008a03d91400140801f9d0012ac80480802cb7013c0c808a6c8f6800720801b4f0256948036080e07b0024e88072080e43b004b7480460801faf007ba880020803a13008b3c8090084f7230000948006080119b000d288040080114502b608805a08005110084b4800e9b07e8006c0800d3f03b510805a0cb174003008761c0078080d96f00050c804c04e6e4005408001c900dd1c838a0827ebd0000a880180801a6b0e1948824e08011050e18148190080092b9af7dc808c0802af10081f4801808510050003748064,
  0x84a85b000304800a0581e8006c08002090a50f080c606c774006e080314b000628817e08016c300300c810808027c50110ac80908c51ac01a433906c000c021f84000e080008908000a30289c1003608099bf00032c8018ce405c000a08002a1538830804e523adc0026a2dcb800061c8cdc003c080062b0af07c800610dc18001c080286708a420803c0805cc9005ec88024081125d002be0802c08403250002488010080001f080002b0bf80900c8080485500af188120132c68016e1ee06c04f25a4378014839c378001a1317740072bd6df00048083f2890000e08010a43940004a0812839001564804c1a6f1c00207f3d8c0064081802b00015c80300801de1004bb4801e08000171f95f0800e090a5400400870ed30001ec8024080ace700039c803c4ae59c00180800641049a4c801a0f5650005825f680003c08018a7015588801a080f2f90003ec8054,
  0x80096b05baf480300800a63007cbc803c081a60900071480180800035710d848002286f48001808788f9000038804c08767e700003081f4083de1d00006882040801da5032500801c9651d8000e8290ac0076080006d139d40803e1a95c400460805d310108a8803e0801127003224806c08127a30004b4801c080dc61000ec480120804d0f01b3a88104080d2e9002900824a06798c00560802e1f009ec0808208067cd001fa4800cb5a82c0014080075101bdcc800a2ff028004e44505c009e0800281080033b00cc51007c080144d004878812808000b3029bd8805408017d50372e080a8038bd00034075f48020a08129d3002124801e2abcb80008825d78000a0fe0940092080eb09004610808208000c502946c80981fbbd40064054bdc002c2410cc0018296c3c00ca0806dcf009b2882de080febd00167c804008008337a90ac8024997d4c003808000a707e914803c08e86150000148048,
  0x8001070e27c0809a0837e050005c480c80874e1b00002c81120803707056d48830e3341cc004808010fd0064f4803c08007cd04045480103d874400680800cb5399ee4803a0800017080038f0a3a71003069d9b0000c080027704fd58801808889a90000a88030080521f0002e880240807baf002a00807a0cbf840040096ce1d00000c816e08003f101ae5082d808000e938c000800c1b2b78004628cfbc0032276a280012050d8c000a08002b302b440805a099e640014080082300377c804208084a9000fe0804e08012df05da548076080032b00e5388350080609d0003b8807c6a5b40004401f108001c1a4480002c0800b470028588010034218003e47defc00160800ec30d0da080744fb35800465c517c004237306800360806fbf0045b4800608e209900003080260800101052dbc80848009cc009a080cc61000588813a084c4c500004c82dc673834009c081545100026c80a0,
  0xd2bf6c005e157290003e080022304c1bc80160806a75000b58803c61575004f40801d6900647881540954c00018080340f0084f080080800a7b06af0080160800bcf00dbb48080080df1300016c803a414ba000020800c950022cc802878f89400482d8c7c002c080f540022080161b000ba080060814b4900015c80380809a9d00064c80c60803b710053f880b203ca8c003c080078b11df3c804a0801f0f00bd088076302db40074081d18f0019ac803401cc8c00c008022030baa8c800c080092b36843c802c06bbcc007801cb2c00c03bc75c026a08027d10009f880400802c390030a8804eb8ab8c000e08003d70bdac080280cf6f0005a080eadf00183c81460809f05000230831e03d10c002208004692245b0800603236400020800989093620803608036070007248004147f540036080cea7000540801208017f5014ab4801838c6f4001a0804291000848803c,
  0x30f80009c080308500143880de080002b09a6b481260235c0000a08150610004448062080074b85abb8800a08c3dc007a021560003c08004e113af0880100b1eb800ae0ba8ac001808002690ad5a4803c174114002a08114a7003ed080141e6d88000a080bd67003e948018099324008a084d5810003f080420839b7700023480180346440026118730006c081dff3001118800c080006d352000800a08002b30bc6c4803052101c0078080010718f3b480ae2520c004d00b2ee000a004a1600026b07274000608b108001608571d50001a4804845663c00201ce43c00280812db70001bc802c10d4440006085d69d000158802208006df00806480428aadd000060aef240026080527300f3b88028100e18003e080759d000e74812c08062dd011044817401c76c000a0801b651e745880480800f17002b38801e1da69c0050,
  0x54017c00600806377017fe4802e08170e9000258800c02bdd0001e080035f0feb748008080024b064a8c807c08000e39ce5d4800e0806b0f000490805406ed380094080003d080023b2992810032082761700008c801808325a900046c800a080e81900022880300800233080024100cd39009c080bcf3000fc0807e08007b5cfe82c805a6f6cf0001808135b30004208096b58bc4007208015910db45080d827246001ce080874700272481ac083e5ed0001dc837c0c1ee400a4080448f00308c800403d3d4000ec05528004e191cd4007616e9c0001808000ad07da3080b408009d90204d880080801fa5013948803c0800a1f001ae0801c08014cb024d98800e08130af00146c802a0801a17001fa8808a0801a51007b7c8028812b5c00241cca7c000c0800b93006234801489c164005a04b2f8000a1211dc000208017ff001340801e38b664007e8f4778000c080006b38cc5080902d1b1000a8,
  0x85fa79000118801c6ef130000c08020c50197588012080dd0f000eac80669485b8006c080009d08000c70221d100740803e09000db8800a0800409024cb480080767fc001c081dd3d00012c801888e90c0044080bd1700688c80a6081fd3f000858812608012b50f0abc80f20b73573000008808824ad88016a0c8aec02dc084a4970000348118038454001a0800fa100156880520800509003eac806e080018d012158801c100a40002c080052701c658803606760c009c079204001808005ab02075c80b80801f0f026e2c8008038734001c0c94ec00fc03ec4c005c0800443080078b0043b5001c08001618875d4802a08000590ef0a080026c3ecc001c08016d3002214800c146dfc008cd6900400b8195d14010e08000c507b8e880de1c36bc0084080112d0062f480bc626ac4047208009ef06ba78802408007eb0039c08042086de4002c08009c700601480366518a8014a,
  0x80064169c660809c08002510242588036024a74005a09e7c3f00001885900800c5b007958805a080973700496c803a20000074e57008020080093500a0c0800603475c000408015cd100bcc8012080014b080038b0174a9000816b9e8005a7b00640006080050317e8088172080127d001314821208047dd000a108090030cb0000a429ef400180d55c4003c05bdac0056061bc800040800ce50eefe0802003542000cc0802b3d00c8488040185a48001e08001fd00d4f4803e08007bb005bd080120bc95c00840a6a1400940809cf1000714803c2c6f1c002a89367000600876fdf0000f0803e01fc2401fe0820f7500008884060804a6b0023ac80920802a97038b7881140800f2500c9a08018080db31005f30800ab0880c0048080015102ea7c802a0800f430083e88012080e1cb003d2c804e08667ed0001c8802c080c59b000b60815008017b305f980804874fef00004082a7f30001c880b0,
  0x801529049188828408063c50059e0819e0803acd0004e48066080dcdf000668804008036bb01f99880ce45388c005802757c0018080440b0016148060080084103c9cc806e129980002809b1f0001a080a55b000f74805a020ca8000608026cb005104803a5ca0d8002c08008db0060b0802e038634002a0811767003840815cda050800f608027770011dc81043ca2140028080015d08001f300dd1d006c3a1f34001a0809ce300af888004047490001e2073b4000203d330006c0814e5d002e288028080003504405884440801b23001d40818c08000df0255a8802008016a9015308800c432310003a1f82c40014080652f004bac80127412b000362b421c00ea0801915008ad0808e09513c00080f5c0c0066081cfdf0002a8802208171430000cc802408005cf085aac812e0c4bb000780800581040b808012225434010608015490390908056080564d0060948082,
  0xa5d08000789931b0003808003fd08004cd0047e1000a11da8c004e080079d3d69b0805ab1ac8c00180806f2f00a02c801e0add300020080025101643080304225900016080983b0002dc800808015c5000d6c80280800d8b0029c48128127204002814694c003c080002b110bbc80068c790000a8091870f000030806c082255f0008e8812208000e90812cc801cb684940014aff094005405d35c0028a0fc14006c7694f401acda696c00f406e31c00ba02bfb000600800751003870823a08004550089ac81442375c400e60800337010e588006080383300451c8030081bd5d0000ec8012080179b0041c880784b7918002a8de69c005801f37400182ef04400e60809787005728818c08001398c26708064080321d00bfb8804e0d9eb4000cc8bdc4005c01b2d4001c04f68c003e76a73800280646f80198,
  0x2aa6c001214239000100801c3300add0802c0803a03001078800a08021d70a8ef4801a080061f054070810e08017ff03106480a80812479003fdc813689242800fc0803be10079808582080141b0c41ac801808303dd00008480200805f27001504801c02d06c001e077028003e0802fab064e74801808005fb00d394801c08053f30002ac806c65cebc000e0a37c000f6045fc400120816399000770805406c758001c080092500e5b080f8986ba000d80819e310000b08024080f02b000d4880ac20e65000380539e0004608011f5053bbc80980800f07004cf483ba080062f267350806408000ef0c69488012274ac40006202f68001e080017f06009c802c0800527048064832a61c870011a180884003a08006ad02eb188006080078d018864803e08578cf0000a0802a03f80c001020a12c002408275f3000714807e0800a8100ba18802a0818e290004d4801408261890000d48016,
  0x8012733aa65885240800ed10026f081000aa73000180800a1f4fdb80801804e9f00066d31544001e0800cf12432b8804e08066b5024654801e08001df013350804a4e41b400640826a170007148078040f5c003c084d62100009c8038ca1ddc001e08002951201008096098931f00001c802818b8a4001e0804c4b004f68801a08004fd19630c804608004b1005ef88012092e84500000c800cacb6840026080052f0bf000801c0800287006108805008022a30237f880180806fbf0012088060082b307000118806608002230172548102019f7800826eb2840192052140009608000e30105fc830c09e934013e05e38001d40801ea10d1b98800e03eeac001e0800c89142b808034089cdb7000018801e18bacc003208452170001e88012080594d012a94801c080036d058674800ec638000018082d773000350806a080018d4c1cf480240801b830a4fc480440801e0b19964c808e080010d02d870806e,
  0x4dccec006408017630178bc800c0800907001f7480180c294c00020800029080033b36251900a0052b48005c3d51f0008a08d5ded00006480040802f0900072c801a080005346d20080a81988b000d608003b390564c81b8080055d125cfc8024081bc13000c7c800a037a8800680801625320ba8800a08395110001d480200808d0101213c804e8125a80010082caa90000d885e20800dfd00d17c80260808819006878801608094010112a4806e0601c0004c08000710253c8803e09328c0012080009708000b50333390028080500301eac88014080f2650064f0800a41913c006c220dac0032080279b0005c080de3ac9c4000c0b56b4000608000a3156ca080166fd68c006e08023e3000f288028573bb8000e1d5724004e08010b10043f0802801ad00000201ab640024070fe4005a1e280000160a12ec000c0800f4f00465c805493a89c01040dd62c000a,
  0x8021e9004dc0805808001f300a5f080720574bc002c08026290037e4805e144e58003208041ab0003ec808e746ad8004e08007e13e9a9c800c0be6d4004408013ed0c08e4806608048f701745080900669b00172080296f06579c8066080089f001a40804808051e30105f0813408007d302f28880fc03d190033c0800f471dcf68801e0804eb3000334803008009a31dec0c80160d8630000e08002810077bc80220800a8b01e81080200fee7001060800223392dcc80060804eaf0023888042080083306f8ac80540800a7f0a839c8098081f76f000f8c81ce04a120009c081779d000968805208004458b3fbc803c081103b00012c80620800e21003208808e10d1b400082438240016c81630002a9b7294001a12a898055c08153350000f080360800ae70c6594803608006df020868800c080011b080032900d5c100120800679c5dfcc803805b45c000a0d5e2800360465e4005a08231230001c8800e,
  0x3bd6c001812e4e4003608003ad1a58c0800e02a58c003a08007090020d080f008008db0559b08002043804004608003f176bfc0802434e0d8005409d290002a508d64001a3872c8000a080c9cb004b3c80082aec24000a08000c79f96f08038081f9e500016080124c76bc000c0802c0f008f74801e0802e0d0419c8802208003a100e30480de081a4dd000258800e0800c8333d43c80060dfe800030080ba41009be08028084dd1f000150812613643403140800a8b1b281c806c16eac4002a08001df0b79d0802808001011870e0802a0800239080026b02daa500320800de500744880244e706000fc080f077006388806408010690010e0800202d4cc0060080900d008e3c802a083a8e30000c88082080366100a6a4829616a1080156041abc002801a844003c081285d00036c8006080080f00caf880320804c8d000d84802a0b1f200028080ee670041d080c02fd5700008,
  0xbdf0c0018ce9874000208006cd0273d080a80800b5d12a280802808020ff00ecd08002080012530c26c802808000c108003fb039fe50044164a64009603e8880168966638037e0802209003a4c801c081033700120c802a196cb0001208080770050dc8026089dc370000e080220800065080013302dbad003c08d774004e08034ff0008e8800c0283b0001e08255a100006c804e080008908000a302488900a205b3a40044080813b0018c4801c08003a906db9c800c08001cf080024b03ad05010e10d2e0004e080789700bd54800602c3e8000808005b3003448802a23b814009a08039bf014d60801408005c900365880a208a777300008c80360800c41004988806a080227f073a64801208002f50800305013231000604e57c00743ef0bc000a04e5e8000c4ffc50011a08077c50009fc80600af3d4010e1035600018046cb0006e0781e40030080033708003c700b765035812e004028a0802333041e9080ca,
  0x1d72e8000e777c1c000408036af002e8c805c27941c00220a1598001e0810c6700042c804e9a2a2000380805419000530803c080325d000688801e08000b30c8e0480342633c400140809c7f007cc4803608060cd00238080642a7d280012080230b107c1c8038080398b0019f48010086c8350001748060084a66300021c8030080668b00036c80aabe89700010080011b17b710804493c238007608005e70059c4808408007f72b581c80c608009eb01cf98825819b1080270080af8b002f28809c2288a0000c0929e80008023618008a080df1f004744802a3f2d7000660817fa5001844800c05c1bc00420801511010798808a080094f05242480520808fad001770801208058150027b4804a738cf8004e080b0e100035c8012080026900dbc880180620680066045e3c006c080539f000c64806408014a1047d6c8110030f7c00300800f5b0039ac802808044bf00b0948084,
  0x22640000408028df0901388074080149904ca508004080007f04f60880020808bbb000e4480300e4364003008020e30042f4806401de5c00440e2594003417523c002a08003b300853880500808423000bd88082080254f0012b4830016991404fe84a128005008022ed0015088028058ba8004208010790035dc80080800223080035f0146ed003408001b108001df0095050086cd4ae000420d772c005408c1cd500001c805a08006c5005d80802e5a8ed40014080079f94471c80129aac78002a4deffc000a08207cd0003308018055ec0003808007f7380c308022029994002c451a9c004c2abd6c000e083a069000080801e09ce44001c051edc000248d6880024063040004c0801bef00ed18804408061550023e086ea0faebc00de08001eb279290800a08010f139309c800608085a9008bb0809e01cd140042024530004003fe70000c,
  0x4785000265804bc0004080031301e42c803c080046300ce6480a8080c2530015fc802a060780001e08005570144e481147f920c01c40d4234004224db70000c0904af7000028801e03d0f4008e08008272c14e0821802ccb0002804d6a00168080eee100105080a208000e99af59c80544624ec009e08b82c5000058800674c06c00601273240006084c38b000050817e082426900042c80080800c6d10627480282f826c002037a53400060516c800480859465000118801c088560005008009e303e140811e2a959402f61e53d8003a037a64004e080005308000fb2b65a940660865e0300003c80260dec50001e4baebc006008011fb1f9a2480540800be11b064c81442811a4018c08020c300547c801608001cf0868808054080074f021ac880060800293080035f010c5d004e08211af0003f0800c01fab800c608008f90038c480747f675c0072,
  0x2000007442974800208025e1041cc8805808005651f64b88170101f7800ae0806e3b001b6480a80b14cc003605f7500076069954001a0804b4900155080464a5fbc002a080061f455f10802a0803cc70237b48026080683f000af0805e080048b01bcfc8018788eec000e0816a4100033880060803f3d04a00c807c08003b9005f4c833e0801675000d5880c0080410b001ef8803a70983c0066110f2800f81170b800ca43206c008a08152ff0001b081823593440160080136d000d5c806804c0fc005e48a8c0000e080991f00f16480760800a8b64183880120adb14001408036ad0035e4801e083a1cf0002b0800cd90af8000a01db8c006208004c112e240806a0800757297f6c820c080aae90070b4809c7cfff400067a6ed00118067f200054080071316c0f8803c3756c0000608035d500288c800e055478003a08000d308002e30a8d5d00260800ce30e8a088034,
  0x8002d7080030500816d0006080e6090037f8802410416000740b8a380022080e29d0001ec800808009e300262c801c080161b000b7c80a82a4fbc00920800d4f0021c8800a0727d400120800259272700806c08031f7075be8802a0ae48c006e134038000ad9745400560834ecb0003588040080680901dd7882007a7b68051c0802239000980802a041ef40088881f1c000c42f24c004208001b1495a808066d4af6c004802cf7c00800204a4000c080b22d00089c8016037620000668e3a40020080a469004bd480580800f470042548012b23140002008011c5258280800a08001c108002a103d3750018080013d07863c80ba519528000205ac4c0024321fd40042083db370000e8809a022ddc004a26d17000161e6dbc004413a0fc0088080afab003414805a49ae3800b4050490039e02c7d4017205193000ba,
  0x12ea58001c9be7a0003610c4dc0056023c1800240805675011cc0814808050ed01d6d08132080ae130016a4835c189ae4002808012b9024a8c8002900ec00052075a5c009211f678002209da0cb00000c807a0220c000820801dd7147eac800e080012508001f300ec61000c080020b08003d100c3c900220840d27000144803808010215d3eb480221210500320080010d0347908018082b249000760809015c08000121e01cc002209b808007205b104002008003e53f86e4805808150f10004d4800c0802e1f00a9ec80bc0800b7b187e2c804c08027170374ac801a080035b06911880045578e0002401ff6800360805fbd007164808608002a500c4a08070080029308006470099c1055a0800a9f001964802a0819507000a18800c0803dcf0255a0801805a3d0002e29208c00aa160c40002e0807d4d00198c807a0802881003b30804e080204d01fb44805e07d1d8000e23d16c0004,
  0x65cfb80026080e2bb000d8480700800b930e3de48122081892900009880280809a2500022880144d2a900016083248500045c80320802d650005c08040080033519e0c0823c08000e9010dd884e008005170920f8801e0bfbdc000c8a208c001c08009e353540480d83274740006080013d2f88c08032080b8850030d4808e0800ae5001740801a080ab11000ae480400414e4001208006a101e078800ca06050000208006552c10f4802e056c70002a4c7fdc003c0800859073a9480a20800df30049e080689654d00004080025127caf8801208000ad06ab6c800c34f07400800dc1cc00d0093441900000c8194069b440012cac060005e082451b000444813241334000bc26f6a8002209e7840014080d6550001c4817e08003f558536081ac0800c2f23e50880820806901000dec800208005150251008040080008961e780802a10ab4400480801237002f64804402e504001e,
  0x8103bb003a64833a080d01f000d9880682415e801d408439ab0000408016026f7c004419f72c00101ba9140032034f880010080139d0040f8801a080008901aa7c800c0830a270000bc801c0800a8100bc3480080815557000b6c800a0800161080045d02d9c10096087cb530000248020080153d00580c8004080922f0018e4806e08000e30b8030800a512acc00320800259006988801c093cc0004e0804505030b4c810e0801fd308eb48814c10000d30c493080b40801223002cc8835408184e7000260829808002590080d0805c096688f000028801208016e102233480460812f710005e880500806241000718800428d760000c03c2e8003003e74800060355140090080da15002afc80060f25b00006a5108c000e080049d02c9f8800602a39400be08006850c9b40803c072228003c02ee9000e42278c800c60800ef93d4e7480022caff800300800acf00eb78800a0800cfb0078b48066,
  0x802e39001e3080120800a9700200480de9efc10001808014710044a0802a08005b378756c803659aa2000800803b59005620800616e9d4001608047870017e88014136280009621979c000a5f67c000480800a130993f080120800137a9c0a48012255498007e026bbc023408003970072cc8642081fe1d0007808048080015b5c403080080801645006220807c080227f002bc880084dd4a8006c08000710800107043d010004080051727cca8802c0c8060000c0fedf8004e08006790036d4803c0818ccd000d7c8024084ca5d00010c800a0833877000138804a080775d001ccc80060800b7b001828801e082cf400187030ac003425ed74002608002f918da7880068c0aac0022080062f84d968800e4613fc000a0800f4f0556f88062081159300215c801c0855cc000601fe30004e5ad0a400d4b8804c004e03f590000a080b08700612c811608334cf0001908342,
  0x800af1001e2880280800d2b44b5d8800c080114510116080420fa0ec002c3cd904001008bac470000548002c845600078080103d00a910800a0c1c8c00a2080004342d518805a8d8dfc00a80800269016cec807a029560000a2f49cc007e09159003ea080361100f99c83aa0b2c18010808298f30000688048080139301bf6880241ca4800018c757d0001208baa9300001c80100803f3705f1fc8018080014b012c9c806008a8eb900009c801408000d308001c108a075400401c4f4001210d8f800200808b0d000f8880880800cf1007758801808008712a787880205175c8003a0800dff012c24800c0bc1fc0090080e3570005948014080247f12845c80880418ec00380f8e1c01f80801b55012e0c85fa0ca3100036052444005a081b7c100013080222e5b3400260800c61014aa0800c0252e8006a0f98ac0006058668003808041ef0015b88004,
  0x8683dd000040802e0fe07c003808e3c4d00001c8006203cf8001c08002e301f53080200f01900030963f100028080970d000540800c0783480086dc8e2c00ae01d0c005520804f9102155c802808004431ab1348020bb08340010080035b008ba4802008007cf029d4c8016080007f08004070811810044080b43d00c1e8801e29372c00400821361000144809c169a7c008003f974017808001c10a82f480264246a8004208001f701663c80220800047080019908a301000831853000340802ce3072d98802408156010000c080ea0a35b400f6194e80003e08003d103238480a0162894002c080214f0ad09c8004083bec007a080024b0138d0800a01b24c00500800371080058f0042f500c00808699001b5c84621b2a9801dad1cb3c014a0802ed3027230801608004c173ad84803e08127df0027e8806a0800d6900a3748014513f64009a0800e270079388002100018d088b748006,
  0x80007f08001f7202c0100460800e0907431c8072085734f000030803e0805e0d0021d4802a080001718b24080280e6d90000c02bd88001e0804e67002034804a01a7680070a8991800ea039b4c008c73aaf4003c3e1d34003001a1dc00a01b045c000897c2dc001c11499c005c08007511a575c807c0800043087da484200800d3f08e22481d6080015b010cc0802865a270008c0800a755abba880120803e11000fec800c080245f0fa8d4806c0804c57000524800a03ed30003e080038b026df4801808006530cc90480062b9f5800700802d6104cf388078080250100b5f880326c32ec006a2a91b000685b59e000ba28f28c00040ce88c0056260428004005a7680080031cb8004020815800a844188800621bab5c0070080130d19469480120807a690005a082e2081e6e300197481323be8d800780515880044,
  0x800c610408f08014111f6800221440e4003808010fd09d3348070dc350c000220bb70002a080093504193c802e0815691000b4080488b9b90012e0c78c4000608001df00d5e8800a0801d87089634800202a970001c080034716942880020841c40024080066500b8f480f47af3f4001217aa200080102860001008000c11e84008042085153300003c806803ac6c01e00803aa9001c2480f4105c24019a19ce10000c027da8015c081e575000100800408938800a80802a2f001ab880506a4488002208003290295bc815e083941f00008880cc08082430080908016080e6d5000294802a040e90004e08036ad00189c804a086f5ab000040804e08015d7003904802803e4fc005a156060004e0d44cc000837241c0054080263f0011b4803408000ef4084d4806008059f5001af482c40801e0100081c82d20800a8102e01881241532700098,
  0x8001b70081bc8006082ee5b000220801e0826aa30005bc800c0839aaf0000648018088c0e90000c4801c0805c51001fd48002081f9630001a080040b9fe800200a02580078080722f000208800a02d38401b0080002f0800277360d15008408011ef00b48482cc08826e100006483a0080067908cf048096080399500a098801a080c39d007a8480060800bdd7deee8809008001330c8fd880760801da5001b8480325d3e38004608003df00f324802608000530ecc208004080062b031ff880441e70f00012080092f056144803a0805b2500a18880020950b81000014800c080d1d500025c80240801d7500fee480a2080276b021610803c08007e1011d2880ae08009d909d834801c080aa350007d4800c4ef18c005005fd7c004e08096a9006670801c08001199c457880440a17cc700001080b806e04004d00808c810002e0800a0801999000e1c8006080001d08001612f7601005c08c1d6f00003880120935fef0000148030b479ac010e3fde0802a40801c130024608018,
  0x2373780140080004f058868814808004b10f75488060025308001e437eec0014080170f002644804601ea68002c080018d009f408004025128000818000117f0f588004287fa0003c080214102f0e88012088a071000024805a0808eeb00b01082220800d3d012204819e08038cf0429308038080b5fd000f20801801f67000a0126f90016a0801381166b5c808208041b70054a8800ed5ffa4000608ed721000010800a0801de1003d14808c06af3c007c080017b080030104686d002c082122700073c80fa02a00000120b1594005a08004091058888002138c6400a22a6ee000a6352e9c011a347160015e0c0ef41000004802e09413ef000018802001c5e8003a888474009008008332da704801a080032900b840805a1a07dc01b402652c03300819111000294802662a5d8008209b8a4001a08005578e9ac0801202faa4002433cb840054,
  0x99c8bc033619a5b8005a0801e71001994804c08001d30800371046e9d009608008415e7d6080440c1fa8000c08007130508c0801c019f98002c02b450006aa2c66c007a080095909855881fc0d7430003e03850400ae081b6af000bf8803612119c006a4222f800a8061518003c0800cf10d87b080566e32f40036287de8001c080003ba2bac0805408001cd6f25088014080a511001390802208a564000c124134004a080014b01880080880801499007350840e08000714a5b54803e08024b5000758800a7de2cc00200823f3f0001b4804c0801fd3000e6480c8029f3c031012cfe40020d27144006008000951268e480160801bef016fb0802a08000b50a1e2c802ca03a9c0004380e74009c0804a57000354804208000e5080015d0446a10012153e64000872518c002a032a38003008000bf0656a88108510c28013e100019900df94812a,
  0x80281f00063c800c229fd400140804e1700f06480cc07f844001008007cf012f848014080e54b0024f4806c04d80c009602cc3802200da23800aa3a5e24002e031b48000c080008308002bd01ec31000e08006a156bf9c801001b7ec000c08019fd1f0d7c802a07822800380803f650007a8812475d1d00240277b90004a0801e3d03a25c801c5407a4005a59c6d0000e08001af080023b0244c500304d4f5c00d00642e400720800cc70e0c1080d20748a401760953af90000208024080a7590033388078065b48007e080ecad0002bc803c080454100152c800a08000490475e0800e0800e350bb4fc8042080af2b00898080a804be30010008035d500333080180800d2b11bb00828e028254003801b5ec000c08005ab0047cc800c2de58400881bc4440074087a0b900004480104e6dbc01a6081b72d000b20801c08000250cc58880ea1bfb940008,
  0x6589840052071b0800029b276c00060801ae31e8db8800c0807a57005920806a0804601000bc4809208004c7016138838a08015bb01ecbc80ae0b8dd800d87e9a7800e426924000100f46e00182080b2f90006a48084080a985000ed48006357ba8004c08002810b3c708096080002f0800241226a4d002402592c00c201cd98004e0a1074001c389c94004e08043cf023628801a01c2ac00060802dc7010478800a08001913002dc808a08003d1004fe0805408003b950b30880ec09f3a0037e0803d0d000674801e08182c5000328802ea86da40020080507700224c800a0ca3c8003602778c001805c82c003c080010d08ebb4825a808c7000ea080018502f4c4808808003350152ac803e0800a8104c03080280807c1900594080f85322d0001c0a1f5800860801c2d0326e4800a080096b00bc5880120806f83017ebc800c0e4b1c0012080101f01b738804e,
  0x1dcb680042085e60900003c8050080faab00454c8192097d8000a8c417b0000402f1d8001808029bf007e48800c08000e5010fe0801208004a9526974800608002ef0238b0801409eef9f000008803cb3e6d0002e080028300e4848030080085301c2cc800cac3f8c00120802821005dd8800685932c0026084dc00012080d687000244805e0800c951f3fe0801803be500006c80e8c001e082cac50009a8805a08003fd0a4fdc801e0800f070e5f98800e08013670325c480d6086463d000030849a08000fb0553fc80401fe9fc0060547b6c00d2080051717b4e8815c08011ef019620804a08020e300197c80ac08004930135e4808c0837fa300007480060800a9f002b7080464a0b1400a81adb4c003c0cc66c001a08001f308008590087b900120874da3000074802408000a308003290add3500060802363008690802808001a555d880804436c9580024304550003408014bd00c91880200812d73000448804e,
  0x12d32c00022bd4e0002e080152925e7d4802a0ce910003c080b2630002b88080080047f009bc88070a288680062184da4015408000d309a7f4805c0abe44000608c7f550000688082081706500057c803608004a3009a68805c7526c0002408001d300d95880340800aab0574b0802609b62c003a800e50005a40aea400360579f0015e08001f32015ec81923c313001e608001a32e2df48322081aeb500054080740d38f8004c0800463c1c440803204aa94002208044fb00ebf8803c08016d9120420803e080fdc9000b2c80120800829013900800a0aa736f00000c80200f445c004608009851323608020c5c2a0001e08020330872a4803a08181a90011d0802601d7bc005208088eb005640801e01dd6c005a0801e3d002a308036085ad63000144800639fcd8005a080a1e30005dc82ba04e1f001aa08130eb0001ac807845e2940346055fe0000c,
  0x802c35024ce0800408002690158e8828a08005b3bf1a0c81420be380002c01c0d800160ca314002608029050c7a9080180800cfb015580804e08004071e652c800c40eea400348d329400385fed6c00ee0801da50656e880720805b4b007b9c806e080075711d5188052080041b00e88c801a051b80005808045bb0003f083a8080b1d300798080900802a5f058860805634d3ec006c08f075500001c801008039a700e49c80020d9558000abcbac4002a08026290018f0807a1686d40076181110016e11232c004848c18c007a171df00024088ebad00009880780353d80048080d8ad0001b88082080f35f00021c81f408005e7ba31b4804e96d9400042081295b000cdc80460800823002f1080120805ad3004a7c801a059c08007808014590b8f48804038bcc800a808003df00e8f8832c080022302bdc082140800c4105d108812c12ccc0003004aca0001e,
  0x1bcdc006c0857b4005a02ca1000280808f990050a0801808002a10158d080c8081413d0003e080060810d35004894800c08255410000c4802a08100b50008f8805401f480007e01c6ac000426733c00b00ebcf400c40800a677a47d4808006637c03a60800107395868802669670c00304655cc0048080092501214c803a081278b000288802c09b540000601c21c0022091518d00003082b8082dff10001808054080004f080017b03b1d9001a05e354005e08002a50bc0b8807e0817b390027fc800e080204701c510805208000350886ec809208234170005c8803a21bb2c00143525a400460811333000de0802c08023f900ab58803408df39100006080500800bb9006980801226567c001e4f0820000c0800709002618806408002510bd6c0801ec664a400360802f270042d883720800443032604814a40cc20000208043a901ba348012080040900bc98803602e0e40036,
  0x801aff0615d8804ea9ef6c0050100184002a0809b930032f880a60332340054080022d0aaf4c81dc2485c4030402ba94018e0876680036080b867001664800a01ee28002c0804c33003a008078080058f00521080249fcad8004ca7b110003e09a66c001c0800d8711d8ac801e0ecf4000325afa64000408001fd0f1e248050134e34004c080024b8ab13c814408313c019432560c001ec57eb00054025358001c2ea8b0005c08111bf0002d880a699522c000c230dfc063603b08800140801c5502d6e0801608286d300027c800603319800020801115001bbc801c080035fd4e71c801a08eb7a5000068806a08002a500d0d48002080146b0010608030105040005a029554000a100004f1fed98800241123c0052646bf000720802ab90018b480741339b400820252000050080001d34b4608012,
  0x80033d01652480060821905000ca880aa083f57d000064803408026f50baa44803ed09e7000244f7248003608055d90005a4801e117ac0006cce0b8800060df664000a081e9bb000468802a1281e400b477919c003c1865dc009608002bd41b8d8801408126a700014080f0080071f0028a0805403ce48000ad0a13c00143a0f3c006a1e43080014080004304d0808004080a55300127880260826779000f44801608003fd124b00801e02139c00080814c45000c7c803a0801ec715c0c080b609406c019c201144000608006bb00dc50801409719c100002885aa06642c01a4091a37f00003c803c058b24002a30000038f6400802008004cd7302408030137a200048080049dc4763080360515d4002e080014b08004fd016459005a08004cf058014806c097bcf30000248002567a78001e22115c000408052730003cc80720800529004ef0800808052090076c08004,
  0x8001670800283098f1d000208467ef000098800c080125f004a008004080bcd500145881220800d8700370c804c26798400ec080144d0531748148080d8cd00216c81b2080033b00c790801c170e080008d1f9a8002a080071300e98480220804d0f0006f08068072be0027c082d94100012882ec1d3c700038080bb970090a08016080240506138c8018297e6400060800293090588800c080e401001320800808005d501a81080a8080085d012880806004cc40005409064cb0000588034599610001872bb80004e08004fd7c4274806208016af002120806609e3ec001208022670007d080700807d530002108026080017fc27e3c808220b2000068129a7000dc0873f610000d8806c02cee000ba080178d00780c85d62a3a80009608024cd001494801469ad9c00245e6fc4004c8590d400807bf17c001277e13800180815d6300012880060bb09400780da6740004,
  0x9f32100026080110548cd9c801801fd8c001e0af362d000008806a0800c830142ec804ab0be1000120802ba905440c80f00800c950972ac802808000975526fc800e0800265006ac080041475b800b00805da9000e1880f00b0df803b408765f50000b080e40809ded005668801801fa980010171fd8002c1a73a0002808021970060f08062264afc002808000c101c8e48164081f89100007c802a08001a30c3e60805e0a75bbd00000c80300c7adc009805f53400a806351400dc01b3cc0014081049900226480280e27f40012080024b00b4f0808c08019a90e2b58800a01a61c001849a7fc00c6074c5800120581c401160801fff0016d8803c03e38003ae0a607c003405550c015c57fd1400500810d53001cfc809a0af4d000aa14f8f4003a080061f013ea881c80803a51005958807259b1dc001ab7b6c00052,
  0x80099bb32d108098080446500056080dc080037101732885300803bad01c228801208acf0100001c809a08000ef08003b905f3d1003e26fef4000414c67c002a0807efb005028805a01f98c000272bb60000608186d100235c804002bf4400f648bc5801b008002e300f258803208dc7fb00001480aeb4cc98000a0801b230202bc80440818445000d7c808a0e21f8008a075844002808074dd007e24801e0800dd3014778803c08004b100b1c0800edc726c0016070f98007208001010a4e7480ec04738c00460815fd7002970824c080bd6b007f68801e01e00c00441519cc007c97a9ac005a01a1d8037e0803c4f00599480060800089080063d01fce100e4673f080008080017f02a0f8802808026c90035e880020800bfb0029bc800615d3780042562d74004c0d6ac4008414e9a400a8111da400260558b8007208001f700d9f4801203ec600028,
  0x80aba700375080ea05e2e400089db664001c080045d58a7b4806e1d3b480094080374f00423080fe55e58402b81127fc025e0808a5b001bc8816286b46c001e08005cf04fb38805208414890000b4806e08047dd000488800a080009d4a040c80e0080619100091c8028080597b006a44803020e08c0026080095f01236880460802d4d06f504801428c954001e08042430089f88016080063d021c6c800c13869c01020312600030080273506450080a80cad100002081b1790004c482b0b805e401460866f01000040837e08d8bbf00004c80be0800329008cb88042080a7150001748006028488005c080079d345400803c080766900dd48800a7a74a40014150bcc0052080039703f1988012085a8050000548030bc7ec4003e08000ad08002810239f9001e080080f00ac7c80a8080d8670027ec808a093568000c0800f67005b90806408010b1009768807208000f10275ac809208004eb2017a08028,
  0x4ea04002208256b500064881c4080b7ef0001c0800408065a5000b8880320333140064040f2c003608b94f500006082120813c01000344817ea73880007e081520b0004ec819408d8a5100004c80d80a47a4002a22bab8000a12774c0062080093562c780810e080100f017c3c803a08007ed5643308006080490d00324c800e732188004817f04800ac0800c910397e0815e080161303143c8034080b1dd0002f4801e0804b49020b8080120a2e5a500000c802608032170016308028080007103624080020800061080011904087d001008027b30229a480720800b1b1b130881e00805aa1003b58821e0bb324006a08002dd1eb928802608007bb00714480d602f7f00038080094d451580802a080169301a48c80b476a3a4015625e488004c072a8000fe295d14004808f134f00001c80060215480004081b775000de080242e18c800508f95a80004082d133000090805ac4e5c40006,
  0x800f5307e90880f4027c3000980315400244080160f07ccc8804a0c5a740022080014b239460807a080095552e5e480a001ca7c03ce081c93100049080601fc510001c08001cd00f048801208001f30c24fc8020080139100217c80600800f7f009e3c8018244814005208002dd009d20800e0807a650004e48088080143b0047c4800e3dbcc80112082bd5d000054800208145d9000a90803c037bf8007c05ea4000180410d0000c08004e100496880380800b1502fcd8801608032b702052c80607e627c00d808005d5004584805a0802afb01de3886fe08009490368b48010080243d081f24802c2fd9a4003608012df0049788034080f763001b30805403b5c8000e0801777004d1480600800a9307afcc801c02a534003c0800125270a5c807e7d13c000180801c8d00351080744c5b4800340800cc72c93408032019fdc002a28d528001e080bf5f007f048058ada69c0008,
  0x808ce90002d0807229f3dc00c621096004a61c9b1c0034982464001a28f52800908a116801500801ecb0014c880fc07ad400030080024100a960802a08001f70ae8b48028080125300176480060800f472ff5b080204b947000188fe7c000100815e350032a08012080006b4751c4804208040bd000d68802408000710c5fd0800c0b44f8002a08225c5000864801808173ed0000fc807264b4b000122f48c400125f2938010a080b73500019c851041bedc005a0800b6f02f30080580800ffd0042f0807e080af090002f480ba08003b900726080020805c390004e48076244410000c080181d0451f88012080032b27f204804a08025d9000c20800a0803f5f00135c806c0809aff002d84801208010f100a410800c080032900673880780800b99061ba8803e0800107013444801c0db21c009c08005db005844801e0800db7002e208048080027706d290803e08004c100ab4c801201cd90006c,
  0x892d350000a8803ca7a63000e006265000e2223c2c007408039410069dc804e085c56f00009880d80800dc701505881aa1e1acc002813ae5c00c608b79a100001880421dde640036798a0803909c1f08000c080043f01c1408006082931b00033c80b0055594002409c98650000148046142f800008039290000c080230900093880ac08033b9049800802072d7c00006080134300634c8004080006d08000a714ada5001e0803263003ab0804e0807057016d9480480808b0700032481280801c811d98f4810808003cb00c61c8030a0de5400f60a7be0f000008819e0800dcd00361c803c0800d5501d7dc816e09942800900801565003a2880824b36cc006208242ab0012208040080003d223ce080501ae30000060ad1c4007c53cfc40012080078b007728808a0802b3d0a54ec808a1d45100084080035f9f0ee88050080001718a498800a0806fe9015144802c0809e8700acb480a6,
  0x57f38002e0233ac00026ab748001602b9ec00120800d69001368806c58d3100012087359d000024805a079a8802dc08018d9001a40806880eff0001810000b306904080540849993000388800c080544900e00080280800ef94c6e308014081be69000bc8809a5fc73c00860906e8006a080161501266c807e037ae8000639f51c0020023b3c0010080f277000174801a07b9c8005489da30000a080800f017cac8032080366d0030b8800c080062b00b720801e08039cd033d24801c09662a300000c807e443070017a080191b00afd483bc08033a102bc0482f80800257da20a48020080cbd1000dfc8072d12df000240a34f800280205080090082e48002c080006d08001b117ea210016080015d08002950120fd000e1286680024088630000a08003591cc9ec801e0c594000260800481005aac80a008007f70153548042080023b11c370803c721f680078,
  0x69502c003008003350800371011f3d004c09a1c4000c0801e4f013434800e90ae40005e080317f0721448084226a6400121a0b6800380801fe1000f688004080194900efa080900801669001d408024020ec80006080b05300048c80060aef60004a080377f006a648040080a729002514800608005bf00f240803015b82000925477140186080564b0013d0815008010a34ee77082a4080160910df88803c6987f0002c0801c4f0068a880240208f000402835f000920802209002774805e0800029080011b05b711004205510400481a3bbc00200426c400b2069c7800260800a570c88ac8046032640000e080061f0180948024080519700251c810c2bf1dc0024080001d080009db3819500ea10f3f8002408001912df8a0801410f238004e08080db002d448156082150f0000b080e4053d9800960802e0d0008b480c408047c304283484762c62a800164fa8740002,
  0x9b0023000014803a082cee70004e0801a13482400d81534fc004e0801231058c60807004a100004e23fc7c000c0802a250380f48066080040f00888080480ddb500218101bc0012401db38000650883c011a08000bf0800445017ef903240801e8f02c9d080bc0842529000178803c080041b047c00800c22839800240800095080043f01df6100040811b6f00451880060989f40002080e1970017c88042080e903001b0480e2084b5c90000c0800805459001d4081066d000208801207096400061810b8002e091408f00003c80120803e33017838802a08038e103e454803208006f718baa0801e08001cd0b471c80187ec16c01da0825aef00080081440dfe98001c100006713d940802a0800989082a1c8012080032b0ccb28807208284d7000324803208001c90b4580830644c2c401260a7a98002e0232ec001808140110003e48012081afa5001f68803c08026ad001e0080122bdb740038,
  0x8000c70126a48268080016100e3c482760dd9580018027e8800020f7e04000a080235101095080360805f95005a548026021508005820d618000e079e7400300800fad10637c800c083329b000134805408001e70683a480701edee4002c08004c71740ec802e0624a8000808ae46700003880c00801e2f0011f8801ed273dc003608001b100b30080764c16dc001208001af0103b080123c1c8c002a08108950001688008080187d0070788156080009769c0bc80180801625000c64800602a0800082080299b0069b480321834b8011808006fb04d05881520c8b6403e449c7a4002e080943f0079e0800c0e4768006e0801f7b004dfc800a09fa44300001880c00222d8003208174f70000c480b20801c191a42708006b727cc00420d5e400014119098004008045d9000f4880a20800c2f009eac80180359ac0074080080f052db4809a0a0788001a,
  0x80888500c2ac801257639000122cd1140014080517900a13c80640801e1308b74c805a0801b470aa358803608049b50043a4806e03a300002a0807e61001b74801c3e6574003e0935480076080085f02703c800c08cb74003209f98d1000010800a5a482400141a0f1400be0817207000c78807209620400ce0800d01031ca880104488d8000e02482c004212f86801fc080c4550007e0814624aa5c00060803275017bd8804608024a1056ff480c608118c7000db08066085e5430000b4802c1dffd40076080010f03222080560889c9300009480f60802acd01142881c00a30380030135498003608082310161f48026080127316ab3080760801bd9000a148044028a9c011a08041b7000f28801e0801ec701070c80340800ffb0049bc8020126d0400100800fa100666c8044438d9c003c080b98d0021dc80700872c8900012c80f0080042714e0748066080068505b0c88182,
  0x13090c000a47b2d800120b130c0002080007f0aa5f0802a1bfa4c000c080a86d000acc802408003f101edac80cc083b73d00004c801c2ccebc0048083e575000054801a76db58000408247010000c080080f4bb0001c08033d300ee98804808a3fd500001880202d2a9800040803b5f0074a0800e620bac00ac080666100204c809c08001af419d6c80c608007572a829884020d12ec008a046fb0014a08000ad1e7cbc80a20800a9f0028f880c608007e11b06b4816808000b302262c80784b231c00200804a0f0013cc803c0803a1f003134808a98f02000120800be94066cc8018087df2f00004c80180800443c62b94805408000fb08001d302800d00067857e8001808001b700ad088010025548002c0800aab004180803a0800eed10a3c48078c8dad400a4049c1c00ba080017f137fe08030080105101c30081427fca4c05d2089c38001c027d20000e34774c0028,
  0x80061121e50880300800cb5010b7881100e23d801242ebe7004e0080042d4f4d908080080017f2b9db080cc11a2c800840598900082080944b0001ec803c08006fd056afc801a084279f0000a0803a134de4002a080122920a558800c121e00000c2dc3480006080edd9000294801e0ce9a00044081c3b500056880720810127000254800a079920002a080715f00039c800e080038b00b4b0805a5fafd4003608078770005908046080357d013c8c802a080040703d6508018080063d28e480805609ba34004038f4fc007a080a075000be0801606bba4000228a33000243028e8002a080585b022504804e0a9a3800360804f0701306c802408023f3000974806607f4c800d808059e9005a98801602259c00300804c150003b480ce08000e32983608286080036d75afbc806806243400220801147015780806e0800175009afc80ac0e202c02c6080031d18fc40823a,
  0x812fcd0003b4800608001d301d64080120672cc000608cd1f500003080965abb8c003833235c00283630cc00180803ab70008f4802408001eb0800551009a2d00080803c290588948066046db0000a0800095047e74801e166f80000e0801ba700277c801e8ab528002e859e3c0012105fd800a80ed6480134c2bed00096054eb4011e0802e1f00c6a880c810f4f80058083898d00064881ca01dac4002a0715a0046c080007f103818801a0597f4001c08040f900a194804807dd0c001208002c50229c8804808006a10047b8801466ab70009a178434006203e5280016082e50100054c800808002392cb08480f0080090731c9e4805208000970ec89880301fe1f8004430ee90004e02a46c00220801183053a9080260801b0500445c80d2080003d080004309cf410066088f98700005c805a080de4f002ec08084080e7d70026d880f00801aa7009cf88010,
  0x8154010030088060080062300ee18804816d5280054080de7d0011b080c4455268000e080683b000dc4802e0842a150000f080d2080017b01bf6c800c01aa3c003c080097705657480804bc4f4003ca5cc4c021c0804d83008b248018080c839000de480582f1eac03e005dcec00dc080039764bcb480ba02a12000205b052000ba04ba0c0004080035f073b9c80120800925501180803e080118d007cdc804620c5c8004863403800680376a800180800a7f005e48804cb7d4d000680801f01006e80802e040cd4000208fde000be0800c2514a74480361aff58001804360800b0080391d000a4880a808064db0039888060080015b0a05388004758d900044afdbd8071a082379b0000ec80820244b00054081bc910001388056a85a2c000a08006b90055f8802c0804b310003b0800c08001b1080042701a04900b808000b50fa1e880182056380006,
  0x64c128006008003550147d880200801183016eb88076080e63f00090c80b430912c00c0080014b086ed4807a1cb680013615419400de2d85380270080016f108468811408034f10051f080a80a6800009e0803aa90199c4801210fbe000360b2c54002e080052f86b1e88036080139d15fa5c809208008db41d5f880c0080134f00269880120803bad000b3c8042080d94f00422080100813c1b001e0080140812c01000cf8800a080001d080004f0b393500200801d9f078ae480421acb00000c08006470113c8802aa802a4000c600424058008101810017dc8006074790000c08063f5002418800e03d09c00880f5f64001208007c30a20d8800208f6ff10000648048080c30100091c810c66f33c02420800a970033988004081270d0018f080440375c800300378380016080110b0195b4809008450350001d48072080dc61006168807e080d7090004d4800608002f904da30800e080b40b00037480c6,
  0x822acf00035c80160804c8d0006608024080107b003948802c08449410001c080ca0765cc001a79358800340824c4f000150800c5f31780008286358001c9896d0007a0807f130019cc802e5d3c60003808024df000e30801c08005811b6108804e080efe1001554801e08029c303a02080500819b7d00014082b008158ad0002a080180258300002082ab5f000a84803c08082cf000d9c83fc0822d090000c48240081cf690001f480280805e85001f2c80901052c40006080003dace54080021019840012aba838001605e23c00782ce224000608000c5026eb0800e080098953560c807808208e5000b2480340801c19000e1c80501e547c0046082c500018080050900a0e08098084a3db000050801e0801b310bc35480340800329095cac803c0cc93c001208001b705181080200871021000070809c42f9b8001002aa68005409fbd0002408121250010c88006080d5df000744802a,
  0x8002ef00b388804808003350ccbe880da080370300ebb4801c0b361c000c04bce400540802eb1009cb4801a0aa708001608013f9007d7c806e080222501516080ba08097d3000304809a0805e39000fa8800608095390007ec800c080a82b0021fc80900800da307fb3c806e080024b77a8d8801003c16800aac05bfc000c1022fc00c402d42c02180800a7b2c1a4c819e03f538018a0802beb0014ac807a08000fb1b5450814a0813c6900050c807c0a61f4005c,
]

theorem S0 : RSFrame.seg 52999618000000 52999618997584 0x410400000110500114410514100110514514014514104104414410114414114104104000514104010454554045514455554514515514415514555555515505554115555515555554555555515555555554515555554554155544545555155544555515554554555555555555554555554555555555555555515555555555515555555555555555515555554555555514554555555155555555555555555555555554515555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999617991808 0x0 D0 8013 = true := by decide +kernel

theorem F : RSFrame.finOK 52999618000000 52999619000000 52999618997584 0x410400000110500114410514100110514514014514104104414410114414114104104000514104010454554045514455554514515514415514555555515505554115555515555554555555515555555554515555554554155544545555155544555515554554555555555555554555554555555555555555515555555555515555555555555555515555554555555514554555555155555555555555555555555554515555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555515555555555555555554555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999618 * 1000000 ≤ n → n < 52999619 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999618000000 52999617991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999618 <= b) (hhi : b < 52999619) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999618 52999619 RSData.cov b hb hlo hhi
