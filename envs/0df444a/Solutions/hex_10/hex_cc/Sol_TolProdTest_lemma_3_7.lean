-- Prove2me | solution 1 for TolProdTest.lemma_3_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:54:37.518145+00:00
-- url     : https://prove2.me/submissions/34312052-6325-4e00-b397-c5382f294a2b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_a3.hex_dd.Def_TolProdTest_protoT
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

import Theorems.hex_23.hex_20.Thm_TolProdTest_claim_2_1
import Theorems.hex_52.hex_e6.Thm_TolProdTest_corollary_3_2
import Theorems.hex_c6.hex_e4.Thm_TolProdTest_corollary_3_5

set_option autoImplicit false

open Matrix

open TolProdTest
namespace TolProdTest.L37

open scoped ComplexOrder

lemma fprod_nonneg {n d : ℕ} {ρ : Matrix (Config n d) (Config n d) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ fprod ρ := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro r ⟨π, -, rfl⟩
  exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1

lemma xlog_mono {α x y : ℝ} (hα : 0 < α) (hx1 : 1 ≤ α * x) (hxy : x ≤ y) :
    x * Real.log (α * x) ≤ y * Real.log (α * y) := by
  have hx : 0 < x := by
    by_contra h
    push Not at h
    nlinarith
  have hlx : 0 ≤ Real.log (α * x) := Real.log_nonneg hx1
  have hl : Real.log (α * x) ≤ Real.log (α * y) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hxy hα.le)
  calc x * Real.log (α * x) ≤ y * Real.log (α * x) := mul_le_mul_of_nonneg_right hxy hlx
    _ ≤ y * Real.log (α * y) := mul_le_mul_of_nonneg_left hl (by linarith)

end TolProdTest.L37

open TolProdTest.L37

/-- **Lemma 3.7 (one-trial acceptance bounds)**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), p.17: "For the parameters in Equation (67)–Equation (69) and
any ρ ∈ D((C^d)^{⊗n}), the k-copy test satisfies F_prod(ρ) ≥ a ⟹ Z_k(ρ) ≥ p_Y, F_prod(ρ) ≤ b ⟹ Z_k(ρ) ≤ p_N. (71)"

Standing assumptions of §3.4 (p.17): `1 ≥ a > b ≥ 0`, `n ≥ 1`, `d ≥ 2`. `k = protoK a b`, `p_Y = protoPY a b`,
`p_N = protoPN a b` as in (67)–(69). -/
theorem solution (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (a ≤ fprod ρ → protoPY a b ≤ zk ρ (protoK a b)) ∧
      (fprod ρ ≤ b → zk ρ (protoK a b) ≤ protoPN a b) := by
  have hx : 0 < a - b := by linarith
  have heta : 0 < protoEta a b := by unfold protoEta; linarith
  have heta1 : protoEta a b ≤ 1 := by unfold protoEta; linarith
  have hc : protoC a b = b + protoEta a b := by unfold protoC protoEta; ring
  have hcpos : 0 < protoC a b := by rw [hc]; linarith
  have hceta : protoEta a b ≤ protoC a b := by rw [hc]; linarith
  have hq13 : (13 : ℝ) ≤ protoQ a b := by unfold protoQ; exact_mod_cast le_max_left _ _
  have hR1 : (1 : ℝ) ≤ protoR a b := by
    unfold protoR
    have : 0 < 4 * (protoQ a b : ℝ) / protoEta a b := by
      have : (0 : ℝ) < protoQ a b := by linarith
      positivity
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr this))
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  set α : ℝ := 8 * Real.exp 1 * (protoQ a b : ℝ) / protoEta a b with hαdef
  have hαpos : 0 < α := by
    have : (0 : ℝ) < protoQ a b := by linarith
    positivity
  have hαeta : 1 ≤ α * protoEta a b := by
    rw [hαdef, div_mul_cancel₀ _ heta.ne']
    nlinarith
  -- `k ≥ 2`
  have hK2 : 2 ≤ protoK a b := by
    unfold protoK
    have hlogc : 1 ≤ Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b) := by
      have h : Real.exp 1 ≤ 8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b := by
        rw [le_div_iff₀ heta]
        have h1 : Real.exp 1 * protoEta a b ≤ Real.exp 1 * protoC a b :=
          mul_le_mul_of_nonneg_left hceta (by linarith)
        have h2 : 0 ≤ Real.exp 1 * protoC a b := by positivity
        nlinarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) h
    have hbig : 1 < 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * protoC a b / protoEta a b *
        Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b) := by
      have hce : 1 ≤ protoC a b / protoEta a b := by rw [le_div_iff₀ heta]; linarith
      have h1 : 8 ≤ 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * protoC a b / protoEta a b := by
        have : 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * protoC a b / protoEta a b =
            8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * (protoC a b / protoEta a b) := by ring
        rw [this]
        have h2 : 8 ≤ 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) := by nlinarith
        nlinarith
      nlinarith
    have h := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < _ by rw [Nat.cast_one]; exact hbig)
    omega
  constructor
  · intro hf
    unfold protoPY
    have h1 : a ^ protoK a b ≤ fprod ρ ^ protoK a b := pow_le_pow_left₀ (by linarith) hf _
    exact h1.trans (TolProdTest.claim_2_1 hn hd (protoK a b) hK2 ρ hρ)
  · intro hf
    have hf0 := fprod_nonneg hρ.1
    -- Step 1: `F_q(ρ) ≤ c`
    have hε0 : 0 < protoC a b ^ 2 - b ^ 2 := by nlinarith
    have hε1 : protoC a b ^ 2 - b ^ 2 ≤ 1 := by
      have : protoC a b ≤ 1 := by unfold protoC; linarith
      nlinarith
    have h32 := TolProdTest.corollary_3_2 hn hd (protoC a b ^ 2 - b ^ 2) hε0 hε1 ρ hρ
    have hqeq : max 13 ⌈3 / (protoC a b ^ 2 - b ^ 2)⌉₊ = protoQ a b := rfl
    rw [hqeq] at h32
    have hfq : fq (protoQ a b) ρ ≤ protoC a b := by
      have : fq (protoQ a b) ρ ^ 2 ≤ protoC a b ^ 2 := by nlinarith [h32.2]
      nlinarith
    -- Step 2: Corollary 3.5 with `ε = η`
    have hq1 : 1 ≤ protoQ a b := by
      have : (1 : ℝ) ≤ protoQ a b := by linarith
      exact_mod_cast this
    have hmax : max (fq (protoQ a b) ρ) (protoEta a b) ≤ protoC a b := max_le hfq hceta
    have hk : ⌈8 * (protoQ a b : ℝ) * (⌈4 * (protoQ a b : ℝ) / protoEta a b⌉₊ : ℝ) *
        max (fq (protoQ a b) ρ) (protoEta a b) / protoEta a b *
        Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * max (fq (protoQ a b) ρ) (protoEta a b) /
          protoEta a b)⌉₊ ≤ protoK a b := by
      unfold protoK
      apply Nat.ceil_mono
      set m := max (fq (protoQ a b) ρ) (protoEta a b)
      have hm1 : 1 ≤ α * m := le_trans hαeta (mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le)
      have hmono := xlog_mono hαpos hm1 hmax
      have e1 : ∀ y : ℝ, 8 * Real.exp 1 * (protoQ a b : ℝ) * y / protoEta a b = α * y := by
        intro y; rw [hαdef]; ring
      have e2 : ∀ y : ℝ, 8 * (protoQ a b : ℝ) * (⌈4 * (protoQ a b : ℝ) / protoEta a b⌉₊ : ℝ) * y /
          protoEta a b * Real.log (α * y) =
          (8 * (protoQ a b : ℝ) * (⌈4 * (protoQ a b : ℝ) / protoEta a b⌉₊ : ℝ) / protoEta a b) *
            (y * Real.log (α * y)) := by
        intro y; ring
      rw [e1, e1, e2, show (protoR a b : ℝ) = (⌈4 * (protoQ a b : ℝ) / protoEta a b⌉₊ : ℝ) from rfl,
        e2]
      apply mul_le_mul_of_nonneg_left hmono
      have : (0 : ℝ) < protoQ a b := by linarith
      positivity
    have h35 := TolProdTest.corollary_3_5 hn hd hq1 ρ hρ (protoEta a b) heta heta1 (protoK a b) hk
    have hroot : zk ρ (protoK a b) ^ ((1 : ℝ) / protoK a b) ≤ (a + b) / 2 := by
      have : protoC a b + protoEta a b = (a + b) / 2 := by unfold protoC protoEta; ring
      linarith
    unfold protoPN
    by_cases hz : zk ρ (protoK a b) ≤ 0
    · exact hz.trans (pow_nonneg (by linarith) _)
    push Not at hz
    have hKne : protoK a b ≠ 0 := by omega
    have hrt : (zk ρ (protoK a b) ^ ((1 : ℝ) / protoK a b)) ^ protoK a b = zk ρ (protoK a b) := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hz.le hKne
    rw [← hrt]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hz.le _) hroot _
