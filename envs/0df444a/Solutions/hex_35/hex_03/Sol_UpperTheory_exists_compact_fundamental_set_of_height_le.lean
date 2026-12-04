-- Prove2me | solution 1 for UpperTheory.exists_compact_fundamental_set_of_height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:15.725643+00:00
-- url     : https://prove2.me/submissions/0b282160-ee4e-4ada-acf2-2f99daae7048

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_20.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormVecMulGeOfHeight
import Definitions.hex_0c.hex_33.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsCompactFundamentalSetOfHeightLe
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_1f.hex_8a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_forall_of_pos_le_height
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_84.hex_10.Thm_UpperTheory_adelicNorm_vecMul_ge_of_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct
namespace UpperTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ), ∃ C : Set (G1 K n), IsCompact C ∧
        ∀ x : G1 K n, qht x ≤ R → ∃ g ∈ Gam K n, ∃ y ∈ C, x = g * y := by
  intro K _ _ n R
  obtain ⟨c, N, hc, h⟩ := UpperTheory.adelicNorm_vecMul_ge_of_height K n
  have hR : 0 < max 1 R + 1 := by positivity
  obtain ⟨C, hC, hC'⟩ := Reduction.exists_isCompact_forall_of_pos_le_height (K := K) (n := n)
    (ε := (c * (max 1 R + 1) ^ N)⁻¹) (by positivity)
  refine ⟨Subtype.val ⁻¹' C, isClosed_normOneGL.isClosedEmbedding_subtypeVal.isCompact_preimage hC, fun x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt (hx.trans_lt ((le_max_right 1 R).trans_lt (lt_add_one _)))
  obtain ⟨δ, hδ, y, hy, e⟩ := hC' ((γ : G1 K n) * x : G1 K n) ((γ : G1 K n) * x).2 fun v hv => by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have h0 := h ((γ : G1 K n) * x : G1 K n) v hv
      have hq := AutomorphicForm.height_pos (K := K) ((γ : G1 K n) * x : G1 K n).1
      have hp : 0 ≤ Reduction.height ((γ : G1 K n) * x : G1 K n).1 v := by
        by_contra hn
        have : 0 ≤ c * AutomorphicForm.height (K := K) ((γ : G1 K n) * x : G1 K n).1 ^ N := by
          positivity
        nlinarith [not_le.1 hn]
      exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq.le hγ.le N) hc.le) hp)
  let d : G1 K n := ⟨δ, rationalGL_le_normOneGL hδ⟩
  have hd : d ∈ Gam K n := hδ
  refine ⟨(γ : G1 K n)⁻¹ * d, mul_mem (inv_mem γ.2) hd, d⁻¹ * ((γ : G1 K n) * x), ?_, by group⟩
  have e' : δ * y = ((γ : G1 K n) * x : G1 K n).1 := e
  change δ⁻¹ * ((γ : G1 K n) * x : G1 K n).1 ∈ C
  rw [← e', inv_mul_cancel_left]
  exact hy
end UpperTheory
