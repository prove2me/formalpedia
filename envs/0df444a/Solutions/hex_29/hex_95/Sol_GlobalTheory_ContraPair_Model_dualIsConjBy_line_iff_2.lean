-- Prove2me | solution 2 for GlobalTheory.ContraPair.Model.dualIsConjBy_line_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:47:09.268068+00:00
-- url     : https://prove2.me/submissions/e6926082-13b3-4d0c-a840-1b07689ac8fe

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_45.hex_09.Thm_GlobalTheory_ContraPair_Model_op_line
import Theorems.hex_35.hex_20.Thm_GlobalTheory_ContraPair_Model_gen_one
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_ContraPair_Model_paired_line_iff
import Theorems.hex_f6.hex_95.Thm_GlobalTheory_ContraPair_Model_sc_fin
import Theorems.hex_32.hex_fc.Thm_GlobalTheory_ContraPair_Model_sc_cpt
import Theorems.hex_48.hex_4e.Thm_GlobalTheory_ContraPair_Model_sc_lie
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.ContraPair.Model
theorem _root_.solution (ha : a ≤ 1) (μ ψ : HChar L) :
    DualIsConjBy (line ha μ) ψ ↔ IsConjDualBy (line ha μ) ψ := by
  have h0 : IsConjDualBy (line ha μ) ψ ↔ ∀ o : Op L a, sc μ (thetaOp o) = sc (μ * ψ⁻¹) o := by
    rw [IsConjDualBy, ← CuspSub.twist_mul]
    constructor
    · rintro ⟨T, hT⟩ o
      have h := hT o (gen ha μ)
      rw [op_line, op_line, map_smul] at h
      refine smul_left_injective ℂ ((map_ne_zero_iff T T.injective).2 fun e => ?_) h
      have h' := gen_one ha μ
      rw [e] at h'
      exact zero_ne_one h'
    · intro h
      refine ⟨((CuspSub.triv L ha).toTwist μ).symm.trans ((CuspSub.triv L ha).toTwist _), fun o φ => ?_⟩
      rw [op_line, op_line, map_smul, h]
  rw [h0, DualIsConjBy, ← CuspSub.twist_mul, paired_line_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ o
    cases o with
    | fin k => exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h1 k)) ((sc_fin μ k).trans (h1 k).symm)
    | cpt k => exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h2 k)) ((sc_cpt μ k).trans (h2 k).symm)
    | lie X => exact add_right_cancel ((sc_lie μ X).trans (h3 X).symm)
  · intro h
    exact ⟨fun k => h _ ▸ sc_fin μ k, fun k => h _ ▸ sc_cpt μ k, fun X => h _ ▸ sc_lie μ X⟩
end GlobalTheory.ContraPair.Model
