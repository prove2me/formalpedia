-- Prove2me | solution 1 for GlobalTheory.ContraPair.Model.dualIsConjBy_line_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:48.187469+00:00
-- url     : https://prove2.me/submissions/b382bc2b-bd18-482c-96a1-abfecf911b3b

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_35.hex_20.Thm_GlobalTheory_ContraPair_Model_gen_one
import Theorems.hex_45.hex_09.Thm_GlobalTheory_ContraPair_Model_op_line
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_ContraPair_Model_paired_line_iff
import Theorems.hex_32.hex_fc.Thm_GlobalTheory_ContraPair_Model_sc_cpt
import Theorems.hex_f6.hex_95.Thm_GlobalTheory_ContraPair_Model_sc_fin
import Theorems.hex_48.hex_4e.Thm_GlobalTheory_ContraPair_Model_sc_lie
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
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
theorem solution (ha : a ≤ 1) (μ ψ : HChar L) :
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
