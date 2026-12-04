-- Prove2me | solution 1 for GlobalTheory.Orb.exists_map_infFinEquiv_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:34.863718+00:00
-- url     : https://prove2.me/submissions/18e6dec0-d708-4678-be24-0aca59720954

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.Orb
theorem _root_.solution (μ : Measure (GAd σ J)) [μ.IsHaarMeasure] :
    ∃ (μa : Measure (GInf σ J)) (μf : Measure (GFin σ J)), μa.IsHaarMeasure ∧ μf.IsHaarMeasure ∧
      μ.map (infFinEquiv σ J) = μa.prod μf := by
  have := (infFinEquiv σ J).isHaarMeasure_map μ
  let ν : Measure (GInf σ J × GFin σ J) := Measure.haar.prod Measure.haar
  refine ⟨Measure.haarScalarFactor (μ.map (infFinEquiv σ J)) ν • Measure.haar, Measure.haar,
    Measure.IsHaarMeasure.nnreal_smul _ (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne', inferInstance, ?_⟩
  refine (Measure.isMulLeftInvariant_eq_smul _ ν).trans ?_
  exact (Measure.prod_smul_left _).symm
end GlobalTheory.Orb
