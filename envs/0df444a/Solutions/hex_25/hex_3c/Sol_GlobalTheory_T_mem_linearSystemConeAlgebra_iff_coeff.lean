-- Prove2me | solution 1 for GlobalTheory.T.mem_linearSystemConeAlgebra_iff_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:42.309482+00:00
-- url     : https://prove2.me/submissions/6486a867-8f78-4dea-9444-8aafcf40f30e

import Mathlib
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeff
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeffStatement
import Theorems.hex_09.hex_2d.Thm_GlobalTheory_DegCmp_mem_coneAlg_iff_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K V Ω : Type) [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω] (ev : V →ₗ[K] Ω) (p : Polynomial Ω), p ∈ coneAlg ev ↔ ∀ d : ℕ, p.coeff d ∈ ((LinearMap.range ev) ^ d : Submodule K Ω) := by
  first | exact @GlobalTheory.DegCmp.mem_coneAlg_iff_coeff | exact GlobalTheory.DegCmp.mem_coneAlg_iff_coeff | (intros; apply GlobalTheory.DegCmp.mem_coneAlg_iff_coeff <;> assumption)
end _root_.GlobalTheory.T
