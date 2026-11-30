-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Dec.term_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:01:11.327339+00:00
-- url     : https://prove2.me/submissions/c8652080-e41a-41a2-b711-6f39d8cf7a3e

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Dec
variable {K : Type} [CommRing K] {n : ℕ}
variable {P Q₁ Q₂ : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
namespace Formalism.MainNotions.LocalOrbitGerms.Dec
theorem _root_.solution (h₁ : ∀ p, Q₁ p → P p) (h₂ : ∀ p, Q₂ p → P p)
    (x : {p // Q₁ p} → K) (y : {p // Q₂ p} → K) {a b c : Fin n}
    (h : ¬ ((a = c ∨ P (a, c)) ∧ (c = b ∨ P (c, b)))) : mk Q₁ x a c * mk Q₂ y c b = 0 := by
  rw [not_and_or] at h
  rcases h with h | h
  · rw [not_or] at h
    rw [mk_zero Q₁ x h.1 (fun hq => h.2 (h₁ _ hq)), zero_mul]
  · rw [not_or] at h
    rw [mk_zero Q₂ y h.1 (fun hq => h.2 (h₂ _ hq)), mul_zero]
end Formalism.MainNotions.LocalOrbitGerms.Dec
