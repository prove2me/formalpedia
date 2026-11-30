-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Dec.mk_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:01:05.73614+00:00
-- url     : https://prove2.me/submissions/de99f9e5-4c66-46a8-8048-c8df6ea8dc6f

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
import Theorems.hex_42.hex_4c.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_self
import Theorems.hex_97.hex_fa.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_of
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
theorem _root_.solution (X : Matrix (Fin n) (Fin n) K) (h1 : ∀ a, X a a = 1)
    (h0 : ∀ a b, a ≠ b → ¬ P (a, b) → X a b = 0) : mk P (fun p => X p.1.1 p.1.2) = X := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [mk_self, h1]
  · by_cases h : P (a, b)
    · rw [mk_of P _ hab h]
    · rw [mk_zero P _ hab h, h0 a b hab h]
end Formalism.MainNotions.LocalOrbitGerms.Dec
