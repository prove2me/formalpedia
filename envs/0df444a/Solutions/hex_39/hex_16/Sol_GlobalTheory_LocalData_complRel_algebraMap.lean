-- Prove2me | solution 1 for GlobalTheory.LocalData.complRel_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:19.690724+00:00
-- url     : https://prove2.me/submissions/370d3828-5bab-4fc0-af17-2226f201c8c9

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalData
theorem _root_.solution (x y : F) : letI := complRel p
    (algebraMap F (p.adicCompletion F) x ≤ᵥ algebraMap F (p.adicCompletion F) y) ↔
      p.valuation F x ≤ p.valuation F y := by
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p x,
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p y]
  exact Iff.rfl
end GlobalTheory.LocalData
