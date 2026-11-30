-- Prove2me | solution 1 for PI.LocMassTypW.stepW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:44.809959+00:00
-- url     : https://prove2.me/submissions/34c20926-68d3-4f72-b9ca-705126f82fc2

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Theorems.hex_34.hex_6b.Thm_PI_LocMassTypW_stepW_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.LocMassTypW
theorem _root_.solution (hS : SplitR) (hLs : LatStd) (hSat : SatSplit) (hC : WCore) : StepW := by
  intro F E _ _ _ _ _ σ n J ψ v r P Λ T hStd hP hSD hUn hEta hPr hL h hPrh
  obtain ⟨e, π₁, π₂, _he, _hσe, h1, h2, hπe1, hπe2, hπsc, hσ2, hσ1, hO⟩ := hS σ J ψ v hStd hUn hEta
  obtain ⟨Q, hQΛ, hQh⟩ := hLs σ J ψ v Λ hStd hSD hUn hEta hL
  exact stepW_core ⟨e, π₁, π₂, h1, h2, hπe1, hπe2, hπsc, hσ1, hσ2, hO⟩ Q hQΛ hQh hSat hC hPr h hPrh
end PI.LocMassTypW
