-- Prove2me | solution 1 for GlobalTheory.SgInfDD.mem_DD_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:44.341242+00:00
-- url     : https://prove2.me/submissions/3ff3c90d-0725-4e2b-b1b0-25036b1e350a

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_53.hex_00.Thm_GlobalTheory_SgInfDD_gg_one
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_SgInf_mem_DD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace GlobalTheory.SgInfDD
theorem _root_.solution (hσ : IsURepOn (GG k r) σ) (w : H) : w ∈ DD σ w := by
  have := mem_DD σ w (gg_one (k := k) (r := r))
  rwa [hσ.1.1, ContinuousLinearMap.one_apply] at this
end GlobalTheory.SgInfDD
