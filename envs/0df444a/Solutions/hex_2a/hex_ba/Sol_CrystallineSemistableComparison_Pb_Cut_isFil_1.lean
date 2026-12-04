-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Cut.isFil_1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:07.419571+00:00
-- url     : https://prove2.me/submissions/c3cf1a87-d667-4158-b564-ee89e4a0ac7c

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
open CrystallineSemistableComparison.Pb.Cut
variable (E : Frame Φ (d + 1))
variable {E} (Q : Poly Φ)
namespace CrystallineSemistableComparison.Pb.Cut
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (h : IsFil Φ Fil) : IsFil (Φ1 E) (fun r => (Fil r).res (U E)) :=
  ⟨fun r hr Y => h.top r hr Y.T, fun Y => h.one Y.T, fun hr Y => h.anti hr Y.T, fun r r' Y _ _ hx hy => h.mul r r' Y.T hx hy,
    fun k Y _ hx => h.dp_mem k Y.T hx⟩
end CrystallineSemistableComparison.Pb.Cut
