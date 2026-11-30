-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.jacS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:02.307154+00:00
-- url     : https://prove2.me/submissions/41bb6581-48ce-4ff5-b391-89ea43db6895

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {d m : ℕ} (B B' : Subalgebra K R) (hB : B ≤ B') (D : Fin d → Derivation K R R) (κ : Fin m → Fin d) :
    jacS B D κ ≤ jacS B' D κ :=
  AddSubgroup.closure_mono fun _ ⟨b, bs, hy⟩ =>
    ⟨Subalgebra.inclusion hB b, fun l => Subalgebra.inclusion hB (bs l), hy⟩
end CrystallineSemistableComparison.Pb
