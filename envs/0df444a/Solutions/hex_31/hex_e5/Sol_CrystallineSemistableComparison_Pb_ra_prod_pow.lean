-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.ra_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:30.71067+00:00
-- url     : https://prove2.me/submissions/aaeadce1-73c6-4028-97d6-924aa1fc2ba7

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
theorem _root_.solution {d : ℕ} (t : Fin d → Rˣ) (e : Fin d → ℕ) :
    ∏ j, (t j : R) ^ (e j) = tpow t (fun j => (e j : ℤ)) := by
  unfold tpow
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
end CrystallineSemistableComparison.Pb
