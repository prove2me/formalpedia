-- Prove2me | solution 1 for PI.AmpOrbQuot.isClosed_RStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:55.307055+00:00
-- url     : https://prove2.me/submissions/070c1e2d-fc1c-4cf0-8cf3-e95c071ba881

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_d5.hex_e7.Thm_PI_AmpOrbQuot_isClosed_Nset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : IsClosed (RStab k r g) := by
  show IsClosed {a | a ∈ Nset k r ∧ g⁻¹ * a * g ∈ Nset k r}
  rw [Set.setOf_and, Set.setOf_mem_eq]
  exact isClosed_Nset.inter (IsClosed.preimage (f := fun a => g⁻¹ * a * g)
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const) isClosed_Nset)
end PI.AmpOrbQuot
