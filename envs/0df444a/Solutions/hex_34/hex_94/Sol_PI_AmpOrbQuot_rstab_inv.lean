-- Prove2me | solution 1 for PI.AmpOrbQuot.rstab_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:59:55.258015+00:00
-- url     : https://prove2.me/submissions/f1e2941e-86f0-41b9-aa1e-02d6fd5160bf

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_51.hex_45.Thm_PI_AmpOrbQuot_nset_inv
import Theorems.hex_fe.hex_5a.Thm_PI_AmpOrbQuot_nset_uh
import Theorems.hex_4c.hex_d8.Thm_PI_AmpOrbQuot_conj_inv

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
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ RStab k r g) : a⁻¹ ∈ RStab k r g := ⟨nset_inv ha.1, by rw [← conj_inv hg (nset_uh ha.1)]; exact nset_inv ha.2⟩
end PI.AmpOrbQuot
