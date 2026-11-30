-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdxLift_piV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:29.266131+00:00
-- url     : https://prove2.me/submissions/e1ee3554-8335-4d80-8e3c-14db6c8cb43f

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Theorems.hex_2f.hex_6e.Thm_PI_MassDataKppVolLemmas_Bridge_HA_ext
import Theorems.hex_3f.hex_68.Thm_PI_MassDataKppVolLemmas_Comp_piV_mat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (p v : HeightOneSpectrum (𝓞 I.F)) (h : v ≠ p) (y : HA (Fv I.F p) I.cm.sig I.J) :
    piV I v (liftHA I p y) = 1 := by
  apply Bridge_HA_ext
  rw [Comp_piV_mat]
  exact LocIdxLift_liftM_ne I p v h _
end PI.MassDataKppVolLemmas
