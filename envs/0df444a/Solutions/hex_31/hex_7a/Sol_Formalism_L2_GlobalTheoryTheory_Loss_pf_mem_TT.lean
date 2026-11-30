-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_mem_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:31.590344+00:00
-- url     : https://prove2.me/submissions/70c07c16-cc7a-4055-ac41-28dc02fcc3bb

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (t : G.HH (Fm.D x i0)) : t ∈ (Fm.D x i0).host.TT ↔ t.val ∈ Fm.TTn x := by
  rw [← Fm.TT_eq x i0, Finset.mem_image]
  constructor
  · intro h; exact ⟨t, h, rfl⟩
  · rintro ⟨s, hs, hst⟩
    rwa [← Formalism.HC.Frame.A.val_injective _ hst]
end Formalism.L2.GlobalTheoryTheory.Loss
