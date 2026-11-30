-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_bO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:57.250315+00:00
-- url     : https://prove2.me/submissions/2066ea05-ba1f-4b3d-9314-a382e0e54d05

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_52.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_winB_eq
import Theorems.hex_31.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_mem_TT
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB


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
theorem _root_.solution (hx : Fm.x1 < x) (o : Lnk.Wt Fm x i0) :
    bO o ∈ G.box (Fm.D x i0) (G.winB (Fm.D x i0) Fm.GK (Fm.L x i0).sc) := by
  classical
  unfold G.box
  rw [Fintype.mem_piFinset]
  intro t
  by_cases h : t ∈ (Fm.D x i0).host.TT
  · rw [if_pos h]
    have h' := (pf_mem_TT t).1 h
    unfold bO Lnk.bvOf
    rw [dif_pos h', ← pf_winB_eq hx]
    exact (o ⟨_, h'⟩).2.2
  · rw [if_neg h]
    have h' : t.val ∉ Fm.TTn x := fun hh => h ((pf_mem_TT t).2 hh)
    unfold bO Lnk.bvOf
    rw [dif_neg h']
    exact Finset.mem_singleton_self _
end Formalism.L2.GlobalTheoryTheory.Loss
