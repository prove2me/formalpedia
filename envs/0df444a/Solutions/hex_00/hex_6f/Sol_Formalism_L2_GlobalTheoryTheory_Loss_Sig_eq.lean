-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.Sig_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:09.322949+00:00
-- url     : https://prove2.me/submissions/8367e29e-8b60-4dc6-82f2-bfc06a4a9d1e

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_3e.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_cls
import Theorems.hex_e7.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_TT
import Theorems.hex_23.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_aL
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_23.hex_8f.Thm_Formalism_MainNotions_J_sameServed
import Theorems.hex_f5.hex_88.Thm_Formalism_MainNotions_Lnk_hP_eq
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) (i : Fm.Ix x) (o : Lnk.Wt Fm x i0) (hc : Lnk.Carries Fm i (Lnk.avOf o) (Lnk.bvOf o)) (p : ℕ) :
    G.Sig (Fm.Gx x i) Fm.GK (G.aL (Fm.L x i)) (G.bL (Fm.L x i)) p = SigO p o :=
  (J.sameServed Fm.GK (allOf (Fm.Gx x i))
    ⟨viewD (Fm.D x i0), viewL (Fm.L x i0), viewX (Fm.Gx x i0), aO o, bO o⟩ (Fm.R_eq x i i0) (pg_TT i i0) (pg_cls i i0)
    (Fm.hP_eq x i i0) (Lnk.sc_eq Fm hx i i0) (Fm.Sc_shared x i i0) (Fm.eta_eq x i i0) (Fm.bs_eq x i i0) (Fm.off_eq x i i0)
    (Fm.kapI_eq x i i0) (Fm.ep_eq x i i0) (fun t t' ht => (pg_aL i o hc t t' ht).1)
    (fun t t' ht => (pg_aL i o hc t t' ht).2) p).2.1
end Formalism.L2.GlobalTheoryTheory.Loss
