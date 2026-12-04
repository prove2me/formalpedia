-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_frFac_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:19:10.428933+00:00
-- url     : https://prove2.me/submissions/b80fdc42-3a10-4268-808c-bae672edee82

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_ed.hex_b1.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_ratio
import Theorems.hex_0b.hex_75.Thm_Formalism_L2_SG_Pf_BBTie_bt_T_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hD : LocDiffC D Z) (c b : Fin (D.R.rS + 1)) (h : c ≤ b) :
    ∃ k ∈ (Z.M p).L.O, frFac Z.δ p b = k * frFac Z.δ p c := by
  refine ⟨btT Z p ^ (b.val - c.val), ?_, by rw [bt_frFac_ratio Z p c b h, mul_comm]⟩
  rcases Nat.eq_zero_or_pos (b.val - c.val) with h0 | h0
  · rw [h0, pow_zero]; exact Subring.one_mem _
  · have hr : 1 ≤ D.R.rS := by have := b.isLt; omega
    exact Subring.pow_mem _ (bt_T_mem Z p hD hr) _
end Formalism.L2.SG.Pf.BBTie
