-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOrb.rAct_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:02:41.663025+00:00
-- url     : https://prove2.me/submissions/e6440c5d-acc2-4307-9e28-79be6781899d

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_50.hex_e3.Thm_Formalism_L2_SG_Pf_TupOrb_rAct_mul
import Theorems.hex_e8.hex_02.Thm_Formalism_L2_SG_Pf_TupOrb_rAct_one
import Theorems.hex_f5.hex_33.Thm_Formalism_L2_SG_Pf_TupOrb_det_uni
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.TupOrb
theorem _root_.solution {n : ℕ} {β : Matrix (Fin n) (Fin n) E} (h0 : ∀ a c, a < c → β a c = 0) (h1 : ∀ a, β a a = 1)
    {f f' : Fin n → S.V} (h : rAct β f = rAct β f') : f = f' := by
  have hd : IsUnit β.det := by rw [det_uni β h0 h1]; exact isUnit_one
  have h' := congrArg (rAct β⁻¹) h
  rwa [rAct_mul, rAct_mul, Matrix.nonsing_inv_mul _ hd, rAct_one, rAct_one] at h'
end Formalism.L2.SG.Pf.TupOrb
