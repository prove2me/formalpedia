-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.intLow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:05:14.964452+00:00
-- url     : https://prove2.me/submissions/21b1c60f-b130-40fd-8bf3-f77f281b9016

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_31.hex_db.Thm_Formalism_L2_SG_Pf_LocOrbCut_inv_int
import Theorems.hex_f4.hex_7c.Thm_Formalism_L2_SG_Pf_LocOrbCut_lowUni_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {n : ℕ} {l : Matrix (Fin n) (Fin n) E} (h : Formalism.MainNotions.S.TieN.IntLow M l) :
    Formalism.MainNotions.S.TieN.IntLow M l⁻¹ := by
  have u := Formalism.DoubleCosetMeasures.isLowUni_inv E (lowUni_of M h)
  exact ⟨u.2, fun a b hab => u.1 hab, inv_int M.R l h.2.2 (Formalism.DoubleCosetMeasures.isLowUni_det E (lowUni_of M h))⟩
end Formalism.L2.SG.Pf.LocOrbCut
