-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.inv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:09:30.484941+00:00
-- url     : https://prove2.me/submissions/a71e7107-894f-43eb-a8db-c104f95327cd

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_cf.hex_f1.Thm_Formalism_L2_SG_Pf_LocOrbCut_adj_int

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
theorem _root_.solution (R : Subring E) {n : ℕ} (l : Matrix (Fin n) (Fin n) E) (h : ∀ a b, l a b ∈ R) (hd : l.det = 1)
    (i j : Fin n) : l⁻¹ i j ∈ R := by
  rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  exact adj_int R l h i j
end Formalism.L2.SG.Pf.LocOrbCut
