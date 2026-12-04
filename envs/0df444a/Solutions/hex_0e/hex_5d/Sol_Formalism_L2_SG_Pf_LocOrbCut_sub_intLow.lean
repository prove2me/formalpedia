-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.sub_intLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:55:49.632487+00:00
-- url     : https://prove2.me/submissions/5fe3dd4f-1e24-44a4-9157-65733527ef89

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut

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
variable [IsTopologicalRing E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {k n : ℕ} (h : k = n) {A : Matrix (Fin n) (Fin n) E}
    (hA : Formalism.DoubleCosetMeasures.IsLowUni A) (hI : Formalism.DoubleCosetMeasures.IsInt M.R A) :
    Formalism.MainNotions.S.TieN.IntLow M (A.submatrix (finCongr h) (finCongr h)) :=
  ⟨fun i => hA.2 _, fun i j hij => hA.1 hij, fun i j => hI _ _⟩
end Formalism.L2.SG.Pf.LocOrbCut
