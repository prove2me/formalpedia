-- Prove2me | solution 2 for GlobalTheory.T.corank_one_scalar_pair_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:48.945866+00:00
-- url     : https://prove2.me/submissions/98541379-bbcd-4808-93a0-3ede17dea752

import Mathlib
import Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetric
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetricStatement
import Theorems.hex_47.hex_aa.Thm_GlobalTheory_ScalSymm_scal_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ t t' : TauC Y u u', t.G ≠ 0 → t'.G ≠ 0 → (Y.tO u u').s0 t t' = 1 → (Y.tO u u').scal t t' → (Y.tO u u').s0 t' t = 1 ∧ (Y.tO u u').scal t' t := by
  first | exact @GlobalTheory.ScalSymm.scal_symm | exact GlobalTheory.ScalSymm.scal_symm | (intros; apply GlobalTheory.ScalSymm.scal_symm <;> assumption)
end _root_.GlobalTheory.T
