-- Prove2me | solution 2 for GlobalTheory.T.exists_datum_of_two_congruent_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:25.64579+00:00
-- url     : https://prove2.me/submissions/36776eb3-185e-42ce-890e-4cd6dcf1e199

import Mathlib
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Theorems.hex_48.hex_78.Thm_GlobalTheory_LocOver_TermOver_exists_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (P : FPair H r) (t : Term V M r), H.IsTerm t → t.T = P.A.T → t.T' = P.B.T → Tri E P.A.f t.f → Tri E P.B.f t.f' → ∃ d : Datum P, IsTermOver P d t := by
  first | exact @GlobalTheory.LocOver.TermOver.exists_datum | exact GlobalTheory.LocOver.TermOver.exists_datum | (intros; apply GlobalTheory.LocOver.TermOver.exists_datum <;> assumption)
end _root_.GlobalTheory.T
