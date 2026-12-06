-- Prove2me | solution 2 for GlobalTheory.T.term_datum_orbit_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:16:04.005797+00:00
-- url     : https://prove2.me/submissions/64ecb6cc-6a04-49f2-ab7e-09634e718e8d

import Mathlib
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDatumOrbitUnique
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_71.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDatumOrbitUniqueStatement
import Theorems.hex_ae.hex_07.Thm_GlobalTheory_LocOver_orbit_over_unique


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
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → ∀ (d d' : Datum P) (t : Term V M r), Over P d t → Over P d' t → Datum.Rel d d' := by
  first | exact @GlobalTheory.LocOver.orbit_over_unique | exact GlobalTheory.LocOver.orbit_over_unique | (intros; apply GlobalTheory.LocOver.orbit_over_unique <;> assumption)
end _root_.GlobalTheory.T
