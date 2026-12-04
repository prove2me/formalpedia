-- Prove2me | solution 1 for GlobalTheory.T.hermitianFrameCoordinates_transport_innerLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:48.009093+00:00
-- url     : https://prove2.me/submissions/a1425e6c-8b51-4104-b2a1-dd40ea276288

import Mathlib
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLattices
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLatticesStatement
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), ∀ (S : Frames M.L r k) (c : Coord P S), Function.Injective (c.inn P.A.f) ∧ (∀ L, P.A.IsInner L ↔ S.IsInner S.f S.es (c.inn P.A.f L)) ∧ (∀ A, S.IsInner S.f S.es A → ∃ L, A = c.inn P.A.f L) ∧ ∀ L, c.lat (P.A.LamStd L) = S.stdLat S.f S.es (c.inn P.A.f L) := by
  first | exact @GlobalTheory.HL.CoordInnerFst.transport | exact GlobalTheory.HL.CoordInnerFst.transport | (intros; apply GlobalTheory.HL.CoordInnerFst.transport <;> assumption)
end _root_.GlobalTheory.T
