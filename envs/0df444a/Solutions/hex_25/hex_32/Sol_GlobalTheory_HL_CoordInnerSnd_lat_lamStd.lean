-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.lat_lamStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:59.189211+00:00
-- url     : https://prove2.me/submissions/6385d479-452d-41bc-8d14-d17d647981fe

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_4f.hex_96.Thm_GlobalTheory_HL_CoordInnerSnd_lamStd_eq
import Theorems.hex_23.hex_06.Thm_GlobalTheory_HL_CoordInnerSnd_inn_inf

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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
variable (g : Fin (r + 1) → S.V) (gs : Fin r → S.V)
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (hg : ∀ a, g a = c.e (Fr.f a)) (hgs : ∀ a, gs a = c.e (Fr.es a))
    (L : Submodule M.L.O (H.Wb Fr.f)) :
    c.lat (Fr.LamStd L) = S.stdLat g gs (c.inn Fr.f L) := by
  unfold Frames.stdLat
  rw [inn_inf Fr c gs hgs, lamStd_eq]
  unfold Coord.lat
  rw [Submodule.map_sup, Submodule.map_sup, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  have h1 : (fun j : Fin r => g j.castSucc) =
      ((c.e : V →ₗ[E] S.V).restrictScalars M.L.O) ∘ Fr.e := funext fun a => hg _
  have h2 : gs = ((c.e : V →ₗ[E] S.V).restrictScalars M.L.O) ∘ Fr.es := funext fun a => hgs _
  rw [h1, h2]
end GlobalTheory.HL.CoordInnerSnd
