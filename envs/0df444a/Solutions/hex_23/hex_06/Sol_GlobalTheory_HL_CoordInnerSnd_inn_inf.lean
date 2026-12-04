-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.inn_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:23.440223+00:00
-- url     : https://prove2.me/submissions/aef54a86-284c-4d51-96b0-a49b1bdd2537

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_3f.hex_42.Thm_GlobalTheory_HL_CoordInnerSnd_mem_map_sec
import Theorems.hex_5b.hex_6f.Thm_GlobalTheory_HL_CoordInnerSnd_mem_lat
import Theorems.hex_19.hex_84.Thm_GlobalTheory_HL_CoordInnerSnd_mem_inn
import Theorems.hex_5a.hex_93.Thm_GlobalTheory_HL_CoordInnerSnd_mem_perp_es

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
theorem _root_.solution (hgs : ∀ a, gs a = c.e (Fr.es a)) (L : Submodule M.L.O (H.Wb Fr.f)) :
    c.inn Fr.f L ⊓ (perp M.L S.Hm (Submodule.span E (Set.range gs))).restrictScalars M.L.O =
      c.lat (L.map ((sec Fr).restrictScalars M.L.O)) := by
  ext v
  obtain ⟨v, rfl⟩ := c.e.surjective v
  rw [mem_lat, mem_map_sec, Submodule.mem_inf, mem_inn, Submodule.restrictScalars_mem,
    mem_perp_es Fr c gs hgs]
end GlobalTheory.HL.CoordInnerSnd
