-- Prove2me | solution 1 for GlobalTheory.HL.CoordInnerSnd.mem_map_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:03:49.82699+00:00
-- url     : https://prove2.me/submissions/60b4d037-df59-42d9-becd-e106d47b4bbb

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_HL_CoordInnerSnd_h_prF_es
import Theorems.hex_eb.hex_b0.Thm_GlobalTheory_HL_CoordInnerSnd_prF_of
import Theorems.hex_84.hex_40.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_surj
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_prF
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_HL_CoordInnerSnd_sec_mkW
import Theorems.hex_86.hex_15.Thm_GlobalTheory_HL_CoordInnerSnd_mem_pre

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
namespace GlobalTheory.HL.CoordInnerSnd
theorem _root_.solution (L : Submodule M.L.O (H.Wb Fr.f)) (v : V) :
    v ∈ L.map ((sec Fr).restrictScalars M.L.O) ↔ v ∈ pre Fr L ∧ ∀ a, H.h v (Fr.es a) = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := mkW_surj Fr w
    have h : ((sec Fr).restrictScalars M.L.O) (H.mkW Fr.f x) = Fr.prF x := sec_mkW Fr x
    rw [h]
    refine ⟨(mem_pre Fr L _).2 ⟨prF_perp Fr x, ?_⟩, h_prF_es Fr x⟩
    rw [mkW_prF]; exact hw
  · rintro ⟨hv, h2⟩
    obtain ⟨hv, hL⟩ := (mem_pre Fr L v).1 hv
    refine ⟨_, hL, ?_⟩
    exact (sec_mkW Fr ⟨v, hv⟩).trans (prF_of Fr v ((mem_perpX Fr v).1 hv) h2)
end GlobalTheory.HL.CoordInnerSnd
