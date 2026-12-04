-- Prove2me | solution 1 for GlobalTheory.HL.CoordTerm.mem_graphOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:29.220809+00:00
-- url     : https://prove2.me/submissions/70d76ca8-d755-4ea6-86b1-56b19fa04ff9

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_ec.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLatticesStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLatticesStatement
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_HL_CoordTerm_mem_lat
import Theorems.hex_fc.hex_39.Thm_GlobalTheory_HL_CoordTerm_inTh_iff
import Theorems.hex_4e.hex_68.Thm_GlobalTheory_HL_CoordTerm_X_le_perp
import Theorems.hex_74.hex_d3.Thm_GlobalTheory_HL_CoordTerm_mkW_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_HL_CoordInnerSnd_X_le_perp
import Theorems.hex_5b.hex_6f.Thm_GlobalTheory_HL_CoordInnerSnd_mem_lat
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_51.hex_ed.Thm_GlobalTheory_HL_StdLat_mem_lat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CoordTerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k} (c : Coord P S)
namespace GlobalTheory.HL.CoordTerm
theorem _root_.solution (hM : M.OK) (g : SplitG M.L) (hg : M.split = some g) (Λ : Submodule M.L.O V) (T T' : F)
    (p : S.V × S.V) :
    p ∈ S.graphOf (c.lat Λ) ↔ ∃ (x' : ↥(H.perp (H.X P.B.f))) (x : ↥(H.perp (H.X P.A.f))),
      p = (c.e x', c.e x) ∧
        (H.mkW P.B.f x', H.mkW P.A.f x) ∈ H.iotaGraph g ⟨Λ, P.A.f, P.B.f, T, T'⟩ := by
  obtain ⟨hth, -, -, -, -, hX, hX', hp, hp'⟩ := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c
  have hq : S.th = (g.q : F) := by rw [← hth, LocNG.theta, hg]
  obtain ⟨p', p⟩ := p
  obtain ⟨p', rfl⟩ := c.e.surjective p'
  obtain ⟨p, rfl⟩ := c.e.surjective p
  constructor
  · rintro ⟨y', hy', y, hy, h1, h2, h3, h4, h5⟩
    obtain ⟨y', rfl⟩ := c.e.surjective y'
    obtain ⟨y, rfl⟩ := c.e.surjective y
    dsimp only at h3 h4
    rw [← map_sub, ← hX'] at h3
    rw [← map_sub, ← hX] at h4
    rw [← hp'] at h1
    rw [← hp] at h2
    rw [← map_sub, inTh_iff, hq] at h5
    have k1 : p' ∈ H.perp (H.X P.B.f) := by
      have := Submodule.sub_mem _ h1 (X_le_perp P.B h3)
      simpa using this
    have k2 : p ∈ H.perp (H.X P.A.f) := by
      have := Submodule.sub_mem _ h2 (X_le_perp P.A h4)
      simpa using this
    refine ⟨⟨p', k1⟩, ⟨p, k2⟩, rfl, ⟨y', h1⟩, ⟨y, h2⟩, (mem_lat c _ _).1 hy', (mem_lat c _ _).1 hy, ?_, ?_⟩
    · have := Submodule.neg_mem _ h5
      simpa using this
    · refine Prod.ext ?_ ?_
      · exact ((mkW_eq P.B.f ⟨y', h1⟩ ⟨p', k1⟩).2 h3).symm
      · exact ((mkW_eq P.A.f ⟨y, h2⟩ ⟨p, k2⟩).2 h4).symm
  · rintro ⟨x', x, e, y', y, hy', hy, h5, h⟩
    rw [e]
    have e1 : H.mkW P.B.f y' = H.mkW P.B.f x' := (congrArg Prod.fst h).symm
    have e2 : H.mkW P.A.f y = H.mkW P.A.f x := (congrArg Prod.snd h).symm
    rw [mkW_eq] at e1 e2
    refine ⟨c.e y', (mem_lat c _ _).2 hy', c.e y, (mem_lat c _ _).2 hy, (hp' _).1 y'.2, (hp _).1 y.2, ?_, ?_, ?_⟩
    · dsimp only; rw [← map_sub, ← hX']; exact e1
    · dsimp only; rw [← map_sub, ← hX]; exact e2
    · rw [← map_sub, inTh_iff, hq]
      have := Submodule.neg_mem _ h5
      simpa using this
end GlobalTheory.HL.CoordTerm
