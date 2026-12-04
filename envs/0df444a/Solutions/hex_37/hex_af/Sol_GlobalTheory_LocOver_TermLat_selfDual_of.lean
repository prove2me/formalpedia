-- Prove2me | solution 1 for GlobalTheory.LocOver.TermLat.selfDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:08.695627+00:00
-- url     : https://prove2.me/submissions/e59fd4b1-7ad9-4ba0-b1a8-c77a5ee06be5

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLattices
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Theorems.hex_bd.hex_5e.Thm_GlobalTheory_LocOver_TermLat_cj_mem
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
section Mat
variable {E : Type} [CommRing E] {m : ℕ}
end Mat
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
private theorem e_mem_lat_iff {P : FPair H r} {S : Frames M.L r k} (c : Coord P S) (Λ : Submodule M.L.O V) (v : V) :
    c.e v ∈ c.lat Λ ↔ v ∈ Λ := by
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 h
    rwa [← c.e.injective hwv]
  · intro h
    exact Submodule.mem_map.2 ⟨v, h, rfl⟩
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end

set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
include c
namespace GlobalTheory.LocOver.TermLat
theorem _root_.solution (Λ : Submodule M.L.O V) (h : IsSD M.L S.Hm (c.lat Λ)) : H.IsSelfDual Λ := by
  obtain ⟨⟨hfg, hsp⟩, hd⟩ := h
  have hmem : ∀ v, c.e v ∈ c.lat Λ ↔ v ∈ Λ := e_mem_lat_iff c Λ
  refine ⟨?_, ?_, ?_⟩
  · exact Submodule.fg_of_fg_map_injective ((c.e : V →ₗ[E] S.V).restrictScalars M.L.O) c.e.injective hfg
  · apply Submodule.map_injective_of_injective (f := (c.e : V →ₗ[E] S.V)) c.e.injective
    rw [Submodule.map_top, LinearEquiv.range, ← Submodule.span_image]
    exact hsp
  · intro x
    rw [← hmem x, ← hd (c.e x)]
    constructor
    · intro hx y hy
      have h1 := hx (c.e y) ((hmem y).2 hy)
      have h2 : hf M.L S.Hm (c.e y) (c.e x) = H.h y x := c.h_eq y x
      rw [h2] at h1
      rw [H.h_herm]
      exact cj_mem h1
    · intro hx w hw
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hw
      have h2 : hf M.L S.Hm (c.e y) (c.e x) = H.h y x := c.h_eq y x
      show hf M.L S.Hm (c.e y) (c.e x) ∈ M.L.O
      rw [h2, H.h_herm]
      exact cj_mem (hx y hy)
end GlobalTheory.LocOver.TermLat
