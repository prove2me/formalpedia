-- Prove2me | solution 1 for GlobalTheory.LocOver.SameDC.cong_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:51.29948+00:00
-- url     : https://prove2.me/submissions/32fa1d28-5b82-4bde-95bf-3797ea0e0c86

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Theorems.hex_76.hex_87.Thm_GlobalTheory_LocOver_SameDC_smulLat_img
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_LocOver_TermOver_mem_img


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
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.LocOver.SameDC
theorem _root_.solution {r : ℕ} {f₁ f₁' f₂ f₂' : Fin (r + 1) → V} (k : V ≃ₗ[E] V)
    (hX : H.X f₂ = (H.X f₁).map (k : V →ₗ[E] V)) (hX' : H.X f₂' = (H.X f₁').map (k : V →ₗ[E] V))
    (Λ : Submodule M.L.O V) (v : V) :
    Cong H (img k Λ) f₂ f₂' (k v) ↔ Cong H Λ f₁ f₁' v := by
  unfold Cong
  rw [smulLat_img]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hbX, hcX, he⟩
    obtain ⟨a0, ha0, rfl⟩ := (TermOver.mem_img k _ a).1 ha
    obtain ⟨b0, hb0, rfl⟩ := (TermOver.mem_img k _ b).1 hb
    obtain ⟨c0, hc0, rfl⟩ := (TermOver.mem_img k _ c).1 hc
    refine ⟨a0, ha0, b0, hb0, c0, hc0, ?_, ?_, ?_⟩
    · rw [hX] at hbX
      obtain ⟨y, hy, hyk⟩ := hbX
      rw [LinearEquiv.coe_coe] at hyk
      rwa [← k.injective hyk]
    · rw [hX'] at hcX
      obtain ⟨y, hy, hyk⟩ := hcX
      rw [LinearEquiv.coe_coe] at hyk
      rwa [← k.injective hyk]
    · apply k.injective
      rw [he, map_add, map_add]
  · rintro ⟨a, ha, b, hb, c, hc, hbX, hcX, rfl⟩
    refine ⟨k a, (TermOver.mem_img k _ _).2 ⟨a, ha, rfl⟩, k b, (TermOver.mem_img k _ _).2 ⟨b, hb, rfl⟩,
      k c, (TermOver.mem_img k _ _).2 ⟨c, hc, rfl⟩, ?_, ?_, by rw [map_add, map_add]⟩
    · rw [hX]; exact Submodule.mem_map_of_mem hbX
    · rw [hX']; exact Submodule.mem_map_of_mem hcX
end GlobalTheory.LocOver.SameDC
