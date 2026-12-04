-- Prove2me | solution 1 for GlobalTheory.LocOver.SameDC.NU_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:49.110321+00:00
-- url     : https://prove2.me/submissions/7ad29a98-77b3-4c5d-8d0e-8b028030422f

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Theorems.hex_10.hex_12.Thm_GlobalTheory_LocOver_SameDC_unitary_mul
import Theorems.hex_42.hex_34.Thm_GlobalTheory_LocOver_SameDC_unitary_inv
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_LocOver_SameDC_X_comp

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
theorem _root_.solution {r : ℕ} {f : Fin (r + 1) → V} {u k : V ≃ₗ[E] V} (hk : IsUnitary H k)
    (hu : u ∈ NU H f) : k * u * k⁻¹ ∈ NU H (fun b => k (f b)) := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨unitary_mul H (unitary_mul H hk h1) (unitary_inv H hk), fun a => ?_, fun v hv => ?_⟩
  · change k (u (k.symm (k (f a.castSucc)))) - k (f a.castSucc) ∈ _
    rw [LinearEquiv.symm_apply_apply, ← map_sub]
    have := Submodule.mem_map_of_mem (f := (k : V →ₗ[E] V)) (h2 a)
    rw [Submodule.map_span, Set.image_image] at this
    exact this
  · have hv' : k.symm v ∈ H.perp (H.X f) := by
      intro x hx
      rw [← hk (k.symm v) x, LinearEquiv.apply_symm_apply]
      apply hv
      rw [X_comp]
      exact Submodule.mem_map_of_mem hx
    change k (u (k.symm v)) - v ∈ _
    have e : k (u (k.symm v)) - v = k (u (k.symm v) - k.symm v) := by
      rw [map_sub, LinearEquiv.apply_symm_apply]
    rw [e, X_comp]
    exact Submodule.mem_map_of_mem (h3 _ hv')
end GlobalTheory.LocOver.SameDC
