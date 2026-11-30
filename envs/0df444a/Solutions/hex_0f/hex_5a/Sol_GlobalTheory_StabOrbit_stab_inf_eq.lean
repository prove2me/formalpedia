-- Prove2me | solution 1 for GlobalTheory.StabOrbit.stab_inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:08:36.921341+00:00
-- url     : https://prove2.me/submissions/d0f3d08c-f055-40c6-9036-bc84a15e08e5

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
import Theorems.hex_ab.hex_4e.Thm_GlobalTheory_StabOrbit_hR_act
import Theorems.hex_f0.hex_9b.Thm_GlobalTheory_StabOrbit_latHat_mono
import Theorems.hex_ce.hex_25.Thm_GlobalTheory_StabOrbit_proj_mem
import Theorems.hex_38.hex_f5.Thm_GlobalTheory_StabOrbit_mem_latHat_perp_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeOrthogonalParts_mem_stabVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StabOrbit
open scoped TensorProduct Pointwise Matrix
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
omit [NumberField E]
namespace GlobalTheory.StabOrbit
theorem _root_.solution {L : Submodule (𝓞 E) (Fin M → E)} (hL : SelfDualLatticeOrthogonalParts.IsSelfDualLattice σ J L)
    {β : F} (hβ : β = 1 ∨ β = -1) {x : Fin M → E} (hx : x ∈ L) (hq : hE σ J x x = algebraMap F E β) :
    SelfDualLatticeOrthogonalParts.stabHat σ J (L : Set (Fin M → E)) ⊓ SelfDualLatticeOrthogonalParts.stabVec σ J x =
      SelfDualLatticeOrthogonalParts.stabHat σ J (SelfDualLatticeOrthogonalParts.perpPart σ J L x) ⊓ SelfDualLatticeOrthogonalParts.stabVec σ J x := by
  have key : ∀ k ∈ SelfDualLatticeOrthogonalParts.stabHat σ J (SelfDualLatticeOrthogonalParts.perpPart σ J L x) ⊓ SelfDualLatticeOrthogonalParts.stabVec σ J x,
      ∀ y ∈ latHat F E (L : Set (Fin M → E)),
        SelfDualLatticeOrthogonalParts.actVec σ J k y ∈ latHat F E (L : Set (Fin M → E)) := by
    rintro k ⟨hk, hkx⟩ y hy
    have h1 := proj_mem hL hβ hx hq hy
    have h2 := latHat_mono (S := SelfDualLatticeOrthogonalParts.perpPart σ J L x) (T := L) (fun _ h => h.1) h1
    have h3 := latHat_mono (S := SelfDualLatticeOrthogonalParts.perpPart σ J L x) (T := L) (fun _ h => h.1) ((hk _).1 h1)
    have h4 := (SelfDualLatticeOrthogonalParts.mem_stabVec σ J x k).1 hkx
    unfold SelfDualLatticeOrthogonalParts.actVec at h3 h4 ⊢
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h4] at h3
    have := add_mem h3 (sub_mem hy h2)
    rwa [sub_sub_cancel, sub_add_cancel] at this
  apply le_antisymm
  · refine fun k hk => ⟨fun y => ?_, hk.2⟩
    have h4 := (SelfDualLatticeOrthogonalParts.mem_stabVec σ J x k).1 hk.2
    have h5 : hR (Af F) σ J (SelfDualLatticeOrthogonalParts.actVec σ J k (SelfDualLatticeOrthogonalParts.ratVec F x)) (SelfDualLatticeOrthogonalParts.actVec σ J k y) = _ :=
      hR_act (Af F) σ J k _ _
    rw [h4] at h5
    rw [mem_latHat_perp_iff hL hβ hx hq, mem_latHat_perp_iff hL hβ hx hq, h5]
    exact and_congr_left' (hk.1 y)
  · refine fun k hk => ⟨fun y => ⟨key k hk y, fun hy => ?_⟩, hk.2⟩
    have := key k⁻¹ (inv_mem hk) _ hy
    rwa [← SelfDualLatticeOrthogonalParts.actVec_mul, inv_mul_cancel, SelfDualLatticeOrthogonalParts.actVec_one] at this
end GlobalTheory.StabOrbit
