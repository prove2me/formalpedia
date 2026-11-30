-- Prove2me | solution 1 for GlobalTheory.CompactDS.exists_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:20.724128+00:00
-- url     : https://prove2.me/submissions/f6e8f794-dad3-4eab-9881-4e8a4d48ff4a

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompactDS_kset_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.CompactDS
theorem _root_.solution (T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E))
    (hadj : ∀ g x y, ⟪y, T g x⟫_ℂ = ⟪T gᴴ y, x⟫_ℂ) (Λ : Fin N → ℝ) (W : Submodule ℂ E)
    (hW : IsKStableOn (allPos N) T W)
    (hv : ∃ v ∈ W, v ≠ 0 ∧ IsWtOn (Formalism.REAL.Kset (allPos N)) T Λ v)
    (hd : ∀ μ, ∀ v ∈ W, v ≠ 0 → IsWtOn (Formalism.REAL.Kset (allPos N)) T μ v → CDom (allPos N) μ Λ) :
    ∃ S, IsKTypeOf (allPos N) T Λ S := by
  classical
  let P : Submodule ℂ E → Prop := fun S => S ≤ W ∧ IsKStableOn (allPos N) T S ∧
    ∃ v ∈ S, v ≠ 0 ∧ IsWtOn (Formalism.REAL.Kset (allPos N)) T Λ v
  obtain ⟨S, hS, hmin⟩ : ∃ S, P S ∧ ∀ S', P S' → Module.finrank ℂ S ≤ Module.finrank ℂ S' := by
    have hex : ∃ n, ∃ S, P S ∧ Module.finrank ℂ S = n := ⟨_, W, ⟨le_rfl, hW, hv⟩, rfl⟩
    obtain ⟨S, hS, e⟩ := Nat.find_spec hex
    exact ⟨S, hS, fun S' h' => e ▸ Nat.find_min' hex ⟨S', h', rfl⟩⟩
  obtain ⟨hle, hst, v, hvS, hv0, hw⟩ := hS
  refine ⟨S, inferInstance, hst, fun S' hle' hst' => ?_, ⟨v, hvS, hv0, hw⟩,
    fun μ x hx => hd μ x (hle hx)⟩
  have horth : IsKStableOn (allPos N) T S'ᗮ := by
    intro g hg x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [hadj]
    refine hx _ (hst' _ ?_ y hy)
    rw [kset_eq] at hg ⊢
    exact Unitary.star_mem hg
  obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := S'.exists_add_mem_mem_orthogonal v
  by_cases h0 : v₁ = 0
  · left
    subst h0
    rw [zero_add] at hvS hv0 hw
    have hP : P (S'ᗮ ⊓ S) := ⟨inf_le_right.trans hle,
      fun g hg x hx => ⟨horth g hg x hx.1, hst g hg x hx.2⟩, v₂, ⟨h₂, hvS⟩, hv0, hw⟩
    have e := Submodule.eq_of_le_of_finrank_le inf_le_right (hmin _ hP)
    have : S' ≤ S'ᗮ := hle'.trans (e ▸ inf_le_left)
    exact (S'.orthogonal_disjoint).eq_bot_of_le this
  · right
    refine Submodule.eq_of_le_of_finrank_le hle' (hmin _ ⟨hle'.trans hle, hst', v₁, h₁, h0, fun θ hθ => ?_⟩)
    have h := hw θ hθ
    rw [map_add, smul_add] at h
    rw [← sub_eq_zero]
    refine (Submodule.disjoint_def.1 S'.orthogonal_disjoint) _
      (S'.sub_mem (hst' _ hθ _ h₁) (S'.smul_mem _ h₁)) ?_
    have : ∀ a b c d : E, a + b = c + d → a - c = d - b := fun a b c d h => by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    rw [this _ _ _ _ h]
    exact S'ᗮ.sub_mem (S'ᗮ.smul_mem _ h₂) (horth _ hθ _ h₂)
end GlobalTheory.CompactDS
