-- Prove2me | solution 1 for CompanionTheory.Zuck.dec_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:28.610418+00:00
-- url     : https://prove2.me/submissions/13955712-a26f-45bc-8c69-e4945781cca3

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam)
open PI.ZuckTensor (GapAtLeast)
variable {O : Type 1} {N : O → Type} [∀ o, AddCommGroup (N o)] [∀ o, Module ℂ (N o)]
  {Hom : ∀ a b, (N a →ₗ[ℂ] N b) → Prop}
namespace CompanionTheory.Zuck
theorem _root_.solution (C : IsLinCat N Hom) {κ : Type} [Fintype κ] {X : O} {T T' : κ → O}
    (h : ∃ io pr, IsDec Hom X T io pr) (e : ∀ s, IsIso Hom (T s) (T' s)) : ∃ io pr, IsDec Hom X T' io pr := by
  obtain ⟨io, pr, h⟩ := h
  choose f g hf hg hgf hfg using e
  have a1 : ∀ s y, g s (f s y) = y := fun s y => LinearMap.congr_fun (hgf s) y
  have a2 : ∀ s y, f s (g s y) = y := fun s y => LinearMap.congr_fun (hfg s) y
  refine ⟨fun s => io s ∘ₗ g s, fun s => f s ∘ₗ pr s, fun s => C.comp _ _ _ _ _ (hg s) (h.io_hom s),
    fun s => C.comp _ _ _ _ _ (h.pr_hom s) (hf s), ?_, fun s => ?_, fun s s' hs => ?_⟩
  · rw [← h.sum]
    exact Finset.sum_congr rfl fun s _ => LinearMap.ext fun x => by simp [a1]
  · refine LinearMap.ext fun y => ?_
    have := LinearMap.congr_fun (h.pr_io s) (g s y)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    rw [this, a2]
  · refine LinearMap.ext fun y => ?_
    have := LinearMap.congr_fun (h.pr_io_ne s s' hs) (g s' y)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this ⊢
    rw [this, map_zero]
end CompanionTheory.Zuck
