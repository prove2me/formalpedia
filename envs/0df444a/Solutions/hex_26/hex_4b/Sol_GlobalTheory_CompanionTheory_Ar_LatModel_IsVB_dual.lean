-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.IsVB_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:09.542233+00:00
-- url     : https://prove2.me/submissions/435753bb-49b2-455a-9b14-7a10a158f53e

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {L : Lat ξ E} {r : ℕ} (h : L.IsVB r ⊤) : L.dual.IsVB r ⊤ := by
  classical
  intro p _
  obtain ⟨U, hU, b, hs, hb⟩ := h p trivial
  let B : Module.Basis (Fin r) Ω E := Module.Basis.mk (hb p trivial hU).1 hs.ge
  have hB : ∀ i, B i = b i := fun i => Module.Basis.mk_apply _ _ i
  refine ⟨U, hU, B.dualBasis, B.dualBasis.span_eq, fun q _ hq => ⟨B.dualBasis.linearIndependent, ?_⟩⟩
  have hL := (hb q trivial hq).2
  apply le_antisymm
  · intro w hw
    have hw' : ∀ e ∈ L q, w e ∈ regAt ξ q := hw
    rw [← B.dualBasis.sum_repr w]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : B.dualBasis.repr w i ∈ regAt ξ q := by
      rw [Module.Basis.dualBasis_repr, hB]
      exact hw' _ (hL ▸ Submodule.subset_span ⟨i, rfl⟩)
    exact Submodule.smul_mem _ (⟨_, hi⟩ : regAt ξ q) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ e he
    rw [hL] at he
    induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [← hB, Module.Basis.dualBasis_apply_self]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      have : B.dualBasis i (c • x) = (c : Ω) * B.dualBasis i x := by
        rw [show c • x = (c : Ω) • x from rfl, map_smul, smul_eq_mul]
      rw [this]; exact mul_mem c.2 hx
end GlobalTheory.CompanionTheory.Ar.LatModel
