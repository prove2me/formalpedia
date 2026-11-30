-- Prove2me | solution 1 for GlobalTheory.ZH.torus_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:10.616052+00:00
-- url     : https://prove2.me/submissions/15bfc282-866d-44b8-a8da-603ae38389f1

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Theorems.hex_b2.hex_a9.Thm_GlobalTheory_ZH_constFn_id_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.ZH
theorem _root_.solution (N : ℕ) (q : QuadraticMap ℤ X ℝ) (hq : Filter.Tendsto q Filter.cofinite Filter.atTop)
    {J : Type} [Fintype J] (cls : J → X) (hs : ∀ α, Short q N α ↔ α ∈ Set.range cls)
    (hi : ∀ i j m, cls i = cls j + N • m → i = j) :
    (torusFib k X).Good N q cls fun i => torusSec k X 1 (AddMonoidAlgebra.single (cls i) 1) := by
  classical
  have hinj : Function.Injective cls := fun i j h => hi i j 0 (by simpa using h)
  have h0 : ∀ x : X, ∃ m : X, x = x + N • m := fun x => ⟨0, by simp⟩
  have hc0 : constFn (𝟙 (Sp k)) ⊤ 0 = 0 := by simp [constFn]
  have hsum : ∀ (a : J → k) (i₀ : J) (l), ∑ i, constFn (𝟙 (Sp k)) ⊤ (a i) *
      (show Γ(Sp k, ⊤) from (torusFib k X).wt (torusSec k X 1 (AddMonoidAlgebra.single (cls i) 1)) (cls i₀) l) =
        constFn (𝟙 (Sp k)) ⊤ (a i₀) := fun a i₀ l => by
    simp only [wt_torusSec]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ h
      simp [Finsupp.single_apply, hinj.ne h]
    · simp
  refine ⟨hq, fun i => (hs _).2 ⟨i, rfl⟩, fun i β hβ => ?_, fun α hα φ _ => ?_, fun α hα a ha h => ?_⟩
  · obtain ⟨l, hl⟩ := hβ
    replace hl : (AddMonoidAlgebra.single (cls i) (1 : Γ(Sp k, ⊤))).coeff β ≠ 0 :=
      fun h => hl ((wt_torusSec k X 1 _ β l).trans h)
    have : (β : X) = cls i := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    subst this
    exact ⟨(hs _).2 ⟨i, rfl⟩, h0 _⟩
  · obtain ⟨i₀, rfl⟩ := (hs α).1 hα
    obtain ⟨c, hc⟩ := (constFn_id_bijective k).2 ((torusFib k X).wt φ (cls i₀) PUnit.unit)
    refine ⟨Pi.single i₀ c, fun i h => ?_, fun l => ?_⟩
    · obtain rfl : i = i₀ := by
        by_contra h'
        exact h (Pi.single_eq_of_ne h' _)
      exact h0 _
    · refine Eq.trans ?_ (hsum _ i₀ l).symm
      rw [Pi.single_eq_same, hc]
      rfl
  · obtain ⟨i₀, rfl⟩ := (hs α).1 hα
    have h1 : a i₀ = 0 :=
      (constFn_id_bijective k).1 (((hsum a i₀ PUnit.unit).symm.trans (h PUnit.unit)).trans hc0.symm)
    funext i
    by_contra h'
    obtain ⟨m, hm⟩ := ha i h'
    exact h' (hi _ _ m hm ▸ h1)
end GlobalTheory.ZH
