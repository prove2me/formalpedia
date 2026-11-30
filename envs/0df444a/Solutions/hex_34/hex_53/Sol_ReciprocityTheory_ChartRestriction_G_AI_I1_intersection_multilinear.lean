-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.intersection_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:47.304278+00:00
-- url     : https://prove2.me/submissions/86833e69-1682-48b2-bc78-9aa0d02d043c

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_37.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multilin_last
import Theorems.hex_dd.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_intersection_symmetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) (n : ℕ) :
    ∀ (V : Ideal (MRingOver F ι)) (L : Fin n → K → ℤ) (j : Fin n) (a b : K → ℤ),
      IsProjVarF V n → I V n (Function.update L j (a + b)) =
        I V n (Function.update L j a) + I V n (Function.update L j b) := by
  intro V L j a b hV
  cases n with
  | zero => exact j.elim0
  | succ m =>
    set σ := Equiv.swap j (Fin.last m) with hσ
    have key : ∀ c : K → ℤ, I V (m + 1) (Function.update L j c) =
        I V (m + 1) (Fin.snoc (α := fun _ => K → ℤ) (Fin.init (L ∘ σ)) c) := by
      intro c
      rw [← intersection_symmetric hI (m + 1) V (Function.update L j c) σ hV]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [hσ, Fin.snoc_last]
      · have h2 : σ (Fin.castSucc i') ≠ j := by
          intro h
          apply (Fin.castSucc_lt_last i').ne
          have h3 := congrArg σ h
          rw [hσ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h3
          exact h3
        simp only [Function.comp, Fin.snoc_castSucc, Fin.init]
        rw [Function.update_of_ne h2]
    rw [key, key, key, multilin_last hI hV]
end ReciprocityTheory.ChartRestriction.G.AI.I1
