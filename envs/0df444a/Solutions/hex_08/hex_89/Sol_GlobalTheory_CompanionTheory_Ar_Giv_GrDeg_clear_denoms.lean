-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.clear_denoms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:06.421542+00:00
-- url     : https://prove2.me/submissions/5e04e9b4-1f6b-4546-978f-b7a8c2cf6b2c

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_0a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_fib_unfib
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_J_rename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.unfib_fib

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g))
    (f : MvPolynomial (FV ι ι₂) G.Φ) :
    ∃ (d : MRing ι) (F : MRing (Sum.elim ι ι₂)),
      (aeval G.x d : G.Φ) ≠ 0 ∧ C (aeval G.x d) * f = J G F := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨u, v, hv, rfl⟩ := G.gen a
    refine ⟨v, rename inlV u, hv, ?_⟩
    rw [J_rename, ← C_mul, mul_div_cancel₀ _ hv]
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨d₁, F₁, n₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂, n₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, rename inlV d₂ * F₁ + rename inlV d₁ * F₂, ?_, ?_⟩
    · simpa using And.intro n₁ n₂
    · rw [map_add (J G), map_mul (J G), map_mul (J G), J_rename, J_rename, ← e₁, ← e₂,
        map_mul (aeval G.x), map_mul C]
      ring
  | mul_X f q h =>
    obtain ⟨d, F, n, e⟩ := h
    refine ⟨d, F * X ⟨Sum.inr (unfib q).1, (unfib q).2⟩, n, ?_⟩
    have hq : J G (X ⟨Sum.inr (unfib q).1, (unfib q).2⟩) = X q := by
      have : J G (X ⟨Sum.inr (unfib q).1, (unfib q).2⟩) = X (fib (unfib q)) := by
        simp [J]
      rw [this, fib_unfib]
    rw [map_mul, ← e, hq]
    ring
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
