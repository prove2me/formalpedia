-- Prove2me | Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:33:43.175006+00:00
-- url     : https://prove2.me/theorems/baf03bd0-aa44-41bb-9040-3ffc760ad4b2
-- title:
--   Segre Flag Indep Homogeneous Implies General
-- statement:
--   Definitions and structural lemmas for Segre Flag Indep Homogeneous Implies General, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
namespace SegreFlagIndep
section Numbers
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (n : ℕ)
def listNum (L : List (K → ℤ)) : ℤ :=
  if h : L.length = n then I V n (fun j => L.get (Fin.cast h.symm j)) else 0
theorem polyNum_eq {r : ℕ} (deg : Fin r → K → ℤ) (Q : MvPolynomial (Fin r) ℤ) :
    polyNum I V n deg Q = ∑ μ ∈ Q.support, Q.coeff μ * listNum I V n (monoList deg μ) := rfl
theorem polyNum_eq_of_subset {r : ℕ} (deg : Fin r → K → ℤ) (Q : MvPolynomial (Fin r) ℤ)
    (S : Finset (Fin r →₀ ℕ)) (hS : Q.support ⊆ S) :
    polyNum I V n deg Q = ∑ μ ∈ S, Q.coeff μ * listNum I V n (monoList deg μ) := by
  rw [polyNum_eq]
  exact Finset.sum_subset hS fun μ _ hμ => by rw [notMem_support_iff.mp hμ, zero_mul]
def polyNumHom {r : ℕ} (deg : Fin r → K → ℤ) : MvPolynomial (Fin r) ℤ →+ ℤ where
  toFun := polyNum I V n deg
  map_zero' := by simp [polyNum]
  map_add' P Q := by
    classical
    rw [polyNum_eq_of_subset I V n deg (P + Q) (P.support ∪ Q.support) support_add,
      polyNum_eq_of_subset I V n deg P (P.support ∪ Q.support) Finset.subset_union_left,
      polyNum_eq_of_subset I V n deg Q (P.support ∪ Q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    simp only [coeff_add, add_mul]
end Numbers
section Lists
variable {K : Type}
end Lists
section Expand
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (e : ℕ)
end Expand
end SegreFlagIndep
variable (F : Type*) [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
def SegreFlagIndep₂.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (e : ℕ), IsProjVarF (mcIdeal F x) e →
    ∀ (N : ℕ) (E : Type u) [AddCommGroup E] [Module Ω E] (B : ChartBundle F (mseg x) N E)
      (fl₁ fl₂ : FullFlag F x B) (I₀ : IFamily F ι), IsFieldIntersection I₀ →
    ∀ G : MvPolynomial (Fin N) ℤ, G.IsSymmetric →
    ∀ (r : ℕ) (Y : Fin r → K → ℤ) (R : MvPolynomial (Fin r) ℤ),
      polyNum I₀ (mcIdeal F x) e (Fin.append fl₁.deg Y)
          (rename (Fin.castAdd r) G * rename (Fin.natAdd N) R) =
        polyNum I₀ (mcIdeal F x) e (Fin.append fl₂.deg Y)
          (rename (Fin.castAdd r) G * rename (Fin.natAdd N) R)
namespace SegreFlagIndep
end SegreFlagIndep
end GroundTheory.Heights₂.Heights.NumbersDVR


