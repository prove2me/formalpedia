-- Prove2me | Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:39:58.091166+00:00
-- url     : https://prove2.me/theorems/d9c2dc5a-76d7-4de1-b318-3325b1afb068
-- title:
--   Graph Ideal Arithmetic Variety Image
-- statement:
--   Definitions and structural lemmas for Graph Ideal Arithmetic Variety Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealArithmeticVarietyImage.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
def graphForm (g : (Σ k, ι₂ k) → MRing ι) : (Σ k, Sum.elim ι ι₂ k) → MRing ι
  | ⟨.inl k, i⟩ => X ⟨k, i⟩
  | ⟨.inr k, j⟩ => g ⟨k, j⟩
def graphExp : (Σ k, Sum.elim ι ι₂ k) → (K₂ →₀ ℕ)
  | ⟨.inl _, _⟩ => 0
  | ⟨.inr k, _⟩ => Finsupp.single k 1
def graphLift (g : (Σ k, ι₂ k) → MRing ι) :
    MRing (Sum.elim ι ι₂) →+* MvPolynomial K₂ (MRing ι) :=
  eval₂Hom (Int.castRingHom _) fun p => monomial (graphExp p) (graphForm g p)
def baseDeg (δ : K₂ → K → ℕ) (c : K ⊕ K₂ → ℕ) : K → ℕ :=
  fun k => c (.inl k) + ∑ k₂, c (.inr k₂) * δ k₂ k
def expDeg (c : K ⊕ K₂ → ℕ) : K₂ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k₂ => c (.inr k₂)
section Dim
variable (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι)
  (L : Type) [Field L] [Algebra (MvPolynomial K₂ (MRing ι ⧸ P)) L]
  [IsFractionRing (MvPolynomial K₂ (MRing ι ⧸ P)) L]
def graphPt : (Σ k, Sum.elim ι ι₂ k) → L :=
  fun p => algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (graphMap P g (X p))
end Dim
end GlobalTheory.CompanionTheory.Ar.Giv


