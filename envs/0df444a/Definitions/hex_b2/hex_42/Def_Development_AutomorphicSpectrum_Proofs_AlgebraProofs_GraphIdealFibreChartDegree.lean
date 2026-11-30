-- Prove2me | Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:18.96024+00:00
-- url     : https://prove2.me/theorems/b242dea7-bb13-4535-99b7-36dd4fc70684
-- title:
--   Graph Ideal Fibre Chart Degree
-- statement:
--   Definitions and structural lemmas for Graph Ideal Fibre Chart Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealFibreChartDegree.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
abbrev FV (ι : K → Type) (ι₂ : K₂ → Type) : Type :=
  Σ k : FibreBlock (Sum.inl : K → K ⊕ K₂), fibreIdx (Sum.elim ι ι₂) (Sum.inl : K → K ⊕ K₂) k
def fb (k₂ : K₂) : FibreBlock (Sum.inl : K → K ⊕ K₂) := ⟨Sum.inr k₂, by simp⟩
def fib (p : Σ k₂, ι₂ k₂) : FV ι ι₂ := ⟨fb p.1, p.2⟩
def unfib : FV ι ι₂ → Σ k₂, ι₂ k₂
  | ⟨⟨.inl k, h⟩, _⟩ => (h ⟨k, rfl⟩).elim
  | ⟨⟨.inr k₂, _⟩, j⟩ => ⟨k₂, j⟩
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
def xf (G : GenFibre inlV (graphIdeal P g)) : FV ι ι₂ → G.Φ' :=
  fun q => G.x' ⟨q.1.1, q.2⟩
def J (G : GenFibre inlV (graphIdeal P g)) :
    MRing (Sum.elim ι ι₂) →+* MvPolynomial (FV ι ι₂) G.Φ :=
  eval₂Hom (Int.castRingHom _) fun
    | ⟨.inl k, i⟩ => C (G.x ⟨k, i⟩)
    | ⟨.inr k, j⟩ => X (fib ⟨k, j⟩)
def av (G : GenFibre inlV (graphIdeal P g)) (p : Σ k, ι₂ k) : G.Φ := aeval G.x (g p)
def Lq (G : GenFibre inlV (graphIdeal P g))
    (hP : imageZ inlV (graphIdeal P g) = P) : (MRing ι ⧸ P) →+* G.Φ :=
  Ideal.Quotient.lift P (aeval G.x : MRing ι →ₐ[ℤ] G.Φ).toRingHom fun a ha => by
    have hm : a ∈ RingHom.ker (aeval G.x : MRing ι →ₐ[ℤ] G.Φ) := by
      rw [G.ker_x, hP]
      exact ha
    exact (RingHom.mem_ker).1 hm
def cpt (G : GenFibre inlV (graphIdeal P g)) (T : K₂ → G.Φ) : FV ι ι₂ → G.Φ :=
  fun q => av G (unfib q) * T (unfib q).1
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg


