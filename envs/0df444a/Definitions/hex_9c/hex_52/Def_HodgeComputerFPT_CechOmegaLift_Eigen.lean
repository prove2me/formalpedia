-- Prove2me | Definitions.hex_9c.hex_52.Def_HodgeComputerFPT_CechOmegaLift_Eigen
-- name    : HodgeComputerFPT_CechOmegaLift_Eigen
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:26:57.495311+00:00
-- url     : https://prove2.me/theorems/9c5244d8-c170-594e-a092-320207192e51
-- title:
--   HodgeComputer definitions: CechOmegaLift Eigen
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_Eigen` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_b3.hex_8a.Def_HodgeComputerFPT_CechOmegaLift_CocycleAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section GeneralCY3

open FptNormContactMap

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

def projMapTH (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ) :
    THScheme hH ⟶ THScheme hH :=
  letI := CyclicGradRing.gradedRing hH
  Proj.map φ hφ_irr

end SmoothThreefold

/-- Bundled Part 3A diagonal-automorphism eigenvalue theorems for `T_H`. -/
structure EigenDiagBundle : Prop where
  irrelevant_le_map_of_bij : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H},
    Function.Bijective φ →
    letI := CyclicGradRing.gradedRing hH
    HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
      (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ
  projMap_comp_sTH : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ),
    (∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c)) →
    projMapTH hH φ hφ_irr ≫ sTH hH = sTH hH
  diagAut_pullback_omegaR : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (_hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K), (∀ s, c s * cinv s = 1) → ∀ (μ : K),
    (∀ s, φ (Z_hom H s) = c s • Z_hom H s) →
    (∀ i, φ (G_hom H i) = cinv i • G_hom H i) →
    (φ (R_hom H P4) = μ • R_hom H P4) →
    (∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s) →
    (∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i) →
    ∀ (hcomp : projMapTH hH φ hφ_irr ≫ sTH hH = sTH hH),
    H_dR_pullback hcomp ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    (μ * ∏ s : Fin 5, c s) • omegaR_class hH hP4 h6 hSmooth

end GeneralCY3

end FptCechOmegaLift


