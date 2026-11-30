-- Prove2me | Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:59:45.369475+00:00
-- url     : https://prove2.me/theorems/1dd01564-3ca1-58cd-9b3c-0f40800d8d7a
-- title:
--   Barycentric Subdivision Chain Homotopy
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Chain Homotopy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainHomotopy.lean

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Theorems.hex_b4.hex_2e.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopy_boundary_formula
import Theorems.hex_cc.hex_eb.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_succ
import Theorems.hex_76.hex_b4.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_zero

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
set_option linter.deprecated false
noncomputable def barycentricSubdivisionChainHomotopyHom
    (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) :
    (singularChainComplex R X).X p ⟶ (singularChainComplex R X).X q :=
  if h : p + 1 = q then
    -((barycentricSubdivisionHomotopyLinearMap R X p) ≫ eqToHom (by rw [h]))
  else 0
theorem barycentricSubdivisionChainHomotopyHom_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (p : ℕ) :
    barycentricSubdivisionChainHomotopyHom R X p (p + 1)
      = -(barycentricSubdivisionHomotopyLinearMap R X p) := by
  rw [barycentricSubdivisionChainHomotopyHom, dif_pos rfl, eqToHom_refl, Category.comp_id]
theorem barycentricSubdivisionChainHomotopyHom_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) (h : p + 1 ≠ q) :
    barycentricSubdivisionChainHomotopyHom R X p q = 0 := by
  rw [barycentricSubdivisionChainHomotopyHom, dif_neg h]
theorem barycentricSubdivisionChainHomotopy_comm
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    (barycentricSubdivisionChainMap R X).f n
      = dNext n (barycentricSubdivisionChainHomotopyHom R X)
        + prevD n (barycentricSubdivisionChainHomotopyHom R X)
        + HomologicalComplex.Hom.f (𝟙 (singularChainComplex R X)) n := by
  have hd_0 : (singularChainComplex R X).d 1 0 = singularBoundary R X 0 := rfl
  have hd_succ : ∀ m : ℕ, (singularChainComplex R X).d (m + 1) m = singularBoundary R X m := fun _ => rfl
  cases n with
  | zero =>
    have h_dNext : dNext 0 (barycentricSubdivisionChainHomotopyHom R X) = 0 := by
      apply dNext_eq_zero
      rw [ComplexShape.down_Rel]; intro h; omega
    have h_prevD : prevD 0 (barycentricSubdivisionChainHomotopyHom R X)
        = (barycentricSubdivisionChainHomotopyHom R X 0 1) ≫ (singularChainComplex R X).d 1 0 := by
      apply prevD_eq (w := (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    rw [h_dNext, h_prevD, barycentricSubdivisionChainHomotopyHom_succ, hd_0]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    have hform := barycentricSubdivisionHomotopy_boundary_formula R X 0 c
    rw [homotopyBoundaryTerm_zero] at hform
    change (barycentricSubdivisionLinearMap R X 0).hom c =
      0 + (singularBoundary R X 0).hom ((-barycentricSubdivisionHomotopyLinearMap R X 0).hom c) + c
    rw [zero_add, show (-barycentricSubdivisionHomotopyLinearMap R X 0).hom c
        = - (barycentricSubdivisionHomotopyLinearMap R X 0).hom c from rfl, map_neg]
    apply eq_of_sub_eq_zero
    calc
      (barycentricSubdivisionLinearMap R X 0).hom c - (-(singularBoundary R X 0).hom ((barycentricSubdivisionHomotopyLinearMap R X 0).hom c) + c)
        = (singularBoundary R X 0).hom ((barycentricSubdivisionHomotopyLinearMap R X 0).hom c) + 0 - (c - (barycentricSubdivisionLinearMap R X 0).hom c) := by abel
      _ = 0 := by rw [hform, sub_self]
  | succ m =>
    have h_dNext : dNext (m + 1) (barycentricSubdivisionChainHomotopyHom R X)
        = (singularChainComplex R X).d (m + 1) m ≫ (barycentricSubdivisionChainHomotopyHom R X m (m + 1)) := by
      apply dNext_eq (w := (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl))
    have h_prevD : prevD (m + 1) (barycentricSubdivisionChainHomotopyHom R X)
        = (barycentricSubdivisionChainHomotopyHom R X (m + 1) (m + 2)) ≫ (singularChainComplex R X).d (m + 2) (m + 1) := by
      apply prevD_eq (w := (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl))
    rw [h_dNext, h_prevD, barycentricSubdivisionChainHomotopyHom_succ, barycentricSubdivisionChainHomotopyHom_succ,
        hd_succ m, hd_succ (m + 1)]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
    have hform := barycentricSubdivisionHomotopy_boundary_formula R X (m + 1) c
    rw [homotopyBoundaryTerm_succ] at hform
    change (barycentricSubdivisionLinearMap R X (m + 1)).hom c =
      (-barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c)
      + (singularBoundary R X (m + 1)).hom ((-barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c) + c
    rw [show (-barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c)
        = - (barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c) from rfl,
        show (-barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c
        = - (barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c from rfl,
        map_neg]
    apply eq_of_sub_eq_zero
    calc
      (barycentricSubdivisionLinearMap R X (m + 1)).hom c
          - (-(barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c)
             + -(singularBoundary R X (m + 1)).hom ((barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c) + c)
        = ((singularBoundary R X (m + 1)).hom ((barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c)
           + (barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c))
          - (c - (barycentricSubdivisionLinearMap R X (m + 1)).hom c) := by abel
      _ = 0 := by rw [hform, sub_self]
noncomputable def barycentricSubdivision_chainHomotopic_id
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    Homotopy (barycentricSubdivisionChainMap R X) (𝟙 (singularChainComplex R X)) where
  hom := barycentricSubdivisionChainHomotopyHom R X
  zero i j hij := by
    apply barycentricSubdivisionChainHomotopyHom_zero
    rw [ComplexShape.down_Rel] at hij; omega
  comm := barycentricSubdivisionChainHomotopy_comm R X
end AffineBarycentricSubdivision
end SphereOddDegree


