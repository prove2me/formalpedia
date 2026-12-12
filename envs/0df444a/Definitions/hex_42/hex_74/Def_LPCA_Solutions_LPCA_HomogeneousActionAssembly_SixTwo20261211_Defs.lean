-- Prove2me | Definitions.hex_42.hex_74.Def_LPCA_Solutions_LPCA_HomogeneousActionAssembly_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_HomogeneousActionAssembly_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:59.967968+00:00
-- url     : https://prove2.me/theorems/427450b7-ac53-5c9b-aeed-13e9d0e6c29b
-- title:
--   Homogeneous Action Assembly — Theorem 6.2 development
-- statement:
--   Selected constructions and results for homogeneous action assembly, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_HomogeneousActionAssembly.lean, selected declarations in lines 34–41; source SHA-256 7a67a06befa36c136705f2c9c41bb267c58da81144b2d68eda535deafcee5f45; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

universe u



open CategoryTheory

universe v

theorem coordinateEdgeWithCasts {C : Type u} [Category.{v} C]
    {X Y A B A' B' D : C} (μ : X ⟶ Y) (F : X ⟶ A) (G : Y ⟶ B)
    (eA : A ⟶ A') (eB : B ⟶ B') (e10 : B ⟶ D) (e0 : D ⟶ B')
    (ρ0 : A ⟶ D) (ρ1 : A' ⟶ B')
    (hv : μ ≫ G ≫ e10 = F ≫ ρ0) (ht : e10 ≫ e0 = eB)
    (hr : ρ0 ≫ e0 = eA ≫ ρ1) : μ ≫ (G ≫ eB) = (F ≫ eA) ≫ ρ1 := by
  simp only [Category.assoc]
  rw [← ht, reassoc_of% hv, hr]

end LPCA


