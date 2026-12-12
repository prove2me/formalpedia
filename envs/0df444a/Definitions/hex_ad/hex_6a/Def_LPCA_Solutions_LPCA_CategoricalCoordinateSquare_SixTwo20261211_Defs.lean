-- Prove2me | Definitions.hex_ad.hex_6a.Def_LPCA_Solutions_LPCA_CategoricalCoordinateSquare_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CategoricalCoordinateSquare_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:42.100406+00:00
-- url     : https://prove2.me/theorems/ad6a384d-430f-50c2-a457-6ca93874ea68
-- title:
--   Categorical Coordinate Square — Theorem 6.2 development
-- statement:
--   Selected constructions and results for categorical coordinate square, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Compose the degree-cast, complement-removal and quotient squares
--   before instantiating their maps by actual localization comparisons.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CategoricalCoordinateSquare.lean, selected declarations in lines 13–27; source SHA-256 472f18b003e3588856fd8d842915ea56abac7e7a6f5cb62e8b4939ae955d0c45; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C]

/-- Compose the degree-cast, complement-removal and quotient squares
before instantiating their maps by actual localization comparisons. -/
theorem coordinateCompositeSquare
    {X Y A B C0 NA NB NC DA DB DC : C}
    (μ : X ⟶ Y) (ca : X ⟶ A) (cb : Y ⟶ B)
    (eAmb : B ⟶ C0) (qa : A ⟶ C0)
    (rA : A ⟶ NA) (rB : B ⟶ NB) (rBA : C0 ⟶ NC)
    (eA : NA ⟶ DA) (eB : NB ⟶ DB) (eBC : DB ⟶ DC)
    (eBA : NB ⟶ NC) (eAB : NC ⟶ DC) (q0 : NA ⟶ NC) (q1 : DA ⟶ DC)
    (hp : μ ≫ cb ≫ eAmb = ca ≫ qa)
    (hr : rB ≫ eBA = eAmb ≫ rBA) (he : eB ≫ eBC = eBA ≫ eAB)
    (hq : qa ≫ rBA = rA ≫ q0) (hc : q0 ≫ eAB = eA ≫ q1) :
    μ ≫ (cb ≫ rB ≫ eB) ≫ eBC = (ca ≫ rA ≫ eA) ≫ q1 := by
  simp only [Category.assoc]
  rw [he, reassoc_of% hr, reassoc_of% hp, reassoc_of% hq, hc]

end LPCA


