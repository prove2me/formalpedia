-- Prove2me | Definitions.hex_bb.hex_52.Def_WeilConjectures_CurveTrace_PerfectResolutionChartBasic
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:57.524158+00:00
-- url     : https://prove2.me/theorems/bb5250d1-a817-58e9-86c4-4beddfd1d1d2
-- title:
--   The free $\mathbb Z/n$-sheaf on an étale object
-- statement:
--   For an étale $U$ over $X$: `generator U n` $=\mathbb Z[U]/n$; `projection`: the quotient map, an epimorphism (instance); for $F$ killed by $n$, `descend`, `homEquiv`, `sectionsEquiv`: maps $\mathbb Z[U]/n\to F$ are maps from $\mathbb Z[U]$, i.e. sections $F(U)$; `canonicalSection`: the tautological section; `ofSection`: the map attached to a section.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The free $\mathbb Z/n$-sheaf on an étale object -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

variable {X : Scheme.{0}} (U : X.Etale) (n : ℕ)

/-- The free sheaf on an étale object modulo `n`. -/
def generator : SmallEtaleAbelianSheaf X :=
  cokernel (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U))

/-- The quotient map from the free sheaf. -/
def projection : freeSheaf (smallEtaleSiteTopology X) U ⟶ generator U n :=
  cokernel.π (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U))

/-- The quotient map is an epimorphism. Registered as an instance. -/
instance projection_epi : Epi (projection U n) := inferInstanceAs
  (Epi (cokernel.π (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U))))

theorem killed : n • 𝟙 (generator U n) = 0 := by
  change n • 𝟙 (cokernel (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U))) = 0
  apply (cancel_epi (cokernel.π (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U)))).1
  simpa only [ Preadditive.comp_nsmul, Category.comp_id,
    comp_zero, Preadditive.nsmul_comp, Category.id_comp] using
      (cokernel.condition (n • 𝟙 (freeSheaf (smallEtaleSiteTopology X) U)))

variable {F : SmallEtaleAbelianSheaf X} (hF : n • 𝟙 F = 0)

/-- A map from the free sheaf to an `n`-torsion sheaf, descended to the quotient. -/
def descend (f : freeSheaf (smallEtaleSiteTopology X) U ⟶ F) : generator U n ⟶ F :=
  cokernel.desc _ f (by
    calc
      _ = n • f := by simp
      _ = f ≫ (n • 𝟙 F) := by simp
      _ = 0 := by rw [hF, comp_zero])

@[simp] theorem projection_descend (f : freeSheaf (smallEtaleSiteTopology X) U ⟶ F) :
    projection U n ≫ descend U n hF f = f := cokernel.π_desc _ _ _

/-- Maps from the quotient as maps from the free sheaf. -/
def homEquiv : (generator U n ⟶ F) ≃ (freeSheaf (smallEtaleSiteTopology X) U ⟶ F) where
  toFun f := projection U n ≫ f
  invFun := descend U n hF
  left_inv f := by
    apply (cancel_epi (projection U n)).1
    simp
  right_inv f := projection_descend U n hF f

/-- Maps from the quotient as sections over `U`. -/
def sectionsEquiv : (generator U n ⟶ F) ≃ ToType (F.obj.obj (op U)) :=
  (homEquiv U n hF).trans (homFreeSheafEquiv (smallEtaleSiteTopology X) U F)

/-- The tautological section of the quotient over `U`. -/
def canonicalSection : ToType ((generator U n).obj.obj (op U)) :=
  homFreeSheafEquiv (smallEtaleSiteTopology X) U (generator U n) (projection U n)

theorem sectionsEquiv_apply (f : generator U n ⟶ F) :
    sectionsEquiv U n hF f = f.hom.app (op U) (canonicalSection U n) :=
  homFreeSheafEquiv_comp (smallEtaleSiteTopology X) (projection U n) f

/-- The map from the quotient attached to a section. -/
def ofSection (s : ToType (F.obj.obj (op U))) : generator U n ⟶ F :=
  (sectionsEquiv U n hF).symm s

@[simp] theorem ofSection_apply (s : ToType (F.obj.obj (op U))) :
    (ofSection U n hF s).hom.app (op U) (canonicalSection U n) = s := by
  rw [← sectionsEquiv_apply U n hF]
  exact (sectionsEquiv U n hF).apply_symm_apply s

include hF in

theorem hom_ext {f g : generator U n ⟶ F}
    (h : f.hom.app (op U) (canonicalSection U n) = g.hom.app (op U) (canonicalSection U n)) : f = g := by
  apply (sectionsEquiv U n hF).injective
  simpa only [sectionsEquiv_apply] using h

theorem section_killed : n • canonicalSection U n = 0 := by
  have h := congrArg (fun f : generator U n ⟶ generator U n =>
    f.hom.app (op U) (canonicalSection U n)) (killed U n)
  simpa [TorsionColim.nsmul_hom_apply, TorsionColim.zero_hom_apply] using h

end WeilConjectures.CurveTrace.ResolutionChart


