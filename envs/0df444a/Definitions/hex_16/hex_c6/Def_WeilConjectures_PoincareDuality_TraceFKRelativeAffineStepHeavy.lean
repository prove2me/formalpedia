-- Prove2me | Definitions.hex_16.hex_c6.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStepHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeAffineStepHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T23:54:19.867736+00:00
-- url     : https://prove2.me/theorems/16c6ed1d-ee84-5e3a-b624-593e44b12c48
-- title:
--   Relative affine space by induction
-- statement:
--   `relativeAffineTopStep`: the top level system of $\mathbb A^{d+1}_A$ from those of $\mathbb A^d_A$ and the affine line.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative affine space by induction -/

open private WeilConjectures.PoincareDuality.TraceFK.relativeAffine_fibreDimension_le from Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.PoincareDuality.TraceFK
open private relativeAffine_fibreDimension_le from Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep

/-- The top level system of `𝔸^{d+1}_A` from `𝔸^d_A` and the affine line. -/
def relativeAffineTopStep (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P Q : Scheme.{0}}
    (j : Spec (.of (Polynomial B)) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of A)) [IsProper p]
    (k : Spec (.of B) ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ Spec (.of A)) [IsProper q]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q)
    (h : j ≫ p = ((P1.ιU B ≫ P1.π B) ≫ k) ≫ q)
    (d : ℕ) [SmoothOfRelativeDimension d (k ≫ q)] :
    CurveTr.Dsh ℓ (Spec (.of (Polynomial B))) ⋙ RfShriek.higher j p (2 * (d + 1)) ≅
      CurveTr.Dsh ℓ (Spec (.of B)) ⋙ RfShriek.higher k q (2 * d) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let w := Spec.map (CommRingCat.ofHom (algebraMap K A))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hr : LocallyProjective K (P1.π B) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      TraceFormula.Glue.locallyProjective_P1_π_comp K B (Iso.refl (Spec (.of B)))
  letI : SmoothOfRelativeDimension 1 (P1.ιU B ≫ P1.π B) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU B ≫ P1.π B))
  have hY : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast w ℓ hℓ
  let E := lerayNativeLevelsNatIso w j p k q (P1.ιU B) (P1.π B)
    hp hq hr h d 1 ℓ (relativeAffine_fibreDimension_le (k ≫ q) d)
      (relativeAffine_fibreDimension_le (P1.ιU B ≫ P1.π B) 1) hY hS
  exact E ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (affineLineTop ℓ hℓ B) (RfShriek.higher k q (2 * d))

end WeilConjectures.PoincareDuality.TraceFK


