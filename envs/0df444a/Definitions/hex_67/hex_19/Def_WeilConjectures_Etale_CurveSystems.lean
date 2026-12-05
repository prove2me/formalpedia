-- Prove2me | Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems
-- name    : WeilConjectures_Etale_CurveSystems
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:30:57.345882+00:00
-- url     : https://prove2.me/theorems/67192296-e09e-58c2-a6ee-5dbc0c6ae383
-- title:
--   $H^0$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a free system of rank one
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $\ell$ is a prime invertible in $k$.
--   - $X$ is noetherian; `ccPoint` is the connected component of a chosen point, and $X$ has only this connected component (`ccPoint_eq`).
--   - `H0Equiv' ν`: an additive isomorphism $H^0(X_{ét},\mathbb Z/\ell^{\nu+1})\cong(\mathbb Z/\ell^{\nu+1})^1$, the value on the unique connected component; with compatibility under reduction it forms the free system `H0System` of rank $1$ in degree $0$.
--   - The function field has a place of degree $1$ (`exists_place_deg_one`).
-- source:
--   Auxiliary constructions of this formalization ($H^0$ of a constant sheaf on a connected scheme), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_ce.Def_WeilConjectures_Betti_Artin_H0Padic
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^0$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a free system of rank one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {ζ : ℕ → k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

include c in
omit [IsAlgClosed k] in
lemma isNoetherian_curve : IsNoetherian X := by
  have := isLocallyNoetherian_of_curve c
  have := compactSpace_of_isProper c
  exact ⟨⟩

include c in
lemma noetherianSpace_curve : TopologicalSpace.NoetherianSpace X := by
  have := isNoetherian_curve c
  infer_instance

/-- The connected component of a chosen point of `X`. -/
def ccPoint : _root_.ConnectedComponents X :=
  _root_.ConnectedComponents.mk (Nonempty.some inferInstance)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [IsProper c] in
include c in
lemma ccPoint_eq (y : _root_.ConnectedComponents X) : y = ccPoint := by
  have : PreconnectedSpace X := inferInstance
  exact Subsingleton.elim _ _

/-- The isomorphism between `H^0(X, ℤ/ℓ^(ν+1))` and `(ℤ/ℓ^(ν+1))^1` for a connected curve. -/
def H0Equiv' (ν : ℕ) : Hfin ℓ X ν 0 ≃+ (Fin 1 → ZMod (ℓ ^ (ν + 1))) :=
  haveI := noetherianSpace_curve c
  AddEquiv.ofBijective
    ({ toFun := fun x _ ↦ (FiniteFields.Betti.Artin.E0fin ℓ X ν x ccPoint).down
       map_zero' := by ext; rw [map_zero]; rfl
       map_add' := fun x y ↦ by ext; rw [map_add]; rfl } : Hfin ℓ X ν 0 →+ (Fin 1 → ZMod (ℓ ^ (ν + 1))))
    ⟨fun x y h ↦ (FiniteFields.Betti.Artin.E0fin ℓ X ν).injective (funext fun z ↦ by
        rw [ccPoint_eq c z]
        exact ULift.ext _ _ (congrFun h 0)),
      fun v ↦ ⟨(FiniteFields.Betti.Artin.E0fin ℓ X ν).symm fun _ ↦ ⟨v 0⟩, funext fun j ↦ by
        rw [Subsingleton.elim j 0]
        simp⟩⟩

lemma H0Equiv'_apply (ν : ℕ) (x : Hfin ℓ X ν 0) (j : Fin 1) :
    haveI := noetherianSpace_curve c
    H0Equiv' c ℓ ν x j = (FiniteFields.Betti.Artin.E0fin ℓ X ν x ccPoint).down :=
  rfl

/-- The free system of rank one formed by `H^0(X, ℤ/ℓ^(ν+1))` for all `ν`. -/
def H0System : FreeSystem ℓ X 0 1 where
  e := H0Equiv' c ℓ
  compat ν x j := by
    haveI := noetherianSpace_curve c
    rw [H0Equiv'_apply, H0Equiv'_apply, FiniteFields.Betti.Artin.E0fin_redH]
    rfl

include c in

lemma exists_place_deg_one :
    letI := ffAlg c
    ∃ P : AlgebraicCurve.Place k X.functionField, P.deg = 1 := by
  letI := ffAlg c
  haveI := WeilConjectures.isCurveOver_functionField c
  have := compactSpace_of_isProper c
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X)).exists_closed_singleton Set.univ_nonempty
  obtain ⟨v, -⟩ := AlgebraicCurve.exists_place_range_stalk_eq c x hx
  exact ⟨v, AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed v⟩

variable (hdivAll : letI := ffAlg c;
  ∀ n : ℕ, n ≠ 0 → ∀ x : AlgebraicCurve.Pic0 k X.functionField, ∃ y, n • y = x)

end WeilConjectures.Etale


