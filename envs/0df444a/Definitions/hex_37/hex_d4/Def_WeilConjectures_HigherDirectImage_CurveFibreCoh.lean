-- Prove2me | Definitions.hex_37.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveFibreCoh
-- name    : WeilConjectures_HigherDirectImage_CurveFibreCoh
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:36.797954+00:00
-- url     : https://prove2.me/theorems/37d4e401-d9d8-546f-b075-ceb5e24664e5
-- title:
--   Constant coefficients on the closed fibre
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. For $n$ invertible on $A$, $n\neq0$ in $\bar\kappa$ and $\bar\kappa$ has a primitive $n$-th root of unity; the file introduces `barPt`, `coeff0` ($i_0^*p_O^*\mathbb Z/n$), `coeff0Iso` (with the constant sheaf on $X_0$) and `coeffBarIso` (on $\bar X_0$).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant coefficients on the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- A point of `X̄_0`. -/
abbrev barPt : Spec (.of (AlgebraicClosure (kap s))) ⟶ Spec (.of A) :=
  specBar (kap s) ≫ Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (kap s))) ≫ ShStalk.tc s

theorem natCast_ne_zero_bar (n : ℕ) (hn : IsUnit (n : A)) :
    ((n : ℕ) : AlgebraicClosure (kap s)) ≠ 0 := by
  let φ := Spec.preimage (barPt s)
  have h := hn.map φ.hom
  rw [map_natCast] at h
  exact h.ne_zero

/-- The coefficient sheaf `i_0^* p_O^* ℤ/n` on the closed fibre. -/
abbrev coeff0 (n : ℕ) : SmallEtaleAbelianSheaf (X0 D s) :=
  (smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj (const D.X (zmodAb.{0} n)))

/-- `i_0^* p_O^* ℤ/n ≅ ℤ/n` on `X_0`. -/
def coeff0Iso (n : ℕ) : coeff0 D s n ≅ const (X0 D s) (zmodAb.{0} n) :=
  (smallEtalePullback (i0 D s)).mapIso ((smallEtalePullbackConstantIso (pO D s)).app _) ≪≫
    (smallEtalePullbackConstantIso (i0 D s)).app _

section Smooth

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

/-- The pulled-back coefficients on `X̄_0` are constant `ℤ/n`. -/
def coeffBarIso (n : ℕ) :
    (smallEtalePullback (gbar D s)).obj (coeff0 D s n) ≅ const (X0bar D s) (zmodAb.{0} n) :=
  (smallEtalePullback (gbar D s)).mapIso (coeff0Iso D s n) ≪≫
    (smallEtalePullbackConstantIso (gbar D s)).app _

theorem exists_primitiveRoot_bar (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    ∃ ζ : AlgebraicClosure (kap s), IsPrimitiveRoot ζ n := by
  have : NeZero ((n : ℕ) : AlgebraicClosure (kap s)) := ⟨natCast_ne_zero_bar s n hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ n

end Smooth

end WeilConjectures.HigherDirectImage.Curve


