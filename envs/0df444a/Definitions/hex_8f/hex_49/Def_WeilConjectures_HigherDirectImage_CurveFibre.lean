-- Prove2me | Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre
-- name    : WeilConjectures_HigherDirectImage_CurveFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:54:11.354186+00:00
-- url     : https://prove2.me/theorems/8f499086-b403-506b-9a9b-142677849719
-- title:
--   The closed fibre and its algebraic closure
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file introduces `kap` ($\kappa$, a separably closed field), `c0`: $X_0\to\operatorname{Spec}\kappa$ (a base change of $f$: proper, smooth of relative dimension $1$, geometrically integral), `X0bar`, `gbar`, `cbar` (with $\bar X_0$ integral).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_ba.Def_WeilConjectures_HigherDirectImage_CurveLcc
import Definitions.hex_84.hex_b7.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed fibre and its algebraic closure -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Res

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The residue field `κ` of `O^sh`. -/
abbrev kap : Type := OSh s ⧸ mSh s

/-- `κ` is a field. Registered as an instance. -/
instance instFieldKap : Field (kap s) := inferInstanceAs (Field (IsLocalRing.ResidueField (OSh s)))

/-- `κ` is separably closed. Registered as an instance. -/
instance instIsSepClosedKap : IsSepClosed (kap s) :=
  inferInstanceAs (IsSepClosed (IsLocalRing.ResidueField (OSh s)))

/-- The structure morphism `X_0 → Spec κ`. -/
abbrev c0 : X0 D s ⟶ Spec (.of (kap s)) := π0 D s ≫ P1.π (kap s)

theorem isPullback_c0 :
    IsPullback (i0 D s ≫ pO D s) (c0 D s) D.f
      (Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (kap s))) ≫ ShStalk.tc s) :=
  (isPullback_X0 D s).paste_horiz (isPullback_XO D s)

/-- The structure morphism is proper. Registered as an instance. -/
instance isProper_f : IsProper D.f := by
  rw [← D.fac]
  infer_instance

section Smooth

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

/-- `X_0 → Spec κ` is proper. Registered as an instance. -/
instance isProper_c0 : IsProper (c0 D s) :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_c0 D s) inferInstance

/-- `X_0 → Spec κ` is smooth of relative dimension 1. Registered as an instance. -/
instance smooth_c0 : SmoothOfRelativeDimension 1 (c0 D s) :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) (isPullback_c0 D s)
    inferInstance

/-- `X̄_0 → Spec κ̄` is smooth of relative dimension 1. Registered as an instance. -/
instance smooth_cbar : SmoothOfRelativeDimension 1 (pullback.snd (c0 D s) (specBar (kap s))) :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  MorphismProperty.pullback_snd _ _ inferInstance

/-- `X_0 → Spec κ` is geometrically integral. Registered as an instance. -/
instance geometricallyIntegral_c0 : GeometricallyIntegral (c0 D s) :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (isPullback_c0 D s) inferInstance

/-- The base change `X_0 ×_κ κ̄`. -/
abbrev X0bar : Scheme.{0} := pullback (c0 D s) (specBar (kap s))

/-- The projection `X̄_0 → X_0`. -/
abbrev gbar : X0bar D s ⟶ X0 D s := pullback.fst (c0 D s) (specBar (kap s))

/-- The structure morphism `X̄_0 → Spec κ̄`. -/
abbrev cbar : X0bar D s ⟶ Spec (.of (AlgebraicClosure (kap s))) :=
  pullback.snd (c0 D s) (specBar (kap s))

/-- `X̄_0` is integral. Registered as an instance. -/
instance isIntegral_X0bar : IsIntegral (X0bar D s) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (cbar D s)

end Smooth

end WeilConjectures.HigherDirectImage.Curve


