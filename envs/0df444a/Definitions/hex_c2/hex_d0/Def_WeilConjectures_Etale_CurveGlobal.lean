-- Prove2me | Definitions.hex_c2.hex_d0.Def_WeilConjectures_Etale_CurveGlobal
-- name    : WeilConjectures_Etale_CurveGlobal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:59.515032+00:00
-- url     : https://prove2.me/theorems/c2d0f1e9-ca14-5c06-a85d-672648fa9471
-- title:
--   The identity chart of an affine open of a smooth curve and lifts of rational points
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - `idChart c hU`: the chart datum given by a nonempty affine open $U$ with the identity ring map of the Dedekind domain $\Gamma(X,U)$; `idChartMap` is its structure morphism to the final étale object.
--   - `globalUnit X f`: the global section of $j_*\mathbb G_{m,\eta}$ (with $j:\operatorname{Spec}K(X)\to X$) defined by a unit $f\in K(X)^\times$.
--   - For a $k$-point $x$ of $X$ (a section of $c$) whose image lies in $U$, `curveLiftHom` is the factorisation of $x$ through $\operatorname{Spec}\Gamma(X,U)\to X$ and `curveLiftPt` the corresponding point of the identity chart; it maps to $x$ (`map_curveLiftPt`) and its prime ideal is the prime of $\Gamma(X,U)$ corresponding to $x$ (`ptIdeal_curveLiftPt`).
-- source:
--   Auxiliary constructions of this formalization (divisor of a rational function on a smooth curve), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bf.hex_52.Def_WeilConjectures_Etale_CurveGm
import Definitions.hex_96.hex_77.Def_WeilConjectures_Etale_PlaceCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The identity chart of an affine open of a smooth curve and lifts of rational points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

/-- The chart datum given by an affine open `U` with the identity of `Γ(X, U)`. -/
def idChart {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] : ChartData X where
  U := U
  hU := hU
  ne := inferInstance
  B := Γ(X, U)
  φ := 𝟙 _
  hφ := by
    change Algebra.Etale Γ(X, U) Γ(X, U)
    infer_instance
  dom := inferInstance
  ded := isDedekindDomain_affine c hU

/-- The structure morphism of the identity chart to the final étale object. -/
def idChartMap {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    (idChart c hU).obj ⟶ termObj X :=
  MorphismProperty.Over.homMk hU.fromSpec (by
    change hU.fromSpec ≫ 𝟙 X = Spec.map (𝟙 _) ≫ hU.fromSpec
    rw [Category.comp_id, Spec.map_id, Category.id_comp]) trivial

omit [SmoothOfRelativeDimension 1 c] in
lemma isIso_termSnd : IsIso (pullback.snd (termObj X).hom (genericMap X)) := by
  change IsIso (pullback.snd (𝟙 X) (genericMap X))
  infer_instance

variable (X) in

/-- The global section of the pushforward of `𝔾_m` from the generic point defined by a unit of the function field. -/
def globalUnit (f : X.functionFieldˣ) : ToType ((Gpush X).obj.obj (op (termObj X))) :=
  Gm.mk _ (Units.map ((pullback.snd (termObj X).hom (genericMap X)).appTop.hom.comp
    (Scheme.ΓSpecIso X.functionField).inv.hom).toMonoidHom f)

set_option backward.isDefEq.respectTransparency false in
lemma baseChange_map_snd {V W : X.Etale} (h : W ⟶ V) :
    ((smallEtaleBaseChange (genericMap X)).map h).left ≫ pullback.snd V.hom (genericMap X) =
      pullback.snd W.hom (genericMap X) := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

attribute [local instance] ChartData.alg Curve.rightAlg

omit [SmoothOfRelativeDimension 1 c] in
lemma range_sub (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    Set.range (x.1 : Spec (CommRingCat.of k) ⟶ X) ⊆ Set.range hU.fromSpec := by
  rintro _ ⟨y, rfl⟩
  have h : (x.1 : Spec (CommRingCat.of k) ⟶ X) y ∈ (U : Set X) := by
    rwa [Subsingleton.elim y default]
  rw [← hU.range_fromSpec] at h
  exact h

/-- A rational point of `X` lying in the affine open `U`, factored through `Spec Γ(X, U)`. -/
def curveLiftHom (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) : Spec (CommRingCat.of k) ⟶ Spec Γ(X, U) :=
  IsOpenImmersion.lift hU.fromSpec (x.1 : Spec (CommRingCat.of k) ⟶ X) (range_sub c x hU hx)

omit [SmoothOfRelativeDimension 1 c] in
lemma curveLiftHom_fac (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    curveLiftHom c x hU hx ≫ hU.fromSpec = x.1 :=
  IsOpenImmersion.lift_fac _ _ _

/-- A rational point of `X` lying in `U`, as a point of the identity chart of `U`. -/
def curveLiftPt (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) : (etalePt (kPts c)).obj (idChart c hU).obj :=
  ⟨curveLiftHom c x hU hx, by
    have h : curveLiftHom c x hU hx ≫ (idChart c hU).obj.hom = x.1 := by
      change curveLiftHom c x hU hx ≫ (Spec.map (𝟙 _) ≫ hU.fromSpec) = x.1
      rw [Spec.map_id, Category.id_comp, curveLiftHom_fac]
    exact (congrArg (· ∈ kPts c) h).mpr x.2⟩

lemma map_curveLiftPt (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    (etalePt (kPts c)).map (idChartMap c hU) (curveLiftPt c x hU hx) = x :=
  Subtype.ext (curveLiftHom_fac c x hU hx)

lemma ptIdeal_curveLiftPt (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    (idChart c hU).ptIdeal (curveLiftPt c x hU hx).1 = (hU.primeIdealOf ⟨_, hx⟩).asIdeal := by
  have hpt : curveLiftHom c x hU hx (default : Spec (CommRingCat.of k)) = hU.primeIdealOf ⟨_, hx⟩ := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, curveLiftHom_fac]
    rfl
  rw [← hpt]
  change RingHom.ker (Spec.preimage (curveLiftHom c x hU hx)).hom = _
  conv_rhs => rw [← Spec.map_preimage (curveLiftHom c x hU hx)]
  have h0 : (default : Spec (CommRingCat.of k)).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, h0, RingHom.ker_eq_comap_bot]

variable [IsSepClosed k]

end WeilConjectures.Etale


