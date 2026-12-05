-- Prove2me | Definitions.hex_f2.hex_f0.Def_WeilConjectures_HigherDirectImage_CurveGenus
-- name    : WeilConjectures_HigherDirectImage_CurveGenus
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:07:09.696359+00:00
-- url     : https://prove2.me/theorems/f2f085d1-0774-5dbb-9296-23855eec8a6d
-- title:
--   Genus of the geometric fibres
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An elementary fibration over $A$ (Lean `ElemFibData A`) is a scheme $X$ with $f:X\to\operatorname{Spec}A$ and a finite morphism $\pi:X\to\mathbb P^1_A$ with $f=p\circ\pi$; $X_O=X\times_AO^{sh}$, with $p_O:X_O\to X$ and $\pi_O:X_O\to\mathbb P^1_{O^{sh}}$, and $X_0=X_O\times_{\mathbb P^1_{O^{sh}}}\mathbb P^1_\kappa$, with $i_0:X_0\to X_O$. Assume moreover $f$ smooth of relative dimension $1$ and geometrically integral. Then $X_{0}$ is a curve over the separably closed field $\kappa$; $\bar X_0=X_0\times_\kappa\bar\kappa$ with $\bar g:\bar X_0\to X_0$. For a specialization $\alpha:\bar t\to\bar s$, $g_T:\bar X_{0,\bar t}\to X_{O,\bar s}$ is the composite $\bar X_{0,\bar t}\to X_{0,\bar t}\to X_{O,\bar t}\to X_{O,\bar s}$. The file introduces `ffAlgEquivOfIso` (an isomorphism of curves over $k$ induces a $k$-isomorphism of function fields, preserving the genus), `GenusOfFibres c g` (every geometric fibre of $c$ modelled by a curve satisfies Riemann–Roch with genus $g$), the cover `p1Cover` of $\mathbb P^1_B$ by its two standard charts, `coverPreimage`, `xoCover`, and instances on $f_O$ and $\bar c$.
--
--   **Formalization Note.** This file uses the separately published statements `AlgebraicCurve.CurveModel.eq_genusFF_of_forall_ell_sub_ell_eq`, `AlgebraicCurve.genusFF_eq_of_algEquiv` and `AlgebraicGeometry.SmoothProperCurve.exists_curveModel_riemannRoch_of_isAlgClosed` (imported as statements).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_e4.hex_3e.Def_WeilConjectures_HigherDirectImage_CurveSpSquare
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Genus of the geometric fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Transport

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] {k : Type} [Field k] [IsAlgClosed k]
  (c : Y ⟶ Spec (.of k)) (c' : Y' ⟶ Spec (.of k)) (θ : Y' ⟶ Y) [IsIso θ]

/-- The `k`-isomorphism of function fields induced by an isomorphism of curves. -/
def ffAlgEquivOfIso (hθ : θ ≫ c = c') :
    letI := ffAlg c; letI := ffAlg c'
    Y.functionField ≃ₐ[k] Y'.functionField :=
  letI := ffAlg c; letI := ffAlg c'
  AlgEquiv.ofRingEquiv (f := psiFF θ) fun a ↦
    psiFF_base θ c c' (RingEquiv.refl k) (by
      rw [hθ]
      change c' = c' ≫ Spec.map (CommRingCat.ofHom (RingHom.id k))
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) a

omit [IsAlgClosed k] in

theorem curveGenus_eq_of_iso [SmoothOfRelativeDimension 1 c] [IsProper c]
    [SmoothOfRelativeDimension 1 c'] [IsProper c'] (hθ : θ ≫ c = c') :
    curveGenus c = curveGenus c' :=
  letI := ffAlg c; letI := ffAlg c'
  genusFF_eq_of_algEquiv (ffAlgEquivOfIso c c' θ hθ)

end Transport

section Fibre

variable {R : Type} [CommRing R] {C : Scheme.{0}} (c : C ⟶ Spec (.of R)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- Every geometric fibre has genus `g`. -/
def GenusOfFibres (g : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (L : Type) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
    (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
    (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g

theorem curveGenus_eq_of_isPullback {g : ℕ} (hg : GenusOfFibres c g)
    {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}} [IsIntegral Y] {gY : Y ⟶ C}
    {cY : Y ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 cY] [IsProper cY]
    {p : Spec (.of k) ⟶ Spec (.of R)} (h : IsPullback gY cY c p) :
    curveGenus cY = g := by
  obtain ⟨L, _, _, M, e, he, Kc, g', hRR⟩ :=
    SmoothProperCurve.exists_curveModel_riemannRoch_of_isAlgClosed R c k p
  have h1 : g' = g := hg k p L M e he Kc g' hRR
  have h2 : g' = genusFF k L := M.eq_genusFF_of_forall_ell_sub_ell_eq hRR
  let := M.functionFieldAlgebra
  have h3 : genusFF k L = genusFF k M.C.functionField := genusFF_eq_of_algEquiv M.ffAlgEquiv
  have h4 : curveGenus cY = curveGenus M.toBase :=
    curveGenus_eq_of_iso cY M.toBase (e.hom ≫ h.isoPullback.inv)
      (by rw [Category.assoc, h.isoPullback_inv_snd, he])
  rw [h4, ← h1, h2, h3]

end Fibre

/-- The two standard affine charts of `ℙ¹_B`. -/
def p1Cover (B : Type) [CommRing B] : (P1 B).TwoAffineOpenCover where
  U0 := (P1.ιU B).opensRange
  U1 := (P1.ιV B).opensRange
  isAffineOpen_U0 := isAffineOpen_opensRange _
  isAffineOpen_U1 := isAffineOpen_opensRange _
  sup_eq_top := P1.opensRange_sup B
  isAffineOpen_inf := by
    have : IsAffine (pullback (P1.ιU B) (P1.ιV B)) := .of_isIso (P1.interIso B).hom
    have : IsAffineOpen (pullback.fst (P1.ιU B) (P1.ιV B) ≫ P1.ιU B).opensRange :=
      isAffineOpen_opensRange _
    convert this using 1
    exact (TopologicalSpace.Opens.ext
      (IsOpenImmersion.range_pullback_to_base_of_left (P1.ιU B) (P1.ιV B))).symm

/-- The preimage of a two-chart affine cover under an affine morphism. -/
def coverPreimage {X Y : Scheme.{0}} (f : X ⟶ Y) [IsAffineHom f] (𝒱 : Y.TwoAffineOpenCover) :
    X.TwoAffineOpenCover where
  U0 := f ⁻¹ᵁ 𝒱.U0
  U1 := f ⁻¹ᵁ 𝒱.U1
  isAffineOpen_U0 := 𝒱.isAffineOpen_U0.preimage f
  isAffineOpen_U1 := 𝒱.isAffineOpen_U1.preimage f
  sup_eq_top := by rw [← Scheme.Hom.preimage_sup, 𝒱.sup_eq_top]; rfl
  isAffineOpen_inf := by rw [← Scheme.Hom.preimage_inf]; exact 𝒱.isAffineOpen_inf.preimage f

variable {A : Type} [CommRing A] (D : ElemFibData A)

/-- `π_O` is finite. Registered as an instance. -/
instance isFinite_πO {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsFinite (πO D s) :=
  MorphismProperty.pullback_snd _ _ inferInstance

/-- The two-chart affine cover of `X_O`. -/
def xoCover {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    (XO D s).TwoAffineOpenCover :=
  coverPreimage (πO D s) (p1Cover (OSh s))

section Genus

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- `f_O` is proper. Registered as an instance. -/
instance isProper_fO : IsProper (fO D s) :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_XO D s) inferInstance

/-- `f_O` is smooth of relative dimension 1. Registered as an instance. -/
instance smooth_fO : SmoothOfRelativeDimension 1 (fO D s) :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) (isPullback_XO D s)
    inferInstance

/-- `f_O` is geometrically integral. Registered as an instance. -/
instance geometricallyIntegral_fO : GeometricallyIntegral (fO D s) :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (isPullback_XO D s)
    inferInstance

/-- `X̄_0 → Spec κ̄` is proper. Registered as an instance. -/
instance isProper_cbar : IsProper (cbar D s) :=
  MorphismProperty.pullback_snd _ _ inferInstance

end Genus

end WeilConjectures.HigherDirectImage.Curve


