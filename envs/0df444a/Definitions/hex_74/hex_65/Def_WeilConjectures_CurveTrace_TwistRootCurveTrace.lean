-- Prove2me | Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
-- name    : WeilConjectures_CurveTrace_TwistRootCurveTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:58:06.487448+00:00
-- url     : https://prove2.me/theorems/7465eb80-1fb2-57b1-86fd-7117f49003bc
-- title:
--   Roots of Frobenius on a curve over $\bar k$
-- statement:
--   For $k$ finite with $p^e$ elements: `rootBaseAut r`: the $r$-th power of the inverse Frobenius $x\mapsto x^{1/p^{e}}$ on $\operatorname{Spec}\bar k$. For a smooth proper integral curve $d:C\to\operatorname{Spec}\bar k$ and an automorphism $b$ over it: `rootCurveLinRing`, `rootCurveLin`: $p^{er}$-Frobenius composed with $b$ on the function field, a $\bar k$-linear endomorphism; `rootPicT`: the induced endomorphism of $\mathrm{Pic}^0$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 3.4 (tag 03SQ): the geometric Frobenius $\pi_X$ and its base change to $X_{\bar k}$, p. 3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_ef.hex_3e.Def_WeilConjectures_CurveTrace_DerivedStrictSquare
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_a1.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
import Definitions.hex_5a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_eb.hex_c2.Def_WeilConjectures_CurveTrace_TwistCurvePointPermutation
import Definitions.hex_9f.hex_82.Def_WeilConjectures_Etale_GeomFrobH1
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Roots of Frobenius on a curve over $\bar k$ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

/-- A power of the inverse Frobenius on the spectrum of the algebraic closure. -/
abbrev rootBaseAut (r : ℕ) : Aut (Spec (.of (AlgebraicClosure k))) :=
  let a : Aut (Spec (.of (AlgebraicClosure k))) := descendedPointFieldIso (k := k) p e
  a ^ r

variable
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  (r : ℕ) (hr : 0 < r) (b : Aut C)
  (hb : b.hom ≫ d = d ≫ (rootBaseAut (k := k) p e r).hom)

theorem rootBaseAut_hom (r : ℕ) : (rootBaseAut (k := k) p e r).hom = Spec.map (CommRingCat.ofHom
    ((iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r)).symm.toRingHom)) := by
  induction r with
  | zero =>
    have h : (iterateFrobeniusEquiv (AlgebraicClosure k) p (e * 0)).symm.toRingHom =
        RingHom.id _ := by
      ext x
      simp
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  | succ r ih =>
    rw [rootBaseAut, pow_succ', Aut.Aut_mul_def, Iso.trans_hom]
    change (rootBaseAut (k := k) p e r).hom ≫ (descendedPointFieldIso (k := k) p e).hom = _
    rw [ih, descendedPointFieldIso_hom, ← Spec.map_comp]
    congr 1
    ext x
    change _ = (iterateFrobeniusEquiv (AlgebraicClosure k) p (e * (r + 1))).symm x
    rw [mul_add, mul_one, iterateFrobeniusEquiv_symm_add_apply]
    rfl

include hb in

theorem rootCurve_base :
    b.hom ≫ d = d ≫ Spec.map (CommRingCat.ofHom
      ((iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r)).symm.toRingHom)) := by
  rw [hb, rootBaseAut_hom]

variable [CharP C.functionField p]

/-- Frobenius composed with a semilinear automorphism on the function field. -/
def rootCurveLinRing : C.functionField →+* C.functionField :=
  (iterateFrobenius C.functionField p (e * r)).comp (psiFF b.hom).toRingHom

include hb in
theorem rootCurve_lin_commutes (a : AlgebraicClosure k) :
    letI := ffAlg d
    rootCurveLinRing p e r b (algebraMap (AlgebraicClosure k) C.functionField a) =
      algebraMap (AlgebraicClosure k) C.functionField a := by
  change iterateFrobenius C.functionField p (e * r)
      (psiFF b.hom (AlgebraicCurve.baseToFunctionField d a)) = AlgebraicCurve.baseToFunctionField d a
  rw [psiFF_base b.hom d d _ (rootCurve_base p e d r b hb), iterateFrobenius_def, ← map_pow]
  congr 1
  exact (iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r)).apply_symm_apply a

/-- That composite as a linear endomorphism over the algebraic closure. -/
def rootCurveLin :
    letI := ffAlg d
    C.functionField →ₐ[AlgebraicClosure k] C.functionField :=
  letI := ffAlg d
  { rootCurveLinRing p e r b with commutes' := rootCurve_lin_commutes p e d r b hb }

include hb in

theorem rootCurve_psi_base (a : AlgebraicClosure k) :
    letI := ffAlg d
    psiFF b.hom (algebraMap (AlgebraicClosure k) C.functionField a) =
      algebraMap (AlgebraicClosure k) C.functionField
        ((iterateFrobeniusEquiv (AlgebraicClosure k) p (e * r)).symm a) :=
  psiFF_base b.hom d d _ (rootCurve_base p e d r b hb) a

/-- The induced endomorphism of the degree-zero Picard group. -/
def rootPicT :
    letI := ffAlg d
    Pic0 (AlgebraicClosure k) C.functionField →+ Pic0 (AlgebraicClosure k) C.functionField :=
  letI := ffAlg d
  haveI := WeilConjectures.isCurveOver_functionField d
  Curve.pic0Map (Curve.picTransport _ _ (Curve.hψ_symm _ _ (rootCurve_psi_base p e d r b hb)))
    (Curve.picDeg_picTransport _ _ _)

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

section Assembly

variable {F₀ : Type} [Field F₀] [Algebra k F₀] [IsCurveOver k F₀]
  (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
  (o : ℕ) (ho : 0 < o) (θ : F₀ ≃ₐ[k] F₀) (hθo : θ ^ o = 1)

end Assembly

end WeilConjectures.CurveTrace.Twist


