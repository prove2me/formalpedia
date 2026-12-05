-- Prove2me | Definitions.hex_20.hex_aa.Def_WeilConjectures_Etale_ModelPrecompHeavy
-- name    : WeilConjectures_Etale_ModelPrecompHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:39:58.135313+00:00
-- url     : https://prove2.me/theorems/20aa56f5-f0bf-573e-a8ec-9dc9d851ba0c
-- title:
--   The trace defect of an automorphism of affine space
-- statement:
--   For $K$ algebraically closed, $A$ finitely generated over $K$, a locally projective model $C$ of $\mathbb A^d_A\to\operatorname{Spec}A$ and an automorphism $e$ of $\mathbb A^d_A$ over $A$, `traceDefect` is the endomorphism of the levels $\Lambda_{\operatorname{Spec}A,\nu}$: the inverse top trace of the twisted model $C_e$ (`modelPrecomp C e`), the transport along $e$ (`higherShriekConstSourceIso`), and the top trace of $C$.\n\n**Formalization Note.** This bundle holds only this endomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8 and 2.8.2, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy
import Definitions.hex_7d.hex_77.Def_WeilConjectures_Etale_ModelPrecomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace defect of an automorphism of affine space -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineSpaceTop Model higherShriekConstSourceIso)
open WeilConjectures.PoincareDuality (CurveTr.Dsh)

namespace WeilConjectures.Etale

/-- The endomorphism `Tr(C_e)⁻¹ ≫ T_e ≫ Tr(C)` of the levels of `Spec A`, comparing the top traces of `C` and of the twisted model. -/
def traceDefect (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (e : Spec (.of (MvPolynomial (Fin d) A)) ≅ Spec (.of (MvPolynomial (Fin d) A)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))) :
    CurveTr.Dsh ℓ (Spec (.of A)) ⟶ CurveTr.Dsh ℓ (Spec (.of A)) :=
  (relativeAffineSpaceTop ℓ hℓ A d (modelPrecomp C e he) hC).inv ≫
    (higherShriekConstSourceIso ℓ e C.j C.p (2 * d)).hom ≫ (relativeAffineSpaceTop ℓ hℓ A d C hC).hom

end WeilConjectures.Etale


