-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineSpaceTop_zero_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:09.490328+00:00
-- url     : https://prove2.me/submissions/c5282961-7231-4771-a10b-2dd936205282

import Mathlib
import Theorems.hex_b0.hex_06.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_zero
import Theorems.hex_b7.hex_f6.Thm_WeilConjectures_Etale_relativeAffineTopPoint_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineSpaceTop_zero_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top trace of affine $0$-space with an open and closed section is inverse to the unit -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A)))))
    (hC : LocallyProjective K C.p) [IsClosedImmersion C.j]
    (h : ((relativePolynomialZeroIso A).hom ≫ C.j) ≫ C.p = 𝟙 _) (ν : ℕ) :
    (@id (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A))) ⋙ RfShriek.higher C.j C.p 0 ≅
        CurveTr.Dsh ℓ (Spec (.of A))) (relativeAffineSpaceTop ℓ hℓ A 0 C hC)).hom.app ν ≫
      (smallEtalePullbackPushforwardAdjunction (C.j ≫ C.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν) ≫
      (smallEtalePushforward (C.j ≫ C.p)).map (constIso (C.j ≫ C.p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (higherDirectImageZeroIso C.p).hom.app
        ((shriek C.j).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ≫
      (smallEtalePushforward C.p).map
        ((ShriekFin.clopenIso C.j).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ≫
      (smallEtalePushforwardComp C.j C.p).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν) := by
  rw [relativeAffineSpaceTop_zero ℓ hℓ A C hC h]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  exact relativeAffineTopPoint_unit ℓ (relativePolynomialZeroIso A) C.j C.p h ν

end WeilConjectures.Etale
end

end
