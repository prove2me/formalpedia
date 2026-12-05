-- Prove2me | solution 1 for WeilConjectures.Etale.linearSubstIso_perm_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:12.900161+00:00
-- url     : https://prove2.me/submissions/4d71b3b9-eb79-46f9-9bf4-20daa7d5b6e0

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.linearSubstIso_perm_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- The linear substitution given by a permutation matrix is the renaming of variables -/
theorem _root_.solution {K : Type} [Field K] (A : Type) [CommRing A] [Algebra K A] (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    (linearSubstIso A d (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin d) (R := K)).toHomUnits σ⁻¹))).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) σ).toRingHom) := by
  have hM : ((Matrix.GeneralLinearGroup.map (algebraMap K A)
      ((Matrix.permMatrixHom (n := Fin d) (R := K)).toHomUnits σ⁻¹) : Matrix.GeneralLinearGroup (Fin d) A) :
        Matrix (Fin d) (Fin d) A) = σ.permMatrix A := by
    have hinv : (Equiv.Perm.permMatrix K σ⁻¹)⁻¹ = σ.permMatrix K :=
      Matrix.inv_eq_left_inv (by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])
    ext i j
    simp [Matrix.GeneralLinearGroup.map, hinv, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, apply_ite]
    split_ifs with h <;> simp_all
  change Spec.map _ = _
  congr 2
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [linearSubst]
  change (linearSubst A d _) (MvPolynomial.X i) = MvPolynomial.rename σ (MvPolynomial.X i)
  rw [hM]
  simp [linearSubst, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, apply_ite]

end WeilConjectures.Etale
end

end
