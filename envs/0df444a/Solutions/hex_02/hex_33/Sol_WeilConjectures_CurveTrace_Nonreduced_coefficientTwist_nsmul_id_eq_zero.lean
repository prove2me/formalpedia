-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.coefficientTwist_nsmul_id_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:29:52.654968+00:00
-- url     : https://prove2.me/submissions/778d73f2-3669-4c62-85c2-6fb3b0c269d3

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.coefficientTwist_nsmul_id_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The twisted coefficient sheaf $F\otimes\mu_n$ is killed by $n$ -/
theorem _root_.solution
    (X : Scheme.{0}) (n : ℕ) (F : Type 1) [AddCommGroup F] :
    n • 𝟙 (coefficientTwist X n F) = 0 := by
  let P := coefficientPresheaf X n F
  have hMu : n • 𝟙 (mu X n) = 0 := LambdaInj.nsmul_id_tors (Gm X) n
  have hSec (V : X.Etaleᵒᵖ) (x : ToType ((mu X n).obj.obj V)) : n • x = 0 := by
    have h := TorsionColim.nsmul_hom_apply (𝟙 (mu X n)) n V x
    rw [hMu, TorsionColim.zero_hom_apply] at h
    exact h.symm
  have hz (V : X.Etaleᵒᵖ) (z : F ⊗[ℤ] ToType ((mu X n).obj.obj V)) : n • z = 0 := by
    refine TensorProduct.induction_on z (nsmul_zero _) (fun a b => ?_) (fun x y hx hy => ?_)
    · calc
        n • (a ⊗ₜ[ℤ] b) = (n : ℤ) • (a ⊗ₜ[ℤ] b) := (Nat.cast_smul_eq_nsmul ℤ _ _).symm
        _ = a ⊗ₜ[ℤ] ((n : ℤ) • b) := (TensorProduct.tmul_smul _ _ _).symm
        _ = 0 := by rw [Nat.cast_smul_eq_nsmul, hSec, TensorProduct.tmul_zero]
    · rw [nsmul_add, hx, hy, add_zero]
  have hP : n • 𝟙 P = 0 := by
    ext V z
    exact hz V z
  exact TorsionKilling.nsmul_id_map (presheafToSheaf (smallEtaleSiteTopology X) Ab.{1}) hP

end WeilConjectures.CurveTrace.Nonreduced
end

end
