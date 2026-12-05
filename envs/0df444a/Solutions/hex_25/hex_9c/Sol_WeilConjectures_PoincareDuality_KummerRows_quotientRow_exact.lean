-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.KummerRows.quotientRow_exact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:34.456903+00:00
-- url     : https://prove2.me/submissions/7a17bf72-5f1c-4baa-984e-ced7beecba81

import Mathlib
import Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.KummerRows.quotientRow_exact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace WeilConjectures.PoincareDuality.KummerRows

variable {C : Type*} [Category* C] [Abelian C]

variable (S : ShortComplex C) (n : ℕ)

/-- The quotient row is short exact -/
theorem _root_.solution (hS : S.ShortExact) [Mono (scalar n S.X₃)] :
    (quotientRow S n).ShortExact := by
  letI := hS.epi_g
  haveI : Mono (quotientRow S n).f := inferInstanceAs (Mono (pullback.fst S.g (scalar n S.X₃)))
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstanceAs (Epi (divMod S n)) }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ ?_)
  intro A k hk
  have h : (k ≫ S.g) ≫ cokernel.π (scalar n S.X₃) = 0 := by
    rw [Category.assoc]
    exact hk
  have hsc : (ShortComplex.mk (scalar n S.X₃) (cokernel.π (scalar n S.X₃))
      (cokernel.condition (scalar n S.X₃))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _,
      mono_f := inferInstanceAs (Mono (scalar n S.X₃)),
      epi_g := inferInstanceAs (Epi (cokernel.π (scalar n S.X₃))) }
  let l := KernelFork.IsLimit.lift' hsc.fIsKernel _ h
  exact ⟨pullback.lift k l.val l.property.symm, pullback.lift_fst _ _ _⟩

end WeilConjectures.PoincareDuality.KummerRows
end

end
