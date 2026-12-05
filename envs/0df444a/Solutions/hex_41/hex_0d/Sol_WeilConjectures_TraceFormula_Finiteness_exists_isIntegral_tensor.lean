-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:21.771326+00:00
-- url     : https://prove2.me/submissions/d7c43a18-3dc7-49b1-8075-432215d58e04

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

section PolyBC

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C] (E : Type) [Field E] [Algebra L E]

end PolyBC

section CL

variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]

variable (g0 : B0[X])
  (hi : ∀ c : C0, ∃ n : ℕ, IsIntegral B0[X] (algebraMap B0[X] C0 g0 ^ n * c))

end CL

section GenEquiv

variable (B0 : Type)
  [CommRing B0]
  [IsDomain B0]
  (C0 : Type)
  [CommRing C0]
  [Algebra B0[X] C0]

end GenEquiv

section ChartSmooth

variable {R' K' T : Type} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
  [IsFractionRing R' K'] [CommRing T] [IsDomain T] [Algebra R'[X] T] [Algebra R' T]
  [IsScalarTower R' R'[X] T] [Algebra.Etale R'[X] T]

end ChartSmooth

section BaseInt

variable {R A C : Type} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

/-- Generic integrality is preserved by base change -/
theorem _root_.solution (g : R)
    (hi : ∀ c : C, ∃ n : ℕ, IsIntegral R (algebraMap R C g ^ n * c)) (d : A ⊗[R] C) :
    ∃ n : ℕ, IsIntegral A (algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ n * d) := by
  have hG : IsIntegral A (algebraMap A (A ⊗[R] C) (algebraMap R A g)) := isIntegral_algebraMap
  have hinr : ∀ c : C, IsIntegral R c → IsIntegral A ((1 : A) ⊗ₜ[R] c) := fun c hc ↦
    (IsIntegral.map (A := R) (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := C))
      hc).tower_top
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [mul_zero]; exact isIntegral_zero⟩
  | tmul a c =>
    obtain ⟨n, hn⟩ := hi c
    refine ⟨n, ?_⟩
    have h : algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ n * (a ⊗ₜ c) =
        algebraMap A (A ⊗[R] C) a * ((1 : A) ⊗ₜ (algebraMap R C g ^ n * c)) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_pow, mul_one, one_mul, ← map_pow, ← map_pow,
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul, one_mul]
    rw [h]
    exact IsIntegral.mul (A := A ⊗[R] C) isIntegral_algebraMap (hinr _ hn)
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have h : algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ (n + m) * (x + y) =
        algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ m *
          (algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ n * x) +
        algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ n *
          (algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ m * y) := by ring
    rw [h]
    exact IsIntegral.add (A := A ⊗[R] C) (IsIntegral.mul (A := A ⊗[R] C) (hG.pow m) hn)
      (IsIntegral.mul (A := A ⊗[R] C) (hG.pow n) hm)

end BaseInt

end WeilConjectures.TraceFormula.Finiteness
end

end
