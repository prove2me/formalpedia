-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SphSupp_PsBridge_ord_zpow__394deaf7b4f8
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:54:21.742181+00:00
-- url     : https://prove2.me/submissions/fd765efa-68de-4066-b590-2e43734bb7ce

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
noncomputable section

open GlobalTheory.SmGL
open ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

theorem solution (x : kˣ) (m : ℤ) : ord k (x ^ m) = m * ord k x := by
  have h_inv (y : kˣ) : ord k (y⁻¹) = -ord k y := by
    have h := ord_mul k y y⁻¹
    simpa [ord] using h
  have h_nat (y : kˣ) (n : ℕ) :
      ord k (y ^ n) = (n : ℤ) * ord k y := by
    induction n with
    | zero => simp [ord]
    | succ n ih =>
        rw [pow_succ, ord_mul, ih]
        push_cast
        ring
  cases m with
  | ofNat n =>
      exact h_nat x n
  | negSucc n =>
      rw [zpow_negSucc, h_inv (x ^ (n + 1)), h_nat x (n + 1)]
      push_cast
      change -(((n : ℤ) + 1) * ord k x) = (-((n : ℤ) + 1)) * ord k x
      ring

alias «GlobalTheory».«CompanionTheory».«SphSupp».«PsBridge».«ord_zpow'» := solution

#print axioms solution
