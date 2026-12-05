-- Prove2me | Definitions.hex_ec.hex_16.Def_WeilConjectures_CurveTrace_HcCurve
-- name    : WeilConjectures_CurveTrace_HcCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:53.883981+00:00
-- url     : https://prove2.me/theorems/ec165c26-a9b3-559d-837e-b2543e2594ef
-- title:
--   Finite $H^0$ on the boundary of a curve
-- statement:
--   - A group with finite kernel and image under some homomorphism is finite.
--   - For a closed immersion $i:Z\to X$ and $n$: `HZeroZEquiv`: $H^0(Z,i^{*}\mathbb Z/n)\cong H^0(Z,\mathbb Z/n)$; it is finite when $Z$ is finite over $k$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite $H^0$ on the boundary of a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

theorem finite_of_finite_ker_range {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    [Finite f.ker] [Finite f.range] : Finite G := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at h
  apply Nat.finite_of_card_ne_zero
  rw [h]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

omit [IsIntegral X] [IsClosedImmersion i] [IsFinite (i ≫ c)] [NeZero n] in

/-- `H^0` of the pullback of `ℤ/n` to `Z` identified with `H^0(Z, ℤ/n)`. -/
def HZeroZEquiv : ((smallEtalePullback i).obj (const X (zmodAb.{0} n))).H 0 ≃+
    (const Z (zmodAb.{0} n)).H 0 :=
  hIso (constIso i _) 0

omit [IsIntegral X] [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsClosedImmersion i] in
include c in

theorem finite_H_zero_Z : Finite (((smallEtalePullback i).obj (const X (zmodAb.{0} n))).H 0) :=
  have := finite_H_zero_const (i ≫ c) (zmodAb.{0} n)
  (HZeroZEquiv i n).toEquiv.finite_iff.2 this

end WeilConjectures.CurveTrace


