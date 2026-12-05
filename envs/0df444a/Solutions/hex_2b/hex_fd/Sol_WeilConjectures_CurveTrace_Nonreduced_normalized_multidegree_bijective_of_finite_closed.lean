-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_finite_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:24.745837+00:00
-- url     : https://prove2.me/submissions/62a75ae7-b352-4239-9eca-761188abedb9

import Mathlib
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Theorems.hex_92.hex_a9.Thm_WeilConjectures_CurveTrace_Nonreduced_cokernel_H_succ_subsingleton_of_finite_closed
import Theorems.hex_27.hex_c4.Thm_WeilConjectures_CurveTrace_Nonreduced_finite_component_restrictions_bijective_of_cokernel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalized_multidegree_bijective_of_finite_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The multidegree is bijective when the comparison is an isomorphism off a finite closed subset -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P T : Scheme.{0}}
    {j : X ⟶ P} {p : P ⟶ Spec (.of k)}
    (N : NormalizedComponents j p) [Fintype (irreducibleComponents X)]
    (i : T ⟶ reduction P) [IsClosedImmersion i] [IsFinite (i ≫ (reductionInclusion P ≫ p))]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [hmono : Mono (biproduct.lift (fun a => betaMu (N.map a) n))]
    (h : IsIso ((restr (jCompl i)).map (biproduct.lift (fun a => betaMu (N.map a) n)))) :
    Function.Bijective (AddMonoidHom.pi (fun a => componentDegree N n hn a)) := by
  have hF : ∀ a, IsFinite (N.map a) := N.finite
  let t := biproduct.lift (fun a => betaMu (N.map a) n)
  have h₁ := cokernel_H_succ_subsingleton_of_finite_closed (reductionInclusion P ≫ p) i t h 0
  have h₂ := cokernel_H_succ_subsingleton_of_finite_closed (reductionInclusion P ≫ p) i t h 1
  have hcomp := finite_component_restrictions_bijective_of_cokernel N.map
    (mu (reduction P) n) (fun a => mu (N.curve a) n)
    (fun a => betaMu (N.map a) n) h₁ h₂
  let e := Equiv.piCongrRight fun a => by
    let _ : IsIntegral (N.curve a) := N.integral a
    let _ : IsProper (N.map a ≫ reductionInclusion P ≫ p) := N.proper a
    let _ : SmoothOfRelativeDimension 1 (N.map a ≫ reductionInclusion P ≫ p) := N.smooth a
    exact (WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod
      (N.map a ≫ reductionInclusion P ≫ p) n hn).toEquiv
  exact e.bijective.comp hcomp

end WeilConjectures.CurveTrace.Nonreduced
end

end
