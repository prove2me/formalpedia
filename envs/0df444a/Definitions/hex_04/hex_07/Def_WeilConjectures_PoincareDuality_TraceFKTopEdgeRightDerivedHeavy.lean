-- Prove2me | Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:48.836052+00:00
-- url     : https://prove2.me/theorems/040796d0-73f3-578d-afdf-83f45271c8d3
-- title:
--   Amplitude of derived functors on bounded-above complexes
-- statement:
--   Here $P$ is a class of objects stable under isomorphism with $R F(X[-i])$ concentrated in degrees $\le i+d$ for $X$ in $P$. For $K\le e$ with cohomology in $P$, $RF(K)\le e+d$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeAmplitude
import Theorems.hex_67.hex_fc.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerived_isLE_of_bounded_cohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Amplitude of derived functors on bounded-above complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory


namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)

set_option backward.isDefEq.respectTransparency.types false in

theorem rightDerived_isLE_of_cohomology
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d))
    (K : DerivedCategory.Plus A) (b : ℤ) [K.IsLE b]
    (hK : ∀ i, P ((DerivedCategory.Plus.homologyFunctor A i).obj K)) :
    (F.rightDerivedFunctorPlus.obj K).IsLE (b + d) := by
  obtain ⟨a, ha⟩ := K.property
  have hge : K.IsGE a := (K.isGE_ι_obj_iff a).1 ha
  let c := min a b
  have hca : c ≤ a := min_le_left _ _
  have hcb : c ≤ b := min_le_right _ _
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  have hc : K.IsGE c := t.isGE_of_ge K c a hca
  have eq : c + ((b - c).toNat : ℤ) = b := by omega
  have hle : K.IsLE (c + ((b - c).toNat : ℤ)) := by rw [eq]; infer_instance
  have h := WeilConjectures.PoincareDuality.TraceFK.rightDerived_isLE_of_bounded_cohomology F P d hP hsingle (b - c).toNat K c hc hle
    (fun i _ _ ↦ hK i)
  rwa [eq] at h

end WeilConjectures.PoincareDuality.TraceFK


