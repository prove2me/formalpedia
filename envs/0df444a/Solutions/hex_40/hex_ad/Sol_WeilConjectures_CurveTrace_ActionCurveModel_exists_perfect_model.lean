-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ActionCurveModel.exists_perfect_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:37:36.434344+00:00
-- url     : https://prove2.me/submissions/3615ab65-2140-4c6f-81cd-3af72c8f2bdf

import Mathlib
import Definitions.hex_1d.hex_ca.Def_WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy1
import Definitions.hex_f6.hex_15.Def_WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy2
import Theorems.hex_9f.hex_6a.Thm_WeilConjectures_CurveTrace_exists_perfect_model_of_last_cycles

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ActionCurveModel.exists_perfect_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.CurveTrace.ActionCurveModel.finite_algebra

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.ActionCurveModel

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Group G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) [NeZero n] (hA : n • 𝟙 A.V = 0)
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hc : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)

include c hi hc hn in
/-- The cohomology of a curve with group action is a perfect complex over $\mathbb Z/n[G]$ -/
theorem _root_.solution :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (f : P ⟶ complex A n hA), QuasiIso f ∧ (∀ i, Finite (P.X i)) ∧
        (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
          (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by
  let K := complex A n hA
  let : K.IsStrictlyGE 0 := by unfold K complex Godement.Normalized.groupComplex; infer_instance
  let : K.IsLE 2 := by
    rw [CochainComplex.isLE_iff]
    intro i hi'
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    have := zero_cohomology c A n hA hi hc hn q (by omega)
    exact (K.exactAt_iff_isZero_homology (q : ℤ)).2 (ModuleCat.isZero_iff_subsingleton.2 this)
  exact exists_perfect_model_of_last_cycles n G K
    (fun i => Godement.Normalized.group_injective X A.V n hA A.ρ i hi)
    (last_cycles c A n hA hi hc hn) (finite_cohomology c A n hA hi hc hn)

end WeilConjectures.CurveTrace.ActionCurveModel
end

end
