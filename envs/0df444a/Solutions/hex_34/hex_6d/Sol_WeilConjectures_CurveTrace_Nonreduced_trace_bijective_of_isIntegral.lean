-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.trace_bijective_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:31.337607+00:00
-- url     : https://prove2.me/submissions/142f0ca7-e3d0-43fe-9734-f0ff5b7bfee5

import Mathlib
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.trace_bijective_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace WeilConjectures.CurveTrace.Nonreduced

/-- For an integral curve the trace $H^2_c(X,\mu_n)\to\mathbb Z/n$ is bijective -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    [IsOpenImmersion j] {p : P ⟶ Spec (.of k)} {n : ℕ} [NeZero n] {hn : (n : k) ≠ 0}
    (D : Construction j p n hn) [IsIntegral X] : Function.Bijective (trace D) := by
  letI : Fintype (irreducibleComponents X) := D.componentsFinite
  have hcomp : ∀ i : irreducibleComponents X, i.val = Set.univ := fun i ↦
    (Set.subset_univ _).antisymm (i.property.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
  let i0 : irreducibleComponents X :=
    ⟨Set.univ, ⟨IrreducibleSpace.isIrreducible_univ X, fun t _ _ ↦ Set.subset_univ t⟩⟩
  have hi0 : ∀ i : irreducibleComponents X, i = i0 := fun i ↦ Subtype.ext (hcomp i)
  have hmult : ∀ i, genericMultiplicity X i = 1 := by
    intro i
    have hg : i.property.1.genericPoint = genericPoint X := by
      have h1 : IsGenericPoint i.property.1.genericPoint Set.univ :=
        (genericPoints.isGenericPoint_ofComponent i).def.trans (hcomp i)
      exact h1.eq (genericPoint_spec X)
    unfold genericMultiplicity
    rw [hg]
    have : IsSimpleModule (X.presheaf.stalk (genericPoint X)) (X.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (IsSimpleModule X.functionField X.functionField)
    rw [Module.length_eq_one]
    rfl
  have heq : ∀ a, genericMultiplicitySum X n a = a i0 := by
    intro a
    change ∑ i, (genericMultiplicity X i : ZMod n) * a i = a i0
    simp only [hmult, Nat.cast_one, one_mul]
    rw [Finset.sum_eq_single i0 (fun b _ hb ↦ absurd (hi0 b) hb) (fun h ↦ absurd (Finset.mem_univ i0) h)]
  have hS : Function.Bijective (genericMultiplicitySum X n) := by
    constructor
    · intro a b h
      rw [heq, heq] at h
      funext i
      rw [hi0 i]
      exact h
    · intro c
      exact ⟨fun _ ↦ c, by rw [heq]⟩
  unfold trace
  exact hS.comp (coordinates D).bijective

end WeilConjectures.CurveTrace.Nonreduced

end
