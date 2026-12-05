-- Prove2me | solution 1 for WeilConjectures.Etale.isIntegral_adjoinRootPowMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:12.26696+00:00
-- url     : https://prove2.me/submissions/5aaa3fcc-46b3-409b-92dc-eb4d2eafdfc3

import Mathlib
import Theorems.hex_af.hex_fc.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootPowMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIntegral_adjoinRootPowMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- $O_1$ is integral over $A_1$ -/
theorem _root_.solution {A : Type*} [CommRing A] (π : A) (e d : ℕ) (hd : 0 < d) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    Algebra.IsIntegral (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  have : IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) :=
    isScalarTower_adjoinRootPowMap π e d
  have hy : IsIntegral (AdjoinRoot (X ^ e - C π)) (AdjoinRoot.root (X ^ (e * d) - C π)) := by
    refine ⟨X ^ d - C (AdjoinRoot.root (X ^ e - C π)), monic_X_pow_sub_C _ hd.ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    show _ = adjoinRootPowMap π e d (AdjoinRoot.root _)
    simp [adjoinRootPowMap, AdjoinRoot.lift_root]
  have hle : Algebra.adjoin A {AdjoinRoot.root (X ^ (e * d) - C π)} ≤
      (integralClosure (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π))).restrictScalars A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hy)
  rw [AdjoinRoot.adjoinRoot_eq_top] at hle
  exact ⟨fun x => hle (Algebra.mem_top (x := x))⟩

end WeilConjectures.Etale

end
