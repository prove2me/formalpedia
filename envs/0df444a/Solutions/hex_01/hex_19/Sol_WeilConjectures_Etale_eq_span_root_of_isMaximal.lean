-- Prove2me | solution 1 for WeilConjectures.Etale.eq_span_root_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:00.263443+00:00
-- url     : https://prove2.me/submissions/07d930a1-5415-408a-9fdc-8602bc4b1763

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_span_root_of_isMaximal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)

omit [IsDomain A] [IsDiscreteValuationRing A] in
private lemma root_pow_eq' (n : ℕ) (c : A) :
    AdjoinRoot.root (X ^ n - C c) ^ n = AdjoinRoot.of _ c := by
  have := AdjoinRoot.eval₂_root (X ^ n - C c)
  simpa [sub_eq_zero] using this

include hπ he in

/-- The maximal ideal of $A[x]/(x^e-\pi)$ is $(x)$ -/
theorem _root_.solution (M : Ideal (AdjoinRoot (X ^ e - C π))) [M.IsMaximal] :
    M = Ideal.span {AdjoinRoot.root (X ^ e - C π)} := by
  have hmono : (X ^ e - C π : A[X]).Monic := monic_X_pow_sub_C π he.ne'
  have : Module.Finite A (AdjoinRoot (X ^ e - C π)) := hmono.finite_adjoinRoot
  have hMA : M.under A = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A M)
  have hmax : maximalIdeal A = Ideal.span {π} := hπ.maximalIdeal_eq
  have hπM : AdjoinRoot.of _ π ∈ M := by
    have : π ∈ M.under A := by rw [hMA, hmax]; exact Ideal.mem_span_singleton_self π
    simpa [AdjoinRoot.algebraMap_eq] using this
  have hrM : AdjoinRoot.root (X ^ e - C π) ∈ M := by
    rw [← root_pow_eq'] at hπM
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance e hπM
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem M).2 hrM)
  intro y hy
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have hdec : AdjoinRoot.mk (X ^ e - C π) p =
      AdjoinRoot.of _ (p.coeff 0) + AdjoinRoot.root _ * AdjoinRoot.mk _ p.divX := by
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_comm]
  have h0 : AdjoinRoot.of (X ^ e - C π) (p.coeff 0) ∈ M := by
    have := M.sub_mem hy (M.mul_mem_right (AdjoinRoot.mk _ p.divX) hrM)
    rwa [hdec, add_sub_cancel_right] at this
  have h0' : p.coeff 0 ∈ Ideal.span {π} := by
    rw [← hmax, ← hMA]; simpa [AdjoinRoot.algebraMap_eq] using h0
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h0'
  rw [hdec, hc, map_mul, ← root_pow_eq']
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  refine Ideal.mul_mem_right _ _ ?_
  exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) e he

end WeilConjectures.Etale

end
