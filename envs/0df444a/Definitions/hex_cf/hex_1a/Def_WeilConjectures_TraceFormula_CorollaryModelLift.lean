-- Prove2me | Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
-- name    : WeilConjectures_TraceFormula_CorollaryModelLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:16.438962+00:00
-- url     : https://prove2.me/theorems/cf1a8518-7f17-5cfd-ac18-e4dabc1b415c
-- title:
--   Lifting maps from bounded complexes of projective modules along quasi-isomorphisms: the induction data
-- statement:
--   Complexes are those of `ModuleComplexes`. Let $u:D\to L$ be a chain map and quasi-isomorphism, and $P$ a complex of projective modules vanishing above degree $N$.
--   - `LiftInv u w j w' s`: the inductive invariant of the construction, from degree $j$ upwards, of a lift $w'$ of a chain map $w:P\to L$ along $u$ up to a homotopy $s$; `UniqInv`: the corresponding invariant for uniqueness up to homotopy.
--   - The induction starts above $N$ (both invariants hold trivially there, $P$ being zero), and the step in degree $0$ is the lifting property of a projective module against $u$ (`lift_step_zero`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting maps from bounded complexes of projective modules along quasi-isomorphisms: the induction data -/

noncomputable section

namespace WeilConjectures.TraceFormula.Model

namespace Cx

universe u v v' v''

variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}

lemma lift_step_zero (hu : IsChain D L u) (hq : IsQIso D L u) {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Projective R M] (G₁ : M →ₗ[R] D.X 1) (G₂ : M →ₗ[R] L.X 0)
    (hG₁ : ∀ y, D.d 1 (G₁ y) = 0) (hG₂ : ∀ y, u 1 (G₁ y) = L.d 0 (G₂ y)) :
    ∃ h : M →ₗ[R] D.X 0, ∀ y, D.d 0 (h y) = G₁ y ∧ u 0 (h y) = G₂ y := by
  let π : D.X 0 →ₗ[R] D.X 1 × L.X 0 := (D.d 0).prod (u 0)
  have hmem : ∀ y, (G₁.prod G₂) y ∈ LinearMap.range π := fun y ↦ by
    obtain ⟨a', h1, h2⟩ := hq.acyc_zero hu (G₁ y) (G₂ y) (hG₁ y) (hG₂ y)
    exact ⟨a', Prod.ext h1 h2⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π.rangeRestrict
    ((G₁.prod G₂).codRestrict _ hmem) (LinearMap.surjective_rangeRestrict π)
  refine ⟨h, fun y ↦ ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hh y)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

omit [∀ i, Module.Projective R (P.X i)] in
lemma eq_zero_of_bound (hP : ∀ i, N < i → Subsingleton (P.X i)) {i : ℕ} (hi : N < i)
    (x : P.X i) : x = 0 :=
  haveI := hP i hi
  Subsingleton.elim x 0

/-- Inductive invariant for lifting `w : P → L` along `u` up to homotopy, from degree `j` upwards. -/
def LiftInv (u : ∀ i, D.X i →ₗ[R] L.X i) (w : ∀ i, P.X i →ₗ[R] L.X i) (j : ℕ)
    (w' : ∀ i, P.X i →ₗ[R] D.X i) (s : ∀ i, P.X (i + 1) →ₗ[R] L.X i) : Prop :=
  (∀ i, j ≤ i → ∀ x, D.d i (w' i x) = w' (i + 1) (P.d i x)) ∧
  (∀ i, j ≤ i + 1 → ∀ x : P.X (i + 1),
    w (i + 1) x = u (i + 1) (w' (i + 1) x) + L.d i (s i x) + s (i + 1) (P.d (i + 1) x)) ∧
  (j = 0 → ∀ x : P.X 0, w 0 x = u 0 (w' 0 x) + s 0 (P.d 0 x))

omit [∀ i, Module.Projective R (P.X i)] in
lemma liftInv_top (hP : ∀ i, N < i → Subsingleton (P.X i)) (w : ∀ i, P.X i →ₗ[R] L.X i) :
    LiftInv u w (N + 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun i hi x ↦ ?_, fun i hi x ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero N)⟩
  · rw [eq_zero_of_bound hP (by omega) x]; simp
  · rw [eq_zero_of_bound hP (by omega) x]; simp

/-- Inductive invariant for the uniqueness up to homotopy of such lifts. -/
def UniqInv (u : ∀ i, D.X i →ₗ[R] L.X i) (c : ∀ i, P.X i →ₗ[R] D.X i)
    (t : ∀ i, P.X (i + 1) →ₗ[R] L.X i) (j : ℕ) (s : ∀ i, P.X (i + 1) →ₗ[R] D.X i)
    (r : ∀ i, P.X (i + 2) →ₗ[R] L.X i) : Prop :=
  (∀ i, j ≤ i → ∀ y : P.X (i + 1), c (i + 1) y = D.d i (s i y) + s (i + 1) (P.d (i + 1) y)) ∧
  (∀ i, j ≤ i + 1 → ∀ y : P.X (i + 2),
    t (i + 1) y = u (i + 1) (s (i + 1) y) + L.d i (r i y) - r (i + 1) (P.d (i + 2) y)) ∧
  (j = 0 → ∀ y : P.X 1, t 0 y = u 0 (s 0 y) - r 0 (P.d 1 y))

omit [∀ i, Module.Projective R (P.X i)] in
lemma uniqInv_top (hP : ∀ i, N < i → Subsingleton (P.X i)) (c : ∀ i, P.X i →ₗ[R] D.X i)
    (t : ∀ i, P.X (i + 1) →ₗ[R] L.X i) : UniqInv u c t (N + 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun i hi y ↦ ?_, fun i hi y ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero N)⟩
  · rw [eq_zero_of_bound hP (by omega) y]; simp
  · rw [eq_zero_of_bound hP (by omega) y]; simp

end Cx

end WeilConjectures.TraceFormula.Model


