-- Prove2me | solution 1 for PvsNP.binary_matrix_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:07:49.38121+00:00
-- url     : https://prove2.me/submissions/1d10f922-1904-4903-a79a-9c2d672f85c3

import Mathlib

set_option autoImplicit false

namespace PvsNP.ModularMarkerGuard

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A suffix either takes the zero transition or the one transition. -/
theorem binary_reachable_span (layers : List (Bool → V →ₗ[K] V)) (start : V) :
    Submodule.span K
      (layers.foldr
        (fun layer states => layer false '' states ∪ layer true '' states)
        ({start} : Set V)) =
    layers.foldr
      (fun layer states => states.map (layer false) ⊔ states.map (layer true))
      (Submodule.span K ({start} : Set V)) := by
  induction layers with
  | nil => rfl
  | cons layer tail ih =>
      simp only [List.foldr_cons, Submodule.span_union, ← Submodule.map_span, ih]

theorem binary_zero_iff (layers : List (Bool → V →ₗ[K] V)) (start : V)
    (observe : V →ₗ[K] K) :
    (∀ v ∈ layers.foldr
        (fun layer states => layer false '' states ∪ layer true '' states)
        ({start} : Set V), observe v = 0) ↔
      layers.foldr
        (fun layer states => states.map (layer false) ⊔ states.map (layer true))
        (Submodule.span K ({start} : Set V)) ≤ LinearMap.ker observe := by
  rw [← binary_reachable_span layers start, Submodule.span_le]
  rfl

/-- A Boolean mask can assert nonzero signed coordinates using a finite-field inverse. -/
theorem masked_nonzero {A : Type*} (D : A → Bool) (X : A → ℤ) (Y : A → K)
    (identity : ∀ a, (if D a then (1 : K) else 0) * ((X a : K) * Y a - 1) = 0) :
    ∀ a, D a = true → X a ≠ 0 := by
  intro a selected zero
  simpa [selected, zero] using identity a

/-- A cover may overlap and may use different coefficient fields. -/
theorem covered_nonzero {A I : Type*} (X : A → ℤ) (target : A → Bool)
    (D : I → A → Bool) (F : I → Type*) [∀ i, Field (F i)] (Y : ∀ i, A → F i)
    (identities : ∀ i a, (if D i a then (1 : F i) else 0) *
      ((X a : F i) * Y i a - 1) = 0)
    (cover : ∀ a, target a = true → ∃ i, D i a = true) :
    ∀ a, target a = true → X a ≠ 0 := by
  intro a selected
  obtain ⟨i, hi⟩ := cover a selected
  exact masked_nonzero (D i) X (Y i) (identities i) a hi

theorem odd_coordinate_inverse (n : ℤ) :
    ((2 * n + 1 : ℤ) : ZMod 2) * 1 = 1 := by
  have two : (2 : ZMod 2) = 0 := by decide
  push_cast
  simp [two]

end PvsNP.ModularMarkerGuard

theorem solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] (layers : List (Bool → V →ₗ[K] V)) (start : V)
    (observe : V →ₗ[K] K) :
    (∀ v ∈ layers.foldr
        (fun layer states => layer false '' states ∪ layer true '' states)
        ({start} : Set V), observe v = 0) ↔
      layers.foldr
        (fun layer states => states.map (layer false) ⊔ states.map (layer true))
        (Submodule.span K ({start} : Set V)) ≤ LinearMap.ker observe := by
  exact PvsNP.ModularMarkerGuard.binary_zero_iff layers start observe
