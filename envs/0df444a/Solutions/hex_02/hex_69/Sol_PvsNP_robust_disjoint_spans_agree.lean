-- Prove2me | solution 1 for PvsNP.robust_disjoint_spans_agree
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:41:07.418057+00:00
-- url     : https://prove2.me/submissions/25865f62-2a27-43d2-bcee-eb3dadb01725

import Mathlib

set_option autoImplicit false

theorem solution {F V I Layer : Type*} [Field F] [AddCommGroup V]
    [Module F V] [DecidableEq I] [DecidableEq F] [Fintype Layer]
    (retained : Finset I) (layers : Layer → Finset I) (row : I → V) (target : V)
    (observed : I → F) (left right : V →ₗ[F] F) (t : ℕ)
    (inRetained : ∀ layer, layers layer ⊆ retained)
    (disjoint : Pairwise fun a b => Disjoint (layers a) (layers b))
    (spans : ∀ layer, target ∈ Submodule.span F (row '' (layers layer : Set I)))
    (leftFits : (retained.filter (fun i => left (row i) ≠ observed i)).card ≤ t)
    (rightFits : (retained.filter (fun i => right (row i) ≠ observed i)).card ≤ t)
    (many : 2 * t < Fintype.card Layer) :
    left target = right target := by
  classical
  by_contra distinct
  have differs (layer : Layer) : ∃ i ∈ layers layer, left (row i) ≠ right (row i) := by
    by_contra! same
    have agreement : Set.EqOn left right (row '' (layers layer : Set I)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact same i hi
    exact distinct (LinearMap.eqOn_span agreement (spans layer))
  choose index belongs different using differs
  let errors := (retained.filter (fun i => left (row i) ≠ observed i)) ∪
    (retained.filter (fun i => right (row i) ≠ observed i))
  have inErrors (layer : Layer) : index layer ∈ errors := by
    have retainedHere := inRetained layer (belongs layer)
    by_cases first : left (row (index layer)) = observed (index layer)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨retainedHere, fun second => different layer (first.trans second.symm)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨retainedHere, first⟩)
  have injective : Function.Injective (fun layer : Layer => (⟨index layer, inErrors layer⟩ : ↥errors)) := by
    intro a b equal
    by_contra differentLayer
    have clash : index a = index b := congrArg Subtype.val equal
    exact Finset.disjoint_left.mp (disjoint differentLayer) (belongs a) (clash.symm ▸ belongs b)
  have lower : Fintype.card Layer ≤ errors.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ injective
  have upper : errors.card ≤ t + t := Finset.card_union_le _ _ |>.trans (Nat.add_le_add leftFits rightFits)
  omega

#print axioms solution
