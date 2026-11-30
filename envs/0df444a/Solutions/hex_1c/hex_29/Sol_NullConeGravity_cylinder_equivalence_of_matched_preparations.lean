-- Prove2me | solution 1 for NullConeGravity.cylinder_equivalence_of_matched_preparations
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:00:41.645279+00:00
-- url     : https://prove2.me/submissions/43c7f0e1-ceff-4d1f-b0b1-0aba7b857aee

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.DenseEmbedding

open Filter
open scoped Topology

theorem solution {P HL HE : Type*} [AddCommGroup P] [Module ℂ P]
    [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [CompleteSpace HL]
    [NormedAddCommGroup HE] [InnerProductSpace ℂ HE] [CompleteSpace HE]
    (left : P →ₗ[ℂ] HL) (right : P →ₗ[ℂ] HE)
    (denseL : DenseRange left) (denseE : DenseRange right)
    (CL : ℝ → HL →L[ℂ] HL) (CE : ℝ → HE →L[ℂ] HE)
    (short : ℕ → ℝ) (positive : ∀ n, 0 < short n)
    (shortL : ∀ b, Tendsto (fun n => CL (short n) (left b)) atTop (𝓝 (left b)))
    (shortE : ∀ b, Tendsto (fun n => CE (short n) (right b)) atTop (𝓝 (right b)))
    (matching : ∀ s : ℝ, 0 < s → ∀ a b : P,
      inner ℂ (left a) (CL s (left b)) = inner ℂ (right a) (CE s (right b))) :
    ∃ V : HL ≃ₗᵢ[ℂ] HE,
      (∀ a, V (left a) = right a) ∧
      (∀ s : ℝ, 0 < s → ∀ x, V (CL s x) = CE s (V x)) ∧
      (∀ (e : ℕ → P) (A : HL →L[ℂ] HL) (B : HE →L[ℂ] HE),
        (∀ x, V (A x) = B (V x)) →
          (⨆ n, ENNReal.ofReal (inner ℂ (left (e n)) (A (left (e n)))).re) =
            (⨆ n, ENNReal.ofReal (inner ℂ (right (e n)) (B (right (e n)))).re)) := by
  have overlaps (a b : P) : inner ℂ (left a) (left b) = inner ℂ (right a) (right b) := by
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner (shortL b))
      (tendsto_const_nhds.inner (shortE b))
      (Eventually.of_forall (fun n => matching (short n) (positive n) a b))
  have norms (a : P) : ‖right a‖ = ‖left a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (right a),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (left a), overlaps]
  let identity := LinearEquiv.refl ℂ P
  let V := identity.extendOfIsometry left right denseL denseE norms
  have onPrep (a : P) : V (left a) = right a :=
    identity.extendOfIsometry_eq left right denseL denseE norms a
  refine ⟨V, onPrep, ?_, ?_⟩
  · intro s hs
    apply isClosed_property (p := fun x => V (CL s x) = CE s (V x)) denseL
      (isClosed_eq (V.continuous.comp (CL s).continuous)
        ((CE s).continuous.comp V.continuous))
    intro b
    apply ext_inner_left (𝕜 := ℂ)
    apply isClosed_property
      (p := fun y => inner ℂ y (V (CL s (left b))) =
        inner ℂ y (CE s (V (left b)))) denseE (isClosed_eq (by fun_prop) (by fun_prop))
    intro a
    calc
      inner ℂ (right a) (V (CL s (left b))) = inner ℂ (left a) (CL s (left b)) := by
        rw [← onPrep a, V.inner_map_map]
      _ = inner ℂ (right a) (CE s (right b)) := matching s hs a b
      _ = inner ℂ (right a) (CE s (V (left b))) := by rw [onPrep]
  · intro e A B intertwines
    apply iSup_congr
    intro n
    have h := V.inner_map_map (left (e n)) (A (left (e n)))
    rw [intertwines, onPrep] at h
    rw [h]
