-- Prove2me | Definitions.hex_c5.hex_a6.Def_WSubmissionThreeSumTernaryPhysicalMomentSupport
-- name    : WSubmissionThreeSumTernaryPhysicalMomentSupport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:53:43.409904+00:00
-- url     : https://prove2.me/theorems/c5a6ab14-a1e4-5b3c-806f-b4916250473e
-- title:
--   W module Submission.ThreeSum.TernaryPhysicalMomentSupport
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_77.hex_b7.Def_WSubmissionThreeSumFiniteMomentZeroDetector
import Mathlib.Data.Finset.Sort
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryPhysicalMomentSupport
open Finset FiniteMomentZeroDetector
open scoped BigOperators
variable {P : Type*} [Fintype P]
set_option maxHeartbeats 3000000

def support (mode : P → ℤ) : Finset ℤ := univ.image mode

def enumeration (mode : P → ℤ) : Fin (support mode).card ≃o {d : ℤ // d∈support mode} :=
  (support mode).orderIsoOfFin rfl

def values (mode : P → ℤ) (i : Fin (support mode).card) : ℤ := (enumeration mode i).val

def weights (mode mass : P → ℤ) (i : Fin (support mode).card) : ℤ :=
  ∑ a, if mode a=values mode i then mass a else 0

theorem values_injective (mode : P → ℤ) : Function.Injective (values mode) := by
  intro i j hij
  apply (enumeration mode).injective
  exact Subtype.ext hij

theorem values_coverage (mode : P → ℤ) (a : P) : ∃ i, values mode i=mode a := by
  let d : {d : ℤ // d∈support mode} := ⟨mode a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  refine ⟨(enumeration mode).symm d,?_⟩
  exact congrArg Subtype.val ((enumeration mode).apply_symm_apply d)

theorem weights_positive (mode mass : P → ℤ) (hm : ∀ a, 0<mass a)
    (i : Fin (support mode).card) : 0<weights mode mass i := by
  unfold weights
  apply sum_pos'
  · intro a ha
    split_ifs <;> first | exact (hm a).le | rfl
  · have hmem := (enumeration mode i).property
    obtain ⟨a,ha,he⟩ := mem_image.mp hmem
    refine ⟨a,mem_univ _,?_⟩
    have hv : mode a=values mode i := he
    simpa only [if_pos hv] using hm a

theorem grouped_moment (mode mass : P → ℤ) (k : ℕ) :
    moment (values mode) (weights mode mass) k=∑ a, mass a*mode a^k := by
  classical
  unfold moment weights
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  obtain ⟨i,hi⟩ := values_coverage mode a
  rw [sum_eq_single i]
  · simp [hi]
  · intro j hj hji
    have hn : mode a≠values mode j := by
      intro h
      apply hji
      exact values_injective mode (h.symm.trans hi.symm)
    simp [hn]
  · simp

theorem target_iff (mode : P → ℤ) (target : ℤ) :
    (∃ i, values mode i=target) ↔ ∃ a, mode a=target := by
  constructor
  · rintro ⟨i,hi⟩
    have hmem := (enumeration mode i).property
    obtain ⟨a,ha,he⟩ := mem_image.mp hmem
    exact ⟨a,he.trans hi⟩
  · rintro ⟨a,ha⟩
    obtain ⟨i,hi⟩ := values_coverage mode a
    exact ⟨i,hi.trans ha⟩

theorem support_representation (mode mass : P → ℤ) (hm : ∀ a, 0<mass a)
    {H : ℕ} (hH : (support mode).card≤H) :
    ∃ t≤H, ∃ v w : Fin t → ℤ, Function.Injective v ∧
      (∀ i, w i≠0) ∧ (∀ k, moment v w k=∑ a, mass a*mode a^k) ∧
      (∀ target, (∃ i, v i=target) ↔ ∃ a, mode a=target) := by
  refine ⟨(support mode).card,hH,values mode,weights mode mass,values_injective mode,?_,
    grouped_moment mode mass,target_iff mode⟩
  intro i
  exact ne_of_gt (weights_positive mode mass hm i)

end ThreeSum.TernaryPhysicalMomentSupport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


