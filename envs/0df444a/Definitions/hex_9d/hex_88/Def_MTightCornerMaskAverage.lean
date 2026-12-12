-- Prove2me | Definitions.hex_9d.hex_88.Def_MTightCornerMaskAverage
-- name    : MTightCornerMaskAverage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:24:27.042113+00:00
-- url     : https://prove2.me/theorems/9d882153-35ab-5ec2-bc24-b012bdeb0e10
-- title:
--   Matroid prophet module Submission.TightCorner.MaskAverage
-- statement:
--   Module `Submission.TightCorner.MaskAverage` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MaskAverage.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_d3.hex_d6.Def_MTightCornerFocalAverage
import Definitions.hex_8e.hex_71.Def_MOAIProbabilityMatroidProphetFiniteBits
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! A finite, exact pushforward formula for independent bit blocks. No conditioning
on a mask outcome, and no nonzero-frequency assumption on individual fibers. -/
namespace TightCorner
open Finset OAI.MatroidProphet

attribute [local instance] Classical.propDecidable

noncomputable def localMask {ι A : Type*} [Fintype ι] (test : ι → A → Prop)
    (x : ι → A) : Finset ι := univ.filter (fun i => test i (x i))

noncomputable def localFrequency {A : Type*} [Fintype A] (test : A → Prop) : ℝ :=
  (Fintype.card {x // test x} : ℝ) / Fintype.card A

theorem localFrequency_complement {A : Type*} [Fintype A] [Nonempty A] (test : A → Prop) :
    localFrequency (fun x => ¬ test x) = 1 - localFrequency test := by
  unfold localFrequency
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le test), sub_div]
  rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private def localMaskFiber {ι A : Type*} [Fintype ι] (test : ι → A → Prop) (S : Finset ι) :
    {x : ι → A // localMask test x = S} ≃ (∀ i, {a : A // test i a ↔ i ∈ S}) := by
  refine (Equiv.subtypeEquivRight ?_).trans Equiv.subtypePiEquivPi
  intro x
  constructor
  · intro h i
    simp [← h, localMask]
  · intro h
    ext i
    simpa [localMask] using h i

private theorem localMask_weight {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] (test : ι → A → Prop) (S : Finset ι) :
    (Fintype.card {x : ι → A // localMask test x = S} : ℝ) / Fintype.card (ι → A) =
      bitsWeight (fun i => localFrequency (test i)) univ S := by
  rw [Fintype.card_congr (localMaskFiber test S), Fintype.card_pi, Fintype.card_pi]
  push_cast
  simp only [← prod_div_distrib, bitsWeight]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, localFrequency]
  · simp only [hi, iff_false, ite_false]
    have h := localFrequency_complement (test i)
    unfold localFrequency at h ⊢
    rw [← h]
    simp only [Fintype.card_eq_nat_card]

theorem uniformAverage_localMask {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] (test : ι → A → Prop) (f : Finset ι → ℝ) :
    uniformAverage (fun x => f (localMask test x)) =
      bitsExpectation (fun i => localFrequency (test i)) univ f := by
  unfold uniformAverage bitsExpectation
  have hfiber := Finset.sum_fiberwise_eq_sum_filter univ univ (localMask test)
    (fun x => f (localMask test x))
  simp only [mem_univ, filter_true] at hfiber
  rw [powerset_univ, ← hfiber]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro S _
  have h : (∑ x ∈ univ.filter (fun x => localMask test x = S), f (localMask test x)) =
      (Fintype.card {x : ι → A // localMask test x = S} : ℝ) * f S := by
    rw [Fintype.card_subtype]
    calc
      _ = ∑ _x ∈ univ.filter (fun x => localMask test x = S), f S :=
        sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      _ = _ := by simp [nsmul_eq_mul]
  rw [h, mul_right_comm, ← div_eq_mul_inv, localMask_weight]

end TightCorner


