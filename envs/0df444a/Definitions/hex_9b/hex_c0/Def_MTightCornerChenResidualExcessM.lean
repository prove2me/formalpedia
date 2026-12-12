-- Prove2me | Definitions.hex_9b.hex_c0.Def_MTightCornerChenResidualExcessM
-- name    : MTightCornerChenResidualExcessM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:59:13.760084+00:00
-- url     : https://prove2.me/theorems/9bc0b664-5386-5729-8325-765cd26f8109
-- title:
--   Matroid prophet module Submission.TightCorner.ChenResidualExcessM
-- statement:
--   Module `Submission.TightCorner.ChenResidualExcessM` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenResidualExcessM.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_e7.hex_86.Def_MTightCornerChenResidualExcess
import Definitions.hex_7a.hex_99.Def_MTightCornerChenRoleFamily
import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Mathlib
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 16000000

/-! The m-excess and its multiplicity threshold (task doc §3).

`mGen = 51/8 = mu - 4` replaces `mu` in the generator coefficients of Chen's
residual excess. Only the thresholds that are witnessed by at least `kappa^j` live
pairs with generator count `j` are admitted, so the resulting error term
`chenMultiplicityExcess` admits the pointwise indicator bound
`multiplicity_indicator_le_sum`: at any threshold below the multiplicity excess,
some class of `kappa^j` pairs contributes `kappa^j` terms of `kappa^{-j}` to the sum. -/

namespace TightCorner
open Finset

/-- The reduced generator coefficient `m = 51/8`. -/
def mGen : ℚ := 51 / 8

theorem mGen_pos : 0 < mGen := by norm_num [mGen]

theorem mGen_lt_mu : mGen < mu := by norm_num [mGen, mu]

theorem mu_eq : mu = mGen + 4 := by norm_num [mGen, mu]

/-- `kappa^4 > 1/p^4`, i.e. `kappa * p^4 > 1` with `p = 91/250`. -/
theorem epsilon_eq : epsilon = mGen * rho / (4*kappa) + alpha / (4*d) := by unfold epsilon mGen; ring
/-- Note: `epsilon` in `Parameters` uses the literal `51/8` (= `mGen`) to avoid a cycle. -/
theorem kappa_pow4_gt_one : (250 : ℚ) ^ 4 < 57 * 91 ^ 4 := by
  decide +kernel

/-- The exact rational form of `kappa_pow4_gt_one`. -/
theorem kappa_mul_p_pow4_gt_one : (1 : ℚ) < 57 * p ^ 4 := by
  rw [p_eq]
  have h := kappa_pow4_gt_one
  have hpos : (0 : ℚ) < (250 : ℚ) ^ 4 := by positivity
  rw [show (57 : ℚ) * (91 / 250) ^ 4 =
      (57 * 91 ^ 4 : ℚ) / (250 : ℚ) ^ 4 by ring]
  rw [one_lt_div hpos]
  exact_mod_cast h

/-- The generator count of a role assignment: the sum of the four generator
class cardinalities. -/
def genCount {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → Fin 6) : ℕ :=
  (recordSixRoleAssignmentClass r 1).card + (recordSixRoleAssignmentClass r 2).card +
    (recordSixRoleAssignmentClass r 3).card + (recordSixRoleAssignmentClass r 4).card

/-- The generator count equals the cardinality of the generator set. -/
theorem genCount_eq_chenRoleGenerators_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) : genCount r = (chenRoleGenerators r).card := by
  rw [genCount, chenRoleGenerators]
  exact (recordSixRoleAssignmentClass_four_card r 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Chen's residual excess with `mu` replaced by `mGen`. -/
noncomputable def chenRoleExcessM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mGen : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass r 1).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass r 2).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass r 3).card -
    (mGen : ℝ) * (recordSixRoleAssignmentClass r 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass r 5).card

/-- The live pairs of the family `F` satisfying the event. -/
noncomputable def chenLivePairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop) :
    Finset ((ι → Fin 6) × Finset ι) := by
  classical
  exact (univ : Finset ((ι → Fin 6) × Finset ι)).filter fun q =>
    q.2 ∈ F q.1 ∧ event q.1 q.2

theorem mem_chenLivePairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    {q : (ι → Fin 6) × Finset ι} :
    q ∈ chenLivePairs F event ↔ q.2 ∈ F q.1 ∧ event q.1 q.2 := by
  classical
  simp [chenLivePairs]

/-- A finite threshold `s` is multiplicity-admissible if some generator count
`j` has at least `kappa^j` live pairs with that count and `m`-excess at least `s`. -/
def chenMultiplicityAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop)
    (s : ℝ) : Prop :=
  ∃ j : ℕ, kappa ^ j ≤ ((chenLivePairs F event).filter fun q =>
    genCount q.1 = j ∧ s ≤ chenRoleExcessM q.1 q.2).card

/-- The finite set of candidate thresholds: `0` together with the admissible
`m`-excess values taken by live pairs. -/
noncomputable def chenMultiplicityExcessValues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop) :
    Finset ℝ := by
  classical
  exact insert 0 (((chenLivePairs F event).filter fun q =>
    ∃ j : ℕ, kappa ^ j ≤ ((chenLivePairs F event).filter fun q' =>
      genCount q'.1 = j ∧ chenRoleExcessM q.1 q.2 ≤ chenRoleExcessM q'.1 q'.2).card).image
    fun q => chenRoleExcessM q.1 q.2)

theorem mem_chenMultiplicityExcessValues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    {s : ℝ} (h0 : s = 0 ∨ ∃ q ∈ chenLivePairs F event, s = chenRoleExcessM q.1 q.2 ∧
      ∃ j : ℕ, kappa ^ j ≤ ((chenLivePairs F event).filter fun q' =>
        genCount q'.1 = j ∧ s ≤ chenRoleExcessM q'.1 q'.2).card) :
    s ∈ chenMultiplicityExcessValues F event := by
  classical
  rcases h0 with rfl | ⟨q, hq, rfl, hj⟩
  · simp [chenMultiplicityExcessValues]
  · apply mem_insert_of_mem
    apply mem_image.mpr
    exact ⟨q, mem_filter.mpr ⟨hq, hj⟩, rfl⟩

theorem multi_excess_value_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    {s : ℝ} (hs : s ∈ chenMultiplicityExcessValues F event) (hs0 : s ≠ 0) :
    chenMultiplicityAdmissible F event s := by
  classical
  simp only [chenMultiplicityExcessValues, mem_insert, mem_image, mem_filter] at hs
  rcases hs with rfl | ⟨q, ⟨hq, hj⟩, rfl⟩
  · exact absurd rfl hs0
  · exact hj

/-- The multiplicity threshold: the largest admissible `m`-excess threshold,
and `0`. -/
noncomputable def chenMultiplicityExcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop) : ℝ := by
  classical
  exact (chenMultiplicityExcessValues F event).sup' (⟨0, by
    simp [chenMultiplicityExcessValues]⟩) id

theorem chenMultiplicityExcess_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop) :
    0 ≤ chenMultiplicityExcess F event := by
  classical
  exact le_sup' id (by simp [chenMultiplicityExcessValues] :
    0 ∈ chenMultiplicityExcessValues F event)

/-- Any admissible threshold is at most the multiplicity excess. -/
theorem le_chenMultiplicityExcess_of_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    {s : ℝ} (hs : chenMultiplicityAdmissible F event s) :
    s ≤ chenMultiplicityExcess F event := by
  classical
  rcases hs with ⟨j, hj⟩
  set S := (chenLivePairs F event).filter fun q' =>
    genCount q'.1 = j ∧ s ≤ chenRoleExcessM q'.1 q'.2 with hS
  have hSne : S.Nonempty := by
    have hcard : 0 < S.card := lt_of_lt_of_le (Nat.pow_pos (by rw [kappa]; norm_num)) hj
    exact Finset.card_pos.mp hcard
  obtain ⟨q₀, hq₀, hmin⟩ := S.exists_min_image (fun q => chenRoleExcessM q.1 q.2) hSne
  have hq₀live : q₀ ∈ chenLivePairs F event := (mem_filter.mp hq₀).1
  have hq₀le : s ≤ chenRoleExcessM q₀.1 q₀.2 := (mem_filter.mp hq₀).2.2
  have hcount : kappa ^ j ≤ ((chenLivePairs F event).filter fun q' =>
      genCount q'.1 = j ∧ chenRoleExcessM q₀.1 q₀.2 ≤ chenRoleExcessM q'.1 q'.2).card := by
    refine hj.trans (Finset.card_le_card ?_)
    intro q hq
    simp only [hS, mem_filter] at hq ⊢
    refine ⟨hq.1, hq.2.1, hmin q (mem_filter.mpr hq)⟩
  have hmem : chenRoleExcessM q₀.1 q₀.2 ∈ chenMultiplicityExcessValues F event :=
    mem_chenMultiplicityExcessValues (Or.inr ⟨q₀, hq₀live, rfl, j, hcount⟩)
  exact hq₀le.trans (le_sup' id hmem)

/-- KEY pointwise indicator bound. If `x` is below the multiplicity excess,
some generator class `j` contributes at least `kappa^j` live pairs whose term is
`((kappa:ℝ)^j)⁻¹`, so the filtered sum is at least `1`. -/
theorem multiplicity_indicator_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop)
    {x : ℝ} (hx : 0 ≤ x) :
    (if x < chenMultiplicityExcess F event then (1 : ℝ) else 0) ≤
      ∑ q ∈ chenLivePairs F event,
        (((kappa : ℝ) ^ genCount q.1)⁻¹ *
          (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0)) := by
  classical
  by_cases hlt : x < chenMultiplicityExcess F event
  · rw [if_pos hlt]
    -- Unfold the sup' to extract an admissible threshold above `x`.
    have hne : (chenMultiplicityExcessValues F event).Nonempty :=
      ⟨0, by simp [chenMultiplicityExcessValues]⟩
    obtain ⟨s, hs, hxs⟩ := (Finset.lt_sup'_iff (f := id) (a := x) hne).mp hlt
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hxs
      exact absurd hxs (not_lt_of_ge hx)
    obtain ⟨j, hj⟩ := multi_excess_value_admissible hs hs0
    set T := (chenLivePairs F event).filter fun q =>
      genCount q.1 = j ∧ x < chenRoleExcessM q.1 q.2 with hT
    have hTsub : (chenLivePairs F event).filter (fun q =>
        genCount q.1 = j ∧ s ≤ chenRoleExcessM q.1 q.2) ⊆ T := by
      intro q hq
      simp only [hT, mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1, hxs.trans_le hq.2.2⟩
    have hcardT : kappa ^ j ≤ T.card := hj.trans (Finset.card_le_card hTsub)
    have hterm : ∀ q ∈ T, ((kappa : ℝ) ^ genCount q.1)⁻¹ * (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0) =
        ((kappa : ℝ) ^ j)⁻¹ := by
      intro q hq
      have hq' := (mem_filter.mp hq).2
      rw [hq'.1, if_pos hq'.2, mul_one]
    have hsumT : ∑ q ∈ T, (((kappa : ℝ) ^ genCount q.1)⁻¹ *
          (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0)) =
        (T.card : ℝ) * ((kappa : ℝ) ^ j)⁻¹ := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hnonneg : ∀ q ∈ chenLivePairs F event, q ∉ T →
        0 ≤ ((kappa : ℝ) ^ genCount q.1)⁻¹ *
          (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0) := by
      intro q _ _
      apply mul_nonneg (inv_nonneg.mpr (by positivity))
      split_ifs <;> norm_num
    have hTsub2 : T ⊆ chenLivePairs F event := Finset.filter_subset _ _
    have hsplit : ∑ q ∈ T, (((kappa : ℝ) ^ genCount q.1)⁻¹ *
          (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0)) ≤
        ∑ q ∈ chenLivePairs F event, (((kappa : ℝ) ^ genCount q.1)⁻¹ *
          (if x < chenRoleExcessM q.1 q.2 then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub2 (fun q hq hqT => hnonneg q hq hqT)
    have hkappapos : (0 : ℝ) < (kappa : ℝ) ^ j := by
      apply pow_pos
      rw [kappa]; norm_num
    have hge : (1 : ℝ) ≤ (T.card : ℝ) * ((kappa : ℝ) ^ j)⁻¹ := by
      rw [← mul_inv_cancel₀ (ne_of_gt hkappapos)]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hkappapos.le)
      exact_mod_cast hcardT
    rw [hsumT] at hsplit
    exact hge.trans hsplit
  · rw [if_neg hlt]
    apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg (inv_nonneg.mpr (by positivity))
    split_ifs <;> norm_num

/-- If a finset `S` of live pairs all has generator count `j` and `m`-excess
at least `s`, with `|S| ≥ kappa^j`, then `s ≤ chenMultiplicityExcess`. The witness
is the pair in `S` minimizing `m`-excess: every member of `S` has excess at
least that minimum, so the minimum itself is an admissible threshold. -/
theorem multiplicityExcess_ge_of_many {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    (S : Finset ((ι → Fin 6) × Finset ι)) (j : ℕ) (s : ℝ)
    (hlive : ∀ q ∈ S, q ∈ chenLivePairs F event)
    (hgen : ∀ q ∈ S, genCount q.1 = j)
    (hex : ∀ q ∈ S, s ≤ chenRoleExcessM q.1 q.2)
    (hcard : kappa ^ j ≤ S.card) :
    s ≤ chenMultiplicityExcess F event := by
  classical
  have hSne : S.Nonempty := by
    have hpos : 0 < S.card := lt_of_lt_of_le (Nat.pow_pos (by rw [kappa]; norm_num)) hcard
    exact Finset.card_pos.mp hpos
  obtain ⟨q₀, hq₀, hmin⟩ := S.exists_min_image (fun q => chenRoleExcessM q.1 q.2) hSne
  have hq₀s : s ≤ chenRoleExcessM q₀.1 q₀.2 := hex q₀ hq₀
  have hcount : kappa ^ j ≤ ((chenLivePairs F event).filter fun q =>
      genCount q.1 = j ∧ chenRoleExcessM q₀.1 q₀.2 ≤ chenRoleExcessM q.1 q.2).card := by
    refine hcard.trans (Finset.card_le_card ?_)
    intro q hq
    simp only [mem_filter]
    exact ⟨hlive q hq, hgen q hq, hmin q hq⟩
  have hadm : chenMultiplicityAdmissible F event (chenRoleExcessM q₀.1 q₀.2) :=
    ⟨j, hcount⟩
  exact hq₀s.trans (le_chenMultiplicityExcess_of_admissible hadm)

/-- Chen's resource inequality with `mu` replaced by `mGen` (single pair form). -/
theorem chen_residual_resourceM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) (R : Finset ι) (sigma err : ℝ)
    (hsafe : sigma ≤ (kappa : ℝ) * (recordSixRoleAssignmentClass r 5).card + R.card)
    (herr : chenRoleExcessM r R ≤ err) :
    sigma + (recordSixRoleAssignmentClass r 1).card / 4 ≤
      (K : ℝ) * (recordSixRoleAssignmentClass r 5).card +
      (mGen : ℝ) * ((↑(recordSixRoleAssignmentClass r 1).card : ℝ) +
        (recordSixRoleAssignmentClass r 2).card + (recordSixRoleAssignmentClass r 3).card +
        (recordSixRoleAssignmentClass r 4).card) + err := by
  unfold chenRoleExcessM at herr
  push_cast [K]
  linear_combination hsafe + herr

/-- Combined multiplicity resource lemma. If a finset `S` of live pairs all have
the same generator count `j`, the same class-1 count `j₀` and the same class-5
count `z`, each satisfies the safety bound `σ ≤ kappa*z + |R|`, and `|S| ≥ kappa^j`, then
`σ + j₀/4 ≤ K*z + mGen*j + chenMultiplicityExcess F event`.

Proof: the minimizer `q₀ ∈ S` of `chenRoleExcessM` has
`e_m(q₀) ≥ σ - K*z - mGen*j + j₀/4` (by `hsafe` and the definitions, since
`genCount = j` and the class-1 term contributes the `j₀/4` correction), and
`e_m(q₀) ≤ chenMultiplicityExcess` by `multiplicityExcess_ge_of_many`. -/
theorem chen_residual_resourceM_of_many {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    (S : Finset ((ι → Fin 6) × Finset ι)) (j j₀ z : ℕ) (sigma : ℝ)
    (hlive : ∀ q ∈ S, q ∈ chenLivePairs F event)
    (hgen : ∀ q ∈ S, genCount q.1 = j)
    (hc1 : ∀ q ∈ S, (recordSixRoleAssignmentClass q.1 1).card = j₀)
    (hc5 : ∀ q ∈ S, (recordSixRoleAssignmentClass q.1 5).card = z)
    (hsafe : ∀ q ∈ S, sigma ≤ (kappa : ℝ) * (recordSixRoleAssignmentClass q.1 5).card + q.2.card)
    (hcard : kappa ^ j ≤ S.card) :
    sigma + (j₀ : ℝ) / 4 ≤
      (K : ℝ) * (z : ℝ) + (mGen : ℝ) * (j : ℝ) + chenMultiplicityExcess F event := by
  classical
  have hSne : S.Nonempty := by
    have hpos : 0 < S.card := lt_of_lt_of_le (Nat.pow_pos (by rw [kappa]; norm_num)) hcard
    exact Finset.card_pos.mp hpos
  obtain ⟨q₀, hq₀, hmin⟩ := S.exists_min_image (fun q => chenRoleExcessM q.1 q.2) hSne
  have hq₀safe := hsafe q₀ hq₀
  rw [hc5 q₀ hq₀] at hq₀safe
  have hbound : chenRoleExcessM q₀.1 q₀.2 ≤ chenMultiplicityExcess F event := by
    apply multiplicityExcess_ge_of_many (S := S) (j := j)
      (s := chenRoleExcessM q₀.1 q₀.2) hlive hgen (fun q hq => hmin q hq) hcard
  have hgen0 : genCount q₀.1 = j := hgen q₀ hq₀
  have hc10 : (recordSixRoleAssignmentClass q₀.1 1).card = j₀ := hc1 q₀ hq₀
  have hc50 : (recordSixRoleAssignmentClass q₀.1 5).card = z := hc5 q₀ hq₀
  have hsum : (recordSixRoleAssignmentClass q₀.1 2).card +
        (recordSixRoleAssignmentClass q₀.1 3).card +
        (recordSixRoleAssignmentClass q₀.1 4).card =
      j - j₀ := by
    have h := hgen0
    simp only [genCount] at h
    rw [hc10] at h
    omega
  have herr : chenRoleExcessM q₀.1 q₀.2 ≤ chenMultiplicityExcess F event := hbound
  unfold chenRoleExcessM at herr
  rw [hc10, hc50] at herr
  have hjR : ((recordSixRoleAssignmentClass q₀.1 2).card : ℝ) +
        (recordSixRoleAssignmentClass q₀.1 3).card +
        (recordSixRoleAssignmentClass q₀.1 4).card =
      (j : ℝ) - (j₀ : ℝ) := by
    have hcast : ((j - j₀ : ℕ) : ℝ) = (j : ℝ) - (j₀ : ℝ) := by
      rw [Nat.cast_sub]
      · exact Nat.cast_le.mpr (by
          have h := hgen0
          simp only [genCount] at h
          rw [hc10] at h
          omega)
    push_cast
    rw [← hcast, ← hsum]
    norm_cast
  push_cast [K] at herr ⊢
  -- `herr` gives: |R| - (m-1/4)j₀ - m*(j-j₀) - νz ≤ E; with hq₀safe, linarith closes.
  have h234 : (mGen : ℝ) * ((recordSixRoleAssignmentClass q₀.1 2).card : ℝ) +
        (mGen : ℝ) * (recordSixRoleAssignmentClass q₀.1 3).card +
        (mGen : ℝ) * (recordSixRoleAssignmentClass q₀.1 4).card =
      (mGen : ℝ) * ((j : ℝ) - (j₀ : ℝ)) := by
    rw [← mul_add, ← mul_add, hjR]
  linarith [herr, hq₀safe, h234]

end TightCorner


