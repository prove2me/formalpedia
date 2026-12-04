-- Prove2me | solution 1 for RhoArbitrage.rhoInf_fatou_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:20:56.963309+00:00
-- url     : https://prove2.me/submissions/2a716e5a-3fc5-4157-9ec9-648fce10143a

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_8d.hex_0e.Def_RhoArbitrage_HasFatouOn
import Definitions.hex_f8.hex_9e.Def_RhoArbitrage_SensitiveToLargeExpectedLossesOn
import Definitions.hex_99.hex_65.Def_RhoArbitrage_rhoInf
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market
import Theorems.hex_e0.hex_e8.Thm_RhoArbitrage_display_2_1

open MeasureTheory Filter Topology RhoArbitrage

private lemma const_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (c : ℝ) : (fun _ : Ω => c) ∈ L :=
  hL.bounded_mem (fun _ => c) aestronglyMeasurable_const ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

private lemma R_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : M.R i ∈ L := by
  have h1 : M.R i = (M.S0 i)⁻¹ • (M.S1 i + (fun _ => -M.S0 i)) := by
    ext ω; simp [Market.R, sub_eq_add_neg, div_eq_inv_mul]
  rw [h1]
  exact hL.smul_mem _ _ (hL.add_mem _ (hM.S1_mem i) _ (const_mem_L hL (-M.S0 i)))

private lemma R_sub_r_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : (fun ω => M.R i ω - M.r) ∈ L := by
  have h1 : (fun ω => M.R i ω - M.r) = M.R i + (fun _ => -M.r) := by
    ext ω; simp [sub_eq_add_neg]
  rw [h1]
  exact hL.add_mem _ (R_mem_L hL hM i) _ (const_mem_L hL (-M.r))

private lemma finset_sum_mem_L {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) : (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => convert hL.zero_mem; simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + (fun ω => ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    exact hL.add_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma X_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) : M.X π ∈ L := by
  have h1 : M.X π = fun ω => ∑ i : Fin M.d, (π i • (fun ω => M.R i ω - M.r)) ω := by
    ext ω; simp [Market.X]
  rw [h1]
  exact finset_sum_mem_L hL Finset.univ _ fun i _ => hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i)

private lemma X_smul {Ω : Type*} (M : Market Ω) (t : ℝ) (π : Fin M.d → ℝ) :
    M.X (t • π) = t • M.X π := by
  ext ω; simp [Market.X, Finset.mul_sum, mul_assoc]

private lemma smul_mem_excessSpace {Ω : Type*} (M : Market Ω) {X : Ω → ℝ}
    (hX : X ∈ M.excessSpace) (t : ℝ) : t • X ∈ M.excessSpace := by
  rcases hX with ⟨π, rfl⟩
  exact ⟨t • π, X_smul M t π⟩

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ)
    (hS : SensitiveToLargeExpectedLossesOn P M.excessSpace ρ) :
    HasFatouOn P L M.excessSpace (rhoInf ρ) ∧
      SensitiveToLargeExpectedLossesOn P M.excessSpace (rhoInf ρ) := by
  have h21 := display_2_1 P L hL ρ hρ
  have hle_rhoInf : ∀ X ∈ L, ρ X ≤ rhoInf ρ X := h21.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro Xs X Y hXs hX hY hlim hdom
    unfold rhoInf
    refine iSup₂_le ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have htXs : ∀ n, t • Xs n ∈ M.excessSpace := fun n => smul_mem_excessSpace M (hXs n) t
    have htX : t • X ∈ M.excessSpace := smul_mem_excessSpace M hX t
    have htY : t • Y ∈ L := hL.smul_mem t Y hY
    have htlim : ∀ᵐ ω ∂P, Tendsto (fun n => (t • Xs n) ω) atTop (𝓝 ((t • X) ω)) := by
      filter_upwards [hlim] with ω hω
      simpa [Pi.smul_apply, smul_eq_mul] using hω.const_mul t
    have htdom : ∀ n, ∀ᵐ ω ∂P, |(t • Xs n) ω| ≤ (t • Y) ω := by
      intro n
      filter_upwards [hdom n] with ω hω
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0] using
        mul_le_mul_of_nonneg_left hω ht0.le
    have hfatou : ρ (t • X) ≤ liminf (fun n => ρ (t • Xs n)) atTop :=
      hF (fun n => t • Xs n) (t • X) (t • Y) htXs htX htY htlim htdom
    have hliminf_le :
        liminf (fun n => ρ (t • Xs n)) atTop ≤
          (t : EReal) * liminf (fun n => rhoInf ρ (Xs n)) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat]
      refine iSup_le fun N => ?_
      have hstep :
          ((t⁻¹ : ℝ) : EReal) * (⨅ n ≥ N, ρ (t • Xs n)) ≤
            liminf (fun n => rhoInf ρ (Xs n)) atTop := by
        rw [liminf_eq_iSup_iInf_of_nat]
        refine le_iSup_of_le N ?_
        refine le_iInf fun n => le_iInf fun hn => ?_
        calc
          ((t⁻¹ : ℝ) : EReal) * (⨅ k ≥ N, ρ (t • Xs k))
              ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • Xs n) :=
                mul_le_mul_of_nonneg_left (iInf₂_le n hn) (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht0.le))
          _ ≤ rhoInf ρ (Xs n) := le_iSup₂_of_le t ht le_rfl
      have hmul := mul_le_mul_of_nonneg_left hstep (EReal.coe_nonneg.mpr ht0.le)
      rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht0.ne', EReal.coe_one, one_mul] at hmul
    have hmul := mul_le_mul_of_nonneg_left (le_trans hfatou hliminf_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht0.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht0.ne', EReal.coe_one, one_mul] at hmul
  · intro X hX hne hint
    rcases hS X hX hne hint with ⟨lam, hlam, hpos⟩
    refine ⟨lam, hlam, ?_⟩
    rcases hX with ⟨π, rfl⟩
    have hmem : lam • M.X π ∈ L := hL.smul_mem lam _ (X_mem_L hL hM π)
    exact lt_of_lt_of_le hpos (hle_rhoInf _ hmem)
