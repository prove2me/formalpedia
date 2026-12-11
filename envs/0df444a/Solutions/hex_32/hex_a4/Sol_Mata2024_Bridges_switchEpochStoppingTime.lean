-- Prove2me | solution 1 for Mata2024.Bridges.switchEpochStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:17.687588+00:00
-- url     : https://prove2.me/submissions/ac3ded9e-e430-4c88-8b64-4037bea108e9

import Theorems.hex_bc.hex_99.Thm_Mata2024_Bridges_detectEpochFromRationalSamples
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal symmDiff
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (n : ℕ) :
    IsStoppingTime (S.Fmap i) (fun ω => (epoch S n ω : WithTop ℝ≥0)) := by
  classical
  intro t
  let Q (r : ℚ) := min t (Real.toNNReal (r : ℝ))
  let C (z : Fin (n+1) → ℚ) : Set Ω := {ω |
    Monotone (fun k => Q (z k)) ∧ ∀ k : Fin n,
      S.H (Q (z k.castSucc)) ω ≠ S.H (Q (z k.succ)) ω}
  let B : Set Ω := ⋃ z, C z
  let A : Set Ω := {ω | epoch S n ω ≤ t}
  letI : MeasurableSingletonClass E := ⟨fun j => hS.2.1 {j}⟩
  have H := hS
  obtain ⟨_,_,_,hSH,_,_,hp,_,_,_,_,_,hF⟩ := H
  have hHd (s : ℝ≥0) (hs : s ≤ t) : Measurable[S.Fmap i t] (S.H s) :=
    ((hF i).2.1 s).mono ((S.Fmap i).mono hs) le_rfl
  have hC (z : Fin (n+1) → ℚ) : MeasurableSet[S.Fmap i t] (C z) := by
    by_cases hz : Monotone (fun k => Q (z k))
    · have hEq : C z = ⋂ k : Fin n, {ω : Ω | S.H (Q (z k.castSucc)) ω ≠ S.H (Q (z k.succ)) ω} := by
        ext ω
        simp [C,hz]
      rw [hEq]
      exact @MeasurableSet.iInter _ _ (S.Fmap i t) _ _ (fun k =>
        (measurableSet_eq_fun (hHd _ (min_le_left _ _)) (hHd _ (min_le_left _ _))).compl)
    · have hEq : C z = ∅ := by ext ω; simp [C,hz]
      rw [hEq]
      exact @MeasurableSet.empty _ (S.Fmap i t)
  have hB : MeasurableSet[S.Fmap i t] B := @MeasurableSet.iUnion _ _ (S.Fmap i t) _ _ hC
  have hA : MeasurableSet A :=
    measurableSet_le (Finset.measurable_sum _ fun k _ => (hSH k).2) measurable_const
  have hAB : ∀ᵐ ω ∂S.Pmap i, (ω ∈ A ↔ ω ∈ B) := by
    filter_upwards [hp i,Mata2024.Bridges.switchEpochBracket S hS i] with ω ho hE
    have H₀ := Mata2024.Bridges.detectEpochFromRationalSamples (fun k => epoch S k ω)
      hE.1 (fun s => segmentIndex S s ω) hE.2.2.2.2 (fun k => S.state k ω)
      (fun k => (ho.2.1 k).2) n t
    change epoch S n ω ≤ t ↔ ω ∈ B
    rw [Set.mem_iUnion]
    simpa only [C,mem_setOf_eq,fun s => (ho.2.2.2 s).1] using H₀
  let D := B ∆ A
  have hBg : MeasurableSet B := (S.Fmap i).le t B hB
  have hD : MeasurableSet D := hBg.symmDiff hA
  have hD0 : S.Pmap i D = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hAB] with ω hw
    simp [D,Set.mem_symmDiff,hw]
  have hDF : MeasurableSet[S.Fmap i t] D := by
    rw [(hF i).2.2.2 t]
    have hgen : MeasurableSet[MeasurableSpace.generateFrom {A : Set Ω | ∃ N : Set Ω,
        MeasurableSet N ∧ S.Pmap i N = 0 ∧ A ⊆ N}] D :=
      MeasurableSpace.measurableSet_generateFrom ⟨D,hD,hD0,Subset.rfl⟩
    apply (show MeasurableSpace.generateFrom {A : Set Ω | ∃ N : Set Ω,
        MeasurableSet N ∧ S.Pmap i N = 0 ∧ A ⊆ N} ≤ _ from le_sup_right) D
    exact hgen
  have he : B ∆ D = A := symmDiff_right_involutive B A
  have hBF : MeasurableSet[S.Fmap i t] (B ∆ D) := @MeasurableSet.symmDiff _ (S.Fmap i t) _ _ hB hDF
  have hAF : MeasurableSet[S.Fmap i t] A := he ▸ hBF
  convert hAF using 1
  ext ω
  exact WithTop.coe_le_coe
