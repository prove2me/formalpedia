-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.conditionalShortGapsNonexplosion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T12:58:39.567907+00:00
-- url     : https://prove2.me/submissions/41fcbbc2-87d0-4333-a7a6-5c8cc0643bea

import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Uniform conditional short-gap bounds rule out finite accumulation of stopping times. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (T : Nat → Omega → WithTop NNReal)
    (hStop : ∀ n, IsStopTime F (T n))
    (hMono : ∀ w, Monotone (fun n => T n w))
    (d : NNReal) (hd : 0 < d) (p : ENNReal) (hp : p < 1)
    (hStep : ∀ n B, @MeasurableSet Omega (InformationAtStop F (T n)) B →
      P {w | w ∈ B ∧ T (n+1) w ≠ ⊤ ∧
        T (n+1) w ≤ T n w + (d : WithTop NNReal)} ≤
        p * P {w | w ∈ B ∧ T n w ≠ ⊤}) :
    ∀ᵐ w ∂P, ∀ t : NNReal, ∃ n, (t : WithTop NNReal) < T n w := by
  classical
  let E (m k : Nat) : Set Omega := {w | T (m+k) w ≠ ⊤ ∧
    T (m+k) w ≤ T m w + (d : WithTop NNReal)}
  have hE (m k : Nat) : @MeasurableSet Omega (InformationAtStop F (T (m+k))) (E m k) := by
    have h1 := (Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F
      (T m) (T (m+k)) hF.1 (hStop m) (hStop (m+k))
      (fun w => hMono w (Nat.le_add_right m k))).2
    have h2 := (Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F
      (T (m+k)) (T (m+k)) hF.1 (hStop (m+k)) (hStop (m+k))
      (fun _ => le_rfl)).2
    have he : E m k = {w | T (m+k) w ≠ ⊤} ∩
        {w | (T (m+k) w).untopD 0 ≤ (T m w).untopD 0 + d} := by
      ext w
      change (T (m+k) w ≠ ⊤ ∧ T (m+k) w ≤ T m w + (d : WithTop NNReal)) ↔
        (T (m+k) w ≠ ⊤ ∧ (T (m+k) w).untopD 0 ≤ (T m w).untopD 0 + d)
      by_cases h : T (m+k) w = ⊤
      · simp [h]
      · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp h
        obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp
          (ne_of_lt ((hMono w (Nat.le_add_right m k)).trans_lt (lt_top_iff_ne_top.mpr h)))
        change (b : WithTop NNReal) = T m w at hb
        rw [← ha,← hb,← WithTop.coe_add,WithTop.coe_le_coe]
        rfl
    rw [he]
    exact (h2 (measurableSet_singleton (⊤ : WithTop NNReal)).compl).inter
      (measurableSet_le ((WithTop.measurable_untopD 0).comp h2)
        (((WithTop.measurable_untopD 0).comp h1).add measurable_const))
  have hbound (m k : Nat) : P (E m k) ≤ p^k := by
    induction k with
    | zero => simpa using (measure_mono (μ := P) (subset_univ (E m 0)))
    | succ k ih =>
      have hs : E m (k+1) ⊆ {w | w ∈ E m k ∧ T (m+k+1) w ≠ ⊤ ∧
          T (m+k+1) w ≤ T (m+k) w + (d : WithTop NNReal)} := by
        intro w hw
        change T (m+k+1) w ≠ ⊤ ∧ T (m+k+1) w ≤ T m w + (d : WithTop NNReal) at hw
        have hm : T (m+k) w ≤ T (m+k+1) w := hMono w (by omega)
        refine ⟨⟨ne_of_lt (hm.trans_lt (lt_top_iff_ne_top.mpr hw.1)),hm.trans hw.2⟩,
          hw.1,hw.2.trans ?_⟩
        exact add_le_add_left (hMono w (Nat.le_add_right m k)) _
      calc
        P (E m (k+1)) ≤ _ := measure_mono hs
        _ ≤ p * P {w | w ∈ E m k ∧ T (m+k) w ≠ ⊤} :=
          hStep (m+k) (E m k) (hE m k)
        _ ≤ p * P (E m k) := mul_le_mul_right (measure_mono (show {w | w ∈ E m k ∧ T (m+k) w ≠ ⊤} ⊆ E m k from fun _ h => h.1)) _
        _ ≤ p * p^k := mul_le_mul_right ih _
        _ = p^(k+1) := by rw [pow_succ,mul_comm]
  have hzero (m : Nat) : P (⋂ k, E m k) = 0 := by
    apply le_antisymm _ bot_le
    have hlim : Tendsto (fun k : Nat => p^k) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun k => (measure_mono (iInter_subset (E m) k)).trans (hbound m k))
  have hnull : P (⋃ m, ⋂ k, E m k) = 0 := measure_iUnion_null hzero
  have hgood : ∀ᵐ w ∂P, w ∉ ⋃ m, ⋂ k, E m k := ae_iff.mpr (by change P {w | ¬ w ∉ ⋃ m, ⋂ k, E m k} = 0; simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  filter_upwards [hgood] with w hw t
  by_contra! hn
  let S : WithTop NNReal := ⨆ n, T n w
  have hSt : S ≤ (t : WithTop NNReal) := iSup_le hn
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp
    (ne_of_lt (hSt.trans_lt (WithTop.coe_lt_top t)))
  have hSu : ∀ n, T n w ≤ (u : WithTop NNReal) := fun n => (le_iSup (fun n => T n w) n).trans_eq hu.symm
  have hex : ∃ m, (u : WithTop NNReal) ≤ T m w + (d : WithTop NNReal) := by
    by_cases h : u ≤ d
    · refine ⟨0,(WithTop.coe_le_coe.mpr h).trans ?_⟩
      simpa only [zero_add] using
        add_le_add_left (show (0 : WithTop NNReal) ≤ T 0 w from bot_le) (d : WithTop NNReal)
    · have hlt : ((u-d : NNReal) : WithTop NNReal) < S := by
        rw [← hu,WithTop.coe_lt_coe]
        exact tsub_lt_self ((show 0 ≤ d from zero_le).trans_lt (lt_of_not_ge h)) hd
      obtain ⟨m,hm⟩ := lt_iSup_iff.mp hlt
      refine ⟨m,?_⟩
      have he : (u : WithTop NNReal) = ((u-d : NNReal) : WithTop NNReal) + (d : WithTop NNReal) := by
        rw [← WithTop.coe_add,tsub_add_cancel_of_le (le_of_lt (lt_of_not_ge h))]
      rw [he]
      exact add_le_add_left hm.le _
  obtain ⟨m,hm⟩ := hex
  apply hw
  refine mem_iUnion.mpr ⟨m,mem_iInter.mpr fun k => ?_⟩
  exact ⟨ne_of_lt ((hSu (m+k)).trans_lt (WithTop.coe_lt_top u)),(hSu (m+k)).trans hm⟩
