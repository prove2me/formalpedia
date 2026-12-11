-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierAdaptedExistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:16.720096+00:00
-- url     : https://prove2.me/submissions/faf3f0df-364d-485f-8279-4d57f7c4133a

import Theorems.hex_98.hex_d8.Thm_Mata2024_Bridges_switchCanonicalPathwiseBarrier
import Theorems.hex_54.hex_18.Thm_Mata2024_Bridges_switchAdaptedUpperBand
import Theorems.hex_68.hex_fe.Thm_Mata2024_Bridges_switchAdaptedCadlagModification
import Theorems.hex_aa.hex_85.Thm_Mata2024_Bridges_switchObservableForecast
import Theorems.hex_bb.hex_03.Thm_Mata2024_Bridges_switchActualForecastAgreement
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_9a.hex_7c.Thm_Mata2024_Bridges_completedMAPEventCongruence
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b) :
    ∃ π : Policy Ω, IsSwitchBarrier S i b x π := by
  classical
  let Good (ω : Ω) (L R : StieltjesFunction ℝ) : Prop :=
      let τ (n : ℕ) := (epoch S n ω : ℝ)
      let d (n : ℕ) := τ (n+1)-τ n
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
      let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
      (∀ t < 0, L t = 0) ∧ (∀ t < 0, R t = 0) ∧
        (∀ t ≥ 0, x+S.X t.toNNReal ω-L t+R t ∈ Icc 0 (b (S.H t.toNNReal ω))) ∧
        L.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = b (S.H t.toNNReal ω)}ᶜ = 0 ∧
        R.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = 0}ᶜ = 0 ∧
        L.measure ⟂ₘ R.measure ∧
        ∀ t : ℝ≥0, let n := segmentIndex S t ω
          L (t : ℝ) = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n) ∧
          R (t : ℝ) = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n)
  have H : ∀ᵐ ω ∂S.Pmap i, ∃ L R, Good ω L R :=
    Mata2024.Bridges.switchCanonicalPathwiseBarrier S hS i x b hb
  let zeroS : StieltjesFunction ℝ := ⟨fun _ => 0,monotone_const,fun _ => continuousWithinAt_const⟩
  have H' (ω : Ω) : ∃ L R, (∃ U V, Good ω U V) → Good ω L R := by
    by_cases h : ∃ U V, Good ω U V
    · obtain ⟨L,R,hLR⟩ := h
      exact ⟨L,R,fun _ => hLR⟩
    · exact ⟨zeroS,zeroS,fun g => (h g).elim⟩
  choose L R hLR using H'
  let π : Policy Ω := ⟨fun t ω => L ω (t : ℝ),fun t ω => R ω (t : ℝ)⟩
  have hGood : ∀ᵐ ω ∂S.Pmap i, Good ω (L ω) (R ω) :=
    H.mono (fun ω hw => hLR ω hw)
  obtain ⟨Z,hZa,_,hZc,hZX⟩ := Mata2024.Bridges.switchAdaptedCadlagModification S hS i
  obtain ⟨B,hBa,hBc,hBK,hBX⟩ := Mata2024.Bridges.switchAdaptedUpperBand S hS i b
  let forecastL (t : ℝ≥0) (ω : Ω) : ℝ :=
    let τ (n : ℕ) (ω : Ω) := min t (epoch S n ω)
    let T (n : ℕ) (ω : Ω) := τ (n+1) ω-τ n ω
    let W (n : ℕ) (ω : Ω) (s : ℝ≥0) := Z (min t (τ n ω+s)) ω-Z (τ n ω) ω
    let b (n : ℕ) (ω : Ω) := B (τ n ω) ω
    let y (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ) := if s < 0 then 0 else z+W n ω s.toNNReal
    let C₁ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Lst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s+W n ω s)/2+max z 0
    let C₂ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Rst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s-W n ω s)/2+max (-z) 0
    let l (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₁ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let r (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₂ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let δ (n : ℕ) (ω : Ω) := Z (τ (n+1) ω) ω-Z (τ n ω) ω
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j a => a+δ j ω-l j a ω+r j a ω) n
    let n := segmentIndex S t ω
    (∑ j ∈ Finset.range n,l j (z j ω) ω)+C₁ n (z n ω) ω (t-τ n ω)
  let forecastR (t : ℝ≥0) (ω : Ω) : ℝ :=
    let τ (n : ℕ) (ω : Ω) := min t (epoch S n ω)
    let T (n : ℕ) (ω : Ω) := τ (n+1) ω-τ n ω
    let W (n : ℕ) (ω : Ω) (s : ℝ≥0) := Z (min t (τ n ω+s)) ω-Z (τ n ω) ω
    let b (n : ℕ) (ω : Ω) := B (τ n ω) ω
    let y (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ) := if s < 0 then 0 else z+W n ω s.toNNReal
    let C₁ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Lst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s+W n ω s)/2+max z 0
    let C₂ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Rst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s-W n ω s)/2+max (-z) 0
    let l (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₁ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let r (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₂ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let δ (n : ℕ) (ω : Ω) := Z (τ (n+1) ω) ω-Z (τ n ω) ω
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j a => a+δ j ω-l j a ω+r j a ω) n
    let n := segmentIndex S t ω
    (∑ j ∈ Finset.range n,r j (z j ω) ω)+C₂ n (z n ω) ω (t-τ n ω)
  have hMF (t : ℝ≥0) :
      Measurable[S.Fmap i t] (forecastL t) ∧ Measurable[S.Fmap i t] (forecastR t) :=
    Mata2024.Bridges.switchObservableForecast S hS i x t Z B hZa hBa hZc hBc
      (range b) (finite_range _) hBK
  have hEq (t : ℝ≥0) : ∀ᵐ ω ∂S.Pmap i,
      π.L t ω = forecastL t ω ∧ π.R t ω = forecastR t ω := by
    filter_upwards [hGood,Mata2024.Bridges.switchEpochBracket S hS i,
      Mata2024.Bridges.switchActualForecastAgreement S hS i x t b hb Z B hZX hBX] with ω hw hE hEq
    have H := hw.2.2.2.2.2.2 t
    have hd (j : ℕ) : ((epoch S (j+1) ω : ℝ) - (epoch S j ω : ℝ)) = (S.hold j ω : ℝ) := by
      have hh : epoch S (j+1) ω = epoch S j ω+S.hold j ω := Finset.sum_range_succ _ _
      rw [hh,NNReal.coe_add,add_comm,add_sub_cancel_right]
    have hAge : ((t : ℝ)-(epoch S (segmentIndex S t ω) ω : ℝ)).toNNReal =
        t-epoch S (segmentIndex S t ω) ω := by
      have hh := ((hE.2.2.2.2 t (segmentIndex S t ω)).mp rfl).1
      rw [← NNReal.coe_inj,Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hh)),NNReal.coe_sub hh]
    dsimp only [Good] at H
    simp_rw [hd,hAge,Real.toNNReal_coe,add_assoc] at H
    exact ⟨H.1.trans hEq.1,H.2.trans hEq.2⟩
  have hl (t : ℝ≥0) : Measurable[S.Fmap i t] (π.L t) := by
    intro U hU
    exact Mata2024.Bridges.completedMAPEventCongruence S hS i t _ _ ((hMF t).1 hU)
      ((hEq t).mono (fun ω hw => by simp only [mem_preimage,hw.1]))
  have hr (t : ℝ≥0) : Measurable[S.Fmap i t] (π.R t) := by
    intro U hU
    exact Mata2024.Bridges.completedMAPEventCongruence S hS i t _ _ ((hMF t).2 hU)
      ((hEq t).mono (fun ω hw => by simp only [mem_preimage,hw.2]))
  have hrc (U : StieltjesFunction ℝ) (t : ℝ≥0) :
      ContinuousWithinAt (fun s : ℝ≥0 => U (s : ℝ)) (Ici t) t :=
    (U.right_continuous (t : ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun _ hs => by exact_mod_cast hs)
  refine ⟨π,⟨hl,hr,?_⟩,?_⟩
  · filter_upwards [hGood] with ω ho
    have h0 (U : StieltjesFunction ℝ) (hU : ∀ t < 0, U t = 0) : 0 ≤ U 0 :=
      by
        have HH := U.mono (show (-1:ℝ) ≤ 0 by norm_num)
        rw [hU (-1) (by norm_num)] at HH
        exact HH
    exact ⟨(L ω).mono.comp NNReal.coe_mono,(R ω).mono.comp NNReal.coe_mono,h0 _ ho.1,
      h0 _ ho.2.1,hrc _,hrc _⟩
  · filter_upwards [hGood] with ω ho
    have hLm : pathMeasure (fun t => π.L t ω) = (L ω).measure :=
      (Noba2021.Bridges.atomStieltjesBridge (L ω) ho.1).1
    have hRm : pathMeasure (fun t => π.R t ω) = (R ω).measure :=
      (Noba2021.Bridges.atomStieltjesBridge (R ω) ho.2.1).1
    have hPath (t : ℝ) (ht : 0 ≤ t) :
        switchReserve S x π t.toNNReal ω = x+S.X t.toNNReal ω-L ω t+R ω t := by
      simp only [switchReserve,π,Real.coe_toNNReal t ht]
    have hu : {t : ℝ | 0 ≤ t ∧ switchReserve S x π t.toNNReal ω = b (S.H t.toNNReal ω)} =
        {t : ℝ | 0 ≤ t ∧ x+S.X t.toNNReal ω-L ω t+R ω t = b (S.H t.toNNReal ω)} := by
      ext t
      constructor <;> rintro ⟨ht,hv⟩ <;> exact ⟨ht,by simpa only [hPath t ht] using hv⟩
    have hd : {t : ℝ | 0 ≤ t ∧ switchReserve S x π t.toNNReal ω = 0} =
        {t : ℝ | 0 ≤ t ∧ x+S.X t.toNNReal ω-L ω t+R ω t = 0} := by
      ext t
      constructor <;> rintro ⟨ht,hv⟩ <;> exact ⟨ht,by simpa only [hPath t ht] using hv⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro t
      have H := ho.2.2.1 (t : ℝ) t.coe_nonneg
      simpa only [Real.toNNReal_coe,switchReserve,π] using H
    · rw [hu,hLm]
      exact ho.2.2.2.1
    · rw [hd,hRm]
      exact ho.2.2.2.2.1
    · rw [hLm,hRm]
      exact ho.2.2.2.2.2.1
