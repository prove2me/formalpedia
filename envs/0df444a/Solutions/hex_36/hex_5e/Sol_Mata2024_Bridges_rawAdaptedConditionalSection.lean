-- Prove2me | solution 1 for Mata2024.Bridges.rawAdaptedConditionalSection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:00:45.023468+00:00
-- url     : https://prove2.me/submissions/f9d7f266-9bb2-43dd-9bde-0b35370c22c1

import Theorems.hex_43.hex_2d.Thm_Mata2024_Bridges_rawHeadTailObservation
import Theorems.hex_e6.hex_eb.Thm_Mata2024_Bridges_rawObservedPolicyVersion
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Theorems.hex_78.hex_48.Thm_Mata2024_Bridges_adaptedObservedTailSection
import Theorems.hex_f0.hex_a6.Thm_Mata2024_Bridges_adaptedMAPVersionCongruence
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A)
    (hC : ∀ᵐ ω ∂S.Pmap i, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) (Ξ₀ Ξ₁ : Ω→U)
    (hVis : ∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ₁ ω) = (S.X (S.hold 0 ω+t) ω-
        (S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω),S.H (S.hold 0 ω+t) ω))
    (off : (ℝ≥0×(ℝ≥0→ℝ)×ℝ) → ℝ) (hmOff : Measurable off) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ B : ℝ≥0×(C×U)→ℝ, Measurable B ∧
      (∀ h : C, Adapted (S.Fmap j) (fun t ω => B (t,h,Ξ₀ ω))) ∧
      ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        B (t,H ω,Ξ₁ ω) = A (S.hold 0 ω+t) ω-off (H ω) := by
  dsimp only
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  obtain ⟨Yev,hmY,hYe,O,hmO,hO⟩ := Mata2024.Bridges.rawHeadTailObservation i V hV
  obtain ⟨G,hmG,W,hmW,hW,hRepr⟩ := Mata2024.Bridges.rawObservedPolicyVersion S hS i A hA hC O hmO
  let B (z : ℝ≥0×(C×U)) := W (z.2.1.1+z.1,z.2)-off z.2.1
  have hmB : Measurable B :=
    (hmW.comp (((measurable_fst.comp (measurable_fst.comp measurable_snd)).add measurable_fst).prodMk measurable_snd)).sub
      (hmOff.comp (measurable_fst.comp measurable_snd))
  refine ⟨B,hmB,?_,?_⟩
  · intro h
    let T := h.1
    let Y (t : ℝ≥0) := Yev (t,h.2.1)
    let m := h.2.2
    let O₀ (s : ℝ≥0) (ω : Ω) := if s<T then (Y s,i)
      else (Y T+m+S.X (s-T) ω,S.H (s-T) ω)
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let u (n : ℕ) (t : ℝ≥0) := d n (C₀ n (T+t))
    let S₀ (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun n => G (u n t) (fun s => O₀ s.val ω))-off h
    have hmS₀ : Adapted (S.Fmap j) S₀ :=
      Mata2024.Bridges.adaptedObservedTailSection S hS i j T Y m (off h) G hmG
    apply Mata2024.Bridges.adaptedMAPVersionCongruence S hS j S₀ _ hmS₀
    intro t
    filter_upwards [hVis] with ω ho
    have E (s : ℝ≥0) : O (s,h,Ξ₀ ω) = O₀ s ω := by
      have hh := hO T h.2.1 m (Ξ₀ ω) s
      simpa only [O₀,Y,ho] using hh
    change S₀ t ω = W (T+t,h,Ξ₀ ω)-off h
    rw [hW]
    simp only [S₀,u,d,C₀,E]
  · have H₀ := hS
    obtain ⟨_,_,_,_,_,_,_,_,hD,_,_,_,_⟩ := H₀
    filter_upwards [hRepr,hShift,Mata2024.Bridges.switchFirstLegObservation S hS i,hD i]
      with ω hA' hTail hFirst hCd
    intro hj t
    let T := S.hold 0 ω
    let Y := S.driver (0,i) ω
    let m := S.mark (0,i,j) ω
    have E (s : ℝ≥0) : O (s,H ω,Ξ₁ ω) = (S.X s ω,S.H s ω) := by
      have hY (s : ℝ≥0) : Yev (s,Y) = Y s := hYe Y (fun s => ((hCd 0 i).2 s).1) s
      have hh := hO T Y m (Ξ₁ ω) s
      simp only [hY] at hh
      change O (s,H ω,Ξ₁ ω) = _ at hh
      by_cases hs : s < T
      · rw [hh,if_pos hs]
        exact (hFirst s hs).symm
      · have ht : T+(s-T) = s := add_tsub_cancel_of_le (le_of_not_gt hs)
        have h := hTail hj (s-T)
        rw [show (S.hold 0 ω)+(s-T)=s from ht] at h
        rw [hh,if_neg hs,h]
        congr 1
        dsimp [Y,T,m]
        ring
    change W (T+t,H ω,Ξ₁ ω)-off (H ω) = _
    rw [hA' (H ω,Ξ₁ ω) E]
