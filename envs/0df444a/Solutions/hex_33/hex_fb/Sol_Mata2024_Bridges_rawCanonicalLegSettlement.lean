-- Prove2me | solution 1 for Mata2024.Bridges.rawCanonicalLegSettlement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:12.333415+00:00
-- url     : https://prove2.me/submissions/d6febfb4-684c-4553-9de7-4c9d039278eb

import Theorems.hex_ba.hex_14.Thm_Mata2024_Bridges_rawCanonicalLegCash
import Theorems.hex_64.hex_ef.Thm_Mata2024_Bridges_rawObservedLeftLimit
import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Theorems.hex_a6.hex_60.Thm_Mata2024_Bridges_stoppedRegulatorDiscountRawVersion
import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem solution (b q : ℝ) (hq : 0 < q) :
    let U := ℝ×(ℝ≥0→ℝ)
    ∃ B : ℝ≥0×U → ℝ, ∃ L R : ℝ≥0×U → ℝ≥0∞, Measurable B ∧ Measurable L ∧ Measurable R ∧
      ∀ (x : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b then Lst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max x 0
        let r (s : ℝ≥0) := if 0 < b then Rst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-x) 0
        B (T,x,Y) = x+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ) ∧
        L (T,x,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure l) ∧
        R (T,x,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure r) := by
  dsimp only
  let U := ℝ×(ℝ≥0→ℝ)
  obtain ⟨l,r,hml,hmr,hC⟩ := Mata2024.Bridges.rawCanonicalLegCash b
  obtain ⟨lleft,hmℓ,hℓ⟩ := Mata2024.Bridges.rawObservedLeftLimit l hml
  obtain ⟨rleft,hmρ,hρ⟩ := Mata2024.Bridges.rawObservedLeftLimit r hmr
  obtain ⟨Yev,hmY,hYe⟩ := Mata2024.Bridges.rawPathEvaluation
  obtain ⟨ldisc,hdl,hl⟩ := Mata2024.Bridges.stoppedRegulatorDiscountRawVersion l hml q hq
  obtain ⟨rdisc,hdr,hr⟩ := Mata2024.Bridges.stoppedRegulatorDiscountRawVersion r hmr q hq
  let B (p : ℝ≥0×U) := p.2.1+Yev (p.1,p.2.2)-lleft (p.1,p.2)+rleft (p.1,p.2)
  let L (p : ℝ≥0×U) := ldisc (p.2,(p.1:ℝ))
  let R (p : ℝ≥0×U) := rdisc (p.2,(p.1:ℝ))
  have hmD : Measurable (fun p : ℝ≥0×U => ((p.1:ℝ),p.2)) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  have hmD' : Measurable (fun p : ℝ≥0×U => (p.2,(p.1:ℝ))) :=
    measurable_snd.prodMk (measurable_coe_nnreal_real.comp measurable_fst)
  have hmB : Measurable B :=
    (((measurable_fst.comp measurable_snd).add
      (hmY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).sub
        (hmℓ.comp hmD)).add (hmρ.comp hmD)
  refine ⟨B,L,R,hmB,hdl.comp hmD',hdr.comp hmD',?_⟩
  intro x Y hY0 hY hb T hT
  let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
  let A (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ)
    else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0
  let C (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ)
    else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0
  obtain ⟨S,T',hS0,hT0,hSC,_,_,_,_⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hY0 hY b x hb
  have heA (t : ℝ≥0) : l (t,x,Y) = A t := (hC x Y hY t).1
  have heC (t : ℝ≥0) : r (t,x,Y) = C t := (hC x Y hY t).2
  have hS (t : ℝ≥0) : S t = A t := (hSC t).1
  have hC' (t : ℝ≥0) : T' t = C t := (hSC t).2
  have hcon (Z : StieltjesFunction ℝ) (V : ℝ≥0 → ℝ) (hV : ∀ t : ℝ≥0, Z t = V t)
      (hZ : ∀ t < 0,Z t = 0) :
      Monotone V ∧ 0 ≤ V 0 ∧ (∀ t, ContinuousWithinAt V (Ici t) t) ∧
      leftLim (fun s : ℝ => V s.toNNReal) (T:ℝ) = leftLim Z (T:ℝ) := by
    have hc : ∀ t, ContinuousWithinAt V (Ici t) t := by
      have heq : V = fun s : ℝ≥0 => Z s := funext (fun s => (hV s).symm)
      rw [heq]
      intro t
      exact (Z.right_continuous t).comp
        NNReal.continuous_coe.continuousWithinAt (fun s hs => by exact_mod_cast hs)
    have hZpos : 0 ≤ Z 0 := by
      have H : Z (-1) ≤ Z 0 := Z.mono (by norm_num : (-1:ℝ) ≤ 0)
      rw [hZ (-1) (by norm_num)] at H
      exact H
    have hpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have he : ∀ᶠ s in 𝓝[<] (T:ℝ), 0 ≤ s := mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hpos)
    refine ⟨fun s t hst => by rw [← hV s,← hV t]; exact Z.mono (by exact_mod_cast hst),
      by simpa only [← hV,NNReal.coe_zero] using hZpos,hc,leftLim_eq_of_tendsto ?_⟩
    refine (Z.mono.tendsto_leftLim (T:ℝ)).congr' (he.mono (fun s hs => ?_))
    have hh := hV s.toNNReal
    rwa [Real.coe_toNNReal _ hs] at hh
  have hA := hcon S A hS hS0
  have hC₀ := hcon T' C hC' hT0
  refine ⟨?_,hl (x,Y) A (fun t => (heA t).symm) hA.1 hA.2.1 hA.2.2.1 T T.coe_nonneg,
    hr (x,Y) C (fun t => (heC t).symm) hC₀.1 hC₀.2.1 hC₀.2.2.1 T T.coe_nonneg⟩
  change x+Yev (T,Y)-lleft (T,x,Y)+rleft (T,x,Y) = _
  rw [hYe Y (fun t => (hY t).1),hℓ (x,Y) S (fun t => (hS t).trans (heA t).symm) hS0,
    hρ (x,Y) T' (fun t => (hC' t).trans (heC t).symm) hT0]
  change _ = x+Y T-leftLim (fun s : ℝ => A s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => C s.toNNReal) (T:ℝ)
  rw [hA.2.2.2,hC₀.2.2.2]
