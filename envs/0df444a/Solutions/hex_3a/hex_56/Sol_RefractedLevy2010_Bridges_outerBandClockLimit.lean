-- Prove2me | solution 1 for RefractedLevy2010.Bridges.outerBandClockLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:57.694178+00:00
-- url     : https://prove2.me/submissions/05781bef-a401-44ca-94db-60f6345cff26

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_04.hex_92.Thm_RefractedLevy2010_Bridges_strictClockOuterContinuity

open Set Filter RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (l a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n,0≤ε n) (hA : Antitone ε) (hL : Tendsto ε atTop (𝓝 0)) :
    ∀ ω,Tendsto (fun n => min (lower U (l-ε n) ω) (upper U (a+ε n) ω)) atTop
      (𝓝 (min (lower U l ω) (upper U a ω))) := by
  intro ω
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Bridges.strictClockOuterContinuity U ω l a ε hε hA hL
  exact ((h₃ ▸ tendsto_atTop_iInf h₁) : Tendsto (fun n => lower U (l-ε n) ω)
    atTop (𝓝 (lower U l ω))).min ((h₄ ▸ tendsto_atTop_iInf h₂) :
      Tendsto (fun n => upper U (a+ε n) ω) atTop (𝓝 (upper U a ω)))
