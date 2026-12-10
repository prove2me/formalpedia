-- Prove2me | solution 1 for Mata2024.theorem3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:49:57.92848+00:00
-- url     : https://prove2.me/submissions/64868218-34c5-4c96-a678-ddc2ea015da1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_69.hex_ef.Thm_Mata2024_lemma3_8
import Theorems.hex_5e.hex_bd.Thm_Mata2024_lemma3_2
import Theorems.hex_79.hex_22.Thm_Mata2024_lemma2_1

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let b := candidate M (q+r) r β w;
    Eligible M b ∧ ∀ x ≥ 0,
      Admissible M (q+r) x (barrier M b x) ∧
      terminalOpt M q r β x w = terminalValue M q r β x w (barrier M b x) ∧
      terminalOpt M q r β x w = (barrierValue M q r β b x w : EReal) := by
  dsimp only
  let b := candidate M (q+r) r β w
  let f := fun x => barrierValue M q r β b x w
  have hb : Eligible M b := (Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw).2.2.1
  obtain ⟨d,e,hf,hf2,hs,hi,hbEq,hout⟩ :=
    Mata2024.lemma3_8 P F M hM q r β hq hr hβ w hw hreg
  have hg (x : ℝ) (hx : 0 < x) :
      Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0 := by
    refine ⟨hi x hx,?_⟩
    by_cases hxb : x ≤ b
    · exact (hbEq x ⟨hx,hxb⟩).le
    · exact (hout x (lt_of_not_ge hxb)).2.2
  have hUpper := Mata2024.lemma3_2 P F M hM q r β hq hr hβ w hw f d e hf hf2 hs hg
  refine ⟨hb,fun x _ => ?_⟩
  obtain ⟨hπ,_,_,hv⟩ := Mata2024.lemma2_1 P F M hM q r β hq hr hβ w hw b x hb
  have hLower : terminalValue M q r β x w (barrier M b x) ≤ terminalOpt M q r β x w :=
    le_iSup (fun π : {π : Policy Ω // Admissible M (q+r) x π} =>
      terminalValue M q r β x w π.1) ⟨barrier M b x,hπ⟩
  have hEq : terminalOpt M q r β x w = (f x : EReal) :=
    le_antisymm (hUpper x) (by rwa [← hv])
  exact ⟨hπ,hEq.trans hv.symm,hEq⟩
