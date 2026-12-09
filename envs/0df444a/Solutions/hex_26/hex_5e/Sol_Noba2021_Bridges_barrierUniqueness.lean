-- Prove2me | solution 1 for Noba2021.Bridges.barrierUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:28:03.754834+00:00
-- url     : https://prove2.me/submissions/99e03c0b-be4f-4301-bbd7-da3b4abea42f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_12.hex_df.Thm_Noba2021_Bridges_stieltjesRegulatorPairUnique
import Mathlib.Tactic
open Noba2021 MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ) (ha : 0 ≤ a)
    (π ρ : Policy Ω) (hπ : IsBarrier M a x π) (hρ : IsBarrier M a x ρ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = ρ.L t ω ∧ π.R t ω = ρ.R t ω := by
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2] with ω p q rp rq
  let Y : ℝ≥0 → ℝ := fun t => x + M.X t ω
  obtain ⟨U,L,hU0,hL0,hUL,hb,hUs,hLs,hm⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Y _ _ a ha p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨U',L',hU0',hL0',hUL',hb',hUs',hLs',hm'⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Y _ _ a ha q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2 rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  obtain ⟨hU,hL⟩ := Noba2021.Bridges.stieltjesRegulatorPairUnique
    (fun s => if s < 0 then 0 else Y s.toNNReal) a U L U' L'
    hU0 hL0 hU0' hL0' hb hb' hUs hLs hUs' hLs' hm hm'
  intro t
  exact ⟨(hUL t).1.symm.trans (hU ▸ (hUL' t).1),
    (hUL t).2.symm.trans (hL ▸ (hUL' t).2)⟩
