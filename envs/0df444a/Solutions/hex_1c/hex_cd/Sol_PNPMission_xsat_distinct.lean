-- Prove2me | solution 1 for PNPMission.xsat_distinct
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:42.311137+00:00
-- url     : https://prove2.me/submissions/180fd8f5-54ab-4a11-986f-7782f8729ec2

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (hΨ : ∀ i, Distinct (Ψ i)) :
    ∀ i, ∀ cl ∈ xsatGadgetClauses (Ψ i), Distinct cl := by
  intro i cl hcl
  simp only [xsatGadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact hΨ i
  · exact hΨ i
