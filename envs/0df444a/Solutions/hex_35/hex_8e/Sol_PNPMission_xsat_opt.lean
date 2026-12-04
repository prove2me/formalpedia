-- Prove2me | solution 1 for PNPMission.xsat_opt
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:49.729216+00:00
-- url     : https://prove2.me/submissions/edc62241-e012-4640-8490-bf4c0a60f817

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_98.hex_b7.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ} (ho : XorOpt Ψ o) :
    XsatOpt Ψ (m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    exact ⟨σ, by rw [PNPMission.xsat_value, hσ]⟩
  · rintro _ ⟨σ, rfl⟩
    have h : xorVal Ψ σ ≤ o := ho.2 ⟨σ, rfl⟩
    rw [PNPMission.xsat_value]
    omega
