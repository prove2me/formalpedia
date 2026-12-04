-- Prove2me | solution 1 for PNPMission.xsat_ratio_sat
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:06.532567+00:00
-- url     : https://prove2.me/submissions/14dcc107-111d-46ac-b38c-15411aabf264

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_98.hex_b7.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((2 * m : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    (2 * ρ - 1) * (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by
  have he : (xsatVal Ψ σ : ℚ) = (m : ℚ) + (xorVal Ψ σ : ℚ) := by
    exact_mod_cast PNPMission.xsat_value Ψ σ
  push_cast at h
  linarith
