-- Prove2me | solution 1 for ArrowDebreu.ThmII.theorem_II
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-08T15:46:41.78423+00:00
-- url     : https://prove2.me/submissions/ce81a377-ab26-44a2-8075-9879797cacbd

import Mathlib
import Definitions.hex_f9.hex_8a.Def_ArrowDebreu_Shared_Economy
import Definitions.hex_58.hex_f7.Def_ArrowDebreu_Shared_IsCompetitiveEquilibrium
import Definitions.hex_ef.hex_9d.Def_ArrowDebreu_ThmII_AssumptionsII
import Definitions.hex_a8.hex_f2.Def_ArrowDebreu_Shared_AbstractEconomy
import Definitions.hex_d0.hex_56.Def_ArrowDebreu_ThmII_economyEeps
import Theorems.hex_e4.hex_23.Thm_ArrowDebreu_ThmII_exists_eps_price_floor_slack
import Theorems.hex_3b.hex_6b.Thm_ArrowDebreu_ThmII_competitive_of_price_floor_slack

open ArrowDebreu.Shared

theorem solution {l m n : ℕ} (E : Economy l m n) (hE : ArrowDebreu.ThmII.AssumptionsII E) :
    ∃ (x : Fin m → Fin l → ℝ) (y : Fin n → Fin l → ℝ) (p : Fin l → ℝ),
      IsCompetitiveEquilibrium E x y p := by
  obtain ⟨ε, hε, hε', a, ha, hslack⟩ :=
    ArrowDebreu.ThmII.exists_eps_price_floor_slack E hE
  exact ⟨ArrowDebreu.ThmII.consOf a, ArrowDebreu.ThmII.prodOf a, ArrowDebreu.ThmII.priceOf a,
    ArrowDebreu.ThmII.competitive_of_price_floor_slack E hE.toAssumptionsIIexceptV
      ε hε hε' a ha hslack⟩
