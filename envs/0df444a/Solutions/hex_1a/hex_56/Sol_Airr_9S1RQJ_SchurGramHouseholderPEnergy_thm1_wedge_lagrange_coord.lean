-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:01:04.751089+00:00
-- url     : https://prove2.me/submissions/99482811-e84b-4d44-bb06-5311236cc4b0

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_bf.hex_44.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_add_left
import Theorems.hex_99.hex_94.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_comm
import Theorems.hex_6a.hex_3e.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_da.hex_88.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_sub_left

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution {d : Nat} (a b c : Fin d → Int) (s : Fin d) :
    (normSqFin a - normSqFin c) * b s - dotFin (fun r => a r + c r) b * (a s - c s) =
    dotFin (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s)) := by
  have hdiff : normSqFin a - normSqFin c = dotFin (fun r => a r + c r) (fun r => a r - c r) := by
    unfold normSqFin
    rw [dotFin_add_left, dotFin_comm a (fun r => a r - c r), dotFin_comm c (fun r => a r - c r)]
    rw [dotFin_sub_left, dotFin_sub_left, dotFin_comm c a]
    omega
  rw [hdiff]
  rw [dotFin_comm (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s))]
  rw [dotFin_sub_left]
  have h1 : dotFin (fun r => (a r - c r) * b s) (fun r => a r + c r) =
      dotFin (fun r => a r + c r) (fun r => a r - c r) * b s := by
    have : (fun r => (a r - c r) * b s) = (fun r => b s * (a r - c r)) := by
      funext r; exact Int.mul_comm _ _
    rw [this, dotFin_scale_left, dotFin_comm, Int.mul_comm]
  have h2 : dotFin (fun r => b r * (a s - c s)) (fun r => a r + c r) =
      dotFin (fun r => a r + c r) b * (a s - c s) := by
    have : (fun r => b r * (a s - c s)) = (fun r => (a s - c s) * b r) := by
      funext r; exact Int.mul_comm _ _
    rw [this, dotFin_scale_left, dotFin_comm, Int.mul_comm]
  rw [h1, h2]
