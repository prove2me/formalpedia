-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:00:19.138674+00:00
-- url     : https://prove2.me/submissions/837a0c6b-3aff-4174-9989-e5a4fbd7ff0a

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_bf.hex_44.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_add_left
import Theorems.hex_99.hex_94.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_comm
import Theorems.hex_6a.hex_3e.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_da.hex_88.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_sub_left

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r)
    (s : Fin d) :
    (normSqFin a - normSqFin c) * b s = 0 := by
  have hdiff : normSqFin a - normSqFin c = dotFin (fun r => a r + c r) (fun r => a r - c r) := by
    unfold normSqFin
    rw [dotFin_add_left, dotFin_comm a (fun r => a r - c r), dotFin_comm c (fun r => a r - c r)]
    rw [dotFin_sub_left, dotFin_sub_left, dotFin_comm c a]
    omega
  rw [hdiff]
  have hmul : dotFin (fun r => a r + c r) (fun r => a r - c r) * b s =
      dotFin (fun r => a r + c r) (fun r => (a r - c r) * b s) := by
    rw [Int.mul_comm, dotFin_comm, ← dotFin_scale_left, dotFin_comm]
    congr 1
    funext r
    exact Int.mul_comm (b s) (a r - c r)
  rw [hmul]
  have hsub : (fun r => (a r - c r) * b s) = (fun r => (a s - c s) * b r) := by
    funext r; exact hcomm r s
  rw [hsub, dotFin_comm, dotFin_scale_left, dotFin_comm, horth, Int.mul_zero]
