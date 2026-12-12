-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:57:14.820549+00:00
-- url     : https://prove2.me/submissions/384f280e-bbbe-4239-b571-4162190fbaa2

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_33.hex_fc.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_add_left
import Theorems.hex_fe.hex_a4.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_comm
import Theorems.hex_88.hex_b0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_39.hex_0c.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_sub_left

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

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
