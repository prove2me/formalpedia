-- Prove2me | solution 1 for Erdos1056.erdos_1056_k15
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:19:13.701425+00:00
-- url     : https://prove2.me/submissions/64827f25-1386-4aff-a064-ecffd1af398e

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_af.hex_87.Thm_Erdos1056_prime_p
import Theorems.hex_7c.hex_41.Thm_Erdos1056_witness_k15

open Finset

theorem solution :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (15 + 1) → ℕ) (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  exact ⟨34614961, Erdos1056.prime_p, ![45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462], Fin.strictMono_iff_lt_succ.2 (by decide), Erdos1056.witness_k15⟩
