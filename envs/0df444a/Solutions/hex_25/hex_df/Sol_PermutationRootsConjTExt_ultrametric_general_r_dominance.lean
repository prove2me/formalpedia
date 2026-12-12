-- Prove2me | solution 1 for PermutationRootsConjTExt.ultrametric_general_r_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:13:32.773762+00:00
-- url     : https://prove2.me/submissions/0e972fd3-9e1e-4c83-a405-c87bc20cf35a

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1
import Theorems.hex_0c.hex_38.Thm_PermutationRootsConjTExt_ultrametric_strict_dominance_gap

open PermutationRootsConjTExt

theorem solution
    (v M j fM fPrev fj dM vTr vrf : Nat)
    (hstep : fM = fPrev + dM)
    (hmono : fj ≤ fPrev)
    (hj : j + 1 ≤ M)
    (hrem : vTr < vrf + (v + 1) + dM) :
    vTr + ((v + 1) * j + fj) < vrf + ((v + 1) * M + fM) := by
  have hgap := ultrametric_strict_dominance_gap v M j fM fPrev fj dM hstep hmono hj
  omega
