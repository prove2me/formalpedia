-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.first_difference_eq_range_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:06.62959+00:00
-- url     : https://prove2.me/submissions/a7d26fb8-8e8a-42ce-a964-5e32b82c9132

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ColRows_LastSideProof_ext_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof
namespace GlobalTheory.ColRows.LastSideProof
theorem _root_.solution {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) :
    Br.d0 hN lam sg = ∑ i ∈ Finset.range n, (ext sg i - ext lam (i + 1)) := by
  rw [Br.d0, ← Fin.sum_univ_eq_sum_range (fun i => ext sg i - ext lam (i + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Br.aBr, ← ext_of sg i, ← ext_of lam]
  rfl
end GlobalTheory.ColRows.LastSideProof
