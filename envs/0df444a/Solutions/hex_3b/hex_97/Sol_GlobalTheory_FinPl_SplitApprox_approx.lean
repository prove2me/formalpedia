-- Prove2me | solution 1 for GlobalTheory.FinPl.SplitApprox.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:25:46.00242+00:00
-- url     : https://prove2.me/submissions/f0db0cd2-8d83-4805-b8f2-f432a0c00a21

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_9a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnifUnit
import Theorems.hex_7b.hex_4a.Thm_GlobalTheory_FinPl_SplitApprox_cA_tmul
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_FinPl_SplitApprox_finPart_tmul
import Theorems.hex_28.hex_99.Thm_GlobalTheory_FinPl_SplitApprox_approx_gen
import Theorems.hex_d8.hex_41.Thm_GlobalTheory_FinPl_SplitApprox_tmul_mem
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SplitApprox
variable {D : D7}
namespace GlobalTheory.FinPl.SplitApprox
theorem _root_.solution (N : ℕ) (hN : 0 < N) (z : AE D) : ∃ c : D.host.E, ∃ A ∈ intAE D, ∃ A' ∈ intAE D,
    finPart D (z - incA D c) = N * A ∧ finPart D (cA D z - incA D (star c)) = N * A' :=
  approx_gen (F := D.host.F) (sndA D.host.F) (starRingEnd D.host.E) (finPart D) (cA D) finPart_tmul (map_one _) cA_tmul
    (intAf D.host.F) (intAE D) (fun _ hb _ hx => tmul_mem hb hx)
    (fun x => ((IsFractionRing.isAlgebraic_iff ℤ ℚ D.host.E).2
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple) N
    (GlobalTheory.AdLat.strong_approximation_mod_nat D.host.F N hN).1 z
end GlobalTheory.FinPl.SplitApprox
