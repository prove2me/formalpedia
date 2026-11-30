-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.mem_homogeneousExponentsOneBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:12:14.67313+00:00
-- url     : https://prove2.me/submissions/af2aacc5-06a6-48c2-9235-5dd82884152f

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution {n : ℕ} {m : Unit × Fin d →₀ ℕ} : m ∈ deg1 d n ↔ ∑ i, m ((), i) = n := by
  simp [deg1, Finset.mem_finsuppAntidiag, Fintype.sum_prod_type]
end UpperTheory.V.Z.Sym.Wt
