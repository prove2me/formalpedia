-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Wt.glue_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:31.188962+00:00
-- url     : https://prove2.me/submissions/f34c18d9-c398-4250-9e49-ad07d61388b7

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
theorem solution (μ : K → (Unit × Fin d →₀ ℕ)) (k : K) (i : Fin d) : glue μ (k, i) = μ k ((), i) := by 
  rfl
