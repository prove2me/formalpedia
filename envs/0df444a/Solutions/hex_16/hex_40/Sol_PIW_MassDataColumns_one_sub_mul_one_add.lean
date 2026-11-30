-- Prove2me | solution 1 for PIW.MassDataColumns.one_sub_mul_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:34.227114+00:00
-- url     : https://prove2.me/submissions/02991d4b-c73d-4135-a402-fa94d8f2226c

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (N : Matrix (Idx r k) (Idx r k) K) (hN : N * N = 0) : (1 - N) * (1 + N) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, hN, add_zero, add_sub_cancel_right]
end PIW.MassDataColumns
