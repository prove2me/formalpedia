-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFPB.norm_sq_euc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:19:02.972251+00:00
-- url     : https://prove2.me/submissions/284abaf5-08b9-4dba-b50b-259ce69b233b

import Mathlib
import Definitions.hex_c6.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntgPowQuad
import Definitions.hex_f3.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_IntegrablePolyGauss
import Theorems.hex_19.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_eq
import Theorems.hex_f5.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_KLI_J_zero
import Theorems.hex_18.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_KLI_intg_pow_quad
import Theorems.hex_bc.hex_12.Thm_PositivityTheory_SiegelWeilFormula_KLI_pk_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped FourierTransform
open MeasureTheory Complex MvPolynomial
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFPB
open PositivityTheory.SiegelWeilFormula.KLI (J pk J_eq J_zero intg_pow_quad pk_deg)
variable {ι : Type} [Fintype ι]
namespace PositivityTheory.SiegelWeilFormula.KFPB
theorem _root_.solution (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp
end PositivityTheory.SiegelWeilFormula.KFPB
