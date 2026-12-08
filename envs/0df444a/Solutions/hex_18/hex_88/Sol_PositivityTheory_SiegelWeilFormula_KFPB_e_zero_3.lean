-- Prove2me | solution 3 for PositivityTheory.SiegelWeilFormula.KFPB.e_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:46.70348+00:00
-- url     : https://prove2.me/submissions/cbf6b184-2214-4d78-ab09-dbe1f2dfae64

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
theorem solution (η : EuclideanSpace ℝ ι) (z : ℂ) : 𝐞 (inner ℝ η (0 : EuclideanSpace ℝ ι)) • z = z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold EuclideanSpace; first | rfl | simp_all | ring | omega | grind | aesop)
