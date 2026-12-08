-- Prove2me | solution 1 for GlobalTheory.FlagFibre.measurable_dens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:49:03.54379+00:00
-- url     : https://prove2.me/submissions/d7d3d30c-3faa-4668-bd9c-68d3899abd73

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Theorems.hex_3f.hex_39.Thm_GlobalTheory_FlagFibre_continuous_uni
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre
variable {r p q m : ℕ}
namespace GlobalTheory.FlagFibre
theorem _root_.solution (A : Matrix (Fin m) (Fin m) ℂ) : Measurable (dens A) := by
  refine Finset.measurable_prod _ fun i _ => Measurable.pow_const (Continuous.measurable (Continuous.norm ?_)) _
  exact (((continuous_uni.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    continuous_uni).matrix_submatrix _ _).matrix_det
end GlobalTheory.FlagFibre
