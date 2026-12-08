-- Prove2me | solution 1 for P2M_GlobalTheory_FlagFibre_lminor_neg__317d9876b299
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:36:08.676675+00:00
-- url     : https://prove2.me/submissions/a35d3116-edd3-4249-8887-6df6b4031c6c

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorSignsOverBoundedFlagDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre
namespace GlobalTheory.FlagFibre
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : Fin (m + 1)) :
    lminor (-M) k = (-1) ^ (k : ℕ) * lminor M k := by
  unfold lminor
  rw [submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg, Fintype.card_fin]
end GlobalTheory.FlagFibre
