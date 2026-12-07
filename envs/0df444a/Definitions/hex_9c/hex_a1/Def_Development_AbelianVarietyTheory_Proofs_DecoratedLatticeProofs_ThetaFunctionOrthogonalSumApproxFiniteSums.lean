-- Prove2me | Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionOrthogonalSumApproxFiniteSums
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionOrthogonalSumApproxFiniteSums
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:10:15.978703+00:00
-- url     : https://prove2.me/theorems/9ca1330a-6c12-5f9a-b4ad-05ddafb1a430
-- title:
--   Theta Function Orthogonal Sum Approx Finite Sums
-- statement:
--   Definitions and structural lemmas for Theta Function Orthogonal Sum Approx Finite Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaFunctionOrthogonalSumApproxFiniteSums.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositiStatement
import Definitions.hex_11.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPartitionOne
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PoincareSeriesCompactSupportThetaLawStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
namespace GlobalTheory.ThetaSplitApprox
end GlobalTheory.ThetaSplitApprox
end


