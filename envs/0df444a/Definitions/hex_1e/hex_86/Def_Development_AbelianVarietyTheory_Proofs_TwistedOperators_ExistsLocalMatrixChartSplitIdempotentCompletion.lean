-- Prove2me | Definitions.hex_1e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalMatrixChartSplitIdempotentCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalMatrixChartSplitIdempotentCompletion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:49:29.985989+00:00
-- url     : https://prove2.me/theorems/1e867bd8-d4e1-5503-810f-a72f4daea51c
-- title:
--   Exists Local Matrix Chart Split Idempotent Completion
-- statement:
--   Definitions and structural lemmas for Exists Local Matrix Chart Split Idempotent Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalMatrixChartSplitIdempotentCompletion.lean

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
namespace GlobalTheory.HatLocalChart
open scoped TensorProduct
end GlobalTheory.HatLocalChart


