-- Prove2me | Definitions.hex_72.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDualSoBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDualSoBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:05:06.823541+00:00
-- url     : https://prove2.me/theorems/727c3584-886e-5d09-891d-b2cb79dc2673
-- title:
--   Witt Frame Dual So Bound
-- statement:
--   Definitions and structural lemmas for Witt Frame Dual So Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameDualSoBound.lean

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentListStatement
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConjStatement
import Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelGlExponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL
end


