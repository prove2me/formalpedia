-- Prove2me | Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:19.240985+00:00
-- url     : https://prove2.me/theorems/d80ba0cc-93d3-5a65-9862-8fd92e559503
-- title:
--   Theta Derivative Along Line
-- statement:
--   Definitions and structural lemmas for Theta Derivative Along Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeAlongLine.lean

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
open Filter Topology
open scoped Classical
namespace GlobalTheory.ThK.KernelLineLeft
end GlobalTheory.ThK.KernelLineLeft


