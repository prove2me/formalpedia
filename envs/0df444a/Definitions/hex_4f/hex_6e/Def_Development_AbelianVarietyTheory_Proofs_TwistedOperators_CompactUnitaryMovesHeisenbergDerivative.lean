-- Prove2me | Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryMovesHeisenbergDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryMovesHeisenbergDerivative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:54.463024+00:00
-- url     : https://prove2.me/theorems/4f6edf86-14cf-5f63-82de-f44f04c1c973
-- title:
--   Compact Unitary Moves Heisenberg Derivative
-- statement:
--   Definitions and structural lemmas for Compact Unitary Moves Heisenberg Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryMovesHeisenbergDerivative.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.KHeisComm
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.KHeisComm


