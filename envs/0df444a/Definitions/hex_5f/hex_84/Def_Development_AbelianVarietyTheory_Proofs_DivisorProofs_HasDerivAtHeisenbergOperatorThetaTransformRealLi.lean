-- Prove2me | Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergOperatorThetaTransformRealLi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergOperatorThetaTransformRealLi
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:10:24.827619+00:00
-- url     : https://prove2.me/theorems/5f84d985-f8a8-50d6-8dbf-5bc260e1bc7b
-- title:
--   Has Deriv At Heisenberg Operator Theta Transform Real Li
-- statement:
--   Definitions and structural lemmas for Has Deriv At Heisenberg Operator Theta Transform Real Li, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtHeisenbergOperatorThetaTransformRealLi.lean

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpaceStatement
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSymplecticFormRealOneParamLineEqZeroStatement
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtSchrodingerLinePureTensorZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
namespace GlobalTheory.ThetaDeriv
variable {F : Type} [Field F] [NumberField F] {N : ℕ} [Invertible (2 : AF F)]
end GlobalTheory.ThetaDeriv


