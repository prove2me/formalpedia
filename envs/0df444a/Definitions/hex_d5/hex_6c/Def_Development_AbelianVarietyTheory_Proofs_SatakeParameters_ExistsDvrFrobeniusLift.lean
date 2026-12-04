-- Prove2me | Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:03:06.932719+00:00
-- url     : https://prove2.me/theorems/d56cad4b-e021-5897-9c7c-361907d405b9
-- title:
--   Exists Dvr Frobenius Lift
-- statement:
--   Definitions and structural lemmas for Exists Dvr Frobenius Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDvrFrobeniusLift.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
namespace GlobalTheory.UnramCompletion
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
end GlobalTheory.UnramCompletion
open Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
namespace GlobalTheory.UnramCompletion
end GlobalTheory.UnramCompletion


