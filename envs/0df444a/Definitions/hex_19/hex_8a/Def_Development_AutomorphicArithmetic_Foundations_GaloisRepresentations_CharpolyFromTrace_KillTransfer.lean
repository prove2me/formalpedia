-- Prove2me | Definitions.hex_19.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransfer
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:29.248384+00:00
-- url     : https://prove2.me/theorems/198a3682-b672-545c-99de-7efd9f21d65f
-- title:
--   Kill Transfer
-- statement:
--   Definitions and structural lemmas for Kill Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/KillTransfer.lean

import Definitions.hex_2f.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransferAlt
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleOfRestrictNormalFiniteIndex
import Definitions.hex_16.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulEqZeroSemisimpleRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong UpperTheory.Gal.NearKilling


