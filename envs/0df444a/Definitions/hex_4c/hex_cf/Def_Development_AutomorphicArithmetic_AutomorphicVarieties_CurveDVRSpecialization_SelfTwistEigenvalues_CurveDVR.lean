-- Prove2me | Definitions.hex_4c.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveDVR
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveDVR
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:48:38.473363+00:00
-- url     : https://prove2.me/theorems/4ccf3425-db2e-44ff-9327-c7bce7ce26d8
-- title:
--   Curve DVR
-- statement:
--   Definitions and structural lemmas for Curve DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/CurveDVR.lean

import Mathlib
import Definitions.hex_aa.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveOverSeries
import Definitions.hex_68.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CompleteDVRExt
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CurveDVRPrecompleteFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix


