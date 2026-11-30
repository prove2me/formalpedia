-- Prove2me | Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IrrNormal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IrrNormal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:59.255269+00:00
-- url     : https://prove2.me/theorems/776539c6-ef04-5c34-b576-c6208e96e158
-- title:
--   Irr Normal
-- statement:
--   Definitions and structural lemmas for Irr Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/IrrNormal.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_27.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CharPerm
import Definitions.hex_60.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CliffPrime
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Definitions.hex_7a.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExtIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial UpperTheory.V.U3 UpperTheory.V.Alg


