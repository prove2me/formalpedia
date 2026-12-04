-- Prove2me | Definitions.hex_04.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SupportCompat
-- name    : Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SupportCompat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:36:41.592112+00:00
-- url     : https://prove2.me/theorems/04499ac0-c0a3-5990-b93d-43b5548de283
-- title:
--   Support Compat
-- statement:
--   Definitions and structural lemmas for Support Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SupportCompat.lean

import Definitions.hex_c4.hex_b1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_IsIrreducibleOfIsIrrRep
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
namespace UpperTheory.One.M
open GlobalTheory GlobalTheory.SerSys GlobalTheory.LocGL GlobalTheory.SmGL GlobalTheory.SplitWeil
end UpperTheory.One.M


