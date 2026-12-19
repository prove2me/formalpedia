-- Prove2me | Definitions.hex_bc.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceExp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceExp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T03:07:46.869566+00:00
-- url     : https://prove2.me/theorems/bca1409c-dbc0-50a4-a012-dc379a27817b
-- title:
--   Trace Exp
-- statement:
--   Definitions and structural lemmas for Trace Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/TraceExp.lean

import Definitions.hex_91.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuot
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_f3.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LiftEigen
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter ValuativeRel
open GroundTheory.Global GroundTheory.Global.SemiLocal
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Loc GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open UpperTheory.Gal.LocD UpperTheory.Gal.InertialTypesAlt.G UpperTheory.Gal.Join
open scoped Classical


