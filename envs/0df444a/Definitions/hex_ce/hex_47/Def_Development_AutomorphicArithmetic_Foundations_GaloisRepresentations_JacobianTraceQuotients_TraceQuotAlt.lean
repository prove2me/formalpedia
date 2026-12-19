-- Prove2me | Definitions.hex_ce.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuotAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuotAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T03:03:56.649726+00:00
-- url     : https://prove2.me/theorems/ce473b8a-8452-5dff-adc0-5b24e9e2684f
-- title:
--   Trace Quot Alt
-- statement:
--   Definitions and structural lemmas for Trace Quot Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/TraceQuotAlt.lean

import Definitions.hex_91.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuot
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


