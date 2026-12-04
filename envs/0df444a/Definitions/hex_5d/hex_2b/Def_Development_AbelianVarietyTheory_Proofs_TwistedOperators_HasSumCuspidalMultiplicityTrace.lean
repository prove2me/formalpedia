-- Prove2me | Definitions.hex_5d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCuspidalMultiplicityTrace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCuspidalMultiplicityTrace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:01:37.823788+00:00
-- url     : https://prove2.me/theorems/5d2bf3f1-3c56-5501-ac56-cdfa9e262a63
-- title:
--   Has Sum Cuspidal Multiplicity Trace
-- statement:
--   Definitions and structural lemmas for Has Sum Cuspidal Multiplicity Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumCuspidalMultiplicityTrace.lean

import Mathlib
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
noncomputable section
namespace GlobalTheory.CuspTraceSum
open GlobalTheory.OpTrace GlobalTheory.DiscreteSum ContinuousLinearMap
open scoped InnerProductSpace
end GlobalTheory.CuspTraceSum
namespace GlobalTheory.CuspTraceSum
open GlobalTheory.OpTrace GlobalTheory.DiscreteSum GlobalTheory.AutMult GlobalTheory.AutomorphicL2Unitary MeasureTheory
end GlobalTheory.CuspTraceSum
namespace GlobalTheory.CuspTraceSum
open GlobalTheory.DiscreteSum
end GlobalTheory.CuspTraceSum
end


