-- Prove2me | Definitions.hex_fd.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceMulEndomorphismIsotypicRep
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceMulEndomorphismIsotypicRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:58:55.17294+00:00
-- url     : https://prove2.me/theorems/fd4784ef-78a1-5ede-be14-d134e2882be2
-- title:
--   Trace Mul Endomorphism Isotypic Rep
-- statement:
--   Definitions and structural lemmas for Trace Mul Endomorphism Isotypic Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceMulEndomorphismIsotypicRep.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_a3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFiniteRankTraceOfOfRangeLeFiniteDimensionalStatement
import Definitions.hex_82.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceMatrixPiOperatorStatement
import Definitions.hex_e0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveSumOfLinIndepIntertwinersStatement
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerMemISupRangeEqSumSmulStatement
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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
namespace GlobalTheory.IsoTrace
end GlobalTheory.IsoTrace


