-- Prove2me | Definitions.hex_4c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSeparationOfIwahoriTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSeparationOfIwahoriTrace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:23:08.483509+00:00
-- url     : https://prove2.me/theorems/4c626fc3-4938-5605-960a-1fb62e955d7f
-- title:
--   Trace Separation Of Iwahori Trace
-- statement:
--   Definitions and structural lemmas for Trace Separation Of Iwahori Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSeparationOfIwahoriTrace.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleIrreducibleTorusCharactersStatement
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoeffEqZeroOfSumTraceProjectionsInequivalentIrreStatement
import Definitions.hex_39.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestFamiliesProjectedTranslationOperatorsStatement
import Definitions.hex_47.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleAdmissibleLocalComponentFiniteAStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorTraceEqConstMulLocalTraceStatement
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
noncomputable section
namespace GlobalTheory.TrMultSep
end GlobalTheory.TrMultSep


