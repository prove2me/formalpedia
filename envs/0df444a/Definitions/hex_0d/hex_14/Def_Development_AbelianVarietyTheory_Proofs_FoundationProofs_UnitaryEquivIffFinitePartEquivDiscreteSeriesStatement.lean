-- Prove2me | Definitions.hex_0d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryEquivIffFinitePartEquivDiscreteSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryEquivIffFinitePartEquivDiscreteSeriesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:39:52.814265+00:00
-- url     : https://prove2.me/theorems/0d142664-4780-50cd-8cbe-2cc74b6cbbf1
-- title:
--   Unitary Equiv Iff Finite Part Equiv Discrete Series Statement
-- statement:
--   Definitions and structural lemmas for Unitary Equiv Iff Finite Part Equiv Discrete Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryEquivIffFinitePartEquivDiscreteSeriesStatement.lean

import Mathlib
import Definitions.hex_7f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryEquivIffFinitePartEquivDiscreteSeries
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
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


