-- Prove2me | Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleTorusEllipticElementRealPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleTorusEllipticElementRealPlaceStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:14:47.315803+00:00
-- url     : https://prove2.me/theorems/f9c5f43c-7cd4-5216-a2a0-e1bace4d28c3
-- title:
--   Is Regular Semisimple Torus Elliptic Element Real Place Statement
-- statement:
--   Definitions and structural lemmas for Is Regular Semisimple Torus Elliptic Element Real Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularSemisimpleTorusEllipticElementRealPlaceStatement.lean

import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleTorusEllipticElementRealPlace
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct


