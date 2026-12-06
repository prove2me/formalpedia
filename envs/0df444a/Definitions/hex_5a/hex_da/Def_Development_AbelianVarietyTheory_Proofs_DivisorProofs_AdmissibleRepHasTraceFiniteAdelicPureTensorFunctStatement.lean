-- Prove2me | Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:13:15.15502+00:00
-- url     : https://prove2.me/theorems/5ada328b-366d-57ab-a044-c998342eeb5d
-- title:
--   Admissible Rep Has Trace Finite Adelic Pure Tensor Funct Statement
-- statement:
--   Definitions and structural lemmas for Admissible Rep Has Trace Finite Adelic Pure Tensor Funct Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleRepHasTraceFiniteAdelicPureTensorFunctStatement.lean

import Mathlib
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunct
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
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


