-- Prove2me | Definitions.hex_f7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionFiniteAdelicPureTensorEqLocalConvolutStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionFiniteAdelicPureTensorEqLocalConvolutStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:10:19.170683+00:00
-- url     : https://prove2.me/theorems/f7c1a517-8bf1-5996-a905-56ffcf7dd6f5
-- title:
--   Convolution Finite Adelic Pure Tensor Eq Local Convolut Statement
-- statement:
--   Definitions and structural lemmas for Convolution Finite Adelic Pure Tensor Eq Local Convolut Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConvolutionFiniteAdelicPureTensorEqLocalConvolutStatement.lean

import Mathlib
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionFiniteAdelicPureTensorEqLocalConvolut
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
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


