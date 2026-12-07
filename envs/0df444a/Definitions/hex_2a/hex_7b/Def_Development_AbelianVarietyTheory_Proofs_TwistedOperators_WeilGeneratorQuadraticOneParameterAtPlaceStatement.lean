-- Prove2me | Definitions.hex_2a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilGeneratorQuadraticOneParameterAtPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilGeneratorQuadraticOneParameterAtPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:12.284504+00:00
-- url     : https://prove2.me/theorems/2a7be984-ec5f-5c67-a2d8-ff290f72f83c
-- title:
--   Weil Generator Quadratic One Parameter At Place Statement
-- statement:
--   Definitions and structural lemmas for Weil Generator Quadratic One Parameter At Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilGeneratorQuadraticOneParameterAtPlaceStatement.lean

import Mathlib
import Definitions.hex_f7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilGeneratorQuadraticOneParameterAtPlace
import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec


