-- Prove2me | Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIntegralModelOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIntegralModelOfCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:09:39.896486+00:00
-- url     : https://prove2.me/theorems/a569ebfa-492b-5538-98e0-9e7fff993107
-- title:
--   Zeta Integral Model Of Cover
-- statement:
--   Definitions and structural lemmas for Zeta Integral Model Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ZetaIntegralModelOfCover.lean

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverHaarPushforwardSignatureUnitaryGroupStatement
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelJointHarmonicsFormNormalisationUniqueneStatement
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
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
namespace GlobalTheory.ArchRec.ZetaTransfer
end GlobalTheory.ArchRec.ZetaTransfer


