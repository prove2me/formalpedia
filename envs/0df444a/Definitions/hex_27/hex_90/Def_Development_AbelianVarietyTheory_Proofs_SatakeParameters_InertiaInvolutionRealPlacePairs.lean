-- Prove2me | Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairs
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:03:44.263755+00:00
-- url     : https://prove2.me/theorems/27905614-d618-5bee-9b74-6abd2965bab8
-- title:
--   Inertia Involution Real Place Pairs
-- statement:
--   Definitions and structural lemmas for Inertia Involution Real Place Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertiaInvolutionRealPlacePairs.lean

import Mathlib
import Definitions.hex_20.hex_cf.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FixedIod
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.MainNotions.G (HH)
namespace GlobalTheory.InertiaPairs
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
section HostLemmas
variable {R : Ranks} (H : Host R)
end HostLemmas
end GlobalTheory.InertiaPairs
namespace GlobalTheory.InertiaPairs
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition Polynomial
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
section KurLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Ranks} (H : Host R) (J : H.E →+* ℂ_[p])
end KurLemmas
end GlobalTheory.InertiaPairs
namespace GlobalTheory.InertiaPairs
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
section Fixed
variable {R : Ranks} (H : Host R)
def sInv (R : Ranks) : R.GG := ((1, -1), 1)
end Fixed
end GlobalTheory.InertiaPairs
namespace GlobalTheory.InertiaPairs
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.MainNotions.G (plGG)
end GlobalTheory.InertiaPairs


