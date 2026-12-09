-- Prove2me | Definitions.hex_fb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandard
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T18:59:15.917536+00:00
-- url     : https://prove2.me/theorems/fb6be876-bc9d-50a9-a72c-2b55a8f5181c
-- title:
--   Exists Weil Datum Transport Schwartz Bruhat Standard
-- statement:
--   Definitions and structural lemmas for Exists Weil Datum Transport Schwartz Bruhat Standard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsWeilDatumTransportSchwartzBruhatStandard.lean

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_0a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionLinearThetaFunctionsStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.StdUnn
section Model
variable {X Y G H : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [Monoid G] [Monoid H]
end Model
end GlobalTheory.StdUnn
end


