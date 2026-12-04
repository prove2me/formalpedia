-- Prove2me | Definitions.hex_a0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulStkRowsZeroDiag
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulStkRowsZeroDiag
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T18:48:58.066506+00:00
-- url     : https://prove2.me/theorems/a09202e8-0427-5ee7-8b18-9819a485b0e7
-- title:
--   Mul Stk Rows Zero Diag
-- statement:
--   Definitions and structural lemmas for Mul Stk Rows Zero Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulStkRowsZeroDiag.lean

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_8b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledBasisSkewColumnMatrixGramInverseStatement
import Definitions.hex_a6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KeepsDiagOfMulStkRowsOne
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
open Matrix
variable {D : D7}
end GlobalTheory.StdUnn


