-- Prove2me | Definitions.hex_13.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPoints
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:01:09.598998+00:00
-- url     : https://prove2.me/theorems/1385a6b5-feb4-5553-8b06-60720e6ab58e
-- title:
--   Weak Weil Rep Eq Unit Smul Oscillator Real Points
-- statement:
--   Definitions and structural lemmas for Weak Weil Rep Eq Unit Smul Oscillator Real Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeakWeilRepEqUnitSmulOscillatorRealPoints.lean

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaThetaFunctionsFromMatrixCoefficientsStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.Mem.LiftCmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.RealWeil GlobalTheory.FockCompare GlobalTheory.OrientedHeis
end GlobalTheory.Mem.LiftCmp
end


