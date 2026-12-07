-- Prove2me | Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIntertwinerDownArrowTransportAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIntertwinerDownArrowTransportAdjoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T22:22:28.076335+00:00
-- url     : https://prove2.me/theorems/8277c533-1a42-598e-9407-b11d8afa925d
-- title:
--   Real Intertwiner Down Arrow Transport Adjoint
-- statement:
--   Definitions and structural lemmas for Real Intertwiner Down Arrow Transport Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealIntertwinerDownArrowTransportAdjoint.lean

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEqStatement
import Definitions.hex_25.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
namespace GlobalTheory.AdjTr
variable {D : D7}
end GlobalTheory.AdjTr
end


