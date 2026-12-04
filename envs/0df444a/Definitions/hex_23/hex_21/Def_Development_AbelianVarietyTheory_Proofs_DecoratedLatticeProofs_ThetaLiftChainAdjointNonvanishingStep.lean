-- Prove2me | Definitions.hex_23.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainAdjointNonvanishingStep
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainAdjointNonvanishingStep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:16:50.287091+00:00
-- url     : https://prove2.me/theorems/2321464d-54da-53bd-a976-032e1e966794
-- title:
--   Theta Lift Chain Adjoint Nonvanishing Step
-- statement:
--   Definitions and structural lemmas for Theta Lift Chain Adjoint Nonvanishing Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftChainAdjointNonvanishingStep.lean

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_36.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointExistsUniqueOfPosDefStatement
import Definitions.hex_ca.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemRangeAdjointOfMemSpanEvaluationValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ChainOnto
end GlobalTheory.ChainOnto


