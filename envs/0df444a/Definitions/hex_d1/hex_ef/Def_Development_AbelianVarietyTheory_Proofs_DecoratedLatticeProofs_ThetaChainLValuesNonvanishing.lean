-- Prove2me | Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:51:59.961022+00:00
-- url     : https://prove2.me/theorems/d1ef97ae-fa55-5d3a-b8c6-16d4275c0852
-- title:
--   Theta Chain LValues Nonvanishing
-- statement:
--   Definitions and structural lemmas for Theta Chain LValues Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainLValuesNonvanishing.lean

import Mathlib
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCharQuotientLFunctionEntireNeZeroStatement
import Definitions.hex_0d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainHeckeParameterTwistNextTargetCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section General
variable {K : Type} [Field K] [NumberField K]
end General
end GlobalTheory.ChainOnto
end


