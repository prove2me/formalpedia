-- Prove2me | Definitions.hex_eb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainUpwardInductionFixedMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainUpwardInductionFixedMetric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:40:52.481943+00:00
-- url     : https://prove2.me/theorems/eb52420e-9ec0-5b55-9613-e1b118510650
-- title:
--   Theta Chain Upward Induction Fixed Metric
-- statement:
--   Definitions and structural lemmas for Theta Chain Upward Induction Fixed Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainUpwardInductionFixedMetric.lean

import Mathlib
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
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
end GlobalTheory.ChainOnto
end


