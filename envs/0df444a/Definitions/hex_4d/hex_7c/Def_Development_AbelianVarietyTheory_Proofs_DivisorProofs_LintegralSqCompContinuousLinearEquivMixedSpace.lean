-- Prove2me | Definitions.hex_4d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqCompContinuousLinearEquivMixedSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqCompContinuousLinearEquivMixedSpace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:12:59.948559+00:00
-- url     : https://prove2.me/theorems/4d7ca5fc-fb57-5af5-bd10-e518f46d8d78
-- title:
--   Lintegral Sq Comp Continuous Linear Equiv Mixed Space
-- statement:
--   Definitions and structural lemmas for Lintegral Sq Comp Continuous Linear Equiv Mixed Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralSqCompContinuousLinearEquivMixedSpace.lean

import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


