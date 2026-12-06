-- Prove2me | Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T23:05:39.850313+00:00
-- url     : https://prove2.me/theorems/c3a212e2-92b5-51ff-8cfe-0e7f3017addc
-- title:
--   Theta Transform Doubled Coords Box Product
-- statement:
--   Definitions and structural lemmas for Theta Transform Doubled Coords Box Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformDoubledCoordsBoxProduct.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_dd.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorMemAdelicSchwartzStdChar
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledCoordsThetaTransformProductEqTensorConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.WeilSchrodinger.DblTarget.ThetaBox
variable {F : Type} [Field F] [NumberField F] [Invertible (2 : AdeleRing (𝓞 F) F)]
end GlobalTheory.WeilSchrodinger.DblTarget.ThetaBox
end


