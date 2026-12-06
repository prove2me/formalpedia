-- Prove2me | Definitions.hex_a3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordInverse
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordInverse
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:56:57.286653+00:00
-- url     : https://prove2.me/theorems/a315eb44-103b-5ee7-8346-a663b7eb7384
-- title:
--   Unipotent Coord Inverse
-- statement:
--   Definitions and structural lemmas for Unipotent Coord Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordInverse.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.UnipDom.PlaneInv
open GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.UnipDom.PlaneInv
end


