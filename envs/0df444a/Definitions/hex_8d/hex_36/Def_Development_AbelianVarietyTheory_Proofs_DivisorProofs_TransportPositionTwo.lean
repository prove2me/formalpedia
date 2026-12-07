-- Prove2me | Definitions.hex_8d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPositionTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPositionTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:34:58.866074+00:00
-- url     : https://prove2.me/theorems/8d36e4cd-88de-5d60-aaac-862a8edceac5
-- title:
--   Transport Position Two
-- statement:
--   Definitions and structural lemmas for Transport Position Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPositionTwo.lean

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlace
import Definitions.hex_32.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLattice
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.JacquetFlagLevi
open GlobalTheory.JacquetLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Levi
variable {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
end Levi
section Core
variable {n d d₁ d₂ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂}
end Core
end GlobalTheory.JacquetFlagLevi


