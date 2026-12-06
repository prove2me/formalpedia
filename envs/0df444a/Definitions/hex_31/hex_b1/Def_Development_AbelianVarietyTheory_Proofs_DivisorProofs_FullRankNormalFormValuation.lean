-- Prove2me | Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:03:27.824225+00:00
-- url     : https://prove2.me/theorems/31b11d89-7fb4-4f05-938d-8449298b8320
-- title:
--   Full Rank Normal Form Valuation
-- statement:
--   Definitions and structural lemmas for Full Rank Normal Form Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.FullRankPair
variable {k : Type} [Field k]
def pivotMat {m : ℕ} (x ψ : Fin m → k) (i : Fin m) : Matrix (Fin m) (Fin m) k :=
  1 - (x i)⁻¹ • Matrix.vecMulVec x (Pi.single i 1) + Matrix.vecMulVec (Pi.single i 1) ψ
end GlobalTheory.FullRankPair


