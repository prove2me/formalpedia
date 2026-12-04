-- Prove2me | solution 1 for GlobalTheory.NormalCore.Normalize.bdd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:10.236159+00:00
-- url     : https://prove2.me/submissions/4f48b967-2059-4a01-a55b-ec128fa817ee

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.Normalize
theorem _root_.solution {A B : Type} {c : ValueGroupWithZero k} {X Y : Matrix A B k} (hX : Bdd c X) (hY : Bdd c Y) :
    Bdd c (X + Y) := fun i j => Valuation.map_add_le _ (hX i j) (hY i j)
end GlobalTheory.NormalCore.Normalize
