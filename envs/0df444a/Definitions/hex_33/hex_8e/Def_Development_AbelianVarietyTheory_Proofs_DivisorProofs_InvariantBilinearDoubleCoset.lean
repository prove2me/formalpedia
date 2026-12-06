-- Prove2me | Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCoset
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCoset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:36.259683+00:00
-- url     : https://prove2.me/theorems/338eb4f8-c4cc-5b77-900d-72115eda9f4f
-- title:
--   Invariant Bilinear Double Coset
-- statement:
--   Definitions and structural lemmas for Invariant Bilinear Double Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearDoubleCoset.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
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
noncomputable section
namespace GlobalTheory.BoxTransport
open GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Decomp GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.BoxTransport


