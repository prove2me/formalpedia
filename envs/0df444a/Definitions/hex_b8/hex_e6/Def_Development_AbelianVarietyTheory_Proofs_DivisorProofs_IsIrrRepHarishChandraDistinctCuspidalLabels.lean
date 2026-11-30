-- Prove2me | Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabels
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:22:19.291647+00:00
-- url     : https://prove2.me/theorems/b8e6e47d-3ead-52a3-b7ed-bc17d3342fcc
-- title:
--   Is Irr Rep Harish Chandra Distinct Cuspidal Labels
-- statement:
--   Definitions and structural lemmas for Is Irr Rep Harish Chandra Distinct Cuspidal Labels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrrRepHarishChandraDistinctCuspidalLabels.lean

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducibleStatement
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalPiTensorNoBlockUnipotentFixedStatement
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV Polynomial CategoryTheory
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}
end GlobalTheory.HcIrr


