-- Prove2me | Definitions.hex_cc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentBlockUnipotentIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentBlockUnipotentIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:26:14.278478+00:00
-- url     : https://prove2.me/theorems/cc1fb099-f5ff-5e6f-9fd1-6da938fc2762
-- title:
--   Idempotent Block Unipotent Identity
-- statement:
--   Definitions and structural lemmas for Idempotent Block Unipotent Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentBlockUnipotentIdentity.lean

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreAlt
import Definitions.hex_91.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Decomposition
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.SiegelDiagDecomp
open Matrix
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {β : Type} [Fintype β] [DecidableEq β]
def nMat (β₀ : Matrix β β A) : Matrix (β ⊕ β) (β ⊕ β) A := fromBlocks (1 + β₀) (-β₀) β₀ (1 - β₀)
def nInv (β₀ : Matrix β β A) : Matrix (β ⊕ β) (β ⊕ β) A := fromBlocks (1 - β₀) β₀ (-β₀) (1 + β₀)
end GlobalTheory.SiegelDiagDecomp


