-- Prove2me | Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:53:42.883483+00:00
-- url     : https://prove2.me/theorems/a0795687-f65a-5c8c-866d-8dab28859341
-- title:
--   Levi Embedding Exists Doubling Configuration
-- statement:
--   Definitions and structural lemmas for Levi Embedding Exists Doubling Configuration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingExistsDoublingConfiguration.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviElem
open Matrix
section Abstract
variable {R : Type} [CommRing R]
def cols2 {n : ℕ} (x y : Fin n → R) : Matrix (Fin n) (Fin 2) R := Matrix.of fun i k => ![x i, y i] k
def swap2 : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
def blk {b : ℕ} (g : Matrix (Fin b) (Fin b) R) (t u : R) : Matrix (Fin b ⊕ Fin 2) (Fin b ⊕ Fin 2) R :=
  fromBlocks g 0 0 (diagonal ![t, u])
end Abstract
section Field
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Field
end GlobalTheory.LeviElem


