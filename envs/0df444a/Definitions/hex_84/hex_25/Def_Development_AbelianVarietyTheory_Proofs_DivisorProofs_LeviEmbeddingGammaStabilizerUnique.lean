-- Prove2me | Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:41.649504+00:00
-- url     : https://prove2.me/theorems/84258491-36d3-584a-bee9-f9d13044399e
-- title:
--   Levi Embedding Gamma Stabilizer Unique
-- statement:
--   Definitions and structural lemmas for Levi Embedding Gamma Stabilizer Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
namespace GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
end GlobalTheory.LeviGramDual
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
namespace GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
def gamInv {R : Type} [Ring R] {m : ℕ} (K' : Matrix (Fin m) (Fin m) R) : Matrix (Ix m) (Ix m) R
  | ⟨0, _⟩, ⟨2, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨1, i⟩, ⟨1, j⟩ => K' i j
  | _, _ => 0
section Entries
variable {R : Type} [Ring R] {m : ℕ} (K : Matrix (Fin m) (Fin m) R)
end Entries
end GlobalTheory.LeviGramDual
namespace GlobalTheory.SplitCoord
open GlobalTheory.LeviGramDual
end GlobalTheory.SplitCoord


