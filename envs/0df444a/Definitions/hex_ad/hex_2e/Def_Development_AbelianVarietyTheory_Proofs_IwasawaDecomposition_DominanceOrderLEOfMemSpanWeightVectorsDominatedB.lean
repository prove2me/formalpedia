-- Prove2me | Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:35.328971+00:00
-- url     : https://prove2.me/theorems/ad2e5605-bcb1-4e71-926f-0ef0f6978b92
-- title:
--   Dominance Order LEOf Mem Span Weight Vectors Dominated B
-- statement:
--   Definitions and structural lemmas for Dominance Order LEOf Mem Span Weight Vectors Dominated B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedB.lean

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
namespace GlobalTheory.AlgWtHW.DomLEOfSle
noncomputable def diagU {n : ℕ} (u : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i => (u i : ℂ)), Matrix.diagonal (fun i => ((u i)⁻¹ : ℂˣ)),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
end GlobalTheory.AlgWtHW.DomLEOfSle
namespace GlobalTheory.AlgWtHW.DomLEOfSle
end GlobalTheory.AlgWtHW.DomLEOfSle


