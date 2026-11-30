-- Prove2me | Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:04:11.094937+00:00
-- url     : https://prove2.me/theorems/00ff92a2-cfb5-47b8-9f19-d06d5f528de4
-- title:
--   Intertwiner Matrix Coefficients
-- statement:
--   Definitions and structural lemmas for Intertwiner Matrix Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerMatrixCoefficients.lean

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
namespace GlobalTheory.IntwLeftMul
noncomputable def colMap {V : Type} [AddCommGroup V] [Module ℂ V] (D : Submodule ℂ V) {m : ℕ}
    (b : Fin m → V) (hbD : ∀ i, b i ∈ D) (j : Fin m) :
    EuclideanSpace ℂ (Fin (m * m)) →ₗ[ℂ] D where
  toFun v := ⟨∑ i, v (finProdFinEquiv (i, j)) • b i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbD i)⟩
  map_add' v w := by
    ext; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext; simp [Finset.smul_sum, smul_smul]
end GlobalTheory.IntwLeftMul


