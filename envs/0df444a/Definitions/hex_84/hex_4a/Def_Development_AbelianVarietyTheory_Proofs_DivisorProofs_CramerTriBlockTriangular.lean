-- Prove2me | Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:34:17.467319+00:00
-- url     : https://prove2.me/theorems/844a424e-ac3d-565a-8d9a-d1c3c96a3fab
-- title:
--   Cramer Tri Block Triangular
-- statement:
--   Definitions and structural lemmas for Cramer Tri Block Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WholeFlag.Glue
variable {K : Type} [Field K] {g : ℕ}
def cramerCoef (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) (k : Fin g)
    (j : Fin ((k : ℕ) + 1)) : K :=
  (-1) ^ ((k : ℕ) + (j : ℕ)) * (Matrix.of fun a b : Fin k => H (σ k a) (Fin.castLE k.2 (j.succAbove b))).det /
    minorAt H ((k : ℕ) + 1) k.2 (σ ((k : ℕ) + 1))
def cramerTri (H : Matrix (Fin (g + g)) (Fin g) K) (σ : ∀ k : ℕ, Fin k → Fin (g + g)) : Matrix (Fin g) (Fin g) K :=
  Matrix.of fun l k => ∑ j : Fin ((k : ℕ) + 1), if Fin.castLE k.2 j = l then cramerCoef H σ k j else 0
end GlobalTheory.WholeFlag.Glue
namespace GlobalTheory.WholeFlag.Glue
end GlobalTheory.WholeFlag.Glue
end


