-- Prove2me | Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:31.033229+00:00
-- url     : https://prove2.me/theorems/b12fc83b-43f4-5be5-9fb9-5052a0f7671e
-- title:
--   Line Place
-- statement:
--   Definitions and structural lemmas for Line Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinePlace.lean

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock
namespace GlobalTheory.JacLineSplit
abbrev linePlace {N : ℕ} (h : 2 ≤ N) : (Σ j : Fin 3, Fin (tripSizes 1 (N - 2) N j)) ≃ Fin N :=
  tripPlace (l := 1) (d := N - 2) (N := N) (by omega)
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def firstBlockScalar (N : ℕ) (x : kˣ) : Levi k (fun j : Fin 3 => Fin (tripSizes 1 (N - 2) N j)) :=
  MonoidHom.mulSingle (fun j : Fin 3 => GL (Fin (tripSizes 1 (N - 2) N j)) k) 0
    (Matrix.GeneralLinearGroup.scalar (Fin (tripSizes 1 (N - 2) N 0)) x)
abbrev IndAA (a a' : ℕ) (χ : Fin 2 → kˣ →* ℂˣ) : Type :=
  IndSp (pairPlace (N := a + a') ![a, a'] rfl) (ofChar (pairChar k ![a, a'] χ))
abbrev indAA (a a' : ℕ) (χ : Fin 2 → kˣ →* ℂˣ) : Representation ℂ (GL (Fin (a + a')) k) (IndAA k a a' χ) :=
  pairInd k (N := a + a') ![a, a'] rfl χ
abbrev lineKer (a a' : ℕ) (h : 2 ≤ a + a') (χ : Fin 2 → kˣ →* ℂˣ) : Submodule ℂ (IndAA k a a' χ) :=
  twKer (indAA k a a' χ) (unipRad k (linePlace h)) 1
end GlobalTheory.JacLineSplit


