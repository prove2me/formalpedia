-- Prove2me | Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:29:28.638335+00:00
-- url     : https://prove2.me/theorems/bd583331-9317-5cbf-8669-ae9d626a1e93
-- title:
--   Frame Map Contraction
-- statement:
--   Definitions and structural lemmas for Frame Map Contraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
def contrLin (k : Fin m) : Ext m →ₗ[ℂ] Ext m where
  toFun := contr k
  map_add' v w := by funext S; simp only [contr, Pi.add_apply]; split_ifs <;> ring
  map_smul' c w := by
    funext S; simp only [contr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
end GlobalTheory.TorsionForm.FrameContr
namespace GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
def defect {g : ℕ} (ψ : Matrix (Fin m) (Fin m) ℂ) (d : Fin m) (c : Fin g → ℂ) (x : Fin g → Fin m) :
    Ext m →ₗ[ℂ] Ext m :=
  (extMap ψ).toLinearMap ∘ₗ contrLin d - ∑ a, c a • (contrLin (x a) ∘ₗ (extMap ψ).toLinearMap)
end GlobalTheory.TorsionForm.FrameContr
namespace GlobalTheory.TorsionForm.FrameContr
end GlobalTheory.TorsionForm.FrameContr


