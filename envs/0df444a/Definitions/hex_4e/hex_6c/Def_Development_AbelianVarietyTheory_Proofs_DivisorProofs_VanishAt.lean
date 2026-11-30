-- Prove2me | Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:08:21.623915+00:00
-- url     : https://prove2.me/theorems/4e6cc42d-538a-5c8b-9df6-c24c6f2dd0ca
-- title:
--   Vanish At
-- statement:
--   Definitions and structural lemmas for Vanish At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishAt.lean

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DetEqv
def VanishAt (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) :
    Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n < m → ∀ μ : kˣ →* ℂˣ,
    (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) →
    ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin n) (Fin m) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin m) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin n) (Fin m) k)),
        (∀ (y : Y) (X : Matrix (Fin n) (Fin m) k),
          (Φ' : Y × Matrix (Fin n) (Fin m) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin n) (Fin m) k → ℂ) (y, X * (g : Matrix (Fin m) (Fin m) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      L = 0
end GlobalTheory.DetEqv


