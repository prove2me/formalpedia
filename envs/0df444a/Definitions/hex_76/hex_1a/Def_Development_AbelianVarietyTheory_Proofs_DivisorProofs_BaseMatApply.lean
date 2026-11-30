-- Prove2me | Definitions.hex_76.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseMatApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseMatApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:19:30.907315+00:00
-- url     : https://prove2.me/theorems/761a4160-cfc6-59d2-bccc-3e8c611a2523
-- title:
--   Base Mat Apply
-- statement:
--   Definitions and structural lemmas for Base Mat Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseMatApply.lean

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil
namespace GlobalTheory.TypeTwo.FullRank
def baseMat (R : Type) [Zero R] [One R] (n j : ℕ) : Matrix (Fin n) (Fin j) R :=
  Matrix.of fun i c => if (i : ℕ) = c then 1 else 0
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k]
def IsDens (ν : Measure k) {n j : ℕ} (μ : rkSB k n j j →ₗ[ℂ] ℂ) (ρ : Matrix (Fin n) (Fin j) k → ℂ) : Prop :=
  (∀ x : Matrix (Fin n) (Fin j) k, x.rank = j → ∀ᶠ y in nhds x, ρ y = ρ x) ∧
    ∀ Φ : rkSB k n j j, μ Φ = ∫ x, ρ x * Φ.1 x ∂(volM ν (Fin n) (Fin j))
end GlobalTheory.TypeTwo.FullRank


