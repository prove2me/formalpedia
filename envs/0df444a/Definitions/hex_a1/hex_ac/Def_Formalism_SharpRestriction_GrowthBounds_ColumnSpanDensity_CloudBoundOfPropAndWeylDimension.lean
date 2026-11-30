-- Prove2me | Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:31:52.576241+00:00
-- url     : https://prove2.me/theorems/a1aca0ac-2269-4cba-bf9c-207eaa6c60c4
-- title:
--   Cloud Bound Of Prop And Weyl Dimension
-- statement:
--   Definitions and structural lemmas for Cloud Bound Of Prop And Weyl Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
def cloudAt {n' mm : ℕ} (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (s : Fin n') : Fin mm → ℤ :=
  fun j => lamAt lam0 s j.castSucc.succ
def dimCl {n' mm : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) : ℝ :=
  ((∏ s : TT, weylDim mm (cloudAt lam0 s.val) : ℚ) : ℝ)
def CloudLowerBoundWeyl : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (mm : ℕ), 1 ≤ mm → ∀ (TT : Finset (Fin n')) (a ccl : ℕ) (aw bw : Fin n' → ℤ)
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (A B : TT → ℕ),
    IsBaseWeight TT aw bw ccl lam0 → IsDominant lam0 → (∀ s, s ∉ TT → lam0 s = 0) →
    (∀ s : TT, (A s : ℤ) = aw s - ccl ∧ (B s : ℤ) = bw s - ccl) → 2 * ccl ≤ 8 * a →
    ∀ (t c₂ : ℕ) (D₁ κ₁ κ₂ : ℝ), 0 ≤ D₁ → 4 * D₁ < c₂ → 2 * TT.card * ccl ≤ c₂ → 0 ≤ κ₁ → κ₁ ≤ 1 → 0 ≤ κ₂ →
      RhoL R (flatW (mm + 1) A B) t c₂ D₁ ((1 - κ₁) * dL R (flatW (mm + 1) A B)) →
      RhoL R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) t c₂ D₁
        ((1 - κ₂) * dL R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl))) →
      RhoL R lam0 t (c₂ - 2 * TT.card * ccl) (2 * D₁ + TT.card * (⌈kappaOneExponent p a (mm + 1)⌉₊ : ℕ))
        (dimCl TT lam0 * ((1 - κ₁) * dL R (flatW (mm + 1) A B) -
          κ₂ * dL R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl))))
end Formalism.MainNotions.flipOneThree.Pf
end


