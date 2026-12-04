-- Prove2me | Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:42.056481+00:00
-- url     : https://prove2.me/theorems/c237f183-41ae-516e-b390-44c886ec2456
-- title:
--   Siegel Eisenstein Poles Std
-- statement:
--   Definitions and structural lemmas for Siegel Eisenstein Poles Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelEisensteinPolesStd.lean

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}
def IsSection (χ : (AE D)ˣ →* Circle) (s : ℂ) (φ : G D n → ℂ) : Prop :=
  (∀ p ∈ P D n, ∀ a : GL (Fin n) (AE D), blkA (mat p) = a.1 → ∀ g,
    φ (p * g) = (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      npow (absA D (Matrix.GeneralLinearGroup.det a)) (s + (n : ℂ) / 2) * φ g) ∧
  Continuous φ ∧ IsKFinite (K D n) φ
def stdSec (H : G D n → ℝ≥0) (φ : G D n → ℂ) (s₁ s : ℂ) : G D n → ℂ := fun g => φ g * npow (H g) (s - s₁)
end GlobalTheory.StdUnn
namespace GlobalTheory.Published
open GlobalTheory.StdUnn
def SiegelEisensteinPolesStd : Prop :=
  ∀ (D : D7) (n : ℕ), 0 < n → ∀ (χ : (AE D)ˣ →* Circle) (b : ℕ), IsHeckeChar D χ → ResEta D χ b →
  ∀ H : G D n → ℝ≥0, IsHeight H → ∀ (s₁ : ℂ) (φ : G D n → ℂ), IsSection χ s₁ φ →
  ∀ s₀ : ℂ, 0 < s₀.re → ∀ g, PoleLE (fun s => Eis.cosetSum (P D n) (GF D n) (stdSec H φ s₁ s) g) s₀ 1
end GlobalTheory.Published
end


