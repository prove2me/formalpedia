-- Prove2me | Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
-- name    : GroundTheory_PAdicHodge_RobbaPreparation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:43.328152+00:00
-- url     : https://prove2.me/theorems/ecd164ae-18e8-5937-aac7-30893bea419f
-- title:
--   Robba Preparation
-- statement:
--   Definitions and structural lemmas for Robba Preparation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_03.hex_47.Thm_GroundTheory_PAdicHodge_Laurent_weierstrass_division

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a : ℤ → K} {ρ : ℝ}
end Laurent
namespace Laurent
section Preparation
variable {τ₁ τ₂ : ℝ} {L H : ℤ}
def DivHyp (τ₁ τ₂ : ℝ) (L H : ℤ) (P h : ℤ → K) : Prop :=
  0 < τ₁ ∧ τ₁ ≤ τ₂ ∧ L ≤ H ∧ (∀ n, n < L ∨ H < n → P n = 0) ∧ P L ≠ 0 ∧ P H ≠ 0 ∧
    (∀ i, ‖P i‖ * τ₁ ^ i ≤ ‖P L‖ * τ₁ ^ L) ∧ (∀ i, ‖P i‖ * τ₂ ^ i ≤ ‖P H‖ * τ₂ ^ H) ∧
    ConvergesAt h τ₁ ∧ ConvergesAt h τ₂
def DivSpec (τ₁ τ₂ : ℝ) (L H : ℤ) (P h : ℤ → K) (qr : (ℤ → K) × (ℤ → K)) : Prop :=
  ConvergesAt qr.1 τ₁ ∧ ConvergesAt qr.1 τ₂ ∧ (∀ n, n < L ∨ H < n → qr.2 n = 0) ∧
    h = cmul qr.1 P + qr.2 ∧
    gaussNorm qr.1 τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
    gaussNorm qr.1 τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
    gaussNorm qr.2 τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
      gaussNorm P τ₁ ∧
    gaussNorm qr.2 τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
      gaussNorm P τ₂
theorem exists_divSpec (τ₁ τ₂ : ℝ) (L H : ℤ) (P h : ℤ → K) :
    ∃ qr : (ℤ → K) × (ℤ → K), DivHyp τ₁ τ₂ L H P h → DivSpec τ₁ τ₂ L H P h qr := by
  by_cases hh : DivHyp τ₁ τ₂ L H P h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hh
    obtain ⟨q, r, hq⟩ := weierstrass_division h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨(q, r), fun _ => hq⟩
  · exact ⟨(0, 0), fun h => absurd h hh⟩
def wdiv (τ₁ τ₂ : ℝ) (L H : ℤ) (P h : ℤ → K) : (ℤ → K) × (ℤ → K) :=
  Classical.choose (exists_divSpec τ₁ τ₂ L H P h)
def prepSeq (τ₁ τ₂ : ℝ) (L H : ℤ) (f : ℤ → K) : ℕ → (ℤ → K) × (ℤ → K)
  | 0 => (trunc f (Set.Icc L H), Pi.single 0 1)
  | k + 1 =>
    ((prepSeq τ₁ τ₂ L H f k).1 + (wdiv τ₁ τ₂ L H (prepSeq τ₁ τ₂ L H f k).1
        (f - cmul (prepSeq τ₁ τ₂ L H f k).1 (prepSeq τ₁ τ₂ L H f k).2)).2,
      (prepSeq τ₁ τ₂ L H f k).2 + (wdiv τ₁ τ₂ L H (prepSeq τ₁ τ₂ L H f k).1
        (f - cmul (prepSeq τ₁ τ₂ L H f k).1 (prepSeq τ₁ τ₂ L H f k).2)).1)
end Preparation
end Laurent
namespace Laurent
section PrepInvariant
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}
def PrepInv (τ₁ τ₂ : ℝ) (L H : ℤ) (f : ℤ → K) (F₁ F₂ lam : ℝ) (k : ℕ) : Prop :=
  (∀ n, n < L ∨ H < n → (prepSeq τ₁ τ₂ L H f k).1 n = 0) ∧
  gaussNorm ((prepSeq τ₁ τ₂ L H f k).1 - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁ ∧
  gaussNorm ((prepSeq τ₁ τ₂ L H f k).1 - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂ ∧
  ConvergesAt (prepSeq τ₁ τ₂ L H f k).2 τ₁ ∧ ConvergesAt (prepSeq τ₁ τ₂ L H f k).2 τ₂ ∧
  gaussNorm ((prepSeq τ₁ τ₂ L H f k).2 - Pi.single 0 1) τ₁ ≤ lam ∧
  gaussNorm ((prepSeq τ₁ τ₂ L H f k).2 - Pi.single 0 1) τ₂ ≤ lam ∧
  gaussNorm (f - cmul (prepSeq τ₁ τ₂ L H f k).1 (prepSeq τ₁ τ₂ L H f k).2) τ₁ ≤
    lam ^ (k + 1) * F₁ ∧
  gaussNorm (f - cmul (prepSeq τ₁ τ₂ L H f k).1 (prepSeq τ₁ τ₂ L H f k).2) τ₂ ≤
    lam ^ (k + 1) * F₂
variable (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H) (h₁ : ConvergesAt f τ₁)
  (h₂ : ConvergesAt f τ₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
  (hL : ‖f L‖ * τ₁ ^ L = F₁) (hL' : ∀ i, ‖f i‖ * τ₁ ^ i ≤ F₁)
  (hH : ‖f H‖ * τ₂ ^ H = F₂) (hH' : ∀ i, ‖f i‖ * τ₂ ^ i ≤ F₂)
  (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (he₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁)
  (he₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂)
include hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
end PrepInvariant
end Laurent
namespace Laurent
section PrepLimit
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}
variable (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H) (h₁ : ConvergesAt f τ₁)
  (h₂ : ConvergesAt f τ₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
  (hL : ‖f L‖ * τ₁ ^ L = F₁) (hL' : ∀ i, ‖f i‖ * τ₁ ^ i ≤ F₁)
  (hH : ‖f H‖ * τ₂ ^ H = F₂) (hH' : ∀ i, ‖f i‖ * τ₂ ^ i ≤ F₂)
  (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (he₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁)
  (he₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂)
include hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
end PrepLimit
end Laurent
end GroundTheory.PAdicHodge


