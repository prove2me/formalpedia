-- Prove2me | Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:04.374258+00:00
-- url     : https://prove2.me/theorems/cd6f0720-06f5-5800-a860-bfacd8fbf35b
-- title:
--   Bounds
-- statement:
--   Definitions and structural lemmas for Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/Bounds.lean

import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace Ad3.LR.B
def eta (h : M22) : Fin 2 → ℝ := fun j => (Matrix.of h)⁻¹ 1 j
def innB (Ψ : M23 → ℂ) (h : M22) (β : ℝ) : ℂ :=
  ∫ x : Fin 2 → ℝ, Ψ (Matrix.of.symm (Matrix.of h * blk x)) * psiR (-(β * x 1))
def rt (g : GL (Fin 3) ℝ) (Ψ : M23 → ℂ) (X : M23) : ℂ :=
  Ψ (Matrix.of.symm (Matrix.of X * (g : Matrix (Fin 3) (Fin 3) ℝ)))
def pol (i j : Fin 3) (Ψ : M23 → ℂ) (X : M23) : ℂ :=
  fderiv ℝ Ψ X (Matrix.of.symm (Matrix.of X * Matrix.single i j (1 : ℝ))) + if i = j then Ψ X else 0
def secInt (k : ℕ) (Φ : Sw) (g : GL (Fin 3) ℝ) (h : M22) : ℂ :=
  Wm k (Matrix.of h)⁻¹ * inn Φ g (Matrix.of h) * sg (Matrix.of h).det *
    ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
def maj (k N : ℕ) (a b : ℝ) (h : M22) : ℝ :=
  ‖Wm k (Matrix.diagonal ![a, 1] * (Matrix.of h)⁻¹)‖ * |(Matrix.of h).det| ^ (-(3 : ℝ) / 2) /
    ((1 + ‖h‖) ^ N * (1 + |b| * ‖eta h‖) ^ N)
def IbpBound : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ (Ψ : M23 → ℂ) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) Ψ →
  (∀ n ≤ N, ∀ X : M23, (1 + ‖X‖) ^ (N + 8) * ‖iteratedFDeriv ℝ n Ψ X‖ ≤ B) →
  ∀ (h : M22) (β : ℝ), (Matrix.of h).det ≠ 0 →
    ‖innB Ψ h β‖ ≤ C * B * |(Matrix.of h).det|⁻¹ / ((1 + ‖h‖) ^ N * (1 + |β| * ‖eta h‖) ^ N)
def MajScaled : Prop := ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C : ℝ, ∀ (a b : ℝ), a ≠ 0 → b ≠ 0 →
  Integrable (maj k N a b) ∧ ∫ h, maj k N a b h ≤ C * |a| ^ (1 / 2 : ℝ) * |a * b| ^ (-ε)
def SecInt : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (g : GL (Fin 3) ℝ), Integrable (secInt k Φ g)
def SecTo : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a b : ℝˣ), ∀ o ∈ O3,
  ‖sec k Φ (dg (a * b) b 1 * o)‖ ≤ C * |(a : ℝ)| ^ (1 - ε) * |(b : ℝ)| ^ (1 - ε)
def HasDer : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Φ : Sw) (P : Fin 3 → Fin 3 → Sw), (∀ i j X, P i j X = pol i j Φ X) →
  ∀ g : GL (Fin 3) ℝ, ∃ L : M3 →L[ℝ] ℂ, HasFDerivAt (ext (sec k Φ)) L (Matrix.of.symm (g : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    ∀ m : M3, L m = ∑ i, ∑ j, ((((g⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.of m) i j : ℂ) * sec k (P i j) g
end Ad3.LR.B


