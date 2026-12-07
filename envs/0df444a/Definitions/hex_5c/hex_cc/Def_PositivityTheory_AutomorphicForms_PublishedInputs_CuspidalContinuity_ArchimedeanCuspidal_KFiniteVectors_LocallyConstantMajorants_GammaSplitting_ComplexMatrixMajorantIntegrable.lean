-- Prove2me | Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:42.71105+00:00
-- url     : https://prove2.me/theorems/5ccc3e60-b6a7-528c-9dd8-9ab18ee8e433
-- title:
--   Complex Matrix Majorant Integrable
-- statement:
--   Definitions and structural lemmas for Complex Matrix Majorant Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/GammaSplitting/ComplexMatrixMajorantIntegrable.lean

import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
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
namespace Ad3.K.LC.C
def innQ (Ψ : Sw) (g : GL (Fin 3) ℂ) (h : M22) (β : ℂ) (q : Fin 2 → ℂ) : ℂ :=
  ∫ x : Fin 2 → ℂ, Ψ (Matrix.of.symm (Matrix.of h * blk x * (g : Matrix (Fin 3) (Fin 3) ℂ)), q) * psiC (-(β * x 1))
def pS {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j f
def eta (h : M22) : Fin 2 → ℂ := fun j => (Matrix.of h)⁻¹ 1 j
def Yb (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖g.det‖ ^ 2 / (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) ^ 2
def SecQ : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (g : GL (Fin 3) ℂ),
  sec k Ψ g = ((‖(g : Matrix (Fin 3) (Fin 3) ℂ).det‖ ^ 2 : ℝ) : ℂ) *
    ∫ h : M22, ((‖(Matrix.of h).det‖⁻¹ : ℝ) : ℂ) * W2 k (innQ Ψ g h 1) (Matrix.of h)⁻¹
def IbpQ : Prop := ∀ N : ℕ, ∃ (C : ℝ) (N' : ℕ), ∀ (Ψ : Sw) (h : M22) (β : ℂ), (Matrix.of h).det ≠ 0 →
  ∃ f : SchwartzMap (Fin 2 → ℂ) ℂ, ⇑f = innQ Ψ 1 h β ∧
    pS N f ≤ C * pS N' Ψ * (‖(Matrix.of h).det‖ ^ 2)⁻¹ / ((1 + ‖h‖) ^ N * (1 + ‖β‖ * ‖eta h‖) ^ N)
def AbsoluteZetaIntegralBound : Prop := ∀ (k : ℕ), 3 ≤ k → ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (C : ℝ) (N : ℕ),
  ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ), g.det ≠ 0 →
    Integrable (fun a : ℂˣ => ‖W2 k f (d2 a * g)‖ * ‖(a : ℂ)‖ ^ (2 * σ - 1)) mulC ∧
    ∫ a : ℂˣ, ‖W2 k f (d2 a * g)‖ * ‖(a : ℂ)‖ ^ (2 * σ - 1) ∂mulC ≤ C * pS N f * Yb g ^ (1 / 2 - σ)
def ComplexMatrixMajorantIntegrable : Prop := ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  Integrable (fun h : M22 => ‖(Matrix.of h).det‖ ^ (-2 - 2 * σ) * (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ (2 * σ - 1) /
    ((1 + ‖h‖) ^ N * (1 + (‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2) ^ ((1 : ℝ) / 2) / ‖(Matrix.of h).det‖) ^ N))
def PrimPt : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (a : ℂˣ),
  sec k Ψ (dg a 1 1) = ((‖(a : ℂ)‖ : ℝ) : ℂ) *
    ∫ h : M22, ((‖(Matrix.of h).det‖⁻¹ : ℝ) : ℂ) * W2 k (innQ Ψ 1 h 1) (d2 a * (Matrix.of h)⁻¹)
def prI (k : ℕ) (Ψ : Sw) (n : ℤ) (s : ℂ) (p : ℂˣ × M22) : ℂ :=
  ((‖(Matrix.of p.2).det‖⁻¹ : ℝ) : ℂ) * W2 k (innQ Ψ 1 p.2 1) (d2 p.1 * (Matrix.of p.2)⁻¹) * chC n (s - 1 / 2) p.1
def PrimInt : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (n : ℤ) (s : ℂ), 0 < s.re → s.re < 1 →
  Integrable (prI k Ψ n s) (mulC.prod volume)
def Prim : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (n : ℤ) (s : ℂ), 0 < s.re → s.re < 1 →
  ∫ a, sec k Ψ (dg a 1 1) * chC n (s - 1) a ∂mulC =
    ∫ h : M22, ((‖(Matrix.of h).det‖⁻¹ : ℝ) : ℂ) * z2 k n s (innQ Ψ 1 h 1) (Matrix.of h)⁻¹
end Ad3.K.LC.C


