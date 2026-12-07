-- Prove2me | Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:47.10045+00:00
-- url     : https://prove2.me/theorems/c1bd75b7-60ac-5243-ab4d-e49e9f8aaf61
-- title:
--   Functional Equation GL2 GL1 Complex
-- statement:
--   Definitions and structural lemmas for Functional Equation GL2 GL1 Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/GammaSplitting/FunctionalEquationGL2GL1Complex.lean

import Definitions.hex_68.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_InnW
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
def GamSplit : Prop := ∀ (k : ℕ) (n : ℤ) (s : ℂ), complexGL3 k n s = g2 k n s * gC n s
def TateFunctionalEquationComplex : Prop := ∀ (f : ℂ → ℂ) (n : ℤ) (s : ℂ), 0 < s.re → s.re < 1 → Integrable f →
  Integrable (fun w => f w * ((‖w‖ ^ (2 * (s.re - 1)) : ℝ) : ℂ)) →
  Integrable (fun r => fC f r * ((‖r‖ ^ (-2 * s.re) : ℝ) : ℂ)) →
  z1 (fC f) (-n) (1 - s) = gC n s * z1 f n s
def SlS : Prop := ∀ (Ψ : Sw) (X : M23), ∃ f : SchwartzMap (Fin 2 → ℂ) ℂ, ⇑f = sl Ψ X
def FunctionalEquationGL2GL1Complex : Prop := ∀ (k : ℕ), 3 ≤ k → ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (n : ℤ) (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ),
  g.det ≠ 0 → 0 < s.re → s.re < 1 → z2' k n s f g = g2 k n s * z2 k n s f g
def SectionWhittakerFubini : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (g : GL (Fin 3) ℂ),
  sec k Ψ g = ((‖(g : Matrix (Fin 3) (Fin 3) ℂ).det‖ ^ 2 : ℝ) : ℂ) * ∫ h : M22, innW k Ψ g h 1
end Ad3.K.LC.C


