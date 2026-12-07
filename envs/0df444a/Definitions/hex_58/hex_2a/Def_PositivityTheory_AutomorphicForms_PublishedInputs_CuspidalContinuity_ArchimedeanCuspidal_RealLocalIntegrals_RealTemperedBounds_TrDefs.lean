-- Prove2me | Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:55.956233+00:00
-- url     : https://prove2.me/theorems/582a8947-a7a9-5253-b852-c3585ab79fd8
-- title:
--   Tr Defs
-- statement:
--   Definitions and structural lemmas for Tr Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealTemperedBounds/TrDefs.lean

import Definitions.hex_71.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_MatrixMulApply
import Mathlib
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateTermsVanish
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
namespace Ad3.LR.DTr
def TrLim : Prop := ∀ (Ψ : Sw) (g : GL (Fin 3) ℝ) (a b : Fin 2) (w : M22 → ℂ),
  (∀ h : M22, (Matrix.of h).det < 0 → w h = 0) → ContDiffOn ℝ 1 w {h : M22 | 0 < (Matrix.of h).det} →
  Integrable (fun h : M22 => w h * inn Ψ g (Matrix.of h)) →
  Integrable (fun h : M22 => w h * inn (Rp a b Ψ) g (Matrix.of h)) →
  Integrable (fun h : M22 => Lop a b w h * inn Ψ g (Matrix.of h)) →
  ∫ h, w h * inn (Rp a b Ψ) g (Matrix.of h) = ∫ h, Lop a b w h * inn Ψ g (Matrix.of h)
def WeightVanishesNegDetSmoothPosDet : Prop := ∀ k : ℕ, 3 ≤ k →
  (∀ h : M22, (Matrix.of h).det < 0 → w0 k h = 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (w0 k) {h : M22 | 0 < (Matrix.of h).det}
def DInt1 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (v : ℂ) (a b : Fin 2) (Φ : Sw) (g : GL (Fin 3) ℝ),
  Integrable (fun h : M22 => Lt v a b (w0 k) h * inn Φ g (Matrix.of h))
end Ad3.LR.DTr


