-- Prove2me | Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:00.814853+00:00
-- url     : https://prove2.me/theorems/d3485434-78ff-5ebf-bb62-fac6f709e4ff
-- title:
--   Functional Equation GL2 GL1 Complex
-- statement:
--   Definitions and structural lemmas for Functional Equation GL2 GL1 Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealGammaLimits/FunctionalEquationGL2GL1Complex.lean

import Definitions.hex_e4.hex_fd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_Z2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
namespace Ad3.LR.C
def TateR : Prop := ∀ (f : SchwartzMap ℝ ℂ) (e : Bool) (s : ℂ), 0 < s.re → s.re < 1 →
  z1 (SchwartzMap.fourierTransformCLM ℂ f) e (1 - s) = gT e s * z1 f e s
def TateInt : Prop := ∀ (f : SchwartzMap ℝ ℂ) (e : Bool) (s : ℂ), 0 < s.re →
  Integrable (fun a : ℝˣ => f a * chR e s a) mulR
def FunctionalEquationGL2GL1Complex : Prop := ∀ (k : ℕ), 3 ≤ k → ∀ (δ : Bool) (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ), g.det ≠ 0 →
  0 < s.re → s.re < 1 → z2' k δ s g = g2 k s * z2 k δ s g
def GamSplit : Prop := ∀ (k : ℕ) (δ : Bool) (s : ℂ), 3 ≤ k → gamR k δ s = g2 k s * gT (!δ) s
end Ad3.LR.C


