-- Prove2me | Definitions.hex_e4.hex_fd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_Z2
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_Z2
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:22.678481+00:00
-- url     : https://prove2.me/theorems/e4fd7804-714a-5115-ae85-64d40cc37cd0
-- title:
--   Z2
-- statement:
--   Definitions and structural lemmas for Z2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealGammaLimits/Z2.lean

import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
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
def z1 (f : ℝ → ℂ) (e : Bool) (s : ℂ) : ℂ := ∫ a : ℝˣ, f a * chR e s a ∂mulR
def gT (e : Bool) (s : ℂ) : ℂ :=
  (if e then -I else 1) * Gammaℝ (1 - s + if e then 1 else 0) / Gammaℝ (s + if e then 1 else 0)
def d2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, 1]
def w2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
def z2 (k : ℕ) (δ : Bool) (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∫ a : ℝˣ, Wm k (d2 a * g) * chR δ (s - 1 / 2) a ∂mulR
def z2' (k : ℕ) (δ : Bool) (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∫ a : ℝˣ, Wm k (d2 a * w2 * g) * chR (!δ) (1 / 2 - s) a ∂mulR
def g2 (k : ℕ) (s : ℂ) : ℂ := (-I) ^ (2 * k - 1) * Gammaℂ (1 - s + k - 1) / Gammaℂ (s + k - 1)
end Ad3.LR.C


