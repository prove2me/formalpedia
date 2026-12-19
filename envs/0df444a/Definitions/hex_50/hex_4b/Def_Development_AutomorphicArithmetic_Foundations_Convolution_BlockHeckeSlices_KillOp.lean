-- Prove2me | Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:35:23.793385+00:00
-- url     : https://prove2.me/theorems/504be4a3-968a-57d0-95a8-811f07479cf2
-- title:
--   Kill Op
-- statement:
--   Definitions and structural lemmas for Kill Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillOp.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
namespace UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)
def am : H →L[ℂ] H := ev (C (X none))
def zm (α : Ix K n →₀ ℕ) : H →L[ℂ] H := ev (C (rename some (monomial α 1)))
def tp : MvPolynomial (Ix K n) ℂ →ₗ[ℂ] (H →L[ℂ] H) :=
  (basisMonomials (Ix K n) ℂ).constr ℂ fun α => B ^ α.degree * zm ev α
def yk (W : H →L[ℂ] H) (g : MvPolynomial (Pl K × Fin n) (MvPolynomial (Ix K n) ℂ)) : H →L[ℂ] H :=
  ∑ β ∈ g.support, tp ev B (g.coeff β) * ev (monomial β 1) * W
variable {ev B}
end UpperTheory.ConvolutionTheory.BW.Op


