-- Prove2me | Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:09.325471+00:00
-- url     : https://prove2.me/theorems/a29c4745-fea2-4863-b60a-7037db22c47c
-- title:
--   Dual Stacked Exceptional Base
-- statement:
--   Definitions and structural lemmas for Dual Stacked Exceptional Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalBase.lean

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
section Scale
variable {T : Type} [Fintype T]
def blockVal {R : Type} (P Q : T → R) : (Σ κ, stackedBlocks T κ) → R
  | ⟨.inl _, t⟩ => P t
  | ⟨.inr _, t⟩ => Q t
def blockEval {R : Type} [CommRing R] (P Q : T → R) : MRing (stackedBlocks T) →+* R :=
  eval₂Hom (Int.castRingHom R) (blockVal P Q)
end Scale
section ThetaShiftProofs
variable {K : Type} [Field K] {i m : ℕ}
end ThetaShiftProofs
section Lead
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
end Lead
end
end GlobalTheory.CompanionTheory.Ar.Giv


