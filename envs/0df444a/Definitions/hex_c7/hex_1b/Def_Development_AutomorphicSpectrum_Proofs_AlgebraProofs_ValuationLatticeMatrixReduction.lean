-- Prove2me | Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:53.33333+00:00
-- url     : https://prove2.me/theorems/c71b3dfc-fcbd-5c81-8154-a289154b5c94
-- title:
--   Valuation Lattice Matrix Reduction
-- statement:
--   Definitions and structural lemmas for Valuation Lattice Matrix Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationLatticeMatrixReduction.lean

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
section Lemmas
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
variable [Fintype S] [DecidableEq S] [Module w.valuationSubring W]
  [IsScalarTower w.valuationSubring C W]
end Lemmas
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core


