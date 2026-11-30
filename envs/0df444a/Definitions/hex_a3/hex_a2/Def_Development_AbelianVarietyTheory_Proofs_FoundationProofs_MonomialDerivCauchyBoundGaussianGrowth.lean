-- Prove2me | Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:10:56.872325+00:00
-- url     : https://prove2.me/theorems/a3a25341-109a-40ed-b1c1-8ef35ced3bec
-- title:
--   Monomial Deriv Cauchy Bound Gaussian Growth
-- statement:
--   Definitions and structural lemmas for Monomial Deriv Cauchy Bound Gaussian Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonomialDerivCauchyBoundGaussianGrowth.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.GaussCauchy
noncomputable def curry (D : D7) (N N' : ℕ) :
    (D.what₂.Tau × Fin N' × Fin N → ℂ) →ₗ[ℂ] VC D N N' where
  toFun w := fun τ i j => w (τ, i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.GaussCauchy


