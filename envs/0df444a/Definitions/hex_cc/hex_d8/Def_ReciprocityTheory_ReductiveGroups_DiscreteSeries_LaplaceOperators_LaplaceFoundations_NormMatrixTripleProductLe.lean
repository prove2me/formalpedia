-- Prove2me | Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:30:42.428366+00:00
-- url     : https://prove2.me/theorems/ccd845db-29bf-574d-8407-12ceada318ca
-- title:
--   Norm Matrix Triple Product Le
-- statement:
--   Definitions and structural lemmas for Norm Matrix Triple Product Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
open scoped Nat
section Abstract
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
end Abstract
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
section Op
open scoped NNReal
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
end Op
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


