-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.factorial_exponent_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:40.775+00:00
-- url     : https://prove2.me/submissions/f81b8e43-dd4e-4c6f-9161-d15c61c28818

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {ι : Type} [Fintype ι] {k : ℕ} (μ : ι × Fin k →₀ ℕ) :
    expFact μ = ∏ x : ι, ∏ c : Fin k, (μ (x, c)).factorial := by
  rw [expFact, Finsupp.prod_fintype _ _ (fun _ => rfl), Fintype.prod_prod_type]
end Formalism.MainNotions.ColumnSystems.Pf
