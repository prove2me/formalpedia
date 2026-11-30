-- Prove2me | Definitions.hex_6d.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ChartLeadingWeightTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ChartLeadingWeightTwo
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:37.975561+00:00
-- url     : https://prove2.me/theorems/6de15908-82b7-5be5-b4a2-1e0599ddfa09
-- title:
--   Chart Leading Weight Two
-- statement:
--   Definitions and structural lemmas for Chart Leading Weight Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ChartLeadingWeightTwo.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_6a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NegWeightLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
namespace UpperTheory.V.Alg.M
section Comb
variable {τ : Type}
def Lead {E : Type} [CommRing E] (wt : τ → ℤ) (g : MvPowerSeries τ E) (ν : τ →₀ ℕ) : Prop :=
  g ∈ fil E wt (Finsupp.weight (negW wt) ν) ∧ MvPowerSeries.coeff ν g ≠ 0 ∧
    ∀ ν', Finsupp.weight (negW wt) ν' = Finsupp.weight (negW wt) ν → ν' ≠ ν → MvPowerSeries.coeff ν' g = 0
end Comb
section Chart
variable {O A τ : Type} [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] {𝒜 : ℤ → Submodule O A}
  [GradedAlgebra 𝒜] {x : A →ₐ[O] O} {wt : τ → ℤ} {φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)}
end Chart
end UpperTheory.V.Alg.M


