-- Prove2me | Definitions.hex_60.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrdGeOfLgSumEqLinear
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrdGeOfLgSumEqLinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:52:33.848424+00:00
-- url     : https://prove2.me/theorems/6009f508-f4ab-5ce9-ae5c-eabf6e450f65
-- title:
--   Ord Ge Of Lg Sum Eq Linear
-- statement:
--   Definitions and structural lemmas for Ord Ge Of Lg Sum Eq Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrdGeOfLgSumEqLinear.lean

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
namespace GlobalTheory.ExpWeight
open MvPowerSeries
variable {C : Type} [Field C] {M : ℕ}
def OrdBelow (v : AddValuation C (WithTop ℝ)) (ρ : ℝ) (D : ℕ) (g : MvPowerSeries (Fin M) C)
    (r : ℝ) : Prop :=
  ∀ α : Fin M →₀ ℕ, Finsupp.degree α < D →
    (((r - ρ * (Finsupp.degree α : ℕ) : ℝ)) : WithTop ℝ) ≤ v (coeff α g)
end GlobalTheory.ExpWeight


