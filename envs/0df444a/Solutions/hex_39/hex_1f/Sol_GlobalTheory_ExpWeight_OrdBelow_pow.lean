-- Prove2me | solution 1 for GlobalTheory.ExpWeight.OrdBelow.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:32.586265+00:00
-- url     : https://prove2.me/submissions/ae23ee7b-09ec-436f-acda-837b624262fd

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_60.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrdGeOfLgSumEqLinear
import Theorems.hex_ff.hex_2f.Thm_GlobalTheory_ExpWeight_OrdBelow_mul
import Theorems.hex_60.hex_87.Thm_GlobalTheory_ExpWeight_OrdBelow_pow_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.ExpWeight
open MvPowerSeries
variable {C : Type} [Field C] {M : ℕ}
namespace GlobalTheory.ExpWeight
namespace OrdBelow
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {ρ : ℝ} {D : ℕ}
    {g : MvPowerSeries (Fin M) C} {r : ℝ} (hg0 : constantCoeff g = 0)
    (hg : OrdBelow v ρ D g r) {N : ℕ} (hN : 2 ≤ N) :
    OrdBelow v ρ (D + 1) (g ^ N) ((N : ℝ) * r) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 + 1 := ⟨N - 2, by omega⟩
  have h := OrdBelow.mul (by simp [hg0]) hg0 (hg.pow_succ hg0 k) hg
  rw [_root_.pow_succ g (k + 1)]
  convert h using 1
  push_cast
  ring
end OrdBelow
end GlobalTheory.ExpWeight
