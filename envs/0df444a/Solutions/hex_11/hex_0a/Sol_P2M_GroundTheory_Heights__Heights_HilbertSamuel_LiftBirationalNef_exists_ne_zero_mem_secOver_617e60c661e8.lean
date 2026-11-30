-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:14.696077+00:00
-- url     : https://prove2.me/submissions/5a0580ca-4017-4707-b00c-299ebd1711f6

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Theorems.hex_59.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_loc_one_ne_zero_ba83ed64e8a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
theorem _root_.solution [LinearOrder K] [∀ k, LinearOrder (ι k)] (hB : KH.GlobalSectionsComparisonStatement)
    (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (n : K → ℤ)
    (hg : KH.GeneratedV ℚ (KH.mIdealOver ℚ y) n) : ∃ s ∈ KH.secOver ℚ y n, s ≠ 0 := by
  obtain ⟨φ, hinj, hrange, -⟩ := hB ℚ K ι Ω y n (fun k => ⟨c k, hc k⟩)
  obtain ⟨r, z, u, hz, -, hsum⟩ := hg (chartCell c)
  by_contra hne
  push Not at hne
  have hz0 : ∀ j, z j = 0 := by
    intro j
    have h1 : φ ⟨z j, hz j⟩ ∈ KH.secOver ℚ y n := hrange ▸ LinearMap.mem_range_self φ _
    have h3 : (⟨z j, hz j⟩ : ↥(KH.cechZc ι (KH.quotPart ℚ (KH.mIdealOver ℚ y)) n 0)) = 0 :=
      hinj ((hne _ h1).trans (map_zero φ).symm)
    exact congrArg Subtype.val h3
  apply loc_one_ne_zero (K := K) hc
  exact hsum.symm.trans (Finset.sum_eq_zero fun j _ => by rw [hz0 j]; exact mul_zero (u j))
end GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
