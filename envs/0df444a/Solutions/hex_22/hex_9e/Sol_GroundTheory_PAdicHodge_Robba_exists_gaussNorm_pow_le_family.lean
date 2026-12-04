-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.exists_gaussNorm_pow_le_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:09.042839+00:00
-- url     : https://prove2.me/submissions/8af846c9-6663-4e48-8b2a-1ab99ad8cef9

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_58.hex_58.Thm_GroundTheory_PAdicHodge_Robba_eventually_mem_Ioo
import Theorems.hex_78.hex_86.Thm_GroundTheory_PAdicHodge_Robba_exists_gaussNorm_pow_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {ι : Type*} [Finite ι] (x : ι → Robba K) {Q : ℕ}
    (hQ : 0 < Q) : ∃ n₀ : ℤ, ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ i,
      gaussNorm (x i).coeff (ρ ^ Q) ≤ ρ ^ (((Q : ℤ) - 1) * n₀) * gaussNorm (x i).coeff ρ := by
  have := Fintype.ofFinite ι
  choose n hn using fun i => exists_gaussNorm_pow_le (x i) hQ
  have hQ1 : (0 : ℤ) ≤ (Q : ℤ) - 1 := by omega
  refine ⟨-∑ i, |n i|, ?_⟩
  filter_upwards [eventually_all.2 hn, eventually_mem_Ioo] with ρ h hρ i
  refine (h i).trans (mul_le_mul_of_nonneg_right ?_ (gaussNorm_nonneg hρ.1))
  refine zpow_le_zpow_right_of_le_one₀ hρ.1 hρ.2.le (mul_le_mul_of_nonneg_left ?_ hQ1)
  have h1 : |n i| ≤ ∑ j, |n j| :=
    Finset.single_le_sum (f := fun j => |n j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (n i)
  linarith
end GroundTheory.PAdicHodge.Robba
