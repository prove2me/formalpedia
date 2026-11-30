-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_ratio_A_b27be88f7781
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:51:16.322187+00:00
-- url     : https://prove2.me/submissions/cb0b67a3-03df-44e0-9288-0906a5f6471b

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_a8.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_topLeft_741c6e10133a
import Theorems.hex_f7.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_topLeft_eq_c7538a4e5fba
import Theorems.hex_cb.hex_68.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_mapAlg_02373c15be57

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type)
variable {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution (τ : Ψ) (a : Fin (j - 1)) (b : Fin j) (hab : (a : ℕ) < b) (A : Fin (n - 1)) (B : Fin n)
    (hA : (A : ℕ) = a) (hB : (B : ℕ) = b) :
    pivotMinor (genMat0Fr F Ψ n j τ) A B / leadMinor (genMat0Fr F Ψ n j τ) A =
      φA F Ψ h (pivotRatio F Ψ j (τ, ⟨a, ⟨b, hab⟩⟩)) := by
  rw [pivotMinor_topLeft h _ a b A B hA hB, leadMinor,
    pivotMinor_topLeft h _ a (Fin.castLE (Nat.sub_le j 1) a) A _ hA (by simp [hA]), topLeft_eq,
    pivotMinor_mapAlg, pivotMinor_mapAlg, pivotRatio, map_div₀]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
