-- Prove2me | solution 1 for GlobalTheory.T.balanced_entries_bounded_siegelReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:52.888154+00:00
-- url     : https://prove2.me/submissions/7b21c83d-7e20-4d46-a69d-8806a899cac5

import Mathlib
import Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReduced
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_b3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReducedStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_3b.hex_53.Thm_GlobalTheory_RedTh_balanced_entries_bounded
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ (A A' : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ), _root_.GlobalTheory.RedTh.IsSiegel d u → (∀ i, 0 < d i) → (A.map (Int.cast : ℤ → ℝ))ᵀ * gram d u = gram d u * A'.map (Int.cast : ℤ → ℝ) → (((A' * A).trace : ℤ) : ℝ) ≤ K → ∀ i j, ((|A i j| : ℤ) : ℝ) ≤ C := by
  first | exact @GlobalTheory.RedTh.balanced_entries_bounded | exact GlobalTheory.RedTh.balanced_entries_bounded | (intros; apply GlobalTheory.RedTh.balanced_entries_bounded <;> assumption)
end _root_.GlobalTheory.T
