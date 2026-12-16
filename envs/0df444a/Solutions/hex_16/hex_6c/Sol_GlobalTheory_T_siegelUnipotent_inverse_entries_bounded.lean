-- Prove2me | solution 1 for GlobalTheory.T.siegelUnipotent_inverse_entries_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:35:47.82453+00:00
-- url     : https://prove2.me/submissions/49e544a6-f185-4cb5-87cc-48527b10dc85

import Mathlib
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBounded
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBoundedStatement
import Theorems.hex_7f.hex_90.Thm_GlobalTheory_siegel_unipotent_inv_bounded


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
theorem _root_.solution : ∀ n : ℕ, ∃ c : ℝ, ∀ u : Matrix (Fin n) (Fin n) ℝ, (∀ i, u i i = 1) → (∀ i j, j < i → u i j = 0) → (∀ i j, i < j → |u i j| ≤ 1 / 2) → ∃ v : Matrix (Fin n) (Fin n) ℝ, v * u = 1 ∧ u * v = 1 ∧ (∀ i j, j < i → v i j = 0) ∧ ∀ i j, |v i j| ≤ c := by
  first | exact @GlobalTheory.siegel_unipotent_inv_bounded | exact GlobalTheory.siegel_unipotent_inv_bounded | (intros; apply GlobalTheory.siegel_unipotent_inv_bounded <;> assumption)
end _root_.GlobalTheory.T
