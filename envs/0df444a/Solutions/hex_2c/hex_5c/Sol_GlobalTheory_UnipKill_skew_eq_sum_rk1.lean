-- Prove2me | solution 1 for GlobalTheory.UnipKill.skew_eq_sum_rk1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:36.98706+00:00
-- url     : https://prove2.me/submissions/e5f499c4-a620-4d4d-80da-1330d9adb2b4

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_6a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroHermOfSkewStatement
import Definitions.hex_26.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SkewEqSumRankOneIsotropic
import Theorems.hex_97.hex_29.Thm_GlobalTheory_UnipKill_skew_eq_sum_rk1_of_finrank
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (G : Matrix (Fin N) (Fin N) E) (κ : E), (∀ a b, cc (G a b) = G b a) → G.det ≠ 0 →
    cc κ = -κ → κ ≠ 0 → ∀ (W : Submodule E (Fin N → E)), (∀ u ∈ W, ∀ v ∈ W, herm G u v = 0) →
    ∀ n : Matrix (Fin N) (Fin N) E, IsSkew G n → (∀ y, n.mulVec y ∈ W) →
    ∃ (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E), (∀ j, ξ j ∈ W) ∧ (∀ j, cc (t j) = t j) ∧
      n = ∑ j, (t j * κ) • rk1 G (ξ j) (ξ j) := by
  intro E _ _ _ N G κ hG hdet hκ hκ0 W hW n hn hnW
  exact skew_eq_sum_rk1_of_finrank E N G κ hG hdet hκ hκ0 _ W rfl hW n hn hnW
end GlobalTheory.UnipKill
