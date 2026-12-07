-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:28.076223+00:00
-- url     : https://prove2.me/submissions/a6379976-7ef0-4497-90e5-a21569f06038

import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Definitions.hex_9a.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAll
import Definitions.hex_1f.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopAll
import Definitions.hex_6f.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermDone
import Theorems.hex_ed.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_compact_coef_of_germ_data
import Theorems.hex_22.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_low_levels
import Theorems.hex_ce.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_top_level
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hG : KB.CptCoef p.T.base G) (hnn : ∀ y, 0 < nn y) :
    TBB.BlockGrowthBound p nn G Y K N :=
  block_growth_bound_of_compact_coef_of_germ_data hA p nn G Y K N Cb hCb hG hnn germ_data_low_levels germ_data_top_level
end Formalism.FourierDecayAlt.P.CutBP
