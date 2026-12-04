-- Prove2me | solution 1 for GlobalTheory.Chamber.SumSplit.sum_isOrth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:33:16.860488+00:00
-- url     : https://prove2.me/submissions/e8a95fbd-f0b7-4f68-91fe-cdf04c22a910

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientProductFormula
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.SumSplit
namespace GlobalTheory.Chamber.SumSplit
theorem _root_.solution {k : ℕ} {𝔞 : Submodule ℝ (A0 k)} {X Y W : Finset (SV k) → A0 k} (hX : IsOrth 𝔞 X)
    (hY : IsOrth 𝔞 Y) (hW : ∀ P ∈ parF 𝔞 ∅, W P = X P + Y P) : IsOrth 𝔞 W := by
  intro P hP Q e
  have hQ : Q ∈ parF 𝔞 ∅ := mem_parF.2 ⟨(mem_parF.1 hP).1.mono e, (vecSpan_mono e).trans (mem_parF.1 hP).2.1,
    Finset.empty_subset _⟩
  rw [hW P hP, hW Q hQ, map_add, ← hX P hP Q e, ← hY P hP Q e]
end GlobalTheory.Chamber.SumSplit
