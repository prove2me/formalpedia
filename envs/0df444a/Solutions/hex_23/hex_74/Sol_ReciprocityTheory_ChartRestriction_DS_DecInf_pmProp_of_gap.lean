-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.pmProp_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:03:07.936238+00:00
-- url     : https://prove2.me/submissions/2a4d04fc-717f-4c2c-a89d-ce58e8f73b9f

import Definitions.hex_63.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ProjectionSquareIntegrable
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SquareIntegrableGeneratedVectors
import Theorems.hex_f0.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_pmProp_zero
import Theorems.hex_29.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_pmProp_succ_of_gap
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) (m : ℕ) :
    ∀ {lam : Fin n → ℝ}, S7.IsHCParam lam → ∀ {h : ℝ}, GapAtLeast ε lam h → thrStar ε + m < h →
      ∀ (T : S7.KType ε (lowK ε lam)) (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ : T.V),
        IsPsiFor ε lam T Ψ → v₀ ≠ 0 → PmProp ε m T Ψ v₀ := by
  induction m with
  | zero => intro lam _ h _ _ T Ψ v₀ _ _; exact pmProp_zero T Ψ v₀
  | succ m ih => intro lam hlam h hgap hm T Ψ v₀ hP hv₀; exact pmProp_succ_of_gap hp hq m ih hlam hgap hm hP hv₀
end ReciprocityTheory.ChartRestriction.DS.DecInf
