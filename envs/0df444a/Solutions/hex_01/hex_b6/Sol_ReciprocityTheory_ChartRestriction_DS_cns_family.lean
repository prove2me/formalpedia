-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.cns_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:11:39.072983+00:00
-- url     : https://prove2.me/submissions/5fe568e3-f99a-47af-a0f7-b0c251a28608

import Definitions.hex_c6.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerA
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_a5.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerB
import Theorems.hex_c7.hex_ff.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_cns_data__770c300f1d42
import Theorems.hex_cf.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_cns_shift_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) {ε : Fin n → Bool} (hq : 1 ≤ S7.q0 ε) {μ : Fin n → ℝ}
    (hμ : S7.IsHCParam μ) {h : ℝ} (hG : GapAtLeast ε μ h) (hth : thrStar ε + 1 < h) :
    ∃ (lamS : Fin n → Fin n → ℝ) (Ts : ∀ s, S7.KType ε (lowK ε (lamS s)))
      (Ψs : ∀ s, Matrix (Fin n) (Fin n) ℂ → ((Ts s).V →L[ℂ] (Ts s).V)),
      (∀ s, cns_Ok ε (lamS s) (Ts s) (Ψs s)) ∧
      ∀ s, S7.IsHCParam (shiftF dual μ s) → lamS s = shiftF dual μ s := by
  have hth0 : thrStar ε < h := by linarith
  have hdat : ∀ s, ∃ lam' : Fin n → ℝ, ∃ (T' : S7.KType ε (lowK ε lam'))
      (Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)), cns_Ok ε lam' T' Ψ' ∧
      (S7.IsHCParam (shiftF dual μ s) → lam' = shiftF dual μ s) := by
    intro s
    by_cases hs : S7.IsHCParam (shiftF dual μ s)
    · obtain ⟨T', Ψ', hok⟩ := cns_data' hq hs (cns_shift_gap dual hG s) (by linarith)
      exact ⟨_, T', Ψ', hok, fun _ => rfl⟩
    · obtain ⟨T', Ψ', hok⟩ := cns_data' hq hμ hG hth0
      exact ⟨μ, T', Ψ', hok, fun h' => absurd h' hs⟩
  choose lamS Ts Ψs hS hsh using hdat
  exact ⟨lamS, Ts, Ψs, hS, hsh⟩
end ReciprocityTheory.ChartRestriction.DS
