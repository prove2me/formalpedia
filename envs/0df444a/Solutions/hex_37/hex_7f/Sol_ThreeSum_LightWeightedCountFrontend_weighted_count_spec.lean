-- Prove2me | solution 1 for ThreeSum.LightWeightedCountFrontend.weighted_count_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:13:37.633765+00:00
-- url     : https://prove2.me/submissions/67786e9b-127b-4de0-8db6-990ee12c55ae

import Definitions.hex_65.hex_60.Def_Submission_ThreeSum_ReportingHostRelocation
import Definitions.hex_7e.hex_35.Def_Submission_Weighted_GroupBankResources
import Definitions.hex_3a.hex_e6.Def_Submission_Weighted_WantedRows
import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Theorems.hex_80.hex_c8.Thm_ThreeSum_LightWeightedFrozenQuery_stageValue_count


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.WeightedBankStageModel
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedWantedRowDispatch ThreeSum.LightWeightedPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
namespace ThreeSum.LightWeightedCountFrontend
theorem _root_.solution {lim : Limits} {P : Program}
    {N a b pMain d t count dst keep : ℕ} (argv : List ℤ) (μ : ℕ→ℤ)
    (f g : ℕ→TritWord N→ℤ) (group : ℕ→ℕ) (Q : ℕ→TritWord N)
    (hf : ∀ j<count, ∀ A, f (group j) A≠0 → rank A=a)
    (hg : ∀ j<count, ∀ B, g (group j) B≠0 → rank B=b)
    (hQ : ∀ j<count, rank (Q j)=a+b)
    (h : Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=LightWeightedWantedRows.score
        (fun k A => ThreeSum.TernaryConvolution.factorial A*f k A)
        (fun k B => ThreeSum.TernaryConvolution.factorial B*g k B) group Q j)) :
    Meets lim P pMain d argv μ t (fun _ ν => Kept μ ν keep ∧ ∀ j<count,
      ν (dst+j)=ThreeSum.TernaryConvolution.factorial (Q j)*
        ThreeSum.TernaryConvolution.convolution (f (group j)) (g (group j)) (Q j)) := by
  apply h.mono le_rfl
  intro r ν hv
  refine ⟨hv.1,?_⟩
  intro j hj
  rw [hv.2 j hj]
  exact LightWeightedFrozenQuery.stageValue_count (f (group j)) (g (group j)) (hf j hj) (hg j hj) (Q j) (hQ j hj)
end ThreeSum.LightWeightedCountFrontend
