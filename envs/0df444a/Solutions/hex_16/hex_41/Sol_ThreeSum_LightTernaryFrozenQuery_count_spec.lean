-- Prove2me | solution 1 for ThreeSum.LightTernaryFrozenQuery.count_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:32:03.749773+00:00
-- url     : https://prove2.me/submissions/18d80ba4-1d76-431e-95c8-68abf6194499

import Definitions.hex_24.hex_a6.Def_Submission_ThreeSum_LightTernaryFrozenQueryMain
import Definitions.hex_8c.hex_39.Def_Submission_ThreeSum_TernaryConvolution
import Definitions.hex_0a.hex_24.Def_Submission_ThreeSum_LightTernaryFrozenQueryPhysical
import Theorems.hex_55.hex_00.Thm_ThreeSum_LightTernaryFrozenQuery_stageValue_count
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryFrozenQueryStages ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 5000000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryFrozenQuery
theorem _root_.solution {N a b pMain d time : ℕ} (args : List ℤ) (μ : ℕ→ℤ)
    (f g : TritWord N→ℤ)
    (hf : ∀ A, f A≠0 → rank A=a) (hg : ∀ B, g B≠0 → rank B=b)
    (Q : TritWord N) (hQ : rank Q=a+b)
    (hquery : Meets lim P pMain d args μ time (fun v μ' =>
      v=stageValue N (fun R => ThreeSum.TernaryEuler.binomialZeta
        (fun A => ThreeSum.TernaryConvolution.factorial A*f A) R *
        ThreeSum.TernaryEuler.binomialZeta (fun B => ThreeSum.TernaryConvolution.factorial B*g B) R) Q ∧ μ'=μ)) :
    Meets lim P pMain d args μ time (fun v μ' =>
      v=ThreeSum.TernaryConvolution.factorial Q*ThreeSum.TernaryConvolution.convolution f g Q ∧ μ'=μ) := by
  exact hquery.mono le_rfl (fun v μ' hv =>
    ⟨hv.1.trans (stageValue_count f g hf hg Q hQ),hv.2⟩)
end ThreeSum.LightTernaryFrozenQuery
