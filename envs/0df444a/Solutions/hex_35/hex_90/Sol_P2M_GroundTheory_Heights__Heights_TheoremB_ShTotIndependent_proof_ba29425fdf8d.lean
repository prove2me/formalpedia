-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ShTotIndependent_proof_ba29425fdf8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:00.542881+00:00
-- url     : https://prove2.me/submissions/75bd0a01-c032-438d-9c15-65114d175381

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
import Theorems.hex_04.hex_95.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace ShTotIndependent
theorem _root_.solution (hSh : ShOfPower.Statement) (hTot : TotOfPower.Statement)
    (hEval : DegPolyEval.Statement) (hC : CFlPos.Statement) : ShTotIndependent.Statement := by
  intro d hf
  have key := shTot_relation_trivial d hSh hTot hEval hC
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h := key (fun τ => g (Sum.inl τ)) (fun τ => g (Sum.inr τ))
      (by simpa [Fintype.sum_sum_type] using hg)
    rintro (τ | τ)
    · exact congrFun h.1 τ
    · exact congrFun h.2 τ
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.smul_sum] at hg
    have h := key (fun _ => g 0) (fun _ => g 1) hg
    intro i
    fin_cases i
    · exact congrFun h.1 ⟨0, hf⟩
    · exact congrFun h.2 ⟨0, hf⟩
end ShTotIndependent
end GroundTheory.Heights₂.Heights.TheoremB
