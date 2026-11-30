-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_flagInt_rename_3428c2be270d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:11.66913+00:00
-- url     : https://prove2.me/submissions/6c87d7e4-eecd-4caa-8f5b-5791a3adbee3

import Mathlib
import Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
import Definitions.hex_19.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlockAltUnique
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Theorems.hex_6f.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylAct_comp_cbc1b7eb68c8
import Theorems.hex_b8.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_de4d3f7ac7ea
import Theorems.hex_b7.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
theorem _root_.solution (w : Ψ → Perm (Fin N)) (Q : RootPoly Ψ N) :
    flagInt Ψ N (rename (weylAct Ψ N w) Q) = weylSign Ψ N w * flagInt Ψ N Q := by
  unfold flagInt antisym
  simp_rw [rename_rename, weylAct_comp]
  have hs : ∀ v, weylSign Ψ N v = weylSign Ψ N w * weylSign Ψ N (v * w) := fun v => by
    rw [weylSign_mul, mul_comm (weylSign Ψ N v), ← mul_assoc, weylSign_mul_self, one_mul]
  rw [Finset.sum_congr rfl fun v _ => by rw [hs v, mul_smul], ← Finset.smul_sum, coeff_smul, smul_eq_mul]
  congr 2
  exact Equiv.sum_comp (Equiv.mulRight w) (fun u => weylSign Ψ N u • rename (weylAct Ψ N u) Q)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
