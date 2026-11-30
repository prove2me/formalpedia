-- Prove2me | solution 1 for GlobalTheory.T.momentMeasure_norm_le_one_iff_latticeIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:41.807385+00:00
-- url     : https://prove2.me/submissions/abb7130b-d4b4-4bb2-bef7-7f9708914c9a

import Mathlib
import Definitions.hex_86.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegral
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegralStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_85.hex_ce.Thm_GlobalTheory_MomN_norm_le_one_iff_latInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (lam : Qbar →+* ℂ_[q]) (δ₀ : ℂ) (Ω : ℂ_[q]) (g : ℕ) (S : Setup g) (r : ℕ) (b : Fin r → Fin g → ℂ) (t : Fin g → ℂ) (G : (Fin g → ℂ) → ℂ) (μ : C(Fin r → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q]), (∀ z : Qbar, ι (z : ℂ) = lam z) → δ₀ ≠ 0 → ‖Ω‖ = 1 → S.Ok → GlobalTheory.MomOne.Split S.d q → S.NNBasis q b → S.PrimeTo q t → ContDiff ℂ ⊤ G → MomentProperty lam Ω δ₀ S b (fun _ : Fin 1 => t) μ G → (‖μ‖ ≤ 1 ↔ LatInt ι (Ω / ι δ₀) S.La.toAddSubgroup G) := by
  first | exact @GlobalTheory.MomN.norm_le_one_iff_latInt | exact GlobalTheory.MomN.norm_le_one_iff_latInt | (intros; apply GlobalTheory.MomN.norm_le_one_iff_latInt <;> assumption)
end _root_.GlobalTheory.T
