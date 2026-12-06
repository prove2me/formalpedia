-- Prove2me | solution 1 for GlobalTheory.T.config_A_schwartz_eval_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:04.331552+00:00
-- url     : https://prove2.me/submissions/391cd9ca-799e-40df-9179-b3349e423ab3

import Mathlib
import Definitions.hex_2b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalCompare
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalCompareStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e3.hex_8f.Thm_GlobalTheory_ThK_ConeIntCont_continuous_coneIntegrand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), ∀ (l : (AE F E)ˣ) (y : Fin b × Fin (b + a') → AF F),
      Continuous fun g : UA σ G.V.J => e (G.M.co.rho B.ψ (shiftA H H' l) (om (g, 1) Ψ)) y := by
  first | exact @GlobalTheory.ThK.ConeIntCont.continuous_coneIntegrand | exact GlobalTheory.ThK.ConeIntCont.continuous_coneIntegrand | (intros; apply GlobalTheory.ThK.ConeIntCont.continuous_coneIntegrand <;> assumption)
end _root_.GlobalTheory.T
