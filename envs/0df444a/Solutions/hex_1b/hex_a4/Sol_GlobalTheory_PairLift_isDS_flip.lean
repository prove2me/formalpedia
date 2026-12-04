-- Prove2me | solution 1 for GlobalTheory.PairLift.isDS_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:05:39.428842+00:00
-- url     : https://prove2.me/submissions/9bb2a953-51bf-4da7-90af-926d234f44b9

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_93.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesNegSignatureOfIsDiscreteSeries
import Theorems.hex_b1.hex_85.Thm_GlobalTheory_DSFlip_uJset_not
import Theorems.hex_d9.hex_e5.Thm_GlobalTheory_DSFlip_lowK_not
import Theorems.hex_65.hex_40.Thm_GlobalTheory_DSFlip_vNormSq_not
import Theorems.hex_be.hex_76.Thm_GlobalTheory_DSFlip_isKTypeOf_not
import Theorems.hex_89.hex_18.Thm_GlobalTheory_DSFlip_memLp_flip
import Theorems.hex_c7.hex_f9.Thm_GlobalTheory_DSFlip_coefOn_flip
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
namespace GlobalTheory.PairLift
theorem _root_.solution : ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
    Formalism.MainNotions.S.IsDS ε lam σ → Formalism.MainNotions.S.IsDS (fun a => !ε a) lam σ := by
  intro n H _ _ ε lam σ ⟨hc, hn, hu, hi, hsq, ⟨S, hS⟩, hmin⟩
  refine ⟨hc, hn, ?_, ?_, ?_, ⟨S, ?_⟩, ?_⟩
  · rw [GlobalTheory.DSFlip.uJset_not]; exact hu
  · rw [GlobalTheory.DSFlip.uJset_not]; exact hi
  · intro v w
    rw [GlobalTheory.DSFlip.coefOn_flip]
    exact GlobalTheory.DSFlip.memLp_flip ε (hsq v w)
  · rw [GlobalTheory.DSFlip.isKTypeOf_not, GlobalTheory.DSFlip.lowK_not]; exact hS
  · intro μ S' hS'
    rw [GlobalTheory.DSFlip.lowK_not, GlobalTheory.DSFlip.vNormSq_not, GlobalTheory.DSFlip.vNormSq_not]
    exact hmin μ S' ((GlobalTheory.DSFlip.isKTypeOf_not ε σ μ S').1 hS')
end GlobalTheory.PairLift
