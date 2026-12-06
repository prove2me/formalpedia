-- Prove2me | solution 1 for GlobalTheory.ThK.GLTwo.IsHypPlane.skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:15:53.451624+00:00
-- url     : https://prove2.me/submissions/0bdf834d-d4f0-4887-b507-da6d734c7a6f

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Theorems.hex_f3.hex_05.Thm_GlobalTheory_LeviPlaneSection_form_skew
import Theorems.hex_80.hex_91.Thm_GlobalTheory_LeviPlaneSection_gram_apply
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_SiegelSet_gram_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.GLTwo
namespace IsHypPlane
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} {H : Plane E n n₁} {W : Spc F E n} {W₁ : Spc F E n₁}
    (h : IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (i j : Fin n₁) : σ (W₁.J j i) = -W₁.J i j := by
  rw [← h.2.2.2.2.2, GlobalTheory.LeviPlaneSection.gram_apply, GlobalTheory.LeviPlaneSection.gram_apply,
    GlobalTheory.LeviPlaneSection.form_skew hσ hsk (fun r => H.ι r i), neg_neg]
end IsHypPlane
end GlobalTheory.ThK.GLTwo
