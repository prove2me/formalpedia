-- Prove2me | solution 1 for GlobalTheory.SmoothFactor.exists_sum_conv_ccArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:58:36.445941+00:00
-- url     : https://prove2.me/submissions/10b8618e-3ca9-4676-89a9-95536bb8f449

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_SmoothFactor_isClosedEmbedding_toHomUnits
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_33.hex_04.Thm_GlobalTheory_Orb_ccArch_eq
import Theorems.hex_d7.hex_7b.Thm_GlobalTheory_Orb_isEmbedding_archMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField GlobalTheory.Orb Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv)
open scoped Topology ContDiff Matrix
noncomputable section
open GlobalTheory
open GlobalTheory.SmoothFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.SmoothFactor
theorem _root_.solution (hDM : Published.DixmierMalliavinFactorisation) (h : IsCMExt F E σ) (w : InfinitePlace F)
    (μ : Measure (GArch σ J w)) [μ.IsHaarMeasure] {V : Set (GArch σ J w)} (hV : V ∈ 𝓝 1) {f : GArch σ J w → ℂ}
    (hf : f ∈ CcArch σ J w) :
    ∃ (N : ℕ) (g h : Fin N → GArch σ J w → ℂ),
      (∀ i, g i ∈ CcArch σ J w ∧ h i ∈ CcArch σ J w ∧ tsupport (g i) ⊆ V ∧ tsupport (h i) ⊆ tsupport f) ∧
      f = ∑ i, conv μ (g i) (h i) := by
  let τ : EmbOver E w := Classical.arbitrary _
  rw [ccArch_eq h τ] at hf ⊢
  exact hDM _ _ _ (isClosedEmbedding_toHomUnits (isEmbedding_archMat J h τ)) μ V hV f hf
end GlobalTheory.SmoothFactor
