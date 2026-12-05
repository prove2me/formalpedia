-- Prove2me | solution 1 for PositivityTheory.RL.Up.exists_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:13.527159+00:00
-- url     : https://prove2.me/submissions/63254aa0-ec9e-4aa4-a4de-35d505f2196a

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_44.hex_09.Thm_PositivityTheory_RL_SeminormBoundRestriction_exists_SB
import Theorems.hex_b4.hex_10.Thm_PositivityTheory_RL_SeminormBoundRestriction_pureA_pt
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.RL.Up
theorem _root_.solution (T : SInf F κ →L[ℂ] ℂ) : ∃ l ∈ (adeleClass F).adm κ, ∃ g ∈ SB (κ → Af F), ∀ f : SInf F κ,
    l (pureA F f g) = T f := by
  obtain ⟨g, hg, y, hy⟩ := SeminormBoundRestriction.exists_SB (F := F) (κ := κ)
  let ι : SInf F κ →ₗ[ℂ] ((κ → mixedEmbedding.mixedSpace F) → ℂ) :=
    { toFun := fun f => f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  let l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ := T.toLinearMap ∘ₗ r ∘ₗ LinearMap.funLeft ℂ ℂ fun a => SeminormBoundRestriction.pt a y
  have hl : ∀ (f : SInf F κ) g, l (pureA F f g) = g y • T f := fun f g => by
    have e : LinearMap.funLeft ℂ ℂ (fun a => SeminormBoundRestriction.pt a y) (pureA F f g) = ι (g y • f) := by
      funext a
      exact (SeminormBoundRestriction.pureA_pt _ _ _ _).trans (mul_comm _ _)
    show T (r _) = _
    rw [e, show r (ι (g y • f)) = g y • f from LinearMap.congr_fun hr _, map_smul]
  exact ⟨l, fun g _ => ⟨g y • T, fun f => hl f g⟩, g, hg, fun f => by rw [hl, hy, one_smul]⟩
end PositivityTheory.RL.Up
