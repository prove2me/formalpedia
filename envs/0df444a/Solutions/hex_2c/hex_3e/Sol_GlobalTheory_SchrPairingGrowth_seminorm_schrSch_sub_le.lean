-- Prove2me | solution 1 for GlobalTheory.SchrPairingGrowth.seminorm_schrSch_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:28:53.893292+00:00
-- url     : https://prove2.me/submissions/1ea40110-43d8-474c-9fb4-64f167b265a8

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_31.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_PhaseLipschitz_seminorm_smulLeft_eChar_sub_le
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_SchwartzTranslateLip_translate_sub_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.SchrPairingGrowth
open GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.SchrPairingGrowth
theorem _root_.solution {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P)
    (p : Seminorm ℂ 𝓢(V, ℂ)) (hp : Continuous p) :
    ∃ (q₁ q₂ q₃ : Seminorm ℂ 𝓢(V, ℂ)) (M₁ M₂ M₃ : ℕ), ∀ (w : V × V) (g : 𝓢(V, ℂ)),
      p (schrSch hP w g - g) ≤ (‖pairR hP w.2‖ + |P w.1 w.2 / 2|) * (1 + ‖pairR hP w.2‖) ^ M₁ *
          (‖w.1‖ * (1 + ‖w.1‖) ^ M₃ * q₃ g + q₁ g) + ‖w.1‖ * (1 + ‖w.1‖) ^ M₂ * q₂ g := by
  obtain ⟨q₁, M₁, hq₁, hb₁⟩ := GlobalTheory.PhaseLipschitz.seminorm_smulLeft_eChar_sub_le V p hp
  obtain ⟨q₂, M₂, -, hb₂⟩ := GlobalTheory.SchwartzTranslateLip.translate_sub_le V p hp
  obtain ⟨q₃, M₃, -, hb₃⟩ := GlobalTheory.SchwartzTranslateLip.translate_sub_le V q₁ hq₁
  refine ⟨q₁, q₂, q₃, M₁, M₂, M₃, fun w g => ?_⟩
  set T := SchwartzMap.compSubConstCLM ℂ (-w.1) g with hT
  have h1 := map_add_le_add p (SchwartzMap.smulLeftCLM ℂ
    (fun y => GlobalTheory.Published.Metaplectic.eChar ((-pairR hP w.2) y + -(P w.1 w.2 / 2))) T - T) (T - g)
  rw [sub_add_sub_cancel] at h1
  have e : schrSch hP w g = SchwartzMap.smulLeftCLM ℂ
    (fun y => GlobalTheory.Published.Metaplectic.eChar ((-pairR hP w.2) y + -(P w.1 w.2 / 2))) T := rfl
  rw [e]
  refine le_trans h1 (add_le_add ((hb₁ _ _ T).trans ?_) (hb₂ _ g))
  rw [norm_neg, abs_neg]
  have h2 := map_add_le_add q₁ (T - g) g
  rw [sub_add_cancel] at h2
  have h3 := hb₃ w.1 g
  gcongr
  linarith
end GlobalTheory.SchrPairingGrowth
