-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.un_add_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:30.342054+00:00
-- url     : https://prove2.me/submissions/327beec2-3e6b-4796-a417-e9b4383e6989

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
import Theorems.hex_ab.hex_81.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_add
import Theorems.hex_74.hex_8c.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_add
import Theorems.hex_c8.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_int
import Theorems.hex_5b.hex_c3.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_det_congr
import Theorems.hex_c6.hex_2a.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_extendedCharacter_congr_of_tame
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
theorem _root_.solution (hδ : IsTame v δ) {n : ℕ} {x s : Matrix (Fin n) (Fin n) (Cv v)} (hx : UnM x)
    (hs : SmM s) : UnM (x + s) ∧ chi0 δ (x + s).det = chi0 δ x.det := by
  have hi := hx.1.add hs.int
  have h1 := det_congr hi hx.1 (by rwa [add_sub_cancel_left])
  refine ⟨⟨hi, ?_⟩, extendedCharacter_congr_of_tame hδ hx.2 h1⟩
  rw [← sub_add_cancel (x + s).det x.det, Valuation.map_add_eq_of_lt_right _ (by rwa [hx.2]), hx.2]
end CompanionTheory.D.Upq.DoubleCosetLemmas
