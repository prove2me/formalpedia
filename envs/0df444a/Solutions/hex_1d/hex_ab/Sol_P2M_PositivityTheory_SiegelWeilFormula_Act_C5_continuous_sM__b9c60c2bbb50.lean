-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_sM__b9c60c2bbb50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:16.739484+00:00
-- url     : https://prove2.me/submissions/4b23610a-b4c3-41e6-984a-1650bd17b72b

import Definitions.hex_3e.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EllA
import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Theorems.hex_eb.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sig2
import Theorems.hex_b2.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sB_cond
import Theorems.hex_fc.hex_8a.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_sB
import Theorems.hex_3e.hex_e6.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply
import Theorems.hex_f0.hex_d4.Thm_PositivityTheory_SiegelWeilFormula_KAway_inFrame_inj
import Theorems.hex_2f.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_kfour_isNMap_nbE
import Theorems.hex_c6.hex_25.Thm_PositivityTheory_SiegelWeilFormula_kfour_nb_continuous
import Theorems.hex_43.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_kunf_mem_nA_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution : Continuous (sM R L) := by
  have hσ := sig2 d
  have hb := d.ok.frame
  have hnb := kfour.isNMap_nbE hσ hb
  have hmem : ∀ b, sB R L b ∈ nA σ d.Y d.b := fun b => (kfour.mem_nA_iff hσ R.hε _).2 (sB_cond b)
  have e : sM R L = fun b => kfour.nbE σ d.Y d.b ⟨sB R L b, hmem b⟩ := by
    funext b
    apply KAway.inFrame_inj d
    rw [inFrame_sM', hnb]
    rfl
  rw [e]
  exact (kfour.nb_continuous hσ hb hnb).comp (continuous_sB.subtype_mk _)
end PositivityTheory.SiegelWeilFormula.Act.C5
