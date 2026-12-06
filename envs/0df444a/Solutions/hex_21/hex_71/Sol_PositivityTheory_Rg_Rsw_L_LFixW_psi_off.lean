-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.psi_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:08.224337+00:00
-- url     : https://prove2.me/submissions/ad4c8dba-ffef-44c8-861d-9f3538458c28

import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Theorems.hex_ba.hex_8a.Thm_PositivityTheory_Rg_Rsw_L_LFixW_exists_fin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_12.hex_80.Thm_PositivityTheory_Rg_Rsw_L_LFixW_IsGood_half
import Theorems.hex_2b.hex_5c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_eventually_good
import Theorems.hex_dc.hex_9a.Thm_PositivityTheory_Rg_Rsw_L_LFixW_psi_kernel
import Theorems.hex_29.hex_8c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trA_fst
import Theorems.hex_a1.hex_53.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trA_snd
import Theorems.hex_db.hex_4e.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trace_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7}
variable {S : Finset (Pl D)}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) :
    ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ z : AE D, OffS S z → ψ (trA z) = 1 ∧ ψ (halfTr z) = 1 := by
  classical
  obtain ⟨S₁, hS₁⟩ := psi_kernel hψ
  obtain ⟨S₂, hS₂⟩ := exists_fin (eventually_good (F := D.host.F) (E := D.host.E))
  refine ⟨S₁ ∪ S₂, fun S hS z hz => ?_⟩
  have h1 : (trA z).1 = 0 := funext fun w => by rw [trA_fst, hz.1 w, map_zero]; rfl
  have hg : ∀ v ∉ S, IsGood D.host.F D.host.E v := fun v hv =>
    hS₂ v fun h => hv (hS (Finset.mem_union_right _ h))
  have h2 : ∀ v ∈ S, (trA z).2 v = 0 := fun v hv => by rw [trA_snd, hz.2.1 v hv, map_zero]
  have h3 : ∀ v ∉ S, (trA z).2 v ∈ v.adicCompletionIntegers D.host.F := fun v hv => by
    rw [trA_snd]; exact trace_mem (hg v hv) (hz.2.2 v hv)
  have hS1 : S₁ ⊆ S := fun v h => hS (Finset.mem_union_left _ h)
  refine ⟨hS₁ S hS1 _ h1 h2 h3, hS₁ S hS1 _ ?_ ?_ ?_⟩
  · show (algebraMap D.host.F (AF D.host.F) (1 / 2)).1 * (trA z).1 = 0
    rw [h1, mul_zero]
  · intro v hv
    show (algebraMap D.host.F (AF D.host.F) (1 / 2)).2 v * (trA z).2 v = 0
    rw [h2 v hv, mul_zero]
  · intro v hv
    show (algebraMap D.host.F (AF D.host.F) (1 / 2)).2 v * (trA z).2 v ∈ _
    refine mul_mem ?_ (h3 v hv)
    have := (hg v hv).half
    rwa [one_div]
end PositivityTheory.Rg.Rsw.L.LFixW
