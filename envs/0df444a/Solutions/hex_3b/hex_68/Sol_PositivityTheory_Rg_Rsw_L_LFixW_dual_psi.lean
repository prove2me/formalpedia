-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.dual_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:48.003878+00:00
-- url     : https://prove2.me/submissions/e09af55e-68a0-4871-8d79-db20a076ef8c

import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Theorems.hex_ba.hex_8a.Thm_PositivityTheory_Rg_Rsw_L_LFixW_exists_fin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_e2.hex_f5.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_psiCond
import Theorems.hex_2b.hex_5c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_eventually_good
import Theorems.hex_63.hex_c6.Thm_PositivityTheory_Rg_Rsw_L_LFixW_mem_of_trace
import Theorems.hex_0a.hex_97.Thm_PositivityTheory_Rg_Rsw_L_LFixW_tmul_one_mem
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
    ∃ S₀ : Finset (Pl D), ∀ v ∉ S₀, ∀ c : Fv D.host.F v ⊗[D.host.F] D.host.E,
      (∀ t ∈ intLoc D.host.F D.host.E v,
        psiV D.host.F ψ v (Algebra.trace (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) (c * t)) = 1) →
      c ∈ intLoc D.host.F D.host.E v := by
  obtain ⟨S₀, hS₀⟩ := exists_fin ((eventually_good (F := D.host.F) (E := D.host.E)).and
    (GlobalTheory.CompanionTheory.PsiCondLoc.psiCond D.host.F ψ hψ))
  refine ⟨S₀, fun v hv c hc => ?_⟩
  obtain ⟨hg, hp⟩ := hS₀ v hv
  refine mem_of_trace hg c fun t ht => (hp _).1 fun s hs => ?_
  have hst : algebraMap (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) s * t ∈ intLoc D.host.F D.host.E v := by
    refine mul_mem ?_ ht
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact tmul_one_mem hs
  have := hc _ hst
  have e : c * (algebraMap (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) s * t) = s • (c * t) := by
    rw [Algebra.smul_def]; ring
  rw [e, LinearMap.map_smul, smul_eq_mul, mul_comm] at this
  exact this
end PositivityTheory.Rg.Rsw.L.LFixW
