-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.exists_rat_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:28.738477+00:00
-- url     : https://prove2.me/submissions/895af253-5043-48eb-a5cb-52733a932c86

import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Theorems.hex_ba.hex_8a.Thm_PositivityTheory_Rg_Rsw_L_LFixW_exists_fin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_7d.hex_b8.Thm_PositivityTheory_Rg_Rsw_L_LFixW_crd_tmul
import Theorems.hex_a1.hex_ec.Thm_PositivityTheory_Rg_Rsw_L_LFixW_eventually_coord
import Theorems.hex_2b.hex_5c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_eventually_good
import Theorems.hex_a8.hex_a6.Thm_PositivityTheory_Rg_Rsw_L_LFixW_mem_intLoc_iff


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
theorem _root_.solution {a b : ℕ} (Q : Matrix (Fin a) (Fin b) D.host.E) :
    ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ i j, IntS S (rat Q i j) := by
  have h : ∀ᶠ v : Pl D in cofinite, IsGood D.host.F D.host.E v ∧ ∀ i j k,
      algebraMap D.host.F (Fv D.host.F v) ((bE D.host.F D.host.E).repr (Q i j) k) ∈ v.adicCompletionIntegers D.host.F :=
    eventually_good.and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_coord (Q i j))
  obtain ⟨S₀, hS₀⟩ := exists_fin h
  refine ⟨S₀, fun S hS i j v hv => ?_⟩
  obtain ⟨hg, hc⟩ := hS₀ v (fun h => hv (hS h))
  show (1 : Fv D.host.F v) ⊗ₜ[D.host.F] Q i j ∈ _
  refine (mem_intLoc_iff hg _).2 fun k => ?_
  rw [crd_tmul, one_mul]
  exact hc i j k
end PositivityTheory.Rg.Rsw.L.LFixW
