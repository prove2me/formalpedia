-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.crd_int_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:09:19.87311+00:00
-- url     : https://prove2.me/submissions/41b21998-32ba-479c-875b-8076ce7518d6

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_18.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IsUnitOfComp
import Theorems.hex_d3.hex_9c.Thm_PositivityTheory_Rg_Rsw_L_LGenK_crd_tmul
import Theorems.hex_a9.hex_cf.Thm_PositivityTheory_Rg_Rsw_L_LGenK_crd_add
import Theorems.hex_cb.hex_ca.Thm_PositivityTheory_Rg_Rsw_L_LGenK_crd_neg
import Theorems.hex_60.hex_26.Thm_PositivityTheory_Rg_Rsw_L_LGenK_crd_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution (k : Fin (Module.finrank D.host.F D.host.E)) :
    ∀ᶠ v in Filter.cofinite, ∀ y ∈ intLoc D.host.F D.host.E (v : Pl D),
      crd (Fv D.host.F v) y k ∈ (v : Pl D).adicCompletionIntegers D.host.F := by
  classical
  set b := Module.finBasis D.host.F D.host.E
  set B := NumberField.RingOfIntegers.basis D.host.E
  have hev : ∀ᶠ v in Filter.cofinite, ∀ j,
      algebraMap D.host.F (Fv D.host.F v) (b.repr ((B j : 𝓞 D.host.E) : D.host.E) k) ∈
        (v : Pl D).adicCompletionIntegers D.host.F := by
    rw [Filter.eventually_all]; intro j
    exact (algebraMap D.host.F (Af D.host.F) (b.repr ((B j : 𝓞 D.host.E) : D.host.E) k)).2
  filter_upwards [hev] with v hv
  intro y hy
  refine intLoc_induction (p := fun y => crd (Fv D.host.F v) y k ∈ (v : Pl D).adicCompletionIntegers D.host.F)
    ?_ ?_ ?_ ?_ hy
  · intro a ha o
    rw [crd_tmul]
    refine mul_mem ha ?_
    have ho : (o : D.host.E) = ∑ j, (B.repr o j) • ((B j : 𝓞 D.host.E) : D.host.E) := by
      conv_lhs => rw [← B.sum_repr o]
      push_cast
      rfl
    rw [ho, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, Finsupp.smul_apply, map_zsmul]
    exact zsmul_mem (hv j) _
  · rw [crd_zero]; exact zero_mem _
  · intro y z hy hz; rw [crd_add]; exact add_mem hy hz
  · intro y hy; rw [crd_neg]; exact neg_mem hy
end PositivityTheory.Rg.Rsw.L.LGenK
