-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.heisO_fix_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:46.550217+00:00
-- url     : https://prove2.me/submissions/2a93ba1a-99f7-4215-b3f2-161d22a1ae86

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_c3.hex_55.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_symplOH_half_zero
import Theorems.hex_5e.hex_6e.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_heisO_zero
import Theorems.hex_92.hex_cb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_heisO_add_of_iso
import Theorems.hex_34.hex_93.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_add
import Theorems.hex_c9.hex_f9.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {e : AE D} (hec : e * cA D e = 0) {ι : Type}
    (s : Finset ι) (a : ι → WO S T) (f : WO S T → ℂ) (ha : ∀ i ∈ s, IsHalf e (a i))
    (hf : ∀ i ∈ s, heisO ψ S T (a i) f = f) : heisO ψ S T (∑ i ∈ s, a i) f = f := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, heisO_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs : IsHalf e (∑ j ∈ s, a j) := by
      have : ∀ t : Finset ι, (∀ j ∈ t, IsHalf e (a j)) → IsHalf e (∑ j ∈ t, a j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty]; exact isHalf_zero e
        | insert k t hk iht =>
          intro h
          rw [Finset.sum_insert hk]
          exact isHalf_add (h k (Finset.mem_insert_self k t)) (iht fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact this s fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [heisO_add_of_iso ψ (symplOH_half_zero hec (ha i (Finset.mem_insert_self i s)) hs),
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) (fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      hf i (Finset.mem_insert_self i s)]
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
