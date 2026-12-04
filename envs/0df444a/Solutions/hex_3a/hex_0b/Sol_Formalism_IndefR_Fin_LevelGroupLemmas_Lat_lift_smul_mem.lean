-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.lift_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:12.985968+00:00
-- url     : https://prove2.me/submissions/1598d9c8-eb8e-4008-ab65-421821fb5c78

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_98.hex_17.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul
import Theorems.hex_ef.hex_a1.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_neg
import Theorems.hex_76.hex_d8.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul_smul_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution {y : Af D.host.F ⊗[D.host.F] D.host.E} (hy : y ∈ intAE D) {u : WO S T}
    (hu : u ∈ latAll S T ΛS ΛT) : lift y • u ∈ latAll S T ΛS ΛT := by
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨b, hb, o, rfl⟩ := hz
    rw [lift_tmul]
    exact lift_tmul_smul_mem hb o hu
  | zero => rw [lift_zero, zero_smul]; exact zero_mem _
  | add x y _ _ hx hy => rw [lift_add, add_smul]; exact add_mem hx hy
  | neg x _ hx => rw [lift_neg, neg_smul]; exact neg_mem hx
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
