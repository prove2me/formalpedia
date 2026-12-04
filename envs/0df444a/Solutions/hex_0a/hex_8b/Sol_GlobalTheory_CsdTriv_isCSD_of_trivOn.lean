-- Prove2me | solution 1 for GlobalTheory.CsdTriv.isCSD_of_trivOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:24.993727+00:00
-- url     : https://prove2.me/submissions/08346a89-a19b-4b98-bb40-9a99ae9a9036

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Theorems.hex_34.hex_c0.Thm_GlobalTheory_CsdTriv_finId_finSingle
import Theorems.hex_de.hex_50.Thm_GlobalTheory_CsdTriv_conjFin_finSingle
import Theorems.hex_06.hex_15.Thm_GlobalTheory_CsdTriv_infId_pInf
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_CsdTriv_fin_eq_one
import Theorems.hex_22.hex_78.Thm_GlobalTheory_CsdTriv_inf_eq_one
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_CsdTriv_host_complexConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_CuspRep_pInf_complexConj
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CsdTriv
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
namespace GlobalTheory.CsdTriv
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (χ : HChar H.E), χ.TrivOn H.F → IsCSD H χ := by
  intro R H χ ht
  haveI : IsCMField H.E := H.isCMField_hostE
  have hU : ∀ k : H.Eˣ, Units.map (MonoidHomClass.toMonoidHom H.conj) k =
      cU (AlgEquiv.toRingEquiv (IsCMField.complexConj H.E)) k :=
    fun k => Units.ext (host_complexConj H k).symm
  refine ⟨fun w w' hw k => ?_, fun k => ?_⟩
  · have hp : GlobalTheory.Mem.Chr.ConjPl (AlgEquiv.toRingEquiv (IsCMField.complexConj H.E)) w w' :=
      (GlobalTheory.Mem.Chr.conjPl_iff_mem _ w w').2 fun x y hxy => hw x y (hxy.trans (host_complexConj H _))
    have h1 := fin_eq_one χ (fun _ t _ p => ht.1 p t) (Units.map (Neutral.B1.finiteSingle H.E w) (atFin w k))
    rw [conjFin_finSingle _ hp, map_mul, map_mul, finId_finSingle, finId_finSingle] at h1
    rw [hU]
    exact eq_inv_of_mul_eq_one_right h1
  · have h1 := inf_eq_one χ (fun _ t _ p => ht.2 p t)
      (Units.map (GlobalTheory.CuspRep.pInf H.E).toMonoidHom (Neutral.B1.diagUnits H.E k))
    have e : Units.map (starRingEnd (GlobalTheory.CuspRep.Cinf H.E)).toMonoidHom
        (Units.map (GlobalTheory.CuspRep.pInf H.E).toMonoidHom (Neutral.B1.diagUnits H.E k)) =
        Units.map (GlobalTheory.CuspRep.pInf H.E).toMonoidHom (Neutral.B1.diagUnits H.E (cU (AlgEquiv.toRingEquiv (IsCMField.complexConj H.E)) k)) :=
      Units.ext (GlobalTheory.CuspRep.pInf_complexConj (k : H.E)).symm
    have hinf : ∀ q : H.Eˣ, GlobalTheory.CuspRep.chiInf χ (Units.map (GlobalTheory.CuspRep.pInf H.E).toMonoidHom (Neutral.B1.diagUnits H.E q)) = χ.inf q := fun q => by
      rw [GlobalTheory.CuspRep.chiInf, MonoidHom.comp_apply, infId_pInf, HChar.inf, MonoidHom.comp_apply, infDiag,
        MonoidHom.finsetProd_apply]
      rfl
    rw [e, map_mul, hinf, hinf] at h1
    rw [hU]
    exact eq_inv_of_mul_eq_one_right h1
end GlobalTheory.CsdTriv
