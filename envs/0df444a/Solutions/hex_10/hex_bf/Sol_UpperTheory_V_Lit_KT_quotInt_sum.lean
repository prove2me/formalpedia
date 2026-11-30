-- Prove2me | solution 1 for UpperTheory.V.Lit.KT.quotInt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:56.290171+00:00
-- url     : https://prove2.me/submissions/924eee43-a84d-4ec1-bcff-39b0d50af84d

import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_46.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdNull
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdCount
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c9.hex_08.Thm_UpperTheory_V_Af_Rs_fdFin
import Theorems.hex_3e.hex_d6.Thm_UpperTheory_V_Af_Rs_stripIm
import Theorems.hex_eb.hex_bc.Thm_UpperTheory_V_Af_Rs_volMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
namespace UpperTheory.V.Lit.KT
private theorem fdFin' : Rs.FdFin := Rs.fdFin (Rs.stripIm Rs.volMap) Rs.volMap
private theorem contSL (γ : SL(2, ℤ)) : Continuous fun z : ℍ => γ • z :=
  continuous_const_smul (γ : GL (Fin 2) ℝ)
private theorem intOn {φ : ℍ → ℂ} (hc : Continuous φ) {C : ℝ} (hb : ∀ z, ‖φ z‖ ≤ C) (γ : SL(2, ℤ)) :
    IntegrableOn (fun z : ℍ => φ (γ • z)) ModularGroup.fd :=
  Measure.integrableOn_of_bounded (M := C) fdFin'.2.ne (hc.comp (contSL γ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hb _)
end UpperTheory.V.Lit.KT
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.KT
namespace UpperTheory.V.Lit.KT
theorem _root_.solution (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] {ι : Type} (s : Finset ι) {φ : ι → ℍ → ℂ}
    (hc : ∀ i, Continuous (φ i)) (hb : ∀ i, ∃ C : ℝ, ∀ z, ‖φ i z‖ ≤ C) :
    quotInt H (fun z => ∑ i ∈ s, φ i z) = ∑ i ∈ s, quotInt H (φ i) := by
  haveI : Fintype (SL(2, ℤ) ⧸ H) := Fintype.ofFinite _
  simp only [quotInt, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ => integral_finset_sum _ fun i _ => intOn (hc i) (hb i).choose_spec _
end UpperTheory.V.Lit.KT
