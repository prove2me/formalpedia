-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.nonempty_equiv_contragredient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:31.014398+00:00
-- url     : https://prove2.me/submissions/947cf830-ef20-4821-8782-0e7e2fbfd5d7

import Mathlib
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_eb.hex_09.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_Character
import Definitions.hex_61.hex_2c.Def_GroundTheory_AutomorphicForms_WhittakerLocal
import Definitions.hex_65.hex_32.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_MapThetaTInvariant
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Theorems.hex_26.hex_84.Thm_GroundTheory_Automorphic_ContragredientTranspose_isIrreducible_comp
import Theorems.hex_f5.hex_43.Thm_GroundTheory_Automorphic_ContragredientTranspose_map_thetaT_eq
import Theorems.hex_a4.hex_db.Thm_GroundTheory_Automorphic_ContragredientTranspose_continuous_thetaT
import Theorems.hex_39.hex_03.Thm_GroundTheory_Automorphic_ContragredientTranspose_distChar_biTranslL
import Theorems.hex_48.hex_40.Thm_GroundTheory_Automorphic_ContragredientTranspose_distChar_comp
import Theorems.hex_48.hex_82.Thm_GroundTheory_Automorphic_ContragredientTranspose_distChar_contragredient
import Theorems.hex_95.hex_0a.Thm_GroundTheory_Automorphic_ContragredientTranspose_distribution_transpose_invariant
import Theorems.hex_92.hex_5d.Thm_GroundTheory_Automorphic_ContragredientTranspose_nonempty_equiv_of_distChar_eq
import Theorems.hex_91.hex_57.Thm_GroundTheory_Automorphic_Measures_inv_eq_self_GL
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv
import Theorems.hex_37.hex_12.Thm_GroundTheory_Automorphic_Whittaker_isIrreducible_contragredient
import Theorems.hex_6e.hex_3a.Thm_GroundTheory_Automorphic_isAdmissible_contragredient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open MeasureTheory Measure GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) F) V) (hπ : IsAdmissible π) [π.IsIrreducible] :
    Nonempty ((contragredient π).Equiv
      (π.comp (thetaT : GL (Fin n) F ≃* GL (Fin n) F).toMonoidHom)) := by
  let _ : MeasurableSpace (GL (Fin n) F) := _root_.borel _
  have : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  set μ : Measure (GL (Fin n) F) := haar
  have : μ.IsMulRightInvariant := Measures.isMulRightInvariant_GL F n μ
  have : μ.IsInvInvariant := ⟨Measures.inv_eq_self_GL F n μ⟩
  have hc : Continuous (thetaT : GL (Fin n) F ≃* GL (Fin n) F) := continuous_thetaT
  have hc' : Continuous (thetaT : GL (Fin n) F ≃* GL (Fin n) F).symm := continuous_thetaT
  have := isIrreducible_contragredient hπ
  have := isIrreducible_comp π (thetaT : GL (Fin n) F ≃* GL (Fin n) F)
  refine nonempty_equiv_of_distChar_eq (μ := μ) (isAdmissible_contragredient hπ)
    (isAdmissible_comp _ hc hc' hπ) ?_
  refine LinearMap.ext fun f => ?_
  rw [distChar_contragredient, distChar_comp μ _ hc hc' (map_thetaT_eq μ) hπ]
  have e : compHomeoL (mulEquivHomeo (thetaT : GL (Fin n) F ≃* GL (Fin n) F) hc hc').symm f =
      compHomeoL transposeHomeo (compHomeoL (Homeomorph.inv (GL (Fin n) F)) f) :=
    Subtype.ext (funext fun x => rfl)
  rw [e, distribution_transpose_invariant (distChar μ π hπ) (fun g f => distChar_biTranslL μ hπ g f)]
end GroundTheory.Automorphic.ContragredientTranspose
