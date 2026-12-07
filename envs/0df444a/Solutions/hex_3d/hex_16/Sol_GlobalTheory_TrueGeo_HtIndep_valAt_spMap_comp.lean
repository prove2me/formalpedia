-- Prove2me | solution 1 for GlobalTheory.TrueGeo.HtIndep.valAt_spMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:53:19.504787+00:00
-- url     : https://prove2.me/submissions/ac020940-c52a-4d84-91f5-c4e370c99b29

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
import Theorems.hex_02.hex_08.Thm_GlobalTheory_TrueGeo_HtIndep_below_spMap_comp
import Theorems.hex_3d.hex_82.Thm_GlobalTheory_TrueGeo_HtIndep_valAt_of_factor
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_a8.hex_9a.Thm_GlobalTheory_TrueGeo_Base_valAt_stalk
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtIndep
variable {K : Type} [Field K] {Z : Scheme.{0}}
variable [IsIntegral Z]
namespace GlobalTheory.TrueGeo.HtIndep
theorem _root_.solution (ψ : K →+* K) (y : Sp K ⟶ Z) (f : Z.functionField) :
    valAt (spMap ψ ≫ y) f = ψ (valAt y f) := by
  by_cases h : RegAt (below y) f
  · obtain ⟨a, rfl⟩ := h
    rw [Base.valAt_stalk y]
    refine valAt_of_factor (below y) _ (below_spMap_comp ψ y)
      (Scheme.stalkClosedPointTo y ≫ CommRingCat.ofHom ψ) ?_ a
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  · have h' : ¬ RegAt (below (spMap ψ ≫ y)) f := by rwa [below_spMap_comp]
    rw [valAt, dif_neg h', valAt, dif_neg h, map_zero]
end GlobalTheory.TrueGeo.HtIndep
