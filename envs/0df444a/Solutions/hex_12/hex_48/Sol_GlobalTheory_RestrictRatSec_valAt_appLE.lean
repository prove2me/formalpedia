-- Prove2me | solution 1 for GlobalTheory.RestrictRatSec.valAt_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:12.38348+00:00
-- url     : https://prove2.me/submissions/36c35903-480b-40f0-8b40-6029ca7e9923

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Theorems.hex_22.hex_92.Thm_GlobalTheory_RestrictRatSec_top_le_of_below
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_TrueGeo_OfModel_valAt_fnOf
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option autoImplicit false
open GlobalTheory GlobalTheory.RestrictRatSec
namespace GlobalTheory.RestrictRatSec
theorem _root_.solution {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) (y : Sp K ⟶ Y)
    (z : Sp K ⟶ X) (e : z = y ≫ j) {U : X.Opens} {W : Y.Opens} (l : W ≤ j ⁻¹ᵁ U) (hW : below y ∈ W)
    (h : genericPoint Y ∈ W) (hz : ⊤ ≤ z ⁻¹ᵁ U) (a : Γ(X, U)) :
    valAt y (fnOf W h ((j.appLE U W l).hom a)) =
      (z.appLE U ⊤ hz ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom a := by
  subst e
  rw [OfModel.valAt_fnOf y hW (top_le_of_below y hW), ← Scheme.Hom.appLE_comp_appLE y j U W ⊤ l
    (top_le_of_below y hW)]
  rfl
end GlobalTheory.RestrictRatSec
