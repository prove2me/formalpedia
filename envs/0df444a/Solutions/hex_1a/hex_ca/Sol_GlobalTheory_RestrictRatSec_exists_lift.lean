-- Prove2me | solution 1 for GlobalTheory.RestrictRatSec.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:45:06.108581+00:00
-- url     : https://prove2.me/submissions/2f52f791-3a42-4b05-b809-8a29bb13c2e2

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {X Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) [SurjectiveOnStalks j] (x : Y)
    {f : Y.functionField} (hf : UnitAt x f) :
    ∃ (W : X.Opens) (hx : j x ∈ W) (a : Γ(X, W)), j x ∈ X.basicOpen a ∧
      fnOf (j ⁻¹ᵁ W) (gen_mem (x := x) hx) ((j.appLE W _ le_rfl).hom a) = f := by
  obtain ⟨b, -, hb⟩ := id hf
  obtain ⟨b', rfl⟩ := j.stalkMap_surjective x b
  obtain ⟨W, hx, a, rfl⟩ := X.presheaf.exists_germ_eq b'
  have e : fnOf (j ⁻¹ᵁ W) (gen_mem (x := x) hx) ((j.app W).hom a) = f := by
    rw [← algebraMap_germ (x := x) hx, ← hb]
    exact congrArg _ (Scheme.Hom.germ_stalkMap_apply j W x hx a).symm
  refine ⟨W, hx, a, ?_, by rw [← Scheme.Hom.app_eq_appLE]; exact e⟩
  have := (unitAt_fnOf_iff (U := j ⁻¹ᵁ W) (x := x) hx _ _).1 (e ▸ hf)
  rw [← Scheme.preimage_basicOpen] at this
  exact this
end GlobalTheory.RestrictRatSec
