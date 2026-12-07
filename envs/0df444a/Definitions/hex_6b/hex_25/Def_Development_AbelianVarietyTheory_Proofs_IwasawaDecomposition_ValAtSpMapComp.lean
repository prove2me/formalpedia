-- Prove2me | Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T18:46:11.068383+00:00
-- url     : https://prove2.me/theorems/6b259782-9e8d-506c-a54e-cc7f5e99561f
-- title:
--   Val At Sp Map Comp
-- statement:
--   Definitions and structural lemmas for Val At Sp Map Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtSpMapComp.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
namespace GlobalTheory.TrueGeo.HtIndep
section Values
variable {K : Type} [Field K] {Z : Scheme.{0}}
variable [IsIntegral Z]
end Values
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def act (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (y : AlgPt Y) : AlgPt Y :=
  ⟨spMap (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ y.1, by
    have e : (g : AlgebraicClosure F →+* AlgebraicClosure F).comp (algebraMap F (AlgebraicClosure F)) =
        algebraMap F (AlgebraicClosure F) := RingHom.ext g.commutes
    rw [Category.assoc, y.2, ← Spec.map_comp]
    exact congrArg (fun ρ => spMap ρ) e⟩
theorem act_symm_act (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (y : AlgPt Y) :
    act g.symm (act g y) = y := by
  refine Subtype.ext ?_
  change spMap (g.symm : AlgebraicClosure F →+* AlgebraicClosure F) ≫
    spMap (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ y.1 = y.1
  rw [← Category.assoc, ← Spec.map_comp]
  have e' : Spec.map (CommRingCat.ofHom (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫
      CommRingCat.ofHom (g.symm : AlgebraicClosure F →+* AlgebraicClosure F)) = 𝟙 _ := by
    have e : CommRingCat.ofHom (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫
        CommRingCat.ofHom (g.symm : AlgebraicClosure F →+* AlgebraicClosure F) = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext g.symm_apply_apply)
    rw [e, Spec.map_id]
  rw [e', Category.id_comp]
def actEquiv (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : AlgPt Y ≃ AlgPt Y where
  toFun := act g
  invFun := act g.symm
  left_inv := act_symm_act g
  right_inv := act_symm_act g.symm
variable {C : CxSt F} {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}
end GlobalTheory.TrueGeo.HtIndep


