-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restTypes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:44.828489+00:00
-- url     : https://prove2.me/submissions/70bef221-12ae-40e3-adf7-f6540daf4d39

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_67.hex_9e.Thm_Formalism_MainNotions_G_ColumnFamilies_isoSub_glOps_eq_bot_of_not_dominant
import Theorems.hex_1b.hex_1a.Thm_Formalism_MainNotions_G_ColumnFamilies_isIsotypicProj_of_decomposition
import Theorems.hex_cd.hex_3d.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_isotypic_iff_projections
import Theorems.hex_de.hex_56.Thm_Formalism_MainNotions_G_ColumnFamilies_weights_generated_dominated
import Theorems.hex_39.hex_7e.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_formula_char_zero
import Theorems.hex_48.hex_bc.Thm_Formalism_MainNotions_G_GLWeightTheory_dividedPower_formula_char_zero
import Theorems.hex_a2.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_component_weight_mem
import Theorems.hex_b9.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_monomials_are_weight_vectors
import Theorems.hex_f5.hex_b5.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_locally_finite
import Theorems.hex_6d.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_operators_gl_relations
import Theorems.hex_39.hex_65.Thm_Formalism_MainNotions_G_GLWeightTheory_stable_subspace_complete_reducibility
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_79.hex_7b.Thm_Formalism_MainNotions_G_Joints_isGLRep_glOps
import Theorems.hex_c7.hex_d7.Thm_Formalism_MainNotions_G_Joints_isoDecomp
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestTypes := by
  classical
  intro F _ _ N LL n S pi hpi G
  have h2 := weight_condition_from_integral_form D
  obtain ⟨e, sys⟩ := isoDecomp (glOps F n LL S) D h2 (isGLRep_glOps F (Fin N) LL n S)
  rw [mem_iSup_isotypic_iff_projections LL S sys pi G]
  constructor
  · intro h ν hν hdom
    obtain ⟨lam, hlam, hle⟩ := weights_generated_dominated LL S D sys G pi h ν hν
    exact hpi.2 lam hlam ν hdom hle
  · intro h mu hne
    have hw := isotypic_component_weight_mem LL S (stable_subspace_complete_reducibility D h2) polynomial_operators_gl_relations monomials_are_weight_vectors polynomial_locally_finite dividedPower_formula_char_zero binomial_formula_char_zero
      e (isIsotypicProj_of_decomposition LL S sys) G mu hne
    refine h mu hw ?_
    by_contra hnd
    have h3 := sys.mem mu G
    rw [isoSub_glOps_eq_bot_of_not_dominant LL S D mu hnd] at h3
    exact hne ((Submodule.mem_bot F).1 h3)
end Formalism.MainNotions.G.ColumnFamilies
