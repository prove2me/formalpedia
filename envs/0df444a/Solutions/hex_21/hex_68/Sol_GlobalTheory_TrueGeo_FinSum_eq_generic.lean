-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinSum.eq_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:15.173672+00:00
-- url     : https://prove2.me/submissions/094fc7a5-ad9e-4f3e-ae86-6a8b88868dc9

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommonStatement
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFiniteStatement
import Definitions.hex_14.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaOrderStatement
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinSum
variable {F : Type} [Field F] [NumberField F] {Z : Scheme.{0}} [IsIntegral Z] {q : Z ⟶ Sp (𝓞 F)}
namespace GlobalTheory.TrueGeo.FinSum
theorem _root_.solution (hZ : IsArithVar q 0) {z : Z} (hz : (q z).asIdeal = ⊥) : z = genericPoint Z := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.fromSpecResidueField z ≫ q)
  have e : q z = Spec.map φ (IsLocalRing.closedPoint _) := by
    rw [hφ]
    exact congrArg q (Scheme.fromSpecResidueField_apply _ _).symm
  have hi : Function.Injective φ.hom := (injective_iff_map_eq_zero _).2 fun a ha => by
    have : a ∈ (q z).asIdeal := by
      rw [e]
      change φ.hom a ∈ IsLocalRing.maximalIdeal _
      rw [ha]
      exact zero_mem _
    rwa [hz] at this
  exact SmallSecHeight.eq_genericPoint hZ ((RingHom.charZero_iff hi).1 (inferInstanceAs (CharZero (𝓞 F))))
end GlobalTheory.TrueGeo.FinSum
