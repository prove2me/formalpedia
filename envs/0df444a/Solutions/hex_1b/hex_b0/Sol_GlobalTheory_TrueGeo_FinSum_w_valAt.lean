-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinSum.w_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:54:42.919087+00:00
-- url     : https://prove2.me/submissions/036bc111-b7b7-4d64-9d6b-6d3e90c1587d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommonStatement
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFiniteStatement
import Definitions.hex_14.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaOrderStatement
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_TrueGeo_OfModel_eval_pull
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_TrueGeo_OfModel_valAt_fnOf
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_TrueGeo_OfModel_w_unit
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinSum
variable {F : Type} [Field F] [NumberField F] {Z : Scheme.{0}} [IsIntegral Z] {q : Z ⟶ Sp (𝓞 F)}
namespace GlobalTheory.TrueGeo.FinSum
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : Sp (AlgebraicClosure F) ⟶ Z)
    (yt : Sp e.O ⟶ Z) (h : spMap e.O.subtype ≫ yt = y) {u : Z.functionField}
    (hu : UnitAt (yt (IsLocalRing.closedPoint e.O)) u) : e.w (valAt y u) = 1 := by
  obtain ⟨U, hU, hu⟩ := hu.exists_nhds
  obtain ⟨a, ha⟩ := exists_unit_fnOf_eq hu
  have ht : ⊤ ≤ yt ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem (R := .of e.O) yt hU).ge
  have h₁ : ⊤ ≤ y ⁻¹ᵁ U := fun x _ => by
    change y x ∈ U
    rw [← h]
    exact ht (x := spMap e.O.subtype x) trivial
  have h₂ : below y ∈ U := h₁ trivial
  have h₃ := OfModel.eval_pull e.O.subtype (𝟙 Z) y yt (h.trans (Category.comp_id _).symm) (U := U) (W := U)
    le_rfl h₁ ht a
  have h₄ : (Scheme.Hom.appLE (𝟙 Z) U U le_rfl).hom a = a := by
    exact congrArg (fun ψ => ψ.hom a.val) (Z.presheaf.map_id (Opposite.op U))
  rw [← ha (gen_mem h₂), OfModel.valAt_fnOf y h₂ h₁, ← h₄, h₃]
  exact OfModel.w_unit e (a.isUnit.map _)
end GlobalTheory.TrueGeo.FinSum
