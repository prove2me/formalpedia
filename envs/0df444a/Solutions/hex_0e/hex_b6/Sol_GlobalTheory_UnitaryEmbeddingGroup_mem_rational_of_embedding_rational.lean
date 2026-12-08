-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingGroup.mem_rational_of_embedding_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:44.115526+00:00
-- url     : https://prove2.me/submissions/96ed831e-28e9-4413-8dd0-d219d1bcc635

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Theorems.hex_0d.hex_bc.Thm_GlobalTheory_UnitaryEmbeddingGroup_map_inj
import Theorems.hex_a3.hex_8b.Thm_GlobalTheory_UnitaryEmbeddingGroup_matA_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_dc.hex_cd.Thm_Formalism_L2_DIV_map_inj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_16.hex_63.Thm_GlobalTheory_RealType_unitaryEmbedding_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingGroup
variable {D : D7}
local infixl:70 " ⋆ₘ " => HMul.hMul
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
namespace GlobalTheory.UnitaryEmbeddingGroup
theorem _root_.solution (h : GA D A) (hg : stabilizerEmbedding d h ∈ GQ B) : h ∈ GQ A := by
  obtain ⟨γE, hγE, e⟩ := Subgroup.mem_subgroupOf.1 hg
  set P := frameMat B A d.ι
  set Q := GlobalTheory.UnitaryEmbeddingProperties.qM d
  have e0 : matHom B (stabilizerEmbedding d h) = Formalism.UG.bc (incA D) γE := e.symm
  have e1 : (matHom B (stabilizerEmbedding d h)).1 = γE.val.map (incA D) := by
    rw [e0]; rfl
  have e2 : (matHom B (stabilizerEmbedding d h⁻¹)).1 = (γE⁻¹).val.map (incA D) := by
    have i1 : stabilizerEmbedding d h⁻¹ = (stabilizerEmbedding d h)⁻¹ := map_inv (MonoidHom.mk' (stabilizerEmbedding d) (GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_mul d)) h
    rw [i1, map_inv, e0, ← map_inv]; rfl
  have hA1 : (Q ⋆ₘ γE.val ⋆ₘ P).map (incA D) = (matHom A h).1 := by
    rw [matA_eq d h, e1, Matrix.map_mul, Matrix.map_mul]
  have hA2 : (Q ⋆ₘ (γE⁻¹).val ⋆ₘ P).map (incA D) = (matHom A h⁻¹).1 := by
    rw [matA_eq d h⁻¹, e2, Matrix.map_mul, Matrix.map_mul]
  let M : GL (Fin A.rank) D.host.E := ⟨Q ⋆ₘ γE.val ⋆ₘ P, Q ⋆ₘ (γE⁻¹).val ⋆ₘ P,
    map_inj (by
      show (Q ⋆ₘ γE.val ⋆ₘ P ⋆ₘ (Q ⋆ₘ (γE⁻¹).val ⋆ₘ P)).map (incA D) =
        (1 : Matrix (Fin A.rank) (Fin A.rank) D.host.E).map (incA D)
      rw [Matrix.map_mul, hA1, hA2, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]),
    map_inj (by
      show (Q ⋆ₘ (γE⁻¹).val ⋆ₘ P ⋆ₘ (Q ⋆ₘ γE.val ⋆ₘ P)).map (incA D) =
        (1 : Matrix (Fin A.rank) (Fin A.rank) D.host.E).map (incA D)
      rw [Matrix.map_mul, hA1, hA2, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)])⟩
  have hu : M ∈ Formalism.UG.UJ (D.sp.cm.sig : D.host.E →+* D.host.E) A.gram := by
    show Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (Q ⋆ₘ γE.val ⋆ₘ P) * A.gram * (Q ⋆ₘ γE.val ⋆ₘ P) = A.gram
    apply map_inj
    show (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (Q ⋆ₘ γE.val ⋆ₘ P) * A.gram * (Q ⋆ₘ γE.val ⋆ₘ P)).map (incA D) =
      A.gram.map (incA D)
    rw [Matrix.map_mul, Matrix.map_mul, ← GlobalTheory.AutFunCounterexample.cT_map_gen, hA1]
    exact h.2
  refine Subgroup.mem_subgroupOf.2 ⟨M, hu, Units.ext ?_⟩
  exact hA1
end GlobalTheory.UnitaryEmbeddingGroup
