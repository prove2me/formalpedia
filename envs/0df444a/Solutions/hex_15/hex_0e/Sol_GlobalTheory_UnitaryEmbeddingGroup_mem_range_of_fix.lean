-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingGroup.mem_range_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:05:28.933523+00:00
-- url     : https://prove2.me/submissions/9d6eb331-e304-4cac-b15a-601dcb795fb3

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Theorems.hex_f4.hex_f6.Thm_GlobalTheory_UnitaryEmbeddingGroup_mt_inv_mul
import Theorems.hex_0b.hex_ac.Thm_GlobalTheory_UnitaryEmbeddingGroup_mt_mul_inv
import Theorems.hex_a1.hex_72.Thm_GlobalTheory_UnitaryEmbeddingGroup_unit_gen
import Theorems.hex_03.hex_56.Thm_GlobalTheory_UnitaryEmbeddingGroup_fix_P
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_UnitaryEmbeddingGroup_fix_ker
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_AutFunCompare_embRel_iff
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_8d.hex_19.Thm_GlobalTheory_AutFunCounterexample_gram_pull
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_a6.hex_4d.Thm_GlobalTheory_FunObj_embRel_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_30.Thm_GlobalTheory_UnitaryEmbeddingProperties_qM_mul_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
variable (hε : ε ≠ 0)
include hε
namespace GlobalTheory.UnitaryEmbeddingGroup
theorem _root_.solution (g : GA D B) (hg : mt B g ⋆ₘ d.a.map (incA D) = d.a.map (incA D)) : ∃ h, stabilizerEmbedding d h = g := by
  set P' := (frameMat B A d.ι).map (incA D)
  set Q' := (GlobalTheory.UnitaryEmbeddingProperties.qM d).map (incA D)
  have hg' : mt B g⁻¹ ⋆ₘ d.a.map (incA D) = d.a.map (incA D) := by
    conv_lhs => rw [← hg, ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
  have e1 : mt B g ⋆ₘ P' = P' ⋆ₘ (Q' ⋆ₘ mt B g ⋆ₘ P') := fix_P d hε g hg
  have e2 : mt B g⁻¹ ⋆ₘ P' = P' ⋆ₘ (Q' ⋆ₘ mt B g⁻¹ ⋆ₘ P') := fix_P d hε g⁻¹ hg'
  have hQP : Q' ⋆ₘ P' = 1 := GlobalTheory.UnitaryEmbeddingProperties.qM_mul_map _ d
  have hXY : Q' ⋆ₘ mt B g ⋆ₘ P' ⋆ₘ (Q' ⋆ₘ mt B g⁻¹ ⋆ₘ P') = 1 := by
    rw [Matrix.mul_assoc (Q' ⋆ₘ mt B g), ← e2, ← Matrix.mul_assoc, Matrix.mul_assoc Q', mt_mul_inv, Matrix.mul_one, hQP]
  have hYX : Q' ⋆ₘ mt B g⁻¹ ⋆ₘ P' ⋆ₘ (Q' ⋆ₘ mt B g ⋆ₘ P') = 1 := by
    rw [Matrix.mul_assoc (Q' ⋆ₘ mt B g⁻¹), ← e1, ← Matrix.mul_assoc, Matrix.mul_assoc Q', mt_inv_mul, Matrix.mul_one, hQP]
  have hJA : A.gram.map (incA D) = Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) P' ⋆ₘ B.gram.map (incA D) ⋆ₘ P' := by
    rw [← GlobalTheory.AutFunCounterexample.gram_pull B A d.ι d.isom, Matrix.map_mul, Matrix.map_mul, GlobalTheory.AutFunCounterexample.cT_map_gen]
  have hU : Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) (mt B g) * B.gram.map (incA D) * mt B g =
      B.gram.map (incA D) := g.2
  have hX : Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) (Q' ⋆ₘ mt B g ⋆ₘ P') * A.gram.map (incA D) * (Q' ⋆ₘ mt B g ⋆ₘ P') =
      A.gram.map (incA D) := by
    rw [hJA]
    exact unit_gen _ _ _ _ _ e1.symm hU
  let hm : GA D A := ⟨⟨Q' ⋆ₘ mt B g ⋆ₘ P', Q' ⋆ₘ mt B g⁻¹ ⋆ₘ P', hXY, hYX⟩, hX⟩
  have hrel : EmbRel B A d.ι g hm := ⟨e1, fun x hx => fix_ker d hε g hg x hx⟩
  exact ⟨hm, ((embRel_iff d hm g).1 hrel).symm⟩
end GlobalTheory.UnitaryEmbeddingGroup
