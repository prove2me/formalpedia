-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.norm_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:59.684093+00:00
-- url     : https://prove2.me/submissions/d8e3b2ba-e35c-4bc1-8f7e-70c1412741b4

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e4.hex_cd.Thm_GlobalTheory_SmoothForms_NormInf_infHt_le_height
import Theorems.hex_4f.hex_91.Thm_GlobalTheory_SmoothForms_NormInf_norm_entry_le_opNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (τ : D.what₂.Tau) (g : GA D V)
    (y : Fin V.rank → ℂ) {δ : ℝ} (hδ : ∀ j, ‖y j‖ ≤ δ) (i : Fin V.rank) :
    ‖(archM V (θ τ) g).mulVec y i‖ ≤ (V.rank + 1) * (height θ V g * δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ i)
  have h1 : ∀ j, ‖archM V (θ τ) g i j‖ ≤ height θ V g := fun j =>
    (GlobalTheory.SmoothForms.NormInf.norm_entry_le_opNorm (infMat D.sp.cm.sig V.gram (θ τ) g) i j).trans
      (NNReal.coe_le_coe.2 (((le_max_left _ _).trans (le_max_right _ _)).trans
        (GlobalTheory.SmoothForms.NormInf.infHt_le_height θ V τ g)))
  change ‖∑ j, archM V (θ τ) g i j * y j‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (height θ V g * δ : ℝ) fun j _ => ?_).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (h1 j) (hδ j) (norm_nonneg _) (NNReal.coe_nonneg _)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    linarith
end GlobalTheory.HolDict.ShortVec
