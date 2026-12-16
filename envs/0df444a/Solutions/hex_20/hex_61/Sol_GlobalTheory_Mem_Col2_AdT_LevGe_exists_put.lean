-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.LevGe.exists_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:04:37.881997+00:00
-- url     : https://prove2.me/submissions/d11ca488-2be7-45f5-b540-1075fc4df1a7

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_ca.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrimeStatement
import Definitions.hex_bf.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DeepElementConjRationalAtBadPrimeStatement
import Definitions.hex_b4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLiftStatement
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepNearLiftsComponentMemLocalChartGroup
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_UG_P_afsplitC_prV_ne
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.LevGe
namespace GlobalTheory.Mem.Col2.AdT.LevGe
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) (κ : GL (Fin n) (TensorProduct F E (FiniteAdeleRing (𝓞 F) F))), κ ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) → ∃ x ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F), (∀ v', v' ≠ v → bc (prV (E := E) v') x = 1) ∧ bc (prV (E := E) v) x = bc (prV (E := E) v) κ := by
  intro F E _ _ _ _ _ σ n J v κ hκ
  classical
  refine ⟨Formalism.UG.P.afsplitU v (bc (prV (E := E) v) κ) 1,
    Formalism.UG.P.afsplitU_mem v σ J _ 1 (Formalism.UG.P.afsplit_bc_mem σ J v κ hκ) (one_mem _), fun w hw => ?_, ?_⟩
  · apply Units.ext
    rw [Formalism.UG.P.afsplit_coe_bc_prV, Formalism.UG.P.afsplitU_coe, Formalism.UG.P.afsplitC_prV_ne v w hw, Units.val_one, Units.val_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Formalism.UG.P.afsplit_right1 v _ 1
end GlobalTheory.Mem.Col2.AdT.LevGe
