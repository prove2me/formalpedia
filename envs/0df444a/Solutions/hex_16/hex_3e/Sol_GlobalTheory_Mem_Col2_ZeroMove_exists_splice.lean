-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ZeroMove.exists_splice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:46.182771+00:00
-- url     : https://prove2.me/submissions/cf4cdd5b-b617-490b-85c5-6e0eac3dce89

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_UG_P_afsplitC_prV_ne
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ZeroMove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.ZeroMove
theorem _root_.solution {n : ℕ} (sg : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (W : Finset (HeightOneSpectrum (𝓞 F)))
    (x : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (hx : x ∈ UPts sg J (FiniteAdeleRing (𝓞 F) F)) :
    ∃ κ ∈ UPts sg J (FiniteAdeleRing (𝓞 F) F), (∀ v ∈ W, bc (prV (E := E) v) κ = bc (prV (E := E) v) x) ∧
      ∀ v ∉ W, bc (prV (E := E) v) κ = 1 := by
  classical
  have hne : ∀ (v w : HeightOneSpectrum (𝓞 F)), w ≠ v → ∀ (h : GL (Fin n) (E ⊗[F] v.adicCompletion F))
      (k : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)),
      bc (prV (E := E) w) (Formalism.UG.P.afsplitU v h k) = bc (prV (E := E) w) k := by
    intro v w hw h k
    apply Units.ext
    rw [Formalism.UG.P.afsplit_coe_bc_prV, Formalism.UG.P.afsplitU_coe, Formalism.UG.P.afsplitC_prV_ne v w hw,
      ← Formalism.UG.P.afsplit_coe_bc_prV]
  induction W using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun v hv => absurd hv (Finset.notMem_empty v), fun v _ => map_one _⟩
  | insert v W hvW ih =>
    obtain ⟨κ, hκ, h1, h2⟩ := ih
    refine ⟨Formalism.UG.P.afsplitU v (bc (prV (E := E) v) x) κ,
      Formalism.UG.P.afsplitU_mem v sg J _ _ (Formalism.UG.P.afsplit_bc_mem sg J v x hx) hκ, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases e : w = v
      · subst e
        exact Formalism.UG.P.afsplit_right1 _ _ _
      · rw [hne v w e]
        exact h1 w ((Finset.mem_insert.1 hw).resolve_left e)
    · have e : w ≠ v := fun e => hw (e ▸ Finset.mem_insert_self _ _)
      rw [hne v w e]
      exact h2 w fun h => hw (Finset.mem_insert_of_mem h)
end GlobalTheory.Mem.Col2.ZeroMove
