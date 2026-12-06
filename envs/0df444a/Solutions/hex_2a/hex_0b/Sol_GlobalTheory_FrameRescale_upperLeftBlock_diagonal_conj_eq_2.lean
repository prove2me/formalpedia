-- Prove2me | solution 2 for GlobalTheory.FrameRescale.upperLeftBlock_diagonal_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:48:07.602179+00:00
-- url     : https://prove2.me/submissions/c1b70fd4-bdc7-4389-9b6c-31c1ecb43c0c

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameRescaleConjReductionsDiagonal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_49.hex_2e.Thm_GlobalTheory_SeeConjRead_diagGL_conj_apply
import Theorems.hex_20.hex_27.Thm_GlobalTheory_SeeConjRead_diagGL_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.FrameRescale
open Matrix
variable {D : D7}
local notation "𝒪" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.FrameRescale
theorem _root_.solution {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) (dn : Fin n → κˣ) (d : Fin r → κˣ)
    (hd : ∀ i : Fin r, dn (Fin.castLE hr i) = d i) (X : GL (Fin n) κ) :
    Formalism.L2.DIV.upperLeftBlock hr ((diagGL dn)⁻¹ * X * diagGL dn) = (diagGL d)⁻¹ * Formalism.L2.DIV.upperLeftBlock hr X * diagGL d := by
  have key : ∀ (e : Fin n → κˣ) (Y : GL (Fin n) κ), Y ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) →
      (diagGL e)⁻¹ * Y * diagGL e ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) := by
    intro e Y hY i j hij
    rw [diagGL_conj_apply, hY hij, mul_zero, zero_mul]
  by_cases hX : X ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r)
  · apply Units.ext
    rw [Formalism.L2.DIV.upper_block_val_submatrix hr (key dn X hX)]
    ext i j
    rw [Matrix.submatrix_apply, diagGL_conj_apply, diagGL_conj_apply, Formalism.L2.DIV.upper_block_val_submatrix hr hX,
      Matrix.submatrix_apply, hd, hd]
  · have hY : (diagGL dn)⁻¹ * X * diagGL dn ∉ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) := by
      intro h
      apply hX
      have := key (fun i => (dn i)⁻¹) _ h
      rwa [← diagGL_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc,
        mul_inv_cancel, mul_one] at this
    unfold Formalism.L2.DIV.upperLeftBlock Formalism.L2.DIV.ext1
    rw [dif_neg hX, dif_neg hY, mul_one, inv_mul_cancel]
end GlobalTheory.FrameRescale
