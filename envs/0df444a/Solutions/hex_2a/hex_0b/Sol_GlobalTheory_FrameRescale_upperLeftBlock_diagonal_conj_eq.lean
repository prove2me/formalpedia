-- Prove2me | solution 1 for GlobalTheory.FrameRescale.upperLeftBlock_diagonal_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:21.624063+00:00
-- url     : https://prove2.me/submissions/4df76a1e-a06a-4a8a-9bae-6ed0618b1a38

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameRescaleConjReductionsDiagonal
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_49.hex_2e.Thm_GlobalTheory_SeeConjRead_diagGL_conj_apply
import Theorems.hex_20.hex_27.Thm_GlobalTheory_SeeConjRead_diagGL_inv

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
theorem solution {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) (dn : Fin n → κˣ) (d : Fin r → κˣ)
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
