-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.v_cornerU_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:18.660415+00:00
-- url     : https://prove2.me/submissions/7c952b5c-b1b8-4ca4-93fd-a9bb45537024

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureUniqueSigmaCompactNormalisedCompactOpStatement
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroupStatement
import Definitions.hex_47.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitaryStatement
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCell
import Theorems.hex_58.hex_8b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_diag_inv_of_diag
import Theorems.hex_1c.hex_02.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_diag_mul_mul_diag_apply
import Theorems.hex_b5.hex_b9.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_diag_inv_mul_diag
import Theorems.hex_41.hex_10.Thm_GlobalTheory_BorelUMod_v_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.WeylCell.WeylUnipotentShell
theorem _root_.solution {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} (k : Fin (n / 2))
    (t : GU σ n) (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) (u : GU σ n) :
    Valued.v (cornerU k (t⁻¹ * u * t)) =
      WithZero.exp (2 * ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) *
        Valued.v (cornerU k u) := by
  unfold cornerU
  rw [diag_mul_mul_diag_apply _ _ _ (diag_inv_of_diag t ht) ht]
  have h1 := diag_inv_mul_diag t ht (lo k)
  have h2 := (GlobalTheory.LGrp.mem_GU_iff σ n (t : GL (Fin n) L)).1 t.2 (lo k) (lo k)
  rw [← Subgroup.coe_inv] at h2
  have h0 : ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k) ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h3 : Valued.v ((((t⁻¹ : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k)) =
      WithZero.exp (ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) := by
    rw [eq_inv_of_mul_eq_one_left h1, map_inv₀, GlobalTheory.BorelUMod.v_eq_exp h0, ← WithZero.exp_neg, neg_neg]
  have h4 : Valued.v (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k).rev (lo k).rev) =
      WithZero.exp (ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) (lo k) (lo k))) := by
    rw [← h3, h2, hσ]
  rw [map_mul, map_mul, h3, h4, two_mul, WithZero.exp_add, mul_right_comm]
end GlobalTheory.WeylCell.WeylUnipotentShell
