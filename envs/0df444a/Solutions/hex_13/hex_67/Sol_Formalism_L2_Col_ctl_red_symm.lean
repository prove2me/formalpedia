-- Prove2me | solution 1 for Formalism.L2.Col.ctl_red_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:32.354664+00:00
-- url     : https://prove2.me/submissions/d6d89340-9cd2-4270-91d3-3de0a815c97f

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} {κ : Sp E N ≃ₗ[E] Sp E N} (hκ : κ ∈ GLint E N P) {H : GL (Fin N) (𝓞 E ⧸ P.asIdeal)}
    (hred : ∀ x ∈ stdAt E N P, redV P (κ x) = (H⁻¹).1.mulVec (redV P x)) :
    ∀ x ∈ stdAt E N P, redV P (κ.symm x) = H.1.mulVec (redV P x) := by
  intro x hx
  have hκ' : ∀ y, κ y ∈ stdAt E N P ↔ y ∈ stdAt E N P := hκ
  have hy : κ.symm x ∈ stdAt E N P := (hκ' _).mp (by rw [LinearEquiv.apply_symm_apply]; exact hx)
  have h := hred _ hy
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
end Formalism.L2.Col
