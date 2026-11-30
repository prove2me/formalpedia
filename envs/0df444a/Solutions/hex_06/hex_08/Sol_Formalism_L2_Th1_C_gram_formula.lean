-- Prove2me | solution 1 for Formalism.L2.Th1.C.gram_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:09:43.083354+00:00
-- url     : https://prove2.me/submissions/7a12080c-2064-401d-8694-240ec294fd8a

import Definitions.hex_fe.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_GramFormula
import Definitions.hex_2b.hex_ee.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_UnitaryInverseIdentity
import Definitions.hex_27.hex_82.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SquareEqDiagOfQuadraticEven
import Mathlib
import Definitions.hex_87.hex_3a.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterExistsAllEmbeddings
import Definitions.hex_4e.hex_83.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_TraceDiagonalBis
import Theorems.hex_37.hex_29.Thm_Formalism_L2_Th1_C_Gram_coe_sum_nm
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_e5.hex_d3.Thm_Formalism_HermitianLattices_WeilRepresentation_gram_expansion
import Theorems.hex_e5.hex_ef.Thm_Formalism_L2_Th1_C_Calc_cls_add
import Theorems.hex_c9.hex_03.Thm_Formalism_L2_Th1_C_Calc_cls_eq
import Theorems.hex_b1.hex_51.Thm_Formalism_L2_Th1_C_Calc_cls_smul
import Theorems.hex_59.hex_22.Thm_Formalism_L2_Th1_C_Calc_cls_sum
import Theorems.hex_17.hex_bf.Thm_Formalism_L2_Th1_C_Calc_cob_add
import Theorems.hex_d2.hex_06.Thm_Formalism_L2_Th1_C_Calc_cob_adj
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_Th1_C_Calc_cob_phi
import Theorems.hex_ae.hex_67.Thm_Formalism_L2_Th1_C_Calc_phi_norm
import Theorems.hex_04.hex_b7.Thm_Formalism_L2_Th1_C_Calc_pt_smul
import Theorems.hex_76.hex_70.Thm_Formalism_L2_Th1_C_Calc_pt_sum
import Theorems.hex_91.hex_14.Thm_Formalism_L2_Th1_C_Calc_pt_toM
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Pts Calc Gram Formalism.HermitianLattices.IntegralLatticeDensity
namespace Formalism.L2.Th1.C
theorem _root_.solution : GramFormula := by
  intro K _ _ R l linv ph hFr O _ _ τ hE hB hF1 hN hA n _ k A σ u hu
  have D : Data R l linv τ := ⟨hFr.1, hFr.2.1, hE, hB⟩
  have key := Formalism.HermitianLattices.WeilRepresentation.gram_expansion (saRing O) O (ptsSub D σ) (Ser τ σ ⧸ lgSub D σ)
    (phi D ph) nm (cob_add D hF1) (fun α a b => cob_adj D (hA α) a b)
    (fun α u => phi_norm D (hN α) u) n k A (fun j => toM D (u j) (hu j))
  simp only [cob_phi, pt_smul, pt_toM] at key
  unfold phi at key
  simp only [pt_sum, pt_toM, ← cls_smul, coe_sum_nm] at key
  simp only [← cls_sum] at key
  rw [← cls_add, cls_eq] at key
  exact key
end Formalism.L2.Th1.C
