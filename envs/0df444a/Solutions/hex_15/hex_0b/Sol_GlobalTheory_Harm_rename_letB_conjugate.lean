-- Prove2me | solution 1 for GlobalTheory.Harm.rename_letB_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:05.144666+00:00
-- url     : https://prove2.me/submissions/035cb175-44ba-4055-9b2d-4f7cb2d8618f

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_Harm_thetaLetterEquiv_conjugate
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
variable {n}
namespace GlobalTheory.Harm
theorem _root_.solution {τ : E →+* ℂ} (h : InPsi H τ)
    (i : Fin (Dw.mult (ComplexEmbedding.conjugate τ))) (v : Fin n → E) :
    rename (thetaLetterEquiv Dw n) (letB c (ComplexEmbedding.conjugate τ) i v) =
      yForm ⟨τ, h⟩ (i.cast (mult_conjEmb_of_mem Dw h)) fun k => embF c τ (FD.cc (v k)) := by
  rw [yForm_apply]
  simp only [Formalism.L2.Pj.letB, map_sum, map_mul, rename_C, rename_X, thetaLetterEquiv_conjugate Dw h]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  apply Subtype.ext
  show (ComplexEmbedding.conjugate τ) (v k) = τ (FD.cc (v k))
  rw [ComplexEmbedding.conjugate_coe_eq]
  unfold FD.cc
  exact (IsCMField.complexEmbedding_complexConj E τ (v k)).symm
end GlobalTheory.Harm
