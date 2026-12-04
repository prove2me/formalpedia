-- Prove2me | solution 1 for GlobalTheory.LFCompare.letRep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:20.943866+00:00
-- url     : https://prove2.me/submissions/53edc8e0-2640-4bc6-92f1-8a1b24092c87

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_LFCompare_rename_letRep
import Theorems.hex_ef.hex_46.Thm_GlobalTheory_Harm_HHa_eq_zero_or_rowHighest
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} (Dw : Datum H) (c : Coeff l)
namespace GlobalTheory.LFCompare
theorem _root_.solution (a : (E →+* ℂ) × ℕ → ℕ) (g : GL (Fin n) E) {P : MvPolynomial (LtN Dw n) c.F}
    (hP : P ∈ Submodule.span c.F (HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))) :
    letRep n Dw c g P ∈
      Submodule.span c.F (HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) := by
  rw [← Submodule.mem_comap]
  refine Submodule.span_le.2 (fun Q hQ => ?_) hP
  rcases Harm.HHa_eq_zero_or_rowHighest (n := n) (K := c.F) (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E)
    (Harm.not_mem_hostType_iff H) (fun _ => Harm.mult_of_mem Dw) (fun _ => Harm.mult_conjEmb_of_mem Dw)
    (fun τ i => a (τ, i)) with h0 | ⟨k, k', -, hk⟩
  · rw [h0 Q hQ]
    exact zero_mem _
  · refine Submodule.subset_span ((hk _).2 ?_)
    exact (rename_letRep Dw c g Q).symm ▸ Harm.colAct_mem_rowHighest _ ((hk Q).1 hQ)
end GlobalTheory.LFCompare
