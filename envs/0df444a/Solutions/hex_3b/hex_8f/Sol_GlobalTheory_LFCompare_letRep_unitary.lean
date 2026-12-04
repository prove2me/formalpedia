-- Prove2me | solution 1 for GlobalTheory.LFCompare.letRep_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:21:14.445648+00:00
-- url     : https://prove2.me/submissions/4be8b89f-4f8c-44bc-8d12-a14acaf90ff7

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_LFCompare_rename_letRep
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_Harm_colAct_apply
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_Harm_half_cases
import Theorems.hex_15.hex_0b.Thm_GlobalTheory_Harm_rename_letB_conjugate
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Harm_rename_letB_of_mem
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_Harm_thetaLetterEquiv_conjugate
import Theorems.hex_7a.hex_4f.Thm_GlobalTheory_Harm_thetaLetterEquiv_of_mem
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
theorem _root_.solution (γ : Matrix (Fin n) (Fin n) E) (h : γᴴ * γ = 1) (P : MvPolynomial (LtN Dw n) c.F) :
    letRep n Dw c (uGL γ h) P = gaStar c (γ.map (IsCMField.complexConj E)) P := by
  apply rename_injective _ (Harm.thetaLetterEquiv Dw n).injective
  rw [rename_letRep, Harm.colAct_apply]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ P
  refine MvPolynomial.algHom_ext fun ⟨τ, i, b⟩ => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, Formalism.L2.Pj.gaStar, aeval_X]
  rcases Harm.half_cases (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E)
    (Harm.not_mem_hostType_iff H) τ with hτ | ⟨τ, hτ, rfl⟩
  · rw [Harm.thetaLetterEquiv_of_mem Dw hτ, Harm.colSubst_X_xVar, Harm.rename_letB_of_mem Dw c hτ]
    rfl
  · rw [Harm.thetaLetterEquiv_conjugate Dw hτ, Harm.colSubst_X_yVar, Harm.rename_letB_conjugate Dw c hτ]
    congr 1
    funext k
    exact congrArg (embF c τ) (star_star (γ k b)).symm
end GlobalTheory.LFCompare
