-- Prove2me | solution 1 for PositivityTheory.KCo.tens_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:39.078309+00:00
-- url     : https://prove2.me/submissions/9626e12f-6640-404e-ab90-a313c6ac078f

import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumTensorProduct
import Definitions.hex_c2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DblCoordUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f3.hex_89.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ActsFormula
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.KCo
theorem _root_.solution (φ₁ φ₂ : (κ → Fv F v) → ℂ) (r : (κ → AF F) → ℂ) :
    tens (evFin F v) (boxFun φ₁ φ₂) (boxFun r r) = boxFun (tens (evFin F v) φ₁ r) (tens (evFin F v) φ₂ r) :=
  funext fun _ => mul_mul_mul_comm _ _ _ _
end PositivityTheory.KCo
