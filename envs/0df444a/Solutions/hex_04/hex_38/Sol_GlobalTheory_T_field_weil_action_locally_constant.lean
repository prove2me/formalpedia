-- Prove2me | solution 1 for GlobalTheory.T.field_weil_action_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:51.4499+00:00
-- url     : https://prove2.me/submissions/e70f83da-f892-47fa-bbc0-f128b38e1dd4

import Mathlib
import Definitions.hex_df.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstant
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_f5.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstantStatement
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_CompanionTheory_WeilLocConst_piE_locConst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GL2LocalData.ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η =>
  ∀ c : Eˣ →* ℂˣ, IsUnit1 c → ∀ Φ ∈ GL2LocalData.SBc F E c, ∀ g₀ : GL (Fin 2) F,
    (∃ t : Eˣ, Algebra.norm F (t : E) = (g₀.val).det) →
    ∃ U ∈ nhds g₀, ∀ g ∈ U, GL2LocalData.piE E χ σ η c g Φ = GL2LocalData.piE E χ σ η c g₀ Φ := by
  first | exact @GlobalTheory.CompanionTheory.WeilLocConst.piE_locConst | exact GlobalTheory.CompanionTheory.WeilLocConst.piE_locConst | (intros; apply GlobalTheory.CompanionTheory.WeilLocConst.piE_locConst <;> assumption)
end _root_.GlobalTheory.T
