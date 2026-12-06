-- Prove2me | Definitions.hex_fe.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergWordsWeilOperatorSupNormPolynomialGrow
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergWordsWeilOperatorSupNormPolynomialGrow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:38:27.96082+00:00
-- url     : https://prove2.me/theorems/fe60adf9-2a36-5b92-abf4-3420df59f1b3
-- title:
--   Heisenberg Words Weil Operator Sup Norm Polynomial Grow
-- statement:
--   Definitions and structural lemmas for Heisenberg Words Weil Operator Sup Norm Polynomial Grow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergWordsWeilOperatorSupNormPolynomialGrow.lean

import Mathlib
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPair
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilWordGrowth
open GlobalTheory.Size
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
end GlobalTheory.WeilWordGrowth
namespace GlobalTheory.WeilWordGrowth
open GlobalTheory.Size
end GlobalTheory.WeilWordGrowth
namespace GlobalTheory.WeilWordGrowth
open GlobalTheory.Size Formalism.MainNotions.StandardLattice
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
def moveDir (θ : InfFam D) (τ : D.what₂.Tau) (g : GA D V) (h : GA D W) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) :
    Matrix (Fin W.rank) (Fin V.rank) ℂ :=
  infMat D.sp.cm.sig W.gram (θ τ) h⁻¹ * z * infMat D.sp.cm.sig V.gram (θ τ) g
end GlobalTheory.WeilWordGrowth
namespace GlobalTheory.WeilWordGrowth
open GlobalTheory.Size Formalism.MainNotions.StandardLattice GlobalTheory.OrientedHeis GlobalTheory.FockCompare
end GlobalTheory.WeilWordGrowth
namespace GlobalTheory.WeilWordGrowth
open GlobalTheory.Size
end GlobalTheory.WeilWordGrowth


