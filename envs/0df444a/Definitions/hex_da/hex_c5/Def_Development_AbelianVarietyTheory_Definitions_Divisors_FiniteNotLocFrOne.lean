-- Prove2me | Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FiniteNotLocFrOne
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_FiniteNotLocFrOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:28.756333+00:00
-- url     : https://prove2.me/theorems/dac5a925-1ebc-5f19-af85-1564b146fddc
-- title:
--   Finite Not Loc Fr One
-- statement:
--   Definitions and structural lemmas for Finite Not Loc Fr One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FiniteNotLocFrOne.lean

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_1f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NvalDetFrChgConst
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenImmersionOfSection
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefOneSubOfSumSqLt
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricDataUnique
import Definitions.hex_24.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricChangeOfFrame
import Definitions.hex_da.hex_e3.Def_Development_AbelianVarietyTheory_Counterexamples_MetricPositivity_PosSemidefOfIsMetric
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_db.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDataNonemptyComponent
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSpanningHypotheses
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_78.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDataNonemptyComponentStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefPt.Model
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.Frames
  GlobalTheory.CompHt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
section Dense
def DenseIn {K : Type} [Field K] (T : CDVR) (io : K →+* T.Fr) : Prop :=
  ∀ (x : T.Fr) (d : T.V), d ≠ 0 → ∃ (k : K) (h : T.V), x = io k + algebraMap T.V T.Fr (d * h)
end Dense
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {ξ : ℝ}
end GlobalTheory.DefPt.Model
end


