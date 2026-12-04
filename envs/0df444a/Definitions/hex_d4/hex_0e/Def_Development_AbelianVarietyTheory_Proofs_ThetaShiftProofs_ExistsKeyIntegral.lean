-- Prove2me | Definitions.hex_d4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsKeyIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsKeyIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:01:06.926383+00:00
-- url     : https://prove2.me/theorems/d40e24f1-6e4d-5dd9-9b18-9e5bfc660b24
-- title:
--   Exists Key Integral
-- statement:
--   Definitions and structural lemmas for Exists Key Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsKeyIntegral.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationEqOfIsLocGen
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_KaIndep_Framed_g_eq
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.ArcGamma
section Pull
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : Out.DegPre A}
  {D₁ : Out.DegPre A'} (p : Out.IsPullDeg f D₀ D₁)
include p
theorem g_eq : D₁.P.g = D₀.P.g :=
  H1.dim_unique _ D₁.P.smoothDim
    ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (pull_grp p).1 D₀.P.smoothDim)
    (eSec D₁.P.A (Classical.arbitrary (PrimeSpectrum A')))
end Pull
section Val
variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {V Fr : Type} [CommRing V] [IsDomain V]
  [IsDiscreteValuationRing V] [Field Fr] [Algebra V Fr] [IsFractionRing V Fr] {io : K →+* Fr}
end Val
end GlobalTheory.ArcGamma


