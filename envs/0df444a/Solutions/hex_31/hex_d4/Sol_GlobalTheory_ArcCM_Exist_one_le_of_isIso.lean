-- Prove2me | solution 1 for GlobalTheory.ArcCM.Exist.one_le_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:21.624745+00:00
-- url     : https://prove2.me/submissions/16168459-9430-4fa4-8bad-e4bd371dc6d4

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_ed.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsAnalyticModelOnFrameOrbitIsolatingStatement
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormAnOnOrbit
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPointStatement
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmObjOfPeriod
import Definitions.hex_81.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmObjBaseChange
import Definitions.hex_3a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsComplexArcDatumCmFibreStatement
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArc
import Definitions.hex_8e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcMatchesFrameOfModelOnOrbitStatement
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataDescentNumberFieldStatement
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsScaled
import Definitions.hex_4d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumSectionValueCoeffEqFourierJacobi
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_21.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataAtSplitIsotropicPoint
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_9c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicIndexSums_isotropicIndex_bounds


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
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Exist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.ArcCM.Exist
theorem _root_.solution {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
    {U : Unf Xo c σ r} (hU : IsUnf U) {k : U.Comp} {ξ' : Fin r → E} (hξ : (U.X k).IsIso ξ') :
    1 ≤ Dw.p ∧ 1 ≤ Dw.q := by
  obtain ⟨τ⟩ : Nonempty (U.X k).Ψ := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    by_cases h : τ ∈ (U.X k).Ψ
    · exact ⟨⟨τ, h⟩⟩
    · exact ⟨⟨_, by_contra fun h' => h (((U.X k).cmType τ).2 h')⟩⟩
  have h := IsotropicIndexSums.isotropicIndex_bounds (U.X k) hξ.2.1 hξ.2.2 τ
  have h1 := hU.1
  have h2 := (hU.2.1 k).1
  omega
end GlobalTheory.ArcCM.Exist
