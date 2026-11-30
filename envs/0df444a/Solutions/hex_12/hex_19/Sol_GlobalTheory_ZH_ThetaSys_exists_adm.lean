-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.exists_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:13:20.865511+00:00
-- url     : https://prove2.me/submissions/6355dc12-9a73-4719-abef-49df68ed7f18

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_ac.hex_c0.Thm_GlobalTheory_ZH_ThetaSys_exists_opens_inv_mem
import Theorems.hex_ad.hex_29.Thm_GlobalTheory_ZH_isProjOver_spMap_self
import Theorems.hex_f1.hex_2d.Thm_GlobalTheory_ZH_isNormalScheme_ofAffine_self
import Theorems.hex_d5.hex_22.Thm_GlobalTheory_ZH_hasDiv_ofAffine_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {o Ω}
namespace GlobalTheory.ZH
namespace ThetaSys
theorem _root_.solution (S : ThetaSys o Ω) (h : S.R = ⊥) :
    ∃ U₀, S.admitted (RatModel.ofAffine o Ω o) U₀ := by
  obtain ⟨U, hU, h1, h2⟩ := S.exists_opens_inv_mem (RatModel.ofAffine o Ω o)
  exact ⟨U, ⟨isNormalScheme_ofAffine_self o Ω, isProjOver_spMap_self o,
    hasDiv_ofAffine_self o Ω (Function.ne_iff.2 S.th_ne), hU, h.trans_le bot_le, fun x _ => h1 x,
    fun T c k _ _ => h2 T c k⟩, fun _ _ _ h => hasDiv_ofAffine_self o Ω h⟩
end ThetaSys
end GlobalTheory.ZH
