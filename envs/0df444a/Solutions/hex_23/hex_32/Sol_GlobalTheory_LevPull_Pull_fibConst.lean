-- Prove2me | solution 1 for GlobalTheory.LevPull.Pull.fibConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:23.382681+00:00
-- url     : https://prove2.me/submissions/141a4cc4-6804-42f8-aa21-350dfa40b53c

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevPull
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LevPull
namespace Pull
theorem _root_.solution {d : DeltaDat Xo c 0} {f : Rul Xo c} {g : Rul d.Xo₂ d.c₂} (h : Pull d f g) : FibConst d g :=
  fun k _ _ _ _ hk y₂ y₂' y h₁ h₂ => (h k hk y₂ y h₁).trans (h k hk y₂' y h₂).symm
end Pull
end GlobalTheory.LevPull
