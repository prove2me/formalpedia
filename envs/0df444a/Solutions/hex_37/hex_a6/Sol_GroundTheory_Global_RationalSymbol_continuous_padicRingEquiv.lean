-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.continuous_padicRingEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:32:05.786748+00:00
-- url     : https://prove2.me/submissions/96d7f822-7cb5-46d4-89fc-8ed897b42cc8

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution : Continuous (padicRingEquiv v) :=
  map_continuous (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)
end GroundTheory.Global.RationalSymbol
