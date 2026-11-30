-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.pos_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:32:12.946145+00:00
-- url     : https://prove2.me/submissions/126e84c7-fb36-4717-85ea-718bd1e9a0ee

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
theorem _root_.solution {m : ℕ} (hm : m.Coprime (prime v)) : 0 < m :=
  Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact (Fact.out : (prime v).Prime).one_lt.ne' ((Nat.coprime_zero_left _).1 hm)
end GroundTheory.Global.RationalSymbol
