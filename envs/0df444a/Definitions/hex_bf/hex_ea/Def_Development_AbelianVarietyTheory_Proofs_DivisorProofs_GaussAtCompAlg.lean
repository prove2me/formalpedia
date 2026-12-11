-- Prove2me | Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:07:47.465968+00:00
-- url     : https://prove2.me/theorems/bfeac175-dcc9-50b1-9f97-4b06ffbbc209
-- title:
--   Gauss At Comp Alg
-- statement:
--   Definitions and structural lemmas for Gauss At Comp Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtCompAlg.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageRegSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
namespace GlobalTheory.Desc.GaussComp
section
variable {T E F' FE : Type} [CommRing T] [IsDomain T] [IsPrincipalIdealRing T] [CommRing E] [CommRing F']
  [CommRing FE] [Algebra T E] [Algebra T F'] [Algebra E FE] (θb : F' →+* FE)
end
end GlobalTheory.Desc.GaussComp


