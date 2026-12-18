-- Prove2me | Definitions.hex_16.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOfGalAct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOfGalAct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:49:29.635403+00:00
-- url     : https://prove2.me/theorems/16cbeb97-d890-530d-9fb3-53ca68db4935
-- title:
--   Has Of Gal Act
-- statement:
--   Definitions and structural lemmas for Has Of Gal Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOfGalAct.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedGenericFibreDescendsGaloisStatement
import Definitions.hex_38.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleDescendsAlongGaloisExtensionStatement
import Definitions.hex_42.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationCompleteLocalEvenOnTorusStatement
import Definitions.hex_08.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationPullbackInjectiveLocStatement
import Definitions.hex_da.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoGenericFibreDescendFiniteExtStatement
import Definitions.hex_a5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTrivialisationDescendedClosedTorusStatement
import Definitions.hex_d6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDegDataIsoOfGaloisDescendedGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


