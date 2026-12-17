-- Prove2me | Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalStructureDescendedLineBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalStructureDescendedLineBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:21.6859+00:00
-- url     : https://prove2.me/theorems/d0f0c4cf-2b66-5b99-87f6-69285cc3977b
-- title:
--   Exists Cubical Structure Descended Line Bundle
-- statement:
--   Definitions and structural lemmas for Exists Cubical Structure Descended Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalStructureDescendedLineBundle.lean

import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_5c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedGenericFibreDescendsGaloisStatement
import Definitions.hex_56.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsSubsetAbLocus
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


