-- Prove2me | Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkMapInjectiveBirational
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkMapInjectiveBirational
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T06:12:50.518864+00:00
-- url     : https://prove2.me/theorems/f60750bf-130d-5b40-9055-47e70841972b
-- title:
--   Stalk Map Injective Birational
-- statement:
--   Definitions and structural lemmas for Stalk Map Injective Birational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalkMapInjectiveBirational.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleOfDensePart
import Definitions.hex_0a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericStalkPointInInteriorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.ChartBir
end GlobalTheory.ChartBir


