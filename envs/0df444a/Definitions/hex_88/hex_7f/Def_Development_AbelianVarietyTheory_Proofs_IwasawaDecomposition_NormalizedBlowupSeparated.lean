-- Prove2me | Definitions.hex_88.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupSeparated
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupSeparated
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T17:32:53.044471+00:00
-- url     : https://prove2.me/theorems/887f65b6-0365-53b6-bdc5-0a563bdc85be
-- title:
--   Normalized Blowup Separated
-- statement:
--   Definitions and structural lemmas for Normalized Blowup Separated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalizedBlowupSeparated.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_85.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowProjSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


