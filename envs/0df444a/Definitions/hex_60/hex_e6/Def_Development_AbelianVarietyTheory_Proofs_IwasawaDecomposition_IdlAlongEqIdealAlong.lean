-- Prove2me | Definitions.hex_60.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdlAlongEqIdealAlong
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdlAlongEqIdealAlong
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T01:11:24.885565+00:00
-- url     : https://prove2.me/theorems/60e64564-f033-582f-b0e7-75a6ea41793f
-- title:
--   Idl Along Eq Ideal Along
-- statement:
--   Definitions and structural lemmas for Idl Along Eq Ideal Along, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdlAlongEqIdealAlong.lean

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_NormalisedBlowupCone
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.IndefiniteRowSideFullHecke.NormalisedBlowupCone GlobalTheory.LocM
namespace GlobalTheory.LocM
end GlobalTheory.LocM


