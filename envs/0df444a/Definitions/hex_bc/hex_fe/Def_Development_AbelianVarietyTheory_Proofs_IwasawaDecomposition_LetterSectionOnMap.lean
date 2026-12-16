-- Prove2me | Definitions.hex_bc.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterSectionOnMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterSectionOnMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:34:49.309303+00:00
-- url     : https://prove2.me/theorems/bcfe7e0d-7ebb-5f85-a1ad-412779142e33
-- title:
--   Letter Section On Map
-- statement:
--   Definitions and structural lemmas for Letter Section On Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LetterSectionOnMap.lean

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.HTLine


