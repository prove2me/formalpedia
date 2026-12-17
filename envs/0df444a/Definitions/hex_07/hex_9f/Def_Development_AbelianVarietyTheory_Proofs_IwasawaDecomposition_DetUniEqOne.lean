-- Prove2me | Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetUniEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:17:50.218058+00:00
-- url     : https://prove2.me/theorems/079f0586-8838-5d29-8f6b-9c144475c6ad
-- title:
--   Det Uni Eq One
-- statement:
--   Definitions and structural lemmas for Det Uni Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetUniEqOne.lean

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
namespace GlobalTheory.FlagGen
end GlobalTheory.FlagGen


