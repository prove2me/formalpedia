-- Prove2me | Definitions.hex_eb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelian
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:31:09.360996+00:00
-- url     : https://prove2.me/theorems/ebf67c5e-ef5a-51cb-8390-d96a32e92e91
-- title:
--   Nontrivial Degeneration Outside Abelian
-- statement:
--   Definitions and structural lemmas for Nontrivial Degeneration Outside Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialDegenerationOutsideAbelian.lean

import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.TraitLattice
end GlobalTheory.TraitLattice


