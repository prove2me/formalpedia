-- Prove2me | Definitions.hex_98.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnCones
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnCones
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:30:35.622573+00:00
-- url     : https://prove2.me/theorems/985c6bb7-3a80-5776-91e3-a1aa8d7360f0
-- title:
--   Linear Forms On Cones
-- statement:
--   Definitions and structural lemmas for Linear Forms On Cones, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearFormsOnCones.lean

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


