-- Prove2me | Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormNonlocalMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormNonlocalMaximal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:27:06.477007+00:00
-- url     : https://prove2.me/theorems/02265388-3d92-5a26-8cde-73fa9d1cb0d5
-- title:
--   Boundary Form Nonlocal Maximal
-- statement:
--   Definitions and structural lemmas for Boundary Form Nonlocal Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryFormNonlocalMaximal.lean

import Mathlib
import Definitions.hex_8c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormCompleteExtensionStatement
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedUniformization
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
noncomputable section
namespace GlobalTheory.TraitQuotForm
end GlobalTheory.TraitQuotForm


