-- Prove2me | Definitions.hex_68.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionGenericFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:11:57.673548+00:00
-- url     : https://prove2.me/theorems/68941e92-177c-5b4c-96ba-3c6c5235c550
-- title:
--   Dvr Arc Extension Generic Fibre
-- statement:
--   Definitions and structural lemmas for Dvr Arc Extension Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionGenericFibre.lean

import Mathlib
import Definitions.hex_99.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmIdempotentAddStarEqOne
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Definitions.hex_2e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionResidueStatement
import Definitions.hex_7c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionSpecialStatement
import Definitions.hex_d9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionValuationStatement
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


