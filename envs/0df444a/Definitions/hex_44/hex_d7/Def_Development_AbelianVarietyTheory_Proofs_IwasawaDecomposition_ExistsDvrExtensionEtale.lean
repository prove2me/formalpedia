-- Prove2me | Definitions.hex_44.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionEtale
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionEtale
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:30:27.181005+00:00
-- url     : https://prove2.me/theorems/44d7da49-70cc-5c36-b5da-7487b0b236c4
-- title:
--   Exists Dvr Extension Etale
-- statement:
--   Definitions and structural lemmas for Exists Dvr Extension Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrExtensionEtale.lean

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_bb.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHenselRootResidueStatement
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialApproxPowMaximalStatement
import Definitions.hex_9f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialApproxUniquenessStatement
import Definitions.hex_22.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HenselRootsCompatibleStatement
import Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveElementUnramifiedStatement
import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonUnramifiedExtensionStatement
import Definitions.hex_06.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducibleStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
namespace GlobalTheory.TraitLift
end GlobalTheory.TraitLift


