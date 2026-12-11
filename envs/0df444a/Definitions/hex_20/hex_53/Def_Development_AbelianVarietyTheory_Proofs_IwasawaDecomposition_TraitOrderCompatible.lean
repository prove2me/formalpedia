-- Prove2me | Definitions.hex_20.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:42:47.694751+00:00
-- url     : https://prove2.me/theorems/2053d3f9-826d-5ee6-980b-7f4f5fbc5030
-- title:
--   Trait Order Compatible
-- statement:
--   Definitions and structural lemmas for Trait Order Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraitOrderCompatible.lean

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_cd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizationsStatement
import Definitions.hex_8a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeigStatement
import Definitions.hex_9c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkLocalizationEqGenerizationStatement
import Definitions.hex_50.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionDvrInjectiveStatement
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfInjectiveStatement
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
namespace GlobalTheory.TorRef.Overlap
end GlobalTheory.TorRef.Overlap


