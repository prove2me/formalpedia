-- Prove2me | Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisedAbelianPartIsoOfBundleSquareIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisedAbelianPartIsoOfBundleSquareIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:56.781052+00:00
-- url     : https://prove2.me/theorems/c8d27496-4af9-5e27-8eb7-3306a69a068a
-- title:
--   Polarised Abelian Part Iso Of Bundle Square Iso Statement
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Part Iso Of Bundle Square Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarisedAbelianPartIsoOfBundleSquareIsoStatement.lean

import Mathlib
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisedAbelianPartIsoOfBundleSquareIso
import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


