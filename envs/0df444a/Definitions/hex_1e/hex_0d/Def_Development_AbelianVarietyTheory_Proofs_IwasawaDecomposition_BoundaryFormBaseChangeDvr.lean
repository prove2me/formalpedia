-- Prove2me | Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormBaseChangeDvr
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormBaseChangeDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:03.724437+00:00
-- url     : https://prove2.me/theorems/1e0dfa81-b60c-51f8-9063-18fad472c641
-- title:
--   Boundary Form Base Change Dvr
-- statement:
--   Definitions and structural lemmas for Boundary Form Base Change Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundaryFormBaseChangeDvr.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedUniformization
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_9c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharactersRestrictLinearToTraitUniformisationStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnitsStatement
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
namespace GlobalTheory.TraitCmp
end GlobalTheory.TraitCmp


