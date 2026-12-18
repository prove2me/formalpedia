-- Prove2me | Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPullbackLocalMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPullbackLocalMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:04:46.63861+00:00
-- url     : https://prove2.me/theorems/e73ef852-3afc-56d6-829e-14b7b54a1510
-- title:
--   Exists Linear Uniformisation Pullback Local Map
-- statement:
--   Definitions and structural lemmas for Exists Linear Uniformisation Pullback Local Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUniformisationPullbackLocalMap.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_48.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeOfKernelInGeneratingOpen
import Definitions.hex_6b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmplePrincipalPolarisationEveryFibreOfGenerat
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_e1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPolarisationDescentMulOddVeryDense
import Definitions.hex_96.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLocusEqPreimageModuliAndPrincipal
import Definitions.hex_09.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TautologicalModel
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueRigidifiedLineBundlesCover
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LocalPull
end GlobalTheory.LocalPull


