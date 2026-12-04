-- Prove2me | Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinFlatEtSplitTorus
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinFlatEtSplitTorus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:51:56.303357+00:00
-- url     : https://prove2.me/theorems/e48f33a3-9f99-5cec-9059-da5e94b1820b
-- title:
--   Fin Flat Et Split Torus
-- statement:
--   Definitions and structural lemmas for Fin Flat Et Split Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinFlatEtSplitTorus.lean

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TorusTorsion
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel
section Points
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Sp R)}
variable {W : (Sp R).Opens}
end Points
end GlobalTheory.TorusTorsion


