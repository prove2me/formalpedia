-- Prove2me | Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantTorsionValuesUltrametric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantTorsionValuesUltrametric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:53:14.361755+00:00
-- url     : https://prove2.me/theorems/c79a2d4d-dd16-5d71-b6c0-ba2457bdfa7a
-- title:
--   Galois Equivariant Torsion Values Ultrametric
-- statement:
--   Definitions and structural lemmas for Galois Equivariant Torsion Values Ultrametric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantTorsionValuesUltrametric.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTowerRecognition
import Definitions.hex_77.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPointOfAlgebraicSeriesOneTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationThetaSeriesAlgebraicOverFractionFielStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.Recog
open GlobalTheory GlobalTheory.Ex GlobalTheory.TorusExt GlobalTheory.LabTrans GlobalTheory.SeriesCompare GlobalTheory.ArcPull
end GlobalTheory.Mum.Recog


