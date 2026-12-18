-- Prove2me | Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:23:01.119481+00:00
-- url     : https://prove2.me/theorems/7a43ef2a-4199-595d-831b-c2aaeebb7d14
-- title:
--   Exists Trait Lattice Map At Closed Point
-- statement:
--   Definitions and structural lemmas for Exists Trait Lattice Map At Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitLatticeMapAtClosedPoint.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveLatticeCoordMapEquivariantDvrStatement
import Definitions.hex_c3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismCharacterActionConjugateStatement
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOverOpenPartSubsetAbelianLocusStatement
import Definitions.hex_af.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointCompletionPositiveResidueCharStatement
import Definitions.hex_1e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPulledBackTraitStatement
import Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdicCompletion
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.UPoinc.TraitAtClosed
end GlobalTheory.UPoinc.TraitAtClosed


