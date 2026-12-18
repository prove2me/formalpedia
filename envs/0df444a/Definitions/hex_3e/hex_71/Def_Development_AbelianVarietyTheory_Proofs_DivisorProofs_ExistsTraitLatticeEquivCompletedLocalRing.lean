-- Prove2me | Definitions.hex_3e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeEquivCompletedLocalRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeEquivCompletedLocalRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:47:10.624497+00:00
-- url     : https://prove2.me/theorems/3e7132d4-6c29-5420-94fd-712155c79a6a
-- title:
--   Exists Trait Lattice Equiv Completed Local Ring
-- statement:
--   Definitions and structural lemmas for Exists Trait Lattice Equiv Completed Local Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitLatticeEquivCompletedLocalRing.lean

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPoint
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveLatticeCoordMapEquivariantDvr
import Definitions.hex_48.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeOfKernelInGeneratingOpen
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismCharacterActionConjugate
import Definitions.hex_cd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPulledBackTrait
import Definitions.hex_f9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedPosDefFiniteProjectiveLattice
import Definitions.hex_2e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfIsGrpPullbackFst
import Definitions.hex_0d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsGrpPullbackOfEqId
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
namespace GlobalTheory.UPoinc.TraitCompare
end GlobalTheory.UPoinc.TraitCompare


