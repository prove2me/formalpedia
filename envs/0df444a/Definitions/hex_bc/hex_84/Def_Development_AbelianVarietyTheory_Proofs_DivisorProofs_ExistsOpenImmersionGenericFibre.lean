-- Prove2me | Definitions.hex_bc.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenImmersionGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenImmersionGenericFibre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:07:45.377291+00:00
-- url     : https://prove2.me/theorems/bc84c7a0-e52a-5408-ba3f-04bdadffadc1
-- title:
--   Exists Open Immersion Generic Fibre
-- statement:
--   Definitions and structural lemmas for Exists Open Immersion Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenImmersionGenericFibre.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_cf.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedBlowupCyclotomicAwayProjective
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomExtOfSecCoord
import Definitions.hex_55.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfFiniteGeometricFibres
import Definitions.hex_ea.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecCoordOfSubsingletonPic
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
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
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SecCompact
end GlobalTheory.SecCompact


