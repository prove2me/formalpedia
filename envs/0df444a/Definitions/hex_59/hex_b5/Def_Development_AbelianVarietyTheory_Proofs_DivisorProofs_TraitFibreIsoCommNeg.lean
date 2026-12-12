-- Prove2me | Definitions.hex_59.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitFibreIsoCommNeg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitFibreIsoCommNeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:31:23.967823+00:00
-- url     : https://prove2.me/theorems/59b5b64e-97d9-5554-af32-61434f59a892
-- title:
--   Trait Fibre Iso Comm Neg
-- statement:
--   Definitions and structural lemmas for Trait Fibre Iso Comm Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitFibreIsoCommNeg.lean

import Mathlib
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.ThetaMove
namespace GlobalTheory.ThetaMove
end GlobalTheory.ThetaMove


