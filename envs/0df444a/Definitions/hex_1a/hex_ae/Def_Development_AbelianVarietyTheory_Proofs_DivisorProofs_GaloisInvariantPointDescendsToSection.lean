-- Prove2me | Definitions.hex_1a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:53:09.766479+00:00
-- url     : https://prove2.me/theorems/1aaeb90a-2df6-59c4-92fb-2752f559071a
-- title:
--   Galois Invariant Point Descends To Section
-- statement:
--   Definitions and structural lemmas for Galois Invariant Point Descends To Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisInvariantPointDescendsToSection.lean

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionRationalOfRetractGaloisFixedPoints
import Definitions.hex_45.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfGaloisFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.FinDescent
end GlobalTheory.FinDescent


