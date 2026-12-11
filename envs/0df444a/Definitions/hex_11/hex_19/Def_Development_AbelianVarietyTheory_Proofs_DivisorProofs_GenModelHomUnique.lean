-- Prove2me | Definitions.hex_11.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelHomUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelHomUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:32:22.755043+00:00
-- url     : https://prove2.me/theorems/1119e357-2669-539d-a7c2-882f700cade8
-- title:
--   Gen Model Hom Unique
-- statement:
--   Definitions and structural lemmas for Gen Model Hom Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenModelHomUnique.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT.Gen.Unique
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Gen
variable {G : GDatum} {R : Type} [CommRing R] [Algebra ℚ R]
end GlobalTheory.UPel.HT.Gen.Unique


