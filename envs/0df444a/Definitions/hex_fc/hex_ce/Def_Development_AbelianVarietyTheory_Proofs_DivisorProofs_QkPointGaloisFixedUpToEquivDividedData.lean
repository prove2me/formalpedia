-- Prove2me | Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkPointGaloisFixedUpToEquivDividedData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkPointGaloisFixedUpToEquivDividedData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:11:33.888046+00:00
-- url     : https://prove2.me/theorems/fccee901-6ede-5754-a3ea-3345a1761254
-- title:
--   Qk Point Galois Fixed Up To Equiv Divided Data
-- statement:
--   Definitions and structural lemmas for Qk Point Galois Fixed Up To Equiv Divided Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QkPointGaloisFixedUpToEquivDividedData.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisFixesQuotientPointsOfRational
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_1c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelTorsionPointOfComesFromBaseStatement
import Definitions.hex_46.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQkPointExtensionOfDividedDataStatement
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
namespace GlobalTheory.DivGalFix
open GlobalTheory.TorusExt
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.DivGalFix


