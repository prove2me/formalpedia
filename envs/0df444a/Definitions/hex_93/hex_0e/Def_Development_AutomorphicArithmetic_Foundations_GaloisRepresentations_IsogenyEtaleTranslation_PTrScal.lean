-- Prove2me | Definitions.hex_93.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PTrScal
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PTrScal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T07:28:39.044044+00:00
-- url     : https://prove2.me/theorems/930e5e76-1346-5fea-a51b-bf266038d5db
-- title:
--   PTr Scal
-- statement:
--   Definitions and structural lemmas for PTr Scal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/PTrScal.lean

import Mathlib
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo (KS Lv Sc Integ IsTrans)
namespace UpperTheory.Gal.FixZ
end UpperTheory.Gal.FixZ


