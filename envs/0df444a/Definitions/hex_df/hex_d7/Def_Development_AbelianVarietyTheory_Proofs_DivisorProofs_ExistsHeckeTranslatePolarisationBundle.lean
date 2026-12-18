-- Prove2me | Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeTranslatePolarisationBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeTranslatePolarisationBundle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:00:47.834537+00:00
-- url     : https://prove2.me/theorems/dfd755f5-c0d6-57ce-97e6-20e4f3140388
-- title:
--   Exists Hecke Translate Polarisation Bundle
-- statement:
--   Definitions and structural lemmas for Exists Hecke Translate Polarisation Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeTranslatePolarisationBundle.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_9f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentBundlePowerHeckeQuotientStatement
import Definitions.hex_04.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBirigidifiedBundleOfDescentStatement
import Definitions.hex_35.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedBirigidifiedBundleSymmetricStatement
import Definitions.hex_d8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiInvolutionOfGaloisIsogenyDescentStatement
import Definitions.hex_f2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalDescendedBundleGaloisCoverStatement
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedBundleKernelKilledByIntegerPrimeToPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT.Hecke
end GlobalTheory.UPel.HT.Hecke


