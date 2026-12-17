-- Prove2me | Definitions.hex_bc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothProperModelFinitelyGeneratedSubring
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothProperModelFinitelyGeneratedSubring
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:06:04.628397+00:00
-- url     : https://prove2.me/theorems/bca65986-16dd-516c-b90f-4d10f046e486
-- title:
--   Exists Smooth Proper Model Finitely Generated Subring
-- statement:
--   Definitions and structural lemmas for Exists Smooth Proper Model Finitely Generated Subring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothProperModelFinitelyGeneratedSubring.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_59.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchemeModelsSpreadStatement
import Definitions.hex_bd.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothSpreadsOutStatement
import Definitions.hex_e8.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsProperSpreadsOutStatement
import Definitions.hex_04.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasModelOfSpreading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
namespace GlobalTheory.SmoothProperModel
end GlobalTheory.SmoothProperModel


