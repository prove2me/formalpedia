-- Prove2me | Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyCoeffCongrSamePlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyCoeffCongrSamePlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:55:01.105079+00:00
-- url     : https://prove2.me/theorems/c48498b5-a6aa-591e-88b7-3e48294db67b
-- title:
--   Charpoly Coeff Congr Same Place
-- statement:
--   Definitions and structural lemmas for Charpoly Coeff Congr Same Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyCoeffCongrSamePlace.lean

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocAutHodgeTateWeightsLevelZeroDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.HeightCounting
end GlobalTheory.HeightCounting


