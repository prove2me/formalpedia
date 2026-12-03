-- Prove2me | Definitions.hex_09.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:50:15.208333+00:00
-- url     : https://prove2.me/theorems/097cbce4-b1fc-516a-a6ab-24545433f737
-- title:
--   Stabilises Completed Lattice Iff Local Matrix Integral
-- statement:
--   Definitions and structural lemmas for Stabilises Completed Lattice Iff Local Matrix Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StabilisesCompletedLatticeIffLocalMatrixIntegral.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
namespace GlobalTheory.PlaceComp.StabLoc
section Ring
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (O : Subring R)
end Ring
end GlobalTheory.PlaceComp.StabLoc


