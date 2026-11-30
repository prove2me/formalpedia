-- Prove2me | Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:42:10.836106+00:00
-- url     : https://prove2.me/theorems/bb4c44d4-3595-4cdb-b4dc-9963c0a6dc9c
-- title:
--   Descending Prod Eq Factorial Choose
-- statement:
--   Definitions and structural lemmas for Descending Prod Eq Factorial Choose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section v2dpCon
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
def polarizationSource (LL : Letters ι) (a b : Fin n) (l : ι) : ι × Fin n := if LL.vec l then (l, b) else (l, a)
def polarizationTarget (LL : Letters ι) (a b : Fin n) (l : ι) : ι × Fin n := if LL.vec l then (l, a) else (l, b)
def polarizationLetterSign (R : Type*) [CommRing R] (LL : Letters ι) (l : ι) : R := if LL.vec l then 1 else -1
end v2dpCon
end Formalism.MainNotions.G.GLWeightTheory


