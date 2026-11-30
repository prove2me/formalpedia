-- Prove2me | Definitions.hex_8a.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsCocycle
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsCocycle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:55.920982+00:00
-- url     : https://prove2.me/theorems/8aaa0f60-db3f-5e46-bf53-939ab38e0884
-- title:
--   Obs Cocycle
-- statement:
--   Definitions and structural lemmas for Obs Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsCocycle.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_f8.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section Co
variable {A k ι : Type} [CommRing A] [CommRing k] [Fintype ι] [DecidableEq ι] {K : Ideal A} {σ co : A → k}
end Co
section LC
variable {T A ι : Type} [TopologicalSpace T] [CommRing A] [Fintype ι] [DecidableEq ι]
end LC
section G
variable {O : Type} [CommRing O] [IsLocalRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X}
  {A : Type} [CommRing A] [Algebra O A]
end G


