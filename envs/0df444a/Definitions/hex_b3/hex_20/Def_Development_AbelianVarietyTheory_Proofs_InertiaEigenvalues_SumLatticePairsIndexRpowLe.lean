-- Prove2me | Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:47.462181+00:00
-- url     : https://prove2.me/theorems/b320c72b-58de-489b-b0bf-39d28383d48f
-- title:
--   Sum Lattice Pairs Index Rpow Le
-- statement:
--   Definitions and structural lemmas for Sum Lattice Pairs Index Rpow Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.LatticePairSum
section Index
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)]
end Index
section Lat
variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
noncomputable def incl (r : ℕ) : (Fin r → O) →ₗ[O] (Fin r → K) :=
  LinearMap.compLeft (Algebra.linearMap O K) (Fin r)
abbrev stdLat (r : ℕ) : Submodule O (Fin r → K) :=
  Submodule.span O (Set.range (Pi.basisFun K (Fin r)))
abbrev lat (X : Matrix (Fin r) (Fin r) K) : Submodule O (Fin r → K) :=
  (stdLat O K r).map ((X.mulVecLin).restrictScalars O)
variable {O K}
end Lat
section Main
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
end Main
section Final
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
variable [Finite (IsLocalRing.ResidueField O)]
end Final
end GlobalTheory.LatticePairSum


