-- Prove2me | Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:20.43319+00:00
-- url     : https://prove2.me/theorems/8d02b0ad-53d1-43d5-85a2-280e391a8ce6
-- title:
--   Sum Sublattice Index Rpow Le Solomon
-- statement:
--   Definitions and structural lemmas for Sum Sublattice Index Rpow Le Solomon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean

import Mathlib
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
namespace GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.SubZeta
namespace GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def headL (r : ℕ) : (Fin (r+1) → O) →ₗ[O] O := LinearMap.proj (R := O) (φ := fun _ => O) 0
def consL (r : ℕ) : (Fin r → O) →ₗ[O] (Fin (r+1) → O) where
  toFun y := Fin.cons 0 y
  map_add' y z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
end GlobalTheory.SubZeta
namespace GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.SubZeta


