-- Prove2me | Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:48.302556+00:00
-- url     : https://prove2.me/theorems/646013d2-6fcf-5559-b729-369fc461c15d
-- title:
--   PDual Stacked Exc Coords
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
namespace StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
def ann (L : Submodule (𝓞 K) (Fin i → K)) (y : Fin i → K) : Ideal (𝓞 K) :=
  L.comap (LinearMap.toSpanSingleton (𝓞 K) (Fin i → K) y)
variable {F F' : HermLattice K i}
def intAt (F : HermLattice K i) (w : Fin i → K) (hw : w ∈ F.lattice) (φ : dualLattice F) : 𝓞 K :=
  ⟨(φ : Fin i → K) ⬝ᵥ w, DualLatticeIndexAlt.mem_integralClosure_of_mem_range (φ.2 w hw)⟩
theorem intAt_zero (F : HermLattice K i) (w : Fin i → K) (hw : w ∈ F.lattice) : intAt F w hw 0 = 0 :=
  RingOfIntegers.coe_injective (zero_dotProduct w)
theorem intAt_add (F : HermLattice K i) (w : Fin i → K) (hw : w ∈ F.lattice) (φ ψ : dualLattice F) :
    intAt F w hw (φ + ψ) = intAt F w hw φ + intAt F w hw ψ :=
  RingOfIntegers.coe_injective (add_dotProduct (φ : Fin i → K) ψ w)
def redAt (F : HermLattice K i) {k : Type} [CommRing k] (ρ : 𝓞 K →+* k) (w : Fin i → K) (hw : w ∈ F.lattice) :
    dualLattice F →+ k where
  toFun φ := ρ (intAt F w hw φ)
  map_zero' := by rw [intAt_zero, map_zero]
  map_add' φ ψ := by rw [intAt_add, map_add]
end StackedExceptionalCoordinates
end
end GroundTheory.Heights₂.Heights


