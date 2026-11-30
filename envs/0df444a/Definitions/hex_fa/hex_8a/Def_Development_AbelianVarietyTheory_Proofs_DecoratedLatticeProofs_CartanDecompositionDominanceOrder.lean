-- Prove2me | Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrder
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrder
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:01:11.411562+00:00
-- url     : https://prove2.me/theorems/fa8a80d1-37ec-4ffa-911d-1ad40f0775a4
-- title:
--   Cartan Decomposition Dominance Order
-- statement:
--   Definitions and structural lemmas for Cartan Decomposition Dominance Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceOrder.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_d4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PosIffLtCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
namespace GlobalTheory.ZonalInduct
def psum {N : ℕ} (ν : Fin N → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), ν i
def pot {N : ℕ} (ν : Fin N → ℤ) : ℤ := ∑ j ∈ Finset.range (N + 1), psum ν j
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.ZonalInduct


