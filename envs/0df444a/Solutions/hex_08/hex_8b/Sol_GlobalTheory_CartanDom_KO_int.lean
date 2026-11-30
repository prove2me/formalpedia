-- Prove2me | solution 1 for GlobalTheory.CartanDom.KO_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:26:35.297031+00:00
-- url     : https://prove2.me/submissions/8825a6e3-42c6-4b94-b36e-b4d94e2bc781

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardValLt
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalField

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
open GlobalTheory GlobalTheory.CartanDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CartanDom
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] {κ : GL m k} (hκ : κ ∈ KO k m) (i j : m) :
    valuation k (κ.1 i j) ≤ 1 := by
  obtain ⟨κ₀, rfl⟩ := hκ
  exact (κ₀.1 i j).2
end GlobalTheory.CartanDom
