-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.ko_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:28:38.470993+00:00
-- url     : https://prove2.me/submissions/dec82259-cf50-48fd-8163-31d2b48765ee

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
theorem solution (κ : GL D k) (hκ : κ ∈ KO k D) (v : D → k) (hv : v ∈ mLat k D) :
    κ.1 *ᵥ v ∈ mLat k D := by
  obtain ⟨κ0, hκ0⟩ := hκ
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_lt _ one_ne_zero (fun l _ => ?_)
  rw [map_mul]
  have h1 : valuation k (κ.1 i l) ≤ 1 := by
    rw [← hκ0]
    exact ((valuation k).mem_integer_iff _).1 ((κ0.val i l).2)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) (hv l)
