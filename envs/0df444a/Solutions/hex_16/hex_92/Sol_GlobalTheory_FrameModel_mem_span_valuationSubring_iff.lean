-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_span_valuationSubring_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:45:18.041206+00:00
-- url     : https://prove2.me/submissions/64039d97-e1cc-486a-9199-6fe065bcf123

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {W : Type} [AddCommGroup W] [Module C W]
    [Module O W] [IsScalarTower O C W] [Module v.valuationSubring W]
    [IsScalarTower v.valuationSubring C W] (s : Set W) (x : W) :
    x ∈ Submodule.span v.valuationSubring s ↔ x ∈ Submodule.span O s := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx =>
      obtain ⟨o, ho⟩ := hv.exists_of_le_one ((Valuation.mem_valuationSubring_iff _ _).1 c.2)
      have : c • x = o • x := by
        rw [← algebraMap_smul C c x, ← algebraMap_smul C o x, ho]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul o x _ hx =>
      let c : v.valuationSubring :=
        ⟨algebraMap O C o, (Valuation.mem_valuationSubring_iff _ _).2 (hv.map_le_one _)⟩
      have : o • x = c • x := by
        rw [← algebraMap_smul C c x, ← algebraMap_smul C o x]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx
end GlobalTheory.FrameModel
