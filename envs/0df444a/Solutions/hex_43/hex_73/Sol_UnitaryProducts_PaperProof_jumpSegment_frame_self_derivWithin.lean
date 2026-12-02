-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jumpSegment_frame_self_derivWithin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:16.115435+00:00
-- url     : https://prove2.me/submissions/61f22864-47e1-412d-a561-64f169fb9f78

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_0e.hex_aa.Thm_UnitaryProducts_PaperProof_jumpSegment_derivWithin

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution (A B : 𝕄) {s : ℝ} (hs : s ∈ J) :
    derivWithin (fun t ↦ frameOp (jumpSegment A B t)
      (derivWithin (jumpSegment A B) J t)) J s =
      derivWithin (fun t ↦ frameOp (jumpSegment A B t) (B - A)) J s := by
  exact derivWithin_congr
    (fun t ht ↦ congrArg (frameOp (jumpSegment A B t)) (jumpSegment_derivWithin A B ht))
    (congrArg (frameOp (jumpSegment A B s)) (jumpSegment_derivWithin A B hs))
end UnitaryProducts.PaperProof
