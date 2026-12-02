-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jumpSegment_derivWithin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:51.075624+00:00
-- url     : https://prove2.me/submissions/6bee510b-bf81-4d3c-8e2e-42a67958c11e

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_af.hex_31.Thm_UnitaryProducts_PaperProof_hasDerivAt_jumpSegment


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
    derivWithin (jumpSegment A B) J s = B - A :=
  (hasDerivAt_jumpSegment A B s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one s hs)
end UnitaryProducts.PaperProof
