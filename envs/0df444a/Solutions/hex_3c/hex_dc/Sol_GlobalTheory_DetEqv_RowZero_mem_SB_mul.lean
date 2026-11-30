-- Prove2me | solution 1 for GlobalTheory.DetEqv.RowZero.mem_SB_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:24.32547+00:00
-- url     : https://prove2.me/submissions/dc4439dc-7259-4ffe-b162-36bd67a3f97d

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanish
import Theorems.hex_83.hex_c1.Thm_GlobalTheory_DetEqv_RowZero_mem_SB_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.RowZero
namespace GlobalTheory.DetEqv.RowZero
theorem _root_.solution {Y : Type} [TopologicalSpace Y] {k : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] {a m : ℕ} (g : GL (Fin m) k) {f : Y × Matrix (Fin a) (Fin m) k → ℂ}
    (hf : f ∈ SB (Y × Matrix (Fin a) (Fin m) k)) :
    (fun p : Y × Matrix (Fin a) (Fin m) k => f (p.1, p.2 * (g : Matrix (Fin m) (Fin m) k))) ∈
      SB (Y × Matrix (Fin a) (Fin m) k) := by
  refine mem_SB_of (hf.1.comp_continuous (continuous_fst.prodMk (continuous_snd.matrix_mul continuous_const)))
    ((hf.2.image (continuous_fst.prodMk (continuous_snd.matrix_mul continuous_const) :
      Continuous fun p : Y × Matrix (Fin a) (Fin m) k =>
        (p.1, p.2 * ((g⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k))))) fun p hp => ?_
  refine ⟨(p.1, p.2 * (g : Matrix (Fin m) (Fin m) k)), subset_tsupport _ hp, ?_⟩
  simp only [Matrix.mul_assoc]
  rw [show (g : Matrix (Fin m) (Fin m) k) * ((g⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) = 1 from
    Units.mul_inv g, Matrix.mul_one]
end GlobalTheory.DetEqv.RowZero
