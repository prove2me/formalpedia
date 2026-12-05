-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.blkRow_mem_CSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:36.949624+00:00
-- url     : https://prove2.me/submissions/85312191-c01b-4640-b924-8c349740e96c

import Definitions.hex_d1.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_4e.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapMemCSpanOfRat
import Theorems.hex_db.hex_4c.Thm_Formalism_L2_Forms_blk_sqAct_eq
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Ker_lc_blk_sqAct_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (m : ι → DomWeight k)
    (M : ι → Matrix (Fin k) (Fin k) ℂ) (hM : ∀ τ, IsUnit (M τ).det) (p : MvPolynomial (ι × Fin k × Fin k) ℂ)
    (hp : p ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan m) : blkRow M p ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan m := by
  have hT : ∀ τ, IsUnit ((M τ)ᵀ).det := fun τ => by rw [Matrix.det_transpose]; exact hM τ
  let g : ι → GL (Fin k) ℂ := fun τ => ⟨(M τ)ᵀ, ((M τ)ᵀ)⁻¹, Matrix.mul_nonsing_inv _ (hT τ), Matrix.nonsing_inv_mul _ (hT τ)⟩
  have h := Formalism.L2.Ker.lc_blk_sqAct_mem m g p hp
  rw [blk_sqAct_eq] at h
  have hgT : (fun τ => ((g τ : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ)ᵀ) = M := funext fun τ => Matrix.transpose_transpose _
  rw [hgT] at h
  have hc : (∏ τ, detPow ℂ k (g τ) (m τ).detShift) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ => Units.ne_zero _
  have h2 := Submodule.smul_mem _ (∏ τ, detPow ℂ k (g τ) (m τ).detShift)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
