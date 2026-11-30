-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:25.349923+00:00
-- url     : https://prove2.me/submissions/f3316094-2318-4f0e-bcaa-5070fa0bfa54

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_f4.hex_a2.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sum_wedge_wedge_symm
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_d10_and_d01_of_fderiv_eq_sum_wedge
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_TorsionForm_Pullback_connForm_zero
import Theorems.hex_f2.hex_ec.Thm_GlobalTheory_TorsionForm_Pullback_contr_zero
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_TorsionForm_Pullback_wedge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution (τ' : E' → Matrix (Fin g) (Fin g) ℂ) (h' : Pt E' g → ℝ) (β : Fin n → E')
    (u : ℝ) (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g))
    (ψ : Fin n → E' →L[ℂ] E) (hA : ∀ v w, A (v + w) = A v + A w)
    (hAI : ∀ v, A (Complex.I • v) = Complex.I • A v) (hAb : ∀ v w, Ab (v + w) = Ab v + Ab w)
    (hAbI : ∀ v, Ab (Complex.I • v) = -Complex.I • Ab v) (hψ : ∀ i k, ψ i (β k) = ψ k (β i))
    (hR0 : R P = 0)
    (hR : ∀ w : Pt E' g, fderiv ℝ R P w =
      ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) :
    superconn τ' h' β u R P = 0 := by
  have hA0 : A 0 = 0 := by have := hA 0 0; simpa using this
  have hAb0 : Ab 0 = 0 := by have := hAb 0 0; simpa using this
  have D := d10_and_d01_of_fderiv_eq_sum_wedge R P A Ab ψ hAI hAbI hR
  have hv10 : ∀ a, d10 R P (vert E' a) = 0 := fun a => by
    rw [(D _).1]; simp [vert, hA0, wedge_zero]
  have hv01 : ∀ a, d01 R P (vert E' a) = 0 := fun a => by
    rw [(D _).2]; simp [vert, hAb0, wedge_zero]
  have hdbar : dbarV R P = 0 := by simp [dbarV, hv01, wedge_zero]
  have hadj : dbarAdj τ' h' R P = 0 := by
    simp [dbarAdj, pointDifference, hv10, hR0, contr_zero]
  have hnab : nablaE τ' h' β R P = 0 := by
    simp only [nablaE, pointDifference, hR0, smul_zero, add_zero, connForm_zero, (D _).1, (D _).2]
    rw [Finset.sum_add_distrib]
    have h1 := sum_wedge_wedge_symm (dt g) (fun i k => A (ψ i (β k))) (fun i k => by rw [hψ])
    have h2 := sum_wedge_wedge_symm (dtb g) (fun i k => Ab (ψ i (β k))) (fun i k => by rw [hψ])
    simpa [hor] using congrArg₂ (· + ·) h1 h2
  simp [superconn, hnab, hdbar, hadj]
end GlobalTheory.TorsionForm.Pullback.Tensorial
