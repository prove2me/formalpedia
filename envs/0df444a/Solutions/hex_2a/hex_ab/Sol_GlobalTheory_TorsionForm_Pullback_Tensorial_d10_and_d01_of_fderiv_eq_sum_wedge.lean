-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.d10_and_d01_of_fderiv_eq_sum_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:49.121791+00:00
-- url     : https://prove2.me/submissions/f84ec0c6-290b-497f-8f56-82803b9a4133

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul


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
theorem _root_.solution (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g))
    (ψ : Fin n → E' →L[ℂ] E) (hAI : ∀ v, A (Complex.I • v) = Complex.I • A v)
    (hAbI : ∀ v, Ab (Complex.I • v) = -Complex.I • Ab v)
    (hR : ∀ w : Pt E' g, fderiv ℝ R P w =
      ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) (w : Pt E' g) :
    d10 R P w = ∑ i, wedge (dt g i) (A (ψ i w.1)) ∧
      d01 R P w = ∑ i, wedge (dtb g i) (Ab (ψ i w.1)) := by
  have e1 : ∀ i, A (ψ i (Complex.I • w).1) = Complex.I • A (ψ i w.1) := fun i => by
    rw [Prod.smul_fst, map_smul, hAI]
  have e2 : ∀ i, Ab (ψ i (Complex.I • w).1) = -Complex.I • Ab (ψ i w.1) := fun i => by
    rw [Prod.smul_fst, map_smul, hAbI]
  unfold d10 d01
  rw [hR, hR]
  simp only [e1, e2, wedge_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  set X := ∑ i, wedge (dt g i) (A (ψ i w.1))
  set Y := ∑ i, wedge (dtb g i) (Ab (ψ i w.1))
  constructor
  · match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
end GlobalTheory.TorsionForm.Pullback.Tensorial
