-- Prove2me | solution 1 for WlocSk.NB.cA_cF
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:00:09.170308+00:00
-- url     : https://prove2.me/submissions/b8ea545e-1ee7-4578-80b5-e50c166c286d

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Formalism.QuantumDeterminants WlocSk WlocSk.NB

theorem aux_mk {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (p q : WlocSk.NB.Ix k r) :
    mkM A B C E F (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = WlocSk.NB.blk A B C E F p q := by
  have h : ∀ s, (WlocSk.NB.posE k r).symm (WlocSk.NB.pos k r s) = s := fun s => (WlocSk.NB.posE k r).symm_apply_apply s
  unfold WlocSk.NB.mkM
  rw [h, h]
theorem aux_detcA {k r : ℕ} (x : CI k r → ℂ) : (cA x).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one (fun i _ => ?_)
    unfold WlocSk.NB.cA
    rw [dif_neg (lt_irrefl _), if_pos rfl]
  · intro i j hij
    have hij : j < i := hij
    unfold WlocSk.NB.cA
    rw [dif_neg (not_lt.2 hij.le), if_neg (ne_of_gt hij)]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
theorem _root_.solution (x : CI k r → ℂ) : (cA x)ᴴ * cF x = 1  := by
  unfold WlocSk.NB.cF
  rw [← Matrix.conjTranspose_mul, Matrix.adjugate_mul, aux_detcA, one_smul, Matrix.conjTranspose_one]

