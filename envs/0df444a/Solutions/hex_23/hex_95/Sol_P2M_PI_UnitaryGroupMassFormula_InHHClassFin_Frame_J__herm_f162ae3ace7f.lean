-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:29:06.913816+00:00
-- url     : https://prove2.me/submissions/1839972b-8b60-4af1-b5bc-6d50c6b5795d

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
theorem _root_.solution (fr : Frame I S) : IsHerm (I.cm.sig : I.E →+* I.E) fr.J'  := by
  have hs : (I.cm.sig : I.E →+* I.E) = starRingEnd I.E := rfl
  rw [hs]
  have cmul : ∀ {m p q : Type} [Fintype p] (M : Matrix m p I.E) (N : Matrix p q I.E),
      cT (starRingEnd I.E) (M * N) = cT (starRingEnd I.E) N * cT (starRingEnd I.E) M := by
    intro m p q _ M N
    simp [cT, Matrix.map_mul, Matrix.transpose_mul]
  have hcc : ∀ {m p : Type} (A : Matrix m p I.E), cT (starRingEnd I.E) (cT (starRingEnd I.E) A) = A := by
    intro m p A
    ext i j
    simp [cT]
  have hJ : cT (starRingEnd I.E) I.J = I.J := I.J_herm
  have hM : cT (starRingEnd I.E) (cT (starRingEnd I.E) fr.B * I.J * fr.B) =
      cT (starRingEnd I.E) fr.B * I.J * fr.B := by
    rw [cmul, cmul, hJ, hcc]
    simp [Matrix.mul_assoc]
  unfold Frame.J'
  show cT (starRingEnd I.E) _ = _
  ext i j
  have h1 := congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
  exact h1



