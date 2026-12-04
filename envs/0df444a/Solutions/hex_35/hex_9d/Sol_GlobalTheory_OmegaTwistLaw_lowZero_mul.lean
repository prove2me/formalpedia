-- Prove2me | solution 1 for GlobalTheory.OmegaTwistLaw.lowZero_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:41.892519+00:00
-- url     : https://prove2.me/submissions/de76d1f4-4f64-495e-b051-a3641ccf67d5

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlacesLocalDatumBlockTriangularLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OmegaTwistLaw
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.OmegaTwistLaw
theorem _root_.solution {a b c r : ℕ} {A : Matrix (Fin b) (Fin c) κ} {B : Matrix (Fin c) (Fin a) κ}
    (hA : LowZero r A) (hB : LowZero r B) : LowZero r (A * B) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases le_or_gt r l.val with hl | hl
  · rw [hB l j hl hj, mul_zero]
  · rw [hA i l hi hl, zero_mul]
end GlobalTheory.OmegaTwistLaw
