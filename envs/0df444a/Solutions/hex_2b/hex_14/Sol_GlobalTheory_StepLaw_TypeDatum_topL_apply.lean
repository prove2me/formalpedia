-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.topL_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:02.526945+00:00
-- url     : https://prove2.me/submissions/e934838e-6b98-43f9-ae12-4d43d5e93bd4

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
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
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
theorem solution (hab : a ≤ b) (y : Matrix (Fin b) (Fin a) κ) (p q : Fin a) :
    topL a y p q = y (Fin.castLE hab p) q := by
  unfold topL
  rw [dif_pos ⟨lt_of_lt_of_le p.2 hab, q.2⟩]
  rfl
