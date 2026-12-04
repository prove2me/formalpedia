-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.blkOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:32:44.894419+00:00
-- url     : https://prove2.me/submissions/514c09ce-a02d-4efb-b3f5-cb69dda81d32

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
namespace GlobalTheory.StepLaw.TypeDatum
theorem _root_.solution (ea : a = r + j * t) (eb : b = r + (j + 1) * t) (i : Fin b) (hi : a ≤ i.val) :
    blkOf r t i = j + 1 := by
  unfold blkOf
  have h2 := i.2
  rw [if_neg (by omega), Nat.div_eq_of_lt_le (k := j) (by omega) (by omega)]
end GlobalTheory.StepLaw.TypeDatum
