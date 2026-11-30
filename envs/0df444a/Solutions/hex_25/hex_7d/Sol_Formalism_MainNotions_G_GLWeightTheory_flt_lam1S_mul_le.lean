-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_lam1S_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:10.207306+00:00
-- url     : https://prove2.me/submissions/dd56def9-0d4b-4bd0-900b-66531967b883

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_7e.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_lam1S_le
import Theorems.hex_e9.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_withBot_le_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (F G : MvPolynomial (ι × Fin n) R) : lam1S LL S (F * G) ≤ lam1S LL S F + lam1S LL S G := by
  refine flt_withBot_le_add fun t u ht hu => ?_
  rw [flt_lam1S_le, _root_.map_mul]
  have h1 := (laurentCoeffFiltration R n _ (-1)).mul_mem ((flt_lam1S_le LL S F t).1 ht) ((flt_lam1S_le LL S G u).1 hu)
  rwa [← neg_add] at h1
end Formalism.MainNotions.G.GLWeightTheory
