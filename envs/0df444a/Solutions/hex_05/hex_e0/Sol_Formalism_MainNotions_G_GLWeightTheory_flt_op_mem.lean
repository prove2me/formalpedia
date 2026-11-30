-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_op_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:00.353131+00:00
-- url     : https://prove2.me/submissions/8c72c54f-ff33-4df3-97ed-b060ccb96788

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_66.hex_5c.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_twist_monomial_mem
import Theorems.hex_ef.hex_82.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_divDer_mem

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
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    {e : ℤ} {bm : Bool} (h : flt_compat e bm) {t : ℤ} {F : MvPolynomial (ι × Fin n) R}
    (hF : twistSub LL S j F ∈ (laurentCoeffFiltration R n (ι × Fin n) e).F t) (al be : ι × Fin n →₀ ℕ) :
    twistSub LL S j (monomial al 1 * divDer be F) ∈
      (laurentCoeffFiltration R n (ι × Fin n) e).F (t - (flt_cost LL S bm al + flt_cost LL S (!bm) be)) := by
  rw [_root_.map_mul]
  have h1 := (laurentCoeffFiltration R n _ e).mul_mem (flt_twist_monomial_mem (R := R) LL S j h al) (flt_divDer_mem LL S j h hF be)
  have e2 : t - (flt_cost LL S bm al + flt_cost LL S (!bm) be) =
      -flt_cost LL S bm al + (t - flt_cost LL S (!bm) be) := by ring
  rw [e2]
  exact h1
end Formalism.MainNotions.G.GLWeightTheory
