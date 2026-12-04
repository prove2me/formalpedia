-- Prove2me | solution 2 for Formalism.L2.KerInert.MMFour.det_AB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:51:44.420688+00:00
-- url     : https://prove2.me/submissions/79b394de-1fce-4b58-a01c-ebfad44e0162

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
import Theorems.hex_b6.hex_fb.Thm_Formalism_L2_KerInert_MMFour_AB_eq_reindex
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {n n' r : ℕ} {R : Type*} [CommRing R]
namespace Formalism.L2.KerInert.MMFour
theorem _root_.solution (A : Matrix (Fin r) (Fin r) R) :
    (AB (n' := n') (n := n) A).det = A.det ^ (n' * n) := by
  rw [AB_eq_reindex, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
end Formalism.L2.KerInert.MMFour
