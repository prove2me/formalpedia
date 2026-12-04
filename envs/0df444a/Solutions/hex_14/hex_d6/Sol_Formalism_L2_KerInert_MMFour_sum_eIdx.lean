-- Prove2me | solution 1 for Formalism.L2.KerInert.MMFour.sum_eIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:26:58.063178+00:00
-- url     : https://prove2.me/submissions/4b855d7b-57d9-4b0c-b53f-ff53d1c701a8

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour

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
theorem _root_.solution {M : Type*} [AddCommMonoid M] (F : Fin (n' * n * r) → M) :
    ∑ q, F q = ∑ P : Fin n' × Fin n, ∑ x : Fin r, F (eIdx n' n r (P, x)) := by
  rw [← (eIdx n' n r).sum_comp, Fintype.sum_prod_type]
end Formalism.L2.KerInert.MMFour
