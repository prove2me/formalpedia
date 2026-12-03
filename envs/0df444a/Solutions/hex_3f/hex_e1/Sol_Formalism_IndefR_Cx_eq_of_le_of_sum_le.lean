-- Prove2me | solution 1 for Formalism.IndefR.Cx.eq_of_le_of_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:27.797147+00:00
-- url     : https://prove2.me/submissions/6fb63735-46aa-4bfb-9b92-2c4061d312ff

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
namespace Formalism.IndefR.Cx
theorem _root_.solution {ι : Type} [Fintype ι] (a c : ι → ℕ) (h : ∀ i, a i ≤ c i) (hs : ∑ i, c i ≤ ∑ i, a i) (i : ι) :
    a i = c i := by
  classical
  have hs' : ∑ i, a i = ∑ i, c i := le_antisymm (Finset.sum_le_sum fun i _ => h i) hs
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).1 hs' i (Finset.mem_univ i)
end Formalism.IndefR.Cx
