-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_den_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:58.550869+00:00
-- url     : https://prove2.me/submissions/dcf3b421-5d17-4e8c-b72f-9316cd0f9ed1

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {E A O : Type} [Field E] [CommRing A] [CommRing O] [IsDomain O]
  {n : Type} [Fintype n] [DecidableEq n]
variable {ι : E →+* A} {σ : E →+* E} {τ : A →+* A} {S : Subring A} {d : O →+* E}
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (H : WacCtx ι σ τ S d) (M : Matrix n n A) :
    ∃ r : O, r ≠ 0 ∧ ∀ i j, ι (d r) * M i j ∈ S := by
  classical
  choose r hr0 hr using fun p : n × n => H.den (M p.1 p.2)
  refine ⟨∏ p, r p, Finset.prod_ne_zero_iff.2 fun p _ => hr0 p, fun i j => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ (i, j)), mul_comm (r (i, j)), map_mul,
    map_mul, mul_assoc]
  exact mul_mem (H.dS _) (hr (i, j))
end Formalism.MainNotions.Gaps.CC.WA
