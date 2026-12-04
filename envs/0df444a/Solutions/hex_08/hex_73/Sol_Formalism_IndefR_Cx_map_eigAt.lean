-- Prove2me | solution 1 for Formalism.IndefR.Cx.map_eigAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:45.648734+00:00
-- url     : https://prove2.me/submissions/e646071c-fc1c-441a-84f5-ad861b19f526

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_cb.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPowSub
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
import Theorems.hex_25.hex_be.Thm_Formalism_IndefR_Cx_map_maxGen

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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] {σ : K →+* ℂ}
variable {V E : Type} [AddCommGroup V] [Module K V] [AddCommGroup E] [Module ℂ E]
variable {I : Type}
namespace Formalism.IndefR.Cx
theorem _root_.solution (f : V →ₛₗ[σ] E) {op : I → Module.End K V} {h : I → Module.End ℂ E}
    (hf : ∀ i v, f (op i v) = h i (f v)) {x : I → K} {v : V} (hv : v ∈ eigAt op x) :
    f v ∈ eigAt h (fun i => σ (x i)) := by
  unfold eigAt at hv ⊢
  rw [Submodule.mem_iInf] at hv ⊢
  exact fun i => map_maxGen f (hf i) (hv i)
end Formalism.IndefR.Cx
