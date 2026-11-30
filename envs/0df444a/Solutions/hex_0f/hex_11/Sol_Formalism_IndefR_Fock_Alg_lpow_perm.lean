-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.lpow_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:16:32.195067+00:00
-- url     : https://prove2.me/submissions/16584f17-77c0-4ffe-994d-f453115273c8

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_70.hex_9c.Thm_Formalism_IndefR_Fock_Alg_lpow_cons
import Theorems.hex_06.hex_af.Thm_Formalism_IndefR_Fock_Alg_lpow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) {l l' : List ι} (hp : l.Perm l') :
    lpow aP l v = lpow aP l' v := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [lpow_cons, lpow_cons, ih]
  | swap x y l =>
    show aP y (aP x (lpow aP l v)) = aP x (aP y (lpow aP l v))
    exact h.commP y x _ (lpow_mem h hv l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
end Formalism.IndefR.Fock.Alg
