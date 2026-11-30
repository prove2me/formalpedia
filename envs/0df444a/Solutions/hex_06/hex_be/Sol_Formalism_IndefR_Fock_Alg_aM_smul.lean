-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.aM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:20:29.548621+00:00
-- url     : https://prove2.me/submissions/200ace61-3ba8-458e-bc9b-ec3a59722c31

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_6c.hex_1d.Thm_Formalism_IndefR_Fock_Alg_aM_zero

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
theorem _root_.solution (h : IsCCR Sm aP aM) (i : ι) (c : ℂ) {f : X → ℂ} (hf : f ∈ Sm) : aM i (c • f) = c • aM i f := by
  have e := h.linM i c 0 f h.zero_mem hf
  rwa [zero_add, aM_zero h i, zero_add] at e
end Formalism.IndefR.Fock.Alg
