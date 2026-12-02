-- Prove2me | solution 2 for Formalism.IndefR.Fock.Alg.aM_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:03:32.292148+00:00
-- url     : https://prove2.me/submissions/34870854-5b3a-427a-8f63-8f9b0a28da0c

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle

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
theorem _root_.solution (h : IsCCR Sm aP aM) (i : ι) {f g : X → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm) :
    aM i (f + g) = aM i f + aM i g := by
  have e := h.linM i 1 f g hf hg
  rwa [one_smul, one_smul] at e
end Formalism.IndefR.Fock.Alg
