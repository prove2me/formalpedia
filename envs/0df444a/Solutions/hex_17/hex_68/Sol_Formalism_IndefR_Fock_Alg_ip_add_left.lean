-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_add_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:29:25.67796+00:00
-- url     : https://prove2.me/submissions/00e6c3c6-da25-4da2-86b1-fda950308389

import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
end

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
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
theorem _root_.solution (hs : IsSesq Sm ip) {f g h : X → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm) (hh : h ∈ Sm) :
    ip (f + g) h = ip f h + ip g h  := by
  have := (hs f g h (1 : ℂ) hf hg hh).1
  rwa [one_smul, one_mul] at this

