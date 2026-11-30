-- Prove2me | Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:42.660636+00:00
-- url     : https://prove2.me/theorems/44b352f2-afa2-5392-8536-ec8b7e8e15ca
-- title:
--   Trace Single Mul Single
-- statement:
--   Definitions and structural lemmas for Trace Single Mul Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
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
namespace Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
section CCRAlg
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
def lpow (aP : ι → (X → ℂ) → (X → ℂ)) (l : List ι) (v : X → ℂ) : X → ℂ := l.foldr (fun i g => aP i g) v
end CCRAlg
section Norm
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
def fct (α : ι →₀ ℕ) : ℕ := ∏ k ∈ α.support, (α k).factorial
end Norm
section Mat
variable {m n : ℕ}
def tt (GS : Matrix (Fin n) (Fin n) ℂ) (GT : Matrix (Fin m) (Fin m) ℂ) (z w : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  (GS⁻¹ * wᴴ * GT * z).trace
end Mat
end Formalism.IndefR.Fock.Alg
end


