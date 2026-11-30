-- Prove2me | Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:05:17.731687+00:00
-- url     : https://prove2.me/theorems/95d7e5a3-1d78-50e7-84cc-77c325ff8492
-- title:
--   Mom Tw
-- statement:
--   Definitions and structural lemmas for Mom Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
def twD (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if i.val < r then (-Complex.I) ^ (r - i.val)
  else if r + k < i.val then (-Complex.I) ^ (r - (2 * r + k - i.val))
  else 1
def twT (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.diagonal (twD k r)
def twTi (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  Matrix.diagonal (fun i => star (twD k r i))
def spanA (k r : ℕ) (a : Fin (r + 1)) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun b : {b : Fin r // b.val < a.val} => bvec (eI k r b.1))
def sA (k r : ℕ) (a : Fin (r + 1)) : ℂ := if h : a.val < r then star (twD k r (eI k r ⟨a.val, h⟩)) else 1
def tA (k r : ℕ) (a : Fin (r + 1)) : ℂ := if h : a.val < r then twD k r (eI k r ⟨a.val, h⟩) else 1
end Formalism.MainNotions.S.Pv.Mom


