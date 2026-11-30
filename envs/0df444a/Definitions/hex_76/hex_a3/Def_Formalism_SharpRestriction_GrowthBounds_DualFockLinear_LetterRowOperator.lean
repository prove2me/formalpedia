-- Prove2me | Definitions.hex_76.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:26.762549+00:00
-- url     : https://prove2.me/theorems/76a3a8fa-f521-4a84-a308-970f8d1d40bf
-- title:
--   Letter Row Operator
-- statement:
--   Definitions and structural lemmas for Letter Row Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LetterRowOperator.lean

import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
def letterRowOperator (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (a b : Fin (m + 1)) : Module.End K (VV K m d) :=
  if vec then Ed K (m + 1) d a b else (if a = b then (d : K) • (1 : Module.End K (VV K m d)) else 0) - Ed K (m + 1) d b a
end Formalism.MainNotions.TestSideCounting


