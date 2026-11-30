-- Prove2me | Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:07.265262+00:00
-- url     : https://prove2.me/theorems/b9adde16-4258-5317-b843-bf732722127e
-- title:
--   Not Costly Zero
-- statement:
--   Definitions and structural lemmas for Not Costly Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NotCostlyZero.lean

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
def kaS (ka : Fin (N + 1) → Fin K → ℤ) : Fin (N + 1 + 1) → Fin K → ℤ := Fin.cons 0 ka
def muP (nu : ℕ → ℤ) (ka : Fin (N + 1) → Fin K → ℤ) : Fin (N + 1 + 1) → Fin (1 + K) → ℤ :=
  joinPT (fun t _ => nu t.val) (kaS ka)
structure PH (vecc : Fin N → Bool) (B : Fin N → ℕ) (ka : Fin (N + 1) → Fin K → ℤ) (nu : ℕ → ℤ) : Prop where
  ka0 : ka 0 = 0
  kadom : ∀ i, Dominant (ka i)
  kastep : ∀ i : Fin N, if vecc i then HStrip (ka i.castSucc) (ka i.succ) (B i) else HStrip (ka i.succ) (ka i.castSucc) (B i)
  nu0 : nu 0 = 0
  numono : ∀ t, nu t ≤ nu (t + 1)
  nucov : ∀ i : Fin N, vecc i = false → nu (i.val + 2) = nu (i.val + 1)
  C : ∀ i : Fin N, vecc i = true → ∀ b, ka i.succ b ≤ nu (i.val + 1)
  hK : N < K
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
end Formalism.MainNotions.ColumnSystems.Pf.Col


