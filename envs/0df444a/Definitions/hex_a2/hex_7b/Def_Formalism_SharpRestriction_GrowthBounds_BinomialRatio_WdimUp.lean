-- Prove2me | Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:36:56.914214+00:00
-- url     : https://prove2.me/theorems/a27b9fdc-0470-49c6-b15b-eba0382f554c
-- title:
--   Wdim Up
-- statement:
--   Definitions and structural lemmas for Wdim Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
def WdimUpAt : Prop :=
  ∀ (r : ℕ) [NeZero r] (lam : Fin r → ℤ), Antitone lam → wdim lam ≤ ∏ l, (sdXi r (lam l).natAbs : ℚ)
def wuLam {r : ℕ} (lam : Fin r → ℤ) (y : ℕ) : ℤ := if h : y < r then lam ⟨y, h⟩ else 0
def wuDeg {r : ℕ} (lam : Fin r → ℤ) (a : ℕ) : ℕ :=
  if a < r then (wuLam lam a).toNat else if a < 2 * r then (-(wuLam lam (2 * r - 1 - a))).toNat else 0
def wuLL {r : ℕ} (lam : Fin r → ℤ) : ChainLetters (2 * r + 1) where
  vec := fun a => decide (a.val < r ∨ a.val = 2 * r)
  deg := fun a => wuDeg lam a.val
def wuSt {r : ℕ} (lam : Fin r → ℤ) (n : ℕ) (l : Fin r) : ℤ :=
  if n ≤ r then (if l.val < n then max (lam l) 0 else 0)
  else (if 2 * r ≤ l.val + n then lam l else max (lam l) 0)
end Formalism.MainNotions.ColumnSystems.Pf


