-- Prove2me | Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:45.544778+00:00
-- url     : https://prove2.me/theorems/96d5034c-9db3-570f-af21-61f6ea162a7c
-- title:
--   Gain Of Capacity Loss
-- statement:
--   Definitions and structural lemmas for Gain Of Capacity Loss, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Idx
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
end Idx
section Num
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
def ea_cN (t : ℕ) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (J : ℕ) (s : ZMod (2 * ν)) : ℕ :=
  (nu t lam0 w J ((ea_eS hn).symm s) 1).toNat
def ea_hT (t : ℕ) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (J : ℕ) (s : ZMod (2 * ν))
    (x : Fin (ea_cN hn t lam0 w J s)) : ℕ := ea_colH t lam0 w J ((ea_eS hn).symm s) x.val
def ea_tT (TT : Finset (Fin n')) : Finset (ZMod (2 * ν)) := TT.map (ea_eS hn).toEmbedding
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ
end Num
section Num2
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ
end Num2
end Formalism.MainNotions.FormalGroupSystem.Pf


