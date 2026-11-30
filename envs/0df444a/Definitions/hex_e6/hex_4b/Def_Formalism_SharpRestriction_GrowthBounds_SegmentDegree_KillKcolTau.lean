-- Prove2me | Definitions.hex_e6.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:45.202065+00:00
-- url     : https://prove2.me/theorems/e64be14e-8820-51b6-9406-ef7d2fcb5552
-- title:
--   Kill Kcol Tau
-- statement:
--   Definitions and structural lemmas for Kill Kcol Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/KillKcolTau.lean

import Definitions.hex_5a.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ScaleSCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Abs
variable {R : Type} [CommRing R] {N r : ℕ}
def stg (ν : Fin (N + 1) → Fin r → ℤ) (i : ℕ) : Fin r → ℤ := if h : i < N + 1 then ν ⟨i, h⟩ else 0
def offN (n0 : ℕ) : Set (Fin N × Fin r) := {v | n0 ≤ v.1.val ∧ v.2.val + (v.1.val - n0) + 1 ≠ r}
variable (n0 : ℕ) (hN : n0 + r = N)
def tauI (m : Fin r) : Fin N := ⟨n0 + (r - 1 - m.val), by have := m.isLt; omega⟩
def rises (ν : Fin (N + 1) → Fin r → ℤ) (c : ℤ) (i : ℕ) : Prop := colH (stg ν i) c < colH (stg ν (i + 1)) c
open Classical in

def riseA (ν : Fin (N + 1) → Fin r → ℤ) (c : ℤ) (t : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun m => r - 1 - m.val < t ∧ rises ν c (n0 + (r - 1 - m.val))
end Abs
end Formalism.MainNotions.SelectionLemmas.Pf


