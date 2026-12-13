-- Prove2me | Definitions.hex_19.hex_e1.Def_Rudin_Continuum_BlockSec
-- name    : Rudin_Continuum_BlockSec
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:48.434998+00:00
-- url     : https://prove2.me/theorems/19e16c26-f623-54f5-877b-3845b38db827
-- title:
--   Block sections
-- statement:
--   Defines the section formed by a block of links $l_1, \dots, l_2$ of a piece of the chart of a section $U$ (`blockSection`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/BlockSec.lean

import Mathlib
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section block

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)

/-- The block of links `l₁, …, l₂` of a piece of the chart of `U`. -/
def blockSection (l₁ l₂ : ℕ) (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e) :
    Section Q where
  k := U.k + d
  i := l₁
  j := l₂
  one_le_i := le_trans (pieceSection U h).one_le_i h1
  i_le_j := h12
  j_lt := by
    have := (pieceSection U h).j_lt
    have hce := h.run.1
    change pc.e - 1 + 1 < (Q.Γ (U.k + d)).len at this
    change l₂ + 1 < (Q.Γ (U.k + d)).len
    omega
  nobad m hm1 hm2 := (pieceSection U h).nobad m (le_trans h1 hm1) (by
    change m ≤ pc.e - 1; omega)

variable {l₁ l₂ : ℕ} (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e)

end block

end Plane

end

end Erdos910.Rudin


