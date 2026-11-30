-- Prove2me | Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- name    : Development_EtaleCohomology_DivisorCycles_MinCongr
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:14.912945+00:00
-- url     : https://prove2.me/theorems/a902ad81-b820-5d6b-930a-2a5a78f9beda
-- title:
--   Min Congr
-- statement:
--   Definitions and structural lemmas for Min Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
namespace LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
section
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
noncomputable def coef (a : Mat C N) (i j : Fin n) : C := by
  classical
  exact if h : ∃ c : C, E i j ≠ 0 ∧ p i * a * p j = c • E i j then h.choose else 0
variable {p E}
end
section
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
variable (E) in

noncomputable def blk (j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => E i j ≠ 0
variable (E) in

noncomputable def bb (j : Fin n) : Fin n :=
  if h : (blk E j).Nonempty then (blk E j).min' h else j
variable (E) in

noncomputable def T (w : Fin N → C) : Matrix (Fin N) (Fin n) C := Matrix.of fun x j => (E j (bb E j) *ᵥ w) x
variable (p E) in

noncomputable def rmat (a : Mat C N) : Matrix (Fin n) (Fin n) C := Matrix.of fun i j => coef p E a i j
end
end LateralTheory.DivDb.RepPf


