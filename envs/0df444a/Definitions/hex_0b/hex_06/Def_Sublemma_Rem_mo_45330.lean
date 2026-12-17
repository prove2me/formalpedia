-- Prove2me | Definitions.hex_0b.hex_06.Def_Sublemma_Rem_mo_45330
-- name    : Sublemma_Rem_mo_45330
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:02.979525+00:00
-- url     : https://prove2.me/theorems/0b06a88b-89dd-5041-b8d8-80d4d714502a
-- title:
--   Helpers for mo:45330
-- statement:
--   Lean definitions for Orthogonal representations versus orthogonal matrix representations of graphs.
--
--   Source: https://mathoverflow.net/questions/45330
-- source:
--   https://mathoverflow.net/questions/45330

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Hermitian inner product `⟨x, y⟩ = Σ_k conj(x k) * y k` on `ℂ^d`. -/
def ip {d : ℕ} (x y : Fin d → ℂ) : ℂ :=
  ∑ k, star (x k) * y k

/-- `v` is an orthogonal representation of `G` in dimension `d`. -/
def IsOrthRep {n d : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n → Fin d → ℂ) : Prop :=
  (∀ i, ip (v i) (v i) = 1) ∧ ∀ i j, i ≠ j → (ip (v i) (v j) = 0 ↔ G.Adj i j)

/-- `U` is an orthogonal matrix representation of `G` in dimension `d`. -/
def IsOrthMatRep {n d : ℕ} (G : SimpleGraph (Fin n))
    (U : Fin n → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∀ i j, i ≠ j → ((∀ k, (star (U i).1 * (U j).1) k k = 0) ↔ G.Adj i j)

end Problem


