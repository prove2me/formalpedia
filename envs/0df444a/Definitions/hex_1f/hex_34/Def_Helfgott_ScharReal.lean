-- Prove2me | Definitions.hex_1f.hex_34.Def_Helfgott_ScharReal
-- name    : Helfgott_ScharReal
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T08:28:33.822058+00:00
-- url     : https://prove2.me/theorems/1f34ef13-1574-507b-a8e7-5ffdbda55a85
-- statement:
--   The Dirichlet-character twisted exponential sum S_psi(beta) = sum_n a_n psi(n) e(n beta) over the integers, with beta a real parameter, as used in Bombieri character orthogonality and Helfgott Theorem 7.1.4.
-- source:
--   Helfgott, arXiv:1501.05438, section 12.1; reference implementation TernaryGoldbach/MinorArcs/Bombieri.lean (Schar)

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
open scoped BigOperators

namespace Helfgott

/-- A Dirichlet-character twisted exponential sum `S_ψ(β) = Σ aₙ ψ(n) e(nβ)` on the real line
(the reference repository's `Schar`, as used in Bombieri's identity and Theorem 7.1.4). -/
noncomputable def ScharR {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * TernaryGoldbach.e (n * β)

end Helfgott


