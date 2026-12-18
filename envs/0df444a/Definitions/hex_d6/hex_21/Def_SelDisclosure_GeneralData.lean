-- Prove2me | Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
-- name    : SelDisclosure_GeneralData
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:08.738582+00:00
-- url     : https://prove2.me/theorems/d6219974-fead-5f1b-970d-aaa5a5e2a5dc
-- title:
--   Theorem 15's data-mass assumption: each g_j continuous on ℝ
-- statement:
--   The standing assumption of Theorem 15: the state-contingent densities $g_1,\dots,g_J$ of the data mass are continuous on $\mathbb R$ (and supported on $[0,1]$, so they vanish at $0$ and $1$). No differentiability and no state independence are assumed.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Appendix A, Theorem 15, p. 28 (PDF 29)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

namespace SelDisclosure

/-- The standing assumption of Theorem 15 (Gao, arXiv:2204.07191v3, Appendix A, p. 28 (PDF 29)):
the state-contingent densities `g_1, …, g_J` of the data mass are continuous on `ℝ` (they are
supported on `[0,1]` by `Game.g_support`, so they vanish at `0` and `1`). Nothing else (no
differentiability, no state independence) is assumed. -/
def GeneralData {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) : Prop :=
  ∀ j, Continuous (G.g j)

end SelDisclosure


