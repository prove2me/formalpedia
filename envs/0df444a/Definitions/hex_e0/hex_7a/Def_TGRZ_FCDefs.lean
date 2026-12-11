-- Prove2me | Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
-- name    : TGRZ_FCDefs
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:12:43.391267+00:00
-- url     : https://prove2.me/theorems/e07ae5f9-430e-5da7-b18b-9592725534da
-- title:
--   first-choice truncation parameters $\delta_0,U,V$
-- statement:
--   Defines the first-choice truncation parameters: $\delta_0=\max(2,|\delta|/4)$, $U=\lfloor T^2/(9\sqrt t)\rfloor$ and $V=\lfloor 9T/2\rfloor$ [H,(6.49)].

import Mathlib
namespace Helfgott

noncomputable def delta0book (δ : ℝ) : ℝ := max 2 (|δ| / 4)

noncomputable def U1book (T t : ℝ) : ℕ := ⌊T ^ 2 / (9 * √t)⌋₊

noncomputable def V1book (T : ℝ) : ℕ := ⌊9 * T / 2⌋₊

end Helfgott


