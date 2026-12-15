-- Prove2me | Definitions.hex_d6.hex_9a.Def_HelfEbookOnly
-- name    : HelfEbookOnly
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T13:41:00.819451+00:00
-- url     : https://prove2.me/theorems/d69aa635-3c13-5c9b-8e78-d231a5d6456c

import Mathlib

namespace Helfgott

noncomputable def ebook (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

end Helfgott


