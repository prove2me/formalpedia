-- Prove2me | Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
-- name    : RamanujanLostNotebook_PartI_ch05_ch05K
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:50.381188+00:00
-- url     : https://prove2.me/theorems/be25e88b-e12c-4605-9daf-ae66ffa2d7ce
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05K
-- statement:
--   Complete elliptic integral K(k)=∫₀^{π/2}(1−k²sin²x)⁻¹/² dx. With 0<k<1 the integrand is continuous and positive on this compact interval. Source conventions: Section 5.4, p.137; k is the modulus, not its square.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Complete elliptic integral K(k)=∫₀^{π/2}(1−k²sin²x)⁻¹/² dx. With 0<k<1 the integrand is continuous and positive on this compact interval. Source conventions: Section 5.4, p.137; k is the modulus, not its square. -/
noncomputable def ch05K (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

end RamanujanLostNotebook.PartI

end


