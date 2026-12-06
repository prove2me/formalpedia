-- Prove2me | Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
-- name    : RamanujanLostNotebook_PartI_ch17_ch17K
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:05:55.218996+00:00
-- url     : https://prove2.me/theorems/51215f71-3357-4f25-933b-551d358df601
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 17: ch17K
-- statement:
--   Complete elliptic integral with squared modulus a, i.e. K(sqrt(a)), as on
--   printed p.374. For 0<a<1 the integrand is continuous and strictly positive
--   on [0,pi/2], so the integral exists and is positive. No theorem uses its
--   values outside that interval. The parameter is squared, unlike the book's K(k).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Complete elliptic integral with squared modulus a, i.e. K(sqrt(a)), as on
printed p.374. For 0<a<1 the integrand is continuous and strictly positive
on [0,pi/2], so the integral exists and is positive. No theorem uses its
values outside that interval. The parameter is squared, unlike the book's K(k). -/
noncomputable def ch17K (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - a * Real.sin x ^ 2)

end RamanujanLostNotebook.PartI

end


