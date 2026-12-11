-- Prove2me | Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
-- name    : Helfgott_cP_book
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T07:52:47.61078+00:00
-- url     : https://prove2.me/theorems/e443b92a-a510-5a2b-aee9-2b4e9e641552
-- statement:
--   Smoothed von Mangoldt coefficient cP(x)(n) = Lambda(n) etaPlus(n/x) cast to complex, used as the coefficient sequence whose exponential sum equals S(etaPlus).
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, Lemma 10.3.1; reference implementation TernaryGoldbach/MajorArcs/ArcChars.lean

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
open MeasureTheory FourierTransform Set
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- The coefficient sequence , cast to ℂ (Helfgott Lemma 10.3.1). -/
noncomputable def cP (x : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n * TernaryGoldbach.Helfgott.etaPlus (n / x) : ℝ) : ℂ)

end Helfgott


