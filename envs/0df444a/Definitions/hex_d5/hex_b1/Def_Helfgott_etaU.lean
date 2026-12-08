-- Prove2me | Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
-- name    : Helfgott_etaU
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T12:58:53.567381+00:00
-- url     : https://prove2.me/theorems/d5b12962-6ce2-56ce-9c85-bc5c8ac09573
-- title:
--   Unscaled smoothing eta(u) = int_0^inf eta_2(u/w) phi(w) dw/w
-- statement:
--   Noncomputable definition of etaU (u : R) : R as the Mellin convolution integral of etaTwo with phi, the unscaled smoothing eta of Helfgott Corollary 7.1.3.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/EtaU.lean, definition etaU (line 24)

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open MeasureTheory

namespace Helfgott

/-- The unscaled smoothing `η(u) = ∫_0^∞ η₂(u/w) φ(w) dw/w` used in [H, Cor 7.1.3]. -/
noncomputable def etaU (u : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), etaTwo (u / w) * phi w / w

end Helfgott


