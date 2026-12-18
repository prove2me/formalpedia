-- Prove2me | Definitions.hex_66.hex_33.Def_DoubleDiagonal_Bias
-- name    : DoubleDiagonal_Bias
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:36.173499+00:00
-- url     : https://prove2.me/theorems/66332267-b53f-5fc3-84b6-c1984ef1ef21
-- title:
--   Signed biases of DD and TSRN (Definition 2)
-- statement:
--   Definition 2: $\mathrm{Bias}_{DD}(\varepsilon)=\widehat{GTE}_{DD}(\varepsilon)-GTE(\varepsilon)$ and $\mathrm{Bias}_{TSRN}(\varepsilon)=\widehat{GTE}_{TSRN}(\varepsilon)-GTE(\varepsilon)$.
-- source:
--   arXiv:2610.41294v1, Definition 2, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal
import Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment

/-!
# Signed biases (Chawla–Syrgkanis, Definition 2)

arXiv:2610.41294v1, Definition 2, p. 11.
-/

namespace DoubleDiagonal

/-- `Bias_DD(ε) = GTE^_DD(ε) − GTE(ε)` (Definition 2, p. 11). -/
noncomputable def biasDD (a αL ε : ℝ) : ℝ := ddEps a αL ε - gteEps a ε

/-- `Bias_TSRN(ε) = GTE^_TSRN(ε) − GTE(ε)` (Definition 2, p. 11). -/
noncomputable def biasTSRN (a αL ε : ℝ) : ℝ := tsrnEps a αL ε - gteEps a ε

end DoubleDiagonal


