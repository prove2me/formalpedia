-- Prove2me | Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
-- name    : OAI_NumberTheory_SingleFold_Pell
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T16:25:56.999575+00:00
-- url     : https://prove2.me/theorems/3c2c84b9-70a7-4ea4-a90f-7de2f714a544
-- title:
--   Growth ratio of Pell solutions
-- statement:
--   For an integer $a>1$ let $(x_n,y_n)$ be the solutions of the Pell equation $x^2-(a^2-1)y^2=1$, indexed so that $x_n+y_n\sqrt{a^2-1}=(a+\sqrt{a^2-1})^n$. The ratio of consecutive $y$-values is
--   $$
--   \rho_n=\frac{y_{n+2}}{y_{n+1}} .
--   $$
--
--   These ratios approach $a+\sqrt{a^2-1}$. They control how fast $y_n$ grows, which is needed to compute powers through Pell equations.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/Pell.lean

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/Pell.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SingleFold mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth

namespace OAI

namespace SingleFold.PellPower

variable {a : ℕ} (ha : 1 < a)

noncomputable def rate (n : ℕ) : ℝ := (Pell.yn ha (n+2):ℝ)/Pell.yn ha (n+1)

end SingleFold.PellPower

namespace SingleFold.PellAnalytics
end SingleFold.PellAnalytics

namespace SingleFold.PellSystem
end SingleFold.PellSystem

end OAI


