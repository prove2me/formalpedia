-- Prove2me | Definitions.hex_18.hex_73.Def_OAIQ842AE015
-- name    : OAIQ842AE015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:48:37.733866+00:00
-- url     : https://prove2.me/theorems/18738560-e121-5d0d-a769-8cd28a7d8f61
-- title:
--   Definitions bundle OAIQ842AE015 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1179 declarations of OpenAI's Lean: 1179 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1553`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1554`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1776`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1789`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1878`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_4703_1_239`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8844`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8850`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8851`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8854`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8857`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8862`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8864`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8868`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8871`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8874`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8876`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8878`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8879`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8882`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8887`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8888`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8890`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8898`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8901`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8905`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8914`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8922`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8942`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8944`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8961`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8969`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8986`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8987`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8989`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8991`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8993`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8995`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8996`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9007` and 1139 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean), [`ABC_Effective_Fold_NetworkConstruction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean).
--
--   **Imports.** It imports the bundles `OAIQ842AE013` and `OAIQ842AE023` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ842AE017`; the statements `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7368`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7368_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7370`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7370_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7732`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7732_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7855`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7855_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8000`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8000_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8059`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8059_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8171`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8171_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8172`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8172_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8182`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8182_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8268`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8268_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8341`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8341_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8445`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8445_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8478`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8478_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8479`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8479_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8487`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8487_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8488`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8488_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8557`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8557_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8577`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8577_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8591`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8591_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8622`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8622_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8643`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8646`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8646_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8652`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8652_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8660`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8665`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8665_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8676`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8676_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8680`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8680_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8682`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8682_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8770`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8770_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9112`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9113`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9113_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9114`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9114_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9115`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9115_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9116`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9165`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9165_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9166`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9166_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9167`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9167_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9168`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9168_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9191`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9191_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9193`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9282`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_6347_1_1636` and `OAI.NumberTheory.ABC.Effective.Fold.ec83087_6347_1_1636_q842`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7363`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7363_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7364`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7364_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7368`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7368_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7370`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7370_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7732`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7732_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_7855`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7855_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8000`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8000_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8059`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8059_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8171`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8171_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8172`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8172_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8182`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8182_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8268`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8268_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8341`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8341_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8445`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8445_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8478`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8478_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8479`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8479_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8487`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8487_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8488`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8488_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8557`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8557_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8577`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8577_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8591`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8591_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8622`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8622_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8643`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8646`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8646_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8652`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8652_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8660`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8660_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8665`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8665_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8676`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8676_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8680`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8680_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8682`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8682_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8770`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8770_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_8772`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8772_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9112`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9112_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9113`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9113_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9114`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9114_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9115`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9115_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9116`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9165`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9165_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9166`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9166_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9167`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9167_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9168`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9168_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9191`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9191_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9193`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9282`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9284`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9284_q842`, `OAI_NumberTheory_ABC_Effective_Fold_letter` and `OAI.NumberTheory.ABC.Effective.Fold.letter_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8e.hex_08.Def_OAIQ842AE013
import Definitions.hex_cb.hex_e1.Def_OAIQ842AE023

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_902 :
    Nat :=
  ec83087_5791_1_712 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_938 :
    Nat :=
  ec83087_5791_1_438 ec83087_5791_1_87

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_942 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7839465020631392678532539744254)) ec83087_5791_1_673

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_943 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_5791_1_620

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_944 :
    Nat :=
  ec83087_5791_1_129 ec83087_5791_1_561

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_947 :
    Nat :=
  ec83087_5791_1_102 ec83087_5791_1_617

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_948 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1959866255157848169633134149630)) ec83087_5791_1_624

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_951 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38942227627433644927940408672200747384821)) ec83087_5791_1_591

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_953 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 404)) ec83087_5791_1_692

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_957 :
    Nat :=
  ec83087_5791_1_4 ec83087_5791_1_691

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_959 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3626777569524351966375523123192)) ec83087_5791_1_681

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_960 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38942227627433644927940408672230812155893)) ec83087_5791_1_636

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_961 :
    Nat :=
  ec83087_5791_1_92 ec83087_5791_1_579

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_962 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec83087_5791_1_550

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_963 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 79)) ec83087_5791_1_700

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_979 :
    Nat :=
  ec83087_5791_1_483 ec83087_5791_1_243

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8844 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2184 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8850 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3718 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8851 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1805 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8854 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1846 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8857 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3641 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8862 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2463 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8864 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2195 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8868 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2192 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8871 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3438 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8874 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3809 p m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8876 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2319 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8878 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2081 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8879 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2513 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8882 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2337 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8887 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2429 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8888 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3576 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8890 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2203 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8898 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3567 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8901 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2473 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8905 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2210 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8914 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_3738 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8922 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_4226 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8942 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_4380 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8944 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_4484 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8961 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8773 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8969 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8786 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8986 :
    Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8790 m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8987 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8901 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8989 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8844 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8991 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8843 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8993 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8871 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8995 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8876 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8996 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8862 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9007 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8824 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9008 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8850 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9009 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8854 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9015 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8835 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9017 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8898 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9030 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8878 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9038 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8888 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9039 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8857 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9048 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8864 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9058 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8879 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9059 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8809 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9061 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8887 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9069 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8819 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9073 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8874 p m ν t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9077 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8814 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9078 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8868 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9079 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8905 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9081 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) ec83087_5791_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8817 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9085 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8851 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9088 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8882 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9097 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_8944 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9099 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_8922 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9102 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_8942 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9106 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_8914 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9119 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8961 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9126 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_8969 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9142 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9059 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9148 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_9102 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9156 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_9097 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9158 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec83087_5791_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_9099 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9163 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Int → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) ↦ ec83087_5791_1_9106 p m ν ℓ t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9176 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_5791_1_103) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9126 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9178 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_9119 m t

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9195 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8987 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9199 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9069 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9203 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9030 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9207 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8989 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9208 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9085 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9214 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9017 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9215 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8993 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9216 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9038 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9221 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9059 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9233 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9048 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9238 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8991 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9239 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9009 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9240 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) ec83087_5791_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9081 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9246 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9015 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9249 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) ec83087_5791_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8996 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9250 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8995 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9252 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9088 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9256 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9008 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9258 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9078 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9262 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9077 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9263 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9007 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9265 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9039 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9272 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) ec83087_5791_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9058 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_9275 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9061 p m ν ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_9 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_16 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_5850_1_0

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_11

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_25 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_1 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5850_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_28 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_1 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_32 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_9 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_20

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_20

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_40 :
    Nat :=
  ec83087_5850_1_35 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_41 :
    Nat :=
  ec83087_5850_1_39 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_42 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_25 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_44 :
    Nat :=
  ec83087_5850_1_33 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_45 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_28 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_24

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_49 :
    Nat :=
  ec83087_5850_1_38 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_51 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_5850_1_40

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5850_1_44

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_53 :
    Nat :=
  ec83087_5850_1_39 ec83087_5850_1_0

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5850_1_41

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_56 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5850_1_49

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_58 :
    Nat :=
  ec83087_5850_1_33 ec83087_5850_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21141395875248239995404))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_5850_1_37 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec83087_5850_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_64 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_5850_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_59

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_62 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_74 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_62 (ec83087_5850_1_25 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_68 p ec83087_5850_1_21

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_76 :
    Nat :=
  Nat.add ec83087_5850_1_51 ec83087_5850_1_58

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_77 :
    Nat :=
  Nat.add ec83087_5850_1_56 ec83087_5850_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_68 p ec83087_5850_1_29

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_62 (ec83087_5850_1_9 p) ec83087_5850_1_27

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_84 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_75 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_86 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_79 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_78

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_74 p ec83087_5850_1_31

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_90 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_5 (ec83087_5850_1_75 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_62 (ec83087_5850_1_28 p) ec83087_5850_1_22

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_81 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_5 (ec83087_5850_1_79 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_74 p ec83087_5850_1_30

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_96 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5850_1_94 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_98 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5850_1_91 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_5 (ec83087_5850_1_81 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_87

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_89 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_90 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_93 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_105 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_94 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_106 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_91 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_108 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_96 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_98 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_99 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_112 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec83087_5850_1_89 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_117 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_69 (ec83087_5850_1_75 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_118 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_69 (ec83087_5850_1_79 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_119 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_69 (ec83087_5850_1_81 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_121 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_66 (ec83087_5850_1_90 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_122 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_66 (ec83087_5850_1_93 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_123 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_66 (ec83087_5850_1_99 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_125 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_122 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_126 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_121 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_129 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_123 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_130 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_5 (ec83087_5850_1_119 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_11 (ec83087_5850_1_102 p) ec83087_5850_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_133 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_130 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_131

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_139 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_46 ec83087_5850_1_80 (ec83087_5850_1_89 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_141 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_139 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_143 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_24 ec83087_5850_1_14 (ec83087_5850_1_132 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5850_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_5850_1_3 ec83087_5850_1_124 ec83087_5850_1_61

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_145

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5850_1_26 ec83087_5850_1_144

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_149

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5850_1_155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5850_1_155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_158 :
    Nat :=
  ec83087_5850_1_156 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_159 :
    Nat :=
  ec83087_5850_1_157 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_160 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5850_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_161 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_11

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_162 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_11

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_163 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5850_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_164 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_5850_1_159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_165 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_24

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_166 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_24

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_167 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1507880554248147972406)) ec83087_5850_1_160

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_168 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_169 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_170 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_5850_1_168

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_171 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_172 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5850_1_169

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_173 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_174 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_59

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_175 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_59

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_176 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_177 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_178 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_5850_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec83087_5850_1_0 (ec83087_5850_1_139 p) (ec83087_5850_1_112 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_179 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_47 ec83087_5850_1_85 (ec83087_5850_1_143 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_180 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_181 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_182 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_183 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_184 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5850_1_180

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_185 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_5850_1_181

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_186 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_78

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_187 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5850_1_183

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_188 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5850_1_182

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_189 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_78

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_191 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_87

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_5850_1_20 (ec83087_5850_1_178 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_196 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_87

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_197 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_198 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_199 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_46 (ec83087_5850_1_139 p) (ec83087_5850_1_118 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_200 :
    Nat :=
  Nat.mul (nat_lit 7) ec83087_5850_1_196

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_201 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_199 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_202 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_203 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_204 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_205 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_208 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_209 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_210 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_211 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_212 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_213 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_214 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_5850_1_210

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_215 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5850_1_211

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_216 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_217 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_218 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_219 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_127

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_220 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_131

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_221 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_131

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_222 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_223 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_224 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_225 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_226 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_227 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_228 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_229 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_230 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_231 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5850_1_228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_232 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_233 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_54 (ec83087_5850_1_104 p) (ec83087_5850_1_179 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_234 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_235 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_236 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_5850_1_230

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_237 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5850_1_232

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_238 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_145

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_239 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_145

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_240 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5850_1_234

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_241 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_242 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_146

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_243 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5850_1_238

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_244 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_245 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_246 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_149

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_247 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_149

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_248 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_249 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_250 :
    Nat :=
  ec83087_5850_1_156 ec83087_5850_1_154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_251 :
    Nat :=
  ec83087_5850_1_157 ec83087_5850_1_154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_254 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_57 (ec83087_5850_1_199 p) (ec83087_5850_1_119 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_255 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5850_1_46 (ec83087_5850_1_199 p) (ec83087_5850_1_130 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_256 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5850_1_255 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_257 :
    Nat :=
  Nat.add ec83087_5850_1_162 ec83087_5850_1_166

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_258 :
    Nat :=
  Nat.add ec83087_5850_1_164 ec83087_5850_1_172

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21904333209599998282)) ec83087_5850_1_258

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_261 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_59 (ec83087_5850_1_110 p) (ec83087_5850_1_233 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_262 :
    Nat :=
  Nat.add ec83087_5850_1_168 ec83087_5850_1_181

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_263 :
    Nat :=
  Nat.add ec83087_5850_1_173 ec83087_5850_1_176

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 659706976665599948287)) ec83087_5850_1_262

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_265 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_263

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_266 :
    Nat :=
  Nat.add ec83087_5850_1_202 ec83087_5850_1_163

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_267 :
    Nat :=
  Nat.add ec83087_5850_1_170 ec83087_5850_1_187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_268 :
    Nat :=
  Nat.add ec83087_5850_1_189 ec83087_5850_1_174

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2576980377599999797)) ec83087_5850_1_267

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_270 :
    Nat :=
  Nat.add ec83087_5850_1_209 ec83087_5850_1_163

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_271 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_268

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_272 :
    Nat :=
  Nat.add ec83087_5850_1_185 ec83087_5850_1_183

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_274 :
    Nat :=
  Nat.add ec83087_5850_1_186 ec83087_5850_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_275 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_274

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_276 :
    Nat :=
  Nat.add ec83087_5850_1_215 ec83087_5850_1_177

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_277 :
    Nat :=
  Nat.add ec83087_5850_1_203 ec83087_5850_1_198

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_278 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_279 :
    Nat :=
  ec83087_5850_1_10 ec83087_5850_1_277

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_280 :
    Nat :=
  Nat.add ec83087_5850_1_161 ec83087_5850_1_236

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_281 :
    Nat :=
  Nat.add ec83087_5850_1_208 ec83087_5850_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_282 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_67 (ec83087_5850_1_86 p) (ec83087_5850_1_261 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_283 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_284 :
    Nat :=
  Nat.add ec83087_5850_1_204 ec83087_5850_1_210

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_285 :
    Nat :=
  ec83087_5850_1_4 ec83087_5850_1_281

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_286 :
    Nat :=
  Nat.add ec83087_5850_1_184 ec83087_5850_1_225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_287 :
    Nat :=
  ec83087_5850_1_4 ec83087_5850_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_288 :
    Nat :=
  Nat.add ec83087_5850_1_188 ec83087_5850_1_224

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_289 :
    Nat :=
  ec83087_5850_1_6 ec83087_5850_1_288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_290 :
    Nat :=
  Nat.add ec83087_5850_1_191 ec83087_5850_1_230

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_291 :
    Nat :=
  Nat.add ec83087_5850_1_219 ec83087_5850_1_212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_292 :
    Nat :=
  Nat.add ec83087_5850_1_248 ec83087_5850_1_171

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_293 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_294 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3583)) ec83087_5850_1_290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_295 :
    Nat :=
  ec83087_5850_1_6 ec83087_5850_1_291

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_296 :
    Nat :=
  Nat.add ec83087_5850_1_175 ec83087_5850_1_250

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_297 :
    Nat :=
  Nat.add ec83087_5850_1_216 ec83087_5850_1_220

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_298 :
    Nat :=
  Nat.add ec83087_5850_1_197 ec83087_5850_1_239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_299 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_300 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_296

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_301 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_70 ec83087_5850_1_17 (ec83087_5850_1_282 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_302 :
    Nat :=
  ec83087_5850_1_10 ec83087_5850_1_298

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_303 :
    Nat :=
  Nat.add ec83087_5850_1_213 ec83087_5850_1_230

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_304 :
    Nat :=
  ec83087_5850_1_6 ec83087_5850_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_305 :
    Nat :=
  Nat.add ec83087_5850_1_223 ec83087_5850_1_226

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_306 :
    Nat :=
  Nat.add ec83087_5850_1_242 ec83087_5850_1_217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_307 :
    Nat :=
  Nat.add ec83087_5850_1_245 ec83087_5850_1_214

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_308 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_307

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_309 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_306

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_310 :
    Nat :=
  Nat.add ec83087_5850_1_237 ec83087_5850_1_229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_311 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_73 ec83087_5850_1_13 (ec83087_5850_1_301 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_312 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 219902325555199999)) ec83087_5850_1_310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_313 :
    Nat :=
  Nat.add ec83087_5850_1_243 ec83087_5850_1_235

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_314 :
    Nat :=
  Nat.add ec83087_5850_1_165 ec83087_5850_1_272

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_315 :
    Nat :=
  Nat.add ec83087_5850_1_227 ec83087_5850_1_251

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 335544319)) ec83087_5850_1_313

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_317 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_314

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_318 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_315

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_319 :
    Nat :=
  Nat.add ec83087_5850_1_244 ec83087_5850_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_320 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_319

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_322 :
    Nat :=
  Nat.add ec83087_5850_1_246 ec83087_5850_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_323 :
    Nat :=
  Nat.add ec83087_5850_1_247 ec83087_5850_1_257

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_324 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_323

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_325 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_78 (ec83087_5850_1_92 p) (ec83087_5850_1_311 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_326 :
    Nat :=
  Nat.add ec83087_5850_1_231 ec83087_5850_1_266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_327 :
    Nat :=
  ec83087_5850_1_10 ec83087_5850_1_326

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_328 :
    Nat :=
  Nat.add ec83087_5850_1_299 ec83087_5850_1_167

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_329 :
    Nat :=
  Nat.add ec83087_5850_1_240 ec83087_5850_1_270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_330 :
    Nat :=
  ec83087_5850_1_4 ec83087_5850_1_329

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_331 :
    Nat :=
  Nat.add ec83087_5850_1_286 ec83087_5850_1_218

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_332 :
    Nat :=
  ec83087_5850_1_6 ec83087_5850_1_331

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_87 (ec83087_5850_1_32 p) (ec83087_5850_1_325 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_334 :
    Nat :=
  Nat.add ec83087_5850_1_221 ec83087_5850_1_305

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_335 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_334

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_336 :
    Nat :=
  Nat.add ec83087_5850_1_278 ec83087_5850_1_264

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_337 :
    Nat :=
  Nat.add ec83087_5850_1_269 ec83087_5850_1_275

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_338 :
    Nat :=
  Nat.add ec83087_5850_1_283 ec83087_5850_1_265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_339 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_100 (ec83087_5850_1_108 p) (ec83087_5850_1_333 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_340 :
    Nat :=
  Nat.add ec83087_5850_1_259 ec83087_5850_1_294

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_341 :
    Nat :=
  Nat.add ec83087_5850_1_222 ec83087_5850_1_322

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_342 :
    Nat :=
  ec83087_5850_1_2 ec83087_5850_1_341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_343 :
    Nat :=
  Nat.add ec83087_5850_1_279 ec83087_5850_1_285

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_344 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_107 (ec83087_5850_1_94 p) (ec83087_5850_1_339 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_345 :
    Nat :=
  Nat.add ec83087_5850_1_302 ec83087_5850_1_287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_346 :
    Nat :=
  Nat.add ec83087_5850_1_317 ec83087_5850_1_271

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_347 :
    Nat :=
  Nat.add ec83087_5850_1_289 ec83087_5850_1_304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_348 :
    Nat :=
  Nat.add ec83087_5850_1_293 ec83087_5850_1_300

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_349 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_111) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_111 (ec83087_5850_1_109 p) (ec83087_5850_1_344 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_350 :
    Nat :=
  Nat.add ec83087_5850_1_309 ec83087_5850_1_312

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_351 :
    Nat :=
  Nat.add ec83087_5850_1_318 ec83087_5850_1_308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_352 :
    Nat :=
  Nat.add ec83087_5850_1_316 ec83087_5850_1_320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_353 :
    Nat :=
  Nat.add ec83087_5850_1_295 ec83087_5850_1_332

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_354 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_113 (ec83087_5850_1_91 p) (ec83087_5850_1_349 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_115 (ec83087_5850_1_16 p) (ec83087_5850_1_354 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_356 :
    Nat :=
  Nat.add ec83087_5850_1_327 ec83087_5850_1_330

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_116 ec83087_5850_1_128 (ec83087_5850_1_355 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_358 :
    Nat :=
  Nat.add ec83087_5850_1_328 ec83087_5850_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_359 :
    Nat :=
  Nat.add ec83087_5850_1_335 ec83087_5850_1_342

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_360 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_120 (ec83087_5850_1_126 p) (ec83087_5850_1_357 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_361 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_127 ec83087_5850_1_15 (ec83087_5850_1_360 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_362 :
    Nat :=
  Nat.add ec83087_5850_1_346 ec83087_5850_1_336

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_363 :
    Nat :=
  Nat.add ec83087_5850_1_348 ec83087_5850_1_338

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_364 :
    Nat :=
  Nat.add ec83087_5850_1_347 ec83087_5850_1_345

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_365 :
    Nat :=
  Nat.add ec83087_5850_1_343 ec83087_5850_1_350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_366 :
    Nat :=
  Nat.add ec83087_5850_1_337 ec83087_5850_1_353

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_367 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_131 (ec83087_5850_1_256 p) (ec83087_5850_1_361 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_368 :
    Nat :=
  Nat.add ec83087_5850_1_352 ec83087_5850_1_351

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_369 :
    Nat :=
  Nat.add ec83087_5850_1_324 ec83087_5850_1_359

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_370 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_134 (ec83087_5850_1_201 p) (ec83087_5850_1_367 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_371 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_135 ec83087_5850_1_18 (ec83087_5850_1_370 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_372 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_136 (ec83087_5850_1_133 p) (ec83087_5850_1_371 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_373 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_138 (ec83087_5850_1_105 p) (ec83087_5850_1_372 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_374 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_140 (ec83087_5850_1_42 p) (ec83087_5850_1_373 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_375 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_142 (ec83087_5850_1_106 p) (ec83087_5850_1_374 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_376 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_145 (ec83087_5850_1_45 p) (ec83087_5850_1_375 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_377 :
    Nat :=
  Nat.add ec83087_5850_1_358 ec83087_5850_1_365

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_378 :
    Nat :=
  Nat.add ec83087_5850_1_356 ec83087_5850_1_369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_379 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_146 (ec83087_5850_1_103 p) (ec83087_5850_1_376 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_381 :
    Nat :=
  Nat.add ec83087_5850_1_362 ec83087_5850_1_366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_382 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_147 (ec83087_5850_1_84 p) (ec83087_5850_1_379 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_383 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_149) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_149 (ec83087_5850_1_141 p) (ec83087_5850_1_382 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_384 :
    Nat :=
  Nat.add ec83087_5850_1_368 ec83087_5850_1_363

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_385 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_153) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_153 (ec83087_5850_1_125 p) (ec83087_5850_1_383 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_386 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21141395875248239995404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21141395875248239995404) ec83087_5850_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21141395875248239995404) ec83087_5850_1_154 (ec83087_5850_1_129 p) (ec83087_5850_1_385 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_391 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21141395875248239995404) ec83087_5850_1_155 (ec83087_5850_1_386 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_402 :
    Nat :=
  Nat.add ec83087_5850_1_364 ec83087_5850_1_378

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_403 :
    Nat :=
  Nat.add ec83087_5850_1_377 ec83087_5850_1_384

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5850_1_404 :
    Nat :=
  Nat.add ec83087_5850_1_381 ec83087_5850_1_402

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_6 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_24 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_43 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_49 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_14 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_13

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_34

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_14 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_6347_1_30

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_6347_1_15

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_10

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_6347_1_36

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_6347_1_28

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_6347_1_32

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_39

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_6347_1_40

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_27

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_6347_1_21

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_6347_1_10

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_14 (ec83087_6347_1_6 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_56 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_72

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_66

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_88 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec83087_6347_1_43 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_89 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_6347_1_43 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_72

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_100 :
    Nat :=
  ec83087_6347_1_82 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_102 :
    Nat :=
  ec83087_6347_1_90 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_49 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_6347_1_64

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_59

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_108 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_6347_1_57

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_50

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_111 :
    Nat :=
  ec83087_6347_1_78 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_114 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_6347_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_6347_1_65

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_6347_1_62

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_74

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_71

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_127 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_75 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_155 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_108 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_160 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6347_1_108 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_98

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_163 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_127 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_171 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_6347_1_108 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_95

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_185 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_6347_1_103 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098833486652800))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 305564644))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003417774111976607749228462080))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_157

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_234 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_106 (ec83087_6347_1_56 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_223

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_263 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_198

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_272 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_235 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_269

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_244

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_305 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_235 (ec83087_6347_1_56 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_312 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_263 p (ec83087_6347_1_56 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_313 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_311

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_315 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_311

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_318 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_272 p ec83087_6347_1_61

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_319 :
    Nat :=
  ec83087_6347_1_315 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_329 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_272 p ec83087_6347_1_68

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_330 :
    Nat :=
  ec83087_6347_1_313 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_331 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_312 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Prop :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6347_1_329 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_334 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_312 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_6347_1_27 ec83087_6347_1_47 ec83087_6347_1_207

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_10) :=
  ec83087_6347_1_73 ec83087_6347_1_47 ec83087_6347_1_215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_337 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_327

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_6347_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_6347_1_36 ec83087_6347_1_42 ec83087_6347_1_201

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_339 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_327

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_341 :
    Nat :=
  ec83087_6347_1_339 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_342 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_329 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_343 :
    Nat :=
  ec83087_6347_1_337 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_345 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_346 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_348 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_6347_1_319

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_321

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_352 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_353 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_354 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_344

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_305 p ec83087_6347_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_344

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_305 p ec83087_6347_1_58

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_358 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_235 (ec83087_6347_1_49 p) ec83087_6347_1_51

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_359 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_6347_1_357 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_360 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_6347_1_355 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_361 :
    Nat :=
  ec83087_6347_1_354 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_362 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) (nat_lit 1) (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_363 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_6347_1_358 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_351

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_347

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_370 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_24 (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_371 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_6347_1_346

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_349

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_374 :
    Nat :=
  ec83087_6347_1_356 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_375 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_13

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_379 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_59

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_380 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_13

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_6347_1_37 ec83087_6347_1_133 ec83087_6347_1_203

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_389 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_6347_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec83087_6347_1_32 (ec83087_6347_1_329 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_390 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_358 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_391 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_392 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_369

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_393 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_357 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_394 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_355 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_396 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_398 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_399 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_6347_1_375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_401 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_402 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_360 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_403 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_404 :
    Nat :=
  ec83087_6347_1_392 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_405 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_6347_1_374

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_406 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_361

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_411 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_359 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_414 :
    Nat :=
  ec83087_6347_1_391 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_415 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_6347_1_380

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_416 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_380

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_417 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_363 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_418 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_50

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_420 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_375

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_421 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_6347_1_390 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_422 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_397

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_423 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_397

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_424 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec83087_6347_1_394 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_425 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_6347_1_394 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_426 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_427 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_428 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_429 :
    Nat :=
  ec83087_6347_1_422 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_431 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_6347_1_398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_432 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_6347_1_396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_433 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_6347_1_418

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_436 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_438 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_439 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_441 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_164

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_442 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_443 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_17

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_445 :
    Nat :=
  ec83087_6347_1_423 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_446 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_414

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_448 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21829460)) ec83087_6347_1_406

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_449 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1813388729403497017985566965759)) ec83087_6347_1_420

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_453 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003423440951756051323170324480))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_454 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_430

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_456 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_39

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_457 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_458 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_74

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_459 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_231

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_460 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_443

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_461 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917613988073122156249088))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_462 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_95

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_464 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_95

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_465 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_467 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_442

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_468 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_6347_1_426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_469 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_74

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_470 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_6347_1_426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_471 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583498055811080800))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_473 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_39

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_474 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_6347_1_427

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_475 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_429

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_481 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_482 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_483 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_485 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_486 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_67

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_488 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_489 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_490 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_355 p) ec83087_6347_1_132

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_491 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_6347_1_456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_6347_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_6347_1_64 ec83087_6347_1_44 ec83087_6347_1_338

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_493 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_494 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_6347_1_469

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_495 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_358 p) ec83087_6347_1_132

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_6347_1_71 ec83087_6347_1_45 ec83087_6347_1_335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_497 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_6347_1_464

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_499 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_234 p (ec83087_6347_1_318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_500 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_252

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_503 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_473

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_504 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_505 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_6347_1_456

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6044629098073145873530355711929)) ec83087_6347_1_465

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_508 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_263 p (ec83087_6347_1_318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_510 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_511 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_513 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_515 :
    Nat :=
  ec83087_6347_1_510 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_516 :
    Nat :=
  ec83087_6347_1_511 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_517 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_6347_1_482

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_519 :
    Nat :=
  ec83087_6347_1_315 ec83087_6347_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_520 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_521 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_200

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_522 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_493

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_523 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_524 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_526 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_527 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_528 :
    Nat :=
  ec83087_6347_1_313 ec83087_6347_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_487

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_530 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_508 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_531 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_508 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_532 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4753689750855860237165480629561458687)) ec83087_6347_1_483

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_534 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_537 :
    Nat :=
  ec83087_6347_1_532 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_538 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_527

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_539 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_540 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_6347_1_516

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_541 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_542 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_543 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_544 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_545 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_6347_1_524

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_546 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_547 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_516

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_548 :
    Nat :=
  ec83087_6347_1_534 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_549 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_550 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_552 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_553 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_6347_1_516

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_554 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_515

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_555 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_6347_1_519

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_556 :
    Nat :=
  ec83087_6347_1_339 ec83087_6347_1_283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_560 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_6347_1_548

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_561 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_562 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_34

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_563 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_34

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_564 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_6347_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec83087_6347_1_40 ec83087_6347_1_340 ec83087_6347_1_211

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_565 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_6347_1_548

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_566 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_567 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_552

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_568 :
    Nat :=
  ec83087_6347_1_337 ec83087_6347_1_304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_569 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_6347_1_542

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_570 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_6347_1_549

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_571 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_198

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_572 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_6347_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_6347_1_30 ec83087_6347_1_340 ec83087_6347_1_225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_573 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_198

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_574 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_575 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_6347_1_546

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_576 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_537

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_577 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_24 (ec83087_6347_1_508 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_578 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_6347_1_548

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_579 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_244

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_580 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_4 ec83087_6347_1_340 ec83087_6347_1_206

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_34 ec83087_6347_1_340 ec83087_6347_1_213

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_7 ec83087_6347_1_340 ec83087_6347_1_209

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_6347_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_6347_1_15 ec83087_6347_1_340 ec83087_6347_1_196

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_584 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_585 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_539

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_588 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3626777458843887524118213427129)) ec83087_6347_1_547

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_591 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_592 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_593 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_6347_1_562

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_594 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_595 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_596 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_6347_1_563

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_597 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_269

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_598 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_6347_1_568

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_600 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_601 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_269

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_602 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_603 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_604 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_606 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_13 ec83087_6347_1_79 (ec83087_6347_1_461 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_607 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_17 ec83087_6347_1_79 (ec83087_6347_1_471 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_608 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_6347_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_6347_1_28 (ec83087_6347_1_394 p) ec83087_6347_1_218

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_611 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_39 ec83087_6347_1_79 (ec83087_6347_1_453 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_612 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4753689750854443527220619735997349887)) ec83087_6347_1_578

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_616 :
    Nat :=
  Nat.add ec83087_6347_1_330 ec83087_6347_1_345

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_617 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_98

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_618 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_619 :
    Nat :=
  ec83087_6347_1_354 ec83087_6347_1_325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_621 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_98

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_623 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_624 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_626 :
    Nat :=
  ec83087_6347_1_356 ec83087_6347_1_325

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_627 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_157

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_628 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_629 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_630 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_223

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_631 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_632 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_633 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_634 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_6347_1_619

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_636 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_6347_1_626

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_637 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_638 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_223

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_643 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_6347_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_6347_1_124 ec83087_6347_1_42 ec83087_6347_1_496

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_644 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_263 p (ec83087_6347_1_499 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_645 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_646 :
    Nat :=
  ec83087_6347_1_391 ec83087_6347_1_350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_647 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_353 p) ec83087_6347_1_378

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_648 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_649 :
    Nat :=
  ec83087_6347_1_392 ec83087_6347_1_350

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_650 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_652 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_654 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_655 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_656 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_650

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_657 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_658 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_6347_1_646

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_659 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_660 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_652

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_661 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_6347_1_649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_662 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_347

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_663 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_664 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_665 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_347

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_666 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_6347_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_389 p (ec83087_6347_1_370 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_667 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_6347_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_6347_1_62 ec83087_6347_1_44 ec83087_6347_1_583

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_668 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_55 ec83087_6347_1_47 ec83087_6347_1_582

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_669 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_6347_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_6347_1_57 ec83087_6347_1_45 ec83087_6347_1_572

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_670 :
    Nat :=
  Nat.add ec83087_6347_1_433 ec83087_6347_1_341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_671 :
    Nat :=
  Nat.add ec83087_6347_1_348 ec83087_6347_1_441

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_672 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_673 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_674 :
    Nat :=
  ec83087_6347_1_422 ec83087_6347_1_366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_675 :
    Nat :=
  Nat.add ec83087_6347_1_379 ec83087_6347_1_403

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_676 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_677 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_6347_1_665

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_678 :
    Nat :=
  ec83087_6347_1_423 ec83087_6347_1_366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_679 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_6347_1_657

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_680 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_682 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_664

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_683 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_321

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_684 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_321

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_685 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_6347_1_680

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_686 :
    Nat :=
  Nat.add ec83087_6347_1_343 ec83087_6347_1_474

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_687 :
    Nat :=
  Nat.add ec83087_6347_1_371 ec83087_6347_1_441

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_688 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_312 p) (ec83087_6347_1_508 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_689 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_690 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_6347_1_674

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_691 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_6347_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_6347_1_21 ec83087_6347_1_557 ec83087_6347_1_202

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_694 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_6347_1_54 ec83087_6347_1_340 ec83087_6347_1_388

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_695 :
    Nat :=
  ec83087_6347_1_22 ec83087_6347_1_670

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_696 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_697 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_349

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_698 :
    Nat :=
  Nat.add ec83087_6347_1_405 ec83087_6347_1_439

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_699 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_6347_1_689

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_700 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_349

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_701 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_704 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_50 (ec83087_6347_1_103 p) (ec83087_6347_1_606 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_705 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_74 (ec83087_6347_1_103 p) (ec83087_6347_1_607 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_706 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_67 (ec83087_6347_1_103 p) (ec83087_6347_1_611 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_707 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_6347_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_6347_1_65 (ec83087_6347_1_108 p) (ec83087_6347_1_608 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_10) :=
  ec83087_6347_1_73 ec83087_6347_1_587 ec83087_6347_1_215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_714 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_112 (ec83087_6347_1_666 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_715 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_351

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_716 :
    Nat :=
  Nat.add ec83087_6347_1_415 ec83087_6347_1_467

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_717 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_722 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_6347_1_701

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_723 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_351

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_724 :
    Nat :=
  Nat.add ec83087_6347_1_398 ec83087_6347_1_462

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_725 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_727 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 316368)) ec83087_6347_1_698

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_730 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_234 p (ec83087_6347_1_644 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_735 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_737 :
    Nat :=
  Nat.add ec83087_6347_1_436 ec83087_6347_1_454

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_739 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_744 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_746 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_747 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_412

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_749 :
    Nat :=
  Nat.add ec83087_6347_1_494 ec83087_6347_1_404

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_750 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_753 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec83087_6347_1_716

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9535999)) ec83087_6347_1_724

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_759 :
    Nat :=
  Nat.add ec83087_6347_1_520 ec83087_6347_1_399

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_760 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_762 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_764 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_766 :
    Nat :=
  Nat.add ec83087_6347_1_416 ec83087_6347_1_520

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_767 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_434

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_769 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999)) ec83087_6347_1_749

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_770 :
    Nat :=
  ec83087_6347_1_35 ec83087_6347_1_737

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_772 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_18 (ec83087_6347_1_508 p) (ec83087_6347_1_362 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_95) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_95 ec83087_6347_1_45 ec83087_6347_1_668

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_774 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_430

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_775 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_430

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_776 :
    Nat :=
  Nat.add ec83087_6347_1_521 ec83087_6347_1_432

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_777 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_6347_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_389 p (ec83087_6347_1_577 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_778 :
    Nat :=
  ec83087_6347_1_511 ec83087_6347_1_472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_779 :
    Nat :=
  ec83087_6347_1_510 ec83087_6347_1_472

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_780 :
    Nat :=
  Nat.add ec83087_6347_1_517 ec83087_6347_1_445

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_781 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999998)) ec83087_6347_1_766

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_782 :
    Nat :=
  Nat.add ec83087_6347_1_497 ec83087_6347_1_504

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_786 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_787 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_788 :
    Nat :=
  Nat.add ec83087_6347_1_522 ec83087_6347_1_470

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_790 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_6347_1_779

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_791 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_6347_1_778

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_792 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_455

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_793 :
    Nat :=
  Nat.add ec83087_6347_1_555 ec83087_6347_1_441

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_795 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_53 (ec83087_6347_1_331 p) ec83087_6347_1_581

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_797 :
    Nat :=
  ec83087_6347_1_26 ec83087_6347_1_780

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_799 :
    Nat :=
  Nat.add ec83087_6347_1_481 ec83087_6347_1_528

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_800 :
    Nat :=
  ec83087_6347_1_532 ec83087_6347_1_487

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_801 :
    Nat :=
  Nat.add ec83087_6347_1_523 ec83087_6347_1_485

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_802 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_63) :=
  ec83087_6347_1_114 ec83087_6347_1_587 ec83087_6347_1_336

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_803 :
    Nat :=
  Nat.add ec83087_6347_1_550 ec83087_6347_1_458

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_804 :
    Nat :=
  Nat.add ec83087_6347_1_431 ec83087_6347_1_569

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_805 :
    Nat :=
  ec83087_6347_1_534 ec83087_6347_1_487

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_806 :
    Nat :=
  Nat.add ec83087_6347_1_428 ec83087_6347_1_566

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_807 :
    Nat :=
  Nat.add ec83087_6347_1_544 ec83087_6347_1_486

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_808 :
    Nat :=
  Nat.add ec83087_6347_1_401 ec83087_6347_1_616

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_809 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_6347_1_800

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_811 :
    Nat :=
  Nat.add ec83087_6347_1_538 ec83087_6347_1_491

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_812 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_6347_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_114 (ec83087_6347_1_108 p) ec83087_6347_1_709

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_814 :
    Nat :=
  ec83087_6347_1_9 ec83087_6347_1_801

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37249)) ec83087_6347_1_804

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_816 :
    Nat :=
  ec83087_6347_1_12 ec83087_6347_1_803

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_817 :
    Nat :=
  ec83087_6347_1_2 ec83087_6347_1_806

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_818 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_112 (ec83087_6347_1_777 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_821 :
    Nat :=
  Nat.add ec83087_6347_1_460 ec83087_6347_1_603

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_822 :
    Nat :=
  Nat.add ec83087_6347_1_571 ec83087_6347_1_505

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_823 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_52 (ec83087_6347_1_411 p) ec83087_6347_1_580

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_825 :
    Nat :=
  Nat.add ec83087_6347_1_503 ec83087_6347_1_571

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_826 :
    Nat :=
  Nat.add ec83087_6347_1_570 ec83087_6347_1_488

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_827 :
    Nat :=
  ec83087_6347_1_8 ec83087_6347_1_811

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_829 :
    Nat :=
  ec83087_6347_1_35 ec83087_6347_1_808

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_830 :
    Nat :=
  ec83087_6347_1_20 ec83087_6347_1_807

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_832 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_59 (ec83087_6347_1_56 p) (ec83087_6347_1_772 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_833 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759999998)) ec83087_6347_1_825

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_834 :
    Nat :=
  ec83087_6347_1_2 ec83087_6347_1_826

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_835 :
    Nat :=
  ec83087_6347_1_12 ec83087_6347_1_821

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_837 :
    Nat :=
  Nat.add ec83087_6347_1_631 ec83087_6347_1_468

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_838 :
    Nat :=
  Nat.add ec83087_6347_1_585 ec83087_6347_1_540

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_839 :
    Nat :=
  Nat.add ec83087_6347_1_573 ec83087_6347_1_543

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_6347_1_182 ec83087_6347_1_802

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_845 :
    Nat :=
  Nat.add ec83087_6347_1_598 ec83087_6347_1_556

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_847 :
    Nat :=
  Nat.add ec83087_6347_1_632 ec83087_6347_1_505

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_849 :
    Nat :=
  Nat.add ec83087_6347_1_591 ec83087_6347_1_541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_850 :
    Nat :=
  ec83087_6347_1_20 ec83087_6347_1_839

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_851 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_178) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_178 ec83087_6347_1_42 ec83087_6347_1_773

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_854 :
    Nat :=
  Nat.add ec83087_6347_1_604 ec83087_6347_1_575

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_857 :
    Nat :=
  Nat.add ec83087_6347_1_593 ec83087_6347_1_560

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_858 :
    Nat :=
  Nat.add ec83087_6347_1_513 ec83087_6347_1_634

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_859 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_182 (ec83087_6347_1_812 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_861 :
    Nat :=
  ec83087_6347_1_12 ec83087_6347_1_849

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_862 :
    Nat :=
  ec83087_6347_1_23 ec83087_6347_1_845

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_864 :
    Nat :=
  Nat.add ec83087_6347_1_574 ec83087_6347_1_619

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_865 :
    Nat :=
  Nat.add ec83087_6347_1_561 ec83087_6347_1_627

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_866 :
    Nat :=
  Nat.add ec83087_6347_1_595 ec83087_6347_1_596

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_867 :
    Nat :=
  ec83087_6347_1_1 ec83087_6347_1_858

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_868 :
    Nat :=
  ec83087_6347_1_8 ec83087_6347_1_857

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_869 :
    Nat :=
  Nat.add ec83087_6347_1_500 ec83087_6347_1_675

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_870 :
    Nat :=
  Nat.add ec83087_6347_1_686 ec83087_6347_1_457

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_871 :
    Nat :=
  Nat.add ec83087_6347_1_526 ec83087_6347_1_661

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_872 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_865

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_873 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_106 (ec83087_6347_1_730 p) (ec83087_6347_1_318 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_874 :
    Nat :=
  ec83087_6347_1_2 ec83087_6347_1_864

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_875 :
    Nat :=
  Nat.add ec83087_6347_1_636 ec83087_6347_1_600

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_876 :
    Nat :=
  ec83087_6347_1_22 ec83087_6347_1_870

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_877 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_113 ec83087_6347_1_340 (ec83087_6347_1_706 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_878 :
    Nat :=
  ec83087_6347_1_35 ec83087_6347_1_869

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_879 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_121 ec83087_6347_1_340 (ec83087_6347_1_705 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_880 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_871

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_881 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_110 ec83087_6347_1_340 (ec83087_6347_1_704 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_882 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_6347_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_6347_1_97 (ec83087_6347_1_394 p) ec83087_6347_1_694

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_883 :
    Nat :=
  Nat.add ec83087_6347_1_678 ec83087_6347_1_545

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_884 :
    Nat :=
  Nat.add ec83087_6347_1_629 ec83087_6347_1_628

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_885 :
    Nat :=
  Nat.add ec83087_6347_1_658 ec83087_6347_1_579

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_886 :
    Nat :=
  Nat.add ec83087_6347_1_617 ec83087_6347_1_633

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_887 :
    Nat :=
  Nat.add ec83087_6347_1_637 ec83087_6347_1_618

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_888 :
    Nat :=
  ec83087_6347_1_1 ec83087_6347_1_875

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_889 :
    Nat :=
  Nat.add ec83087_6347_1_753 ec83087_6347_1_449

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_890 :
    Nat :=
  Nat.add ec83087_6347_1_623 ec83087_6347_1_649

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_891 :
    Nat :=
  ec83087_6347_1_0 ec83087_6347_1_887

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_892 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_884

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_893 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_886

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_894 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_885

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_895 :
    Nat :=
  Nat.add ec83087_6347_1_554 ec83087_6347_1_700

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_896 :
    Nat :=
  Nat.add ec83087_6347_1_624 ec83087_6347_1_662

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_897 :
    Nat :=
  Nat.add ec83087_6347_1_677 ec83087_6347_1_597

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_899 :
    Nat :=
  ec83087_6347_1_0 ec83087_6347_1_890

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_900 :
    Nat :=
  Nat.add ec83087_6347_1_782 ec83087_6347_1_438

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_901 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_896

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_902 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_897

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_903 :
    Nat :=
  ec83087_6347_1_33 ec83087_6347_1_895

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_904 :
    Nat :=
  ec83087_6347_1_2 ec83087_6347_1_900

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_905 :
    Nat :=
  Nat.add ec83087_6347_1_679 ec83087_6347_1_654

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_906 :
    Nat :=
  Nat.add ec83087_6347_1_576 ec83087_6347_1_744

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_907 :
    Nat :=
  Nat.add ec83087_6347_1_747 ec83087_6347_1_584

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_908 :
    Nat :=
  Nat.add ec83087_6347_1_767 ec83087_6347_1_553

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_909 :
    Nat :=
  Nat.add ec83087_6347_1_744 ec83087_6347_1_565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_910 :
    Nat :=
  Nat.add ec83087_6347_1_459 ec83087_6347_1_799

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_913 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_914 :
    Nat :=
  Nat.add ec83087_6347_1_506 ec83087_6347_1_788

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_919 :
    Nat :=
  Nat.add ec83087_6347_1_815 ec83087_6347_1_448

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_920 :
    Nat :=
  Nat.add ec83087_6347_1_690 ec83087_6347_1_648

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_921 :
    Nat :=
  Nat.add ec83087_6347_1_567 ec83087_6347_1_759

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_925 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_905

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_926 :
    Nat :=
  ec83087_6347_1_35 ec83087_6347_1_910

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_927 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759923198)) ec83087_6347_1_906

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_928 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_907

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_929 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_98 (ec83087_6347_1_411 p) (ec83087_6347_1_795 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_930 :
    Nat :=
  Nat.add ec83087_6347_1_685 ec83087_6347_1_663

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_931 :
    Nat :=
  Nat.add ec83087_6347_1_683 ec83087_6347_1_659

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_932 :
    Nat :=
  ec83087_6347_1_23 ec83087_6347_1_920

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_933 :
    Nat :=
  Nat.add ec83087_6347_1_787 ec83087_6347_1_565

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_934 :
    Nat :=
  Nat.add ec83087_6347_1_594 ec83087_6347_1_776

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_935 :
    Nat :=
  Nat.add ec83087_6347_1_446 ec83087_6347_1_837

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_936 :
    Nat :=
  Nat.add ec83087_6347_1_671 ec83087_6347_1_687

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_937 :
    Nat :=
  ec83087_6347_1_33 ec83087_6347_1_931

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_938 :
    Nat :=
  ec83087_6347_1_23 ec83087_6347_1_930

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_939 :
    Nat :=
  Nat.add ec83087_6347_1_774 ec83087_6347_1_621

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_940 :
    Nat :=
  ec83087_6347_1_1 ec83087_6347_1_934

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_941 :
    Nat :=
  ec83087_6347_1_0 ec83087_6347_1_935

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_942 :
    Nat :=
  Nat.add ec83087_6347_1_697 ec83087_6347_1_684

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_943 :
    Nat :=
  Nat.add ec83087_6347_1_533 ec83087_6347_1_827

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_944 :
    Nat :=
  Nat.add ec83087_6347_1_475 ec83087_6347_1_847

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_945 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_939

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_946 :
    Nat :=
  Nat.add ec83087_6347_1_722 ec83087_6347_1_691

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_947 :
    Nat :=
  Nat.add ec83087_6347_1_735 ec83087_6347_1_672

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_948 :
    Nat :=
  Nat.add ec83087_6347_1_790 ec83087_6347_1_638

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_949 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_944

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_950 :
    Nat :=
  ec83087_6347_1_33 ec83087_6347_1_942

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_952 :
    Nat :=
  Nat.add ec83087_6347_1_723 ec83087_6347_1_696

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_953 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_948

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_954 :
    Nat :=
  ec83087_6347_1_26 ec83087_6347_1_946

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_955 :
    Nat :=
  Nat.add ec83087_6347_1_775 ec83087_6347_1_676

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_956 :
    Nat :=
  ec83087_6347_1_20 ec83087_6347_1_952

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_957 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_125 (ec83087_6347_1_530 p) (ec83087_6347_1_823 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_958 :
    Nat :=
  Nat.add ec83087_6347_1_739 ec83087_6347_1_715

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_959 :
    Nat :=
  Nat.add ec83087_6347_1_809 ec83087_6347_1_655

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_960 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_200 (ec83087_6347_1_393 p) ec83087_6347_1_851

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_961 :
    Nat :=
  Nat.add ec83087_6347_1_673 ec83087_6347_1_791

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_962 :
    Nat :=
  Nat.add ec83087_6347_1_762 ec83087_6347_1_725

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_963 :
    Nat :=
  ec83087_6347_1_20 ec83087_6347_1_958

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_964 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_959

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_965 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_961

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_966 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_173 (ec83087_6347_1_353 p) (ec83087_6347_1_879 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_967 :
    Nat :=
  Nat.add ec83087_6347_1_656 ec83087_6347_1_822

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_968 :
    Nat :=
  Nat.add ec83087_6347_1_717 ec83087_6347_1_778

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_969 :
    Nat :=
  ec83087_6347_1_0 ec83087_6347_1_962

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_970 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_159) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_159 (ec83087_6347_1_393 p) (ec83087_6347_1_881 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_971 :
    Nat :=
  ec83087_6347_1_0 ec83087_6347_1_968

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_972 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_158) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_158 (ec83087_6347_1_402 p) (ec83087_6347_1_877 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_973 :
    Nat :=
  Nat.add ec83087_6347_1_630 ec83087_6347_1_854

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_976 :
    Nat :=
  Nat.add ec83087_6347_1_792 ec83087_6347_1_764

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_977 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_973

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_978 :
    Nat :=
  Nat.add ec83087_6347_1_760 ec83087_6347_1_805

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_979 :
    Nat :=
  Nat.add ec83087_6347_1_601 ec83087_6347_1_883

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_980 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_107 (ec83087_6347_1_644 p) (ec83087_6347_1_832 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_981 :
    Nat :=
  Nat.add ec83087_6347_1_645 ec83087_6347_1_866

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_982 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_976

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_983 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_978

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_984 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_979

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_985 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_981

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_986 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_162 (ec83087_6347_1_357 p) (ec83087_6347_1_929 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_987 :
    Nat :=
  Nat.add ec83087_6347_1_862 ec83087_6347_1_695

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_988 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_241) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_241 ec83087_6347_1_44 (ec83087_6347_1_960 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_990 :
    Nat :=
  Nat.add ec83087_6347_1_829 ec83087_6347_1_793

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_991 :
    Nat :=
  Nat.add ec83087_6347_1_797 ec83087_6347_1_830

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_992 :
    Nat :=
  Nat.add ec83087_6347_1_660 ec83087_6347_1_908

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_993 :
    Nat :=
  Nat.add ec83087_6347_1_682 ec83087_6347_1_909

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_994 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_157 (ec83087_6347_1_357 p) (ec83087_6347_1_957 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_995 :
    Nat :=
  ec83087_6347_1_31 ec83087_6347_1_992

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_996 :
    Nat :=
  Nat.add ec83087_6347_1_592 ec83087_6347_1_947

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_997 :
    Nat :=
  Nat.add ec83087_6347_1_781 ec83087_6347_1_876

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_998 :
    Nat :=
  ec83087_6347_1_38 ec83087_6347_1_996

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_999 :
    Nat :=
  Nat.add ec83087_6347_1_602 ec83087_6347_1_955

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1001 :
    Nat :=
  Nat.add ec83087_6347_1_904 ec83087_6347_1_755

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1003 :
    Nat :=
  Nat.add ec83087_6347_1_880 ec83087_6347_1_816

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1004 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_205 (ec83087_6347_1_402 p) (ec83087_6347_1_966 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1005 :
    Nat :=
  ec83087_6347_1_25 ec83087_6347_1_999

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1006 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_164 (ec83087_6347_1_329 p) (ec83087_6347_1_980 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1007 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_198 (ec83087_6347_1_355 p) (ec83087_6347_1_972 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1008 :
    Nat :=
  Nat.add ec83087_6347_1_699 ec83087_6347_1_933

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1009 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_228 (ec83087_6347_1_402 p) (ec83087_6347_1_970 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1010 :
    Nat :=
  ec83087_6347_1_19 ec83087_6347_1_1008

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1013 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_204 (ec83087_6347_1_342 p) (ec83087_6347_1_986 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1014 :
    Nat :=
  Nat.add ec83087_6347_1_888 ec83087_6347_1_867

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1018 :
    Nat :=
  Nat.add ec83087_6347_1_941 ec83087_6347_1_835

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1019 :
    Nat :=
  Nat.add ec83087_6347_1_891 ec83087_6347_1_894

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1021 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_223) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_223 (ec83087_6347_1_342 p) (ec83087_6347_1_994 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1022 :
    Nat :=
  Nat.add ec83087_6347_1_892 ec83087_6347_1_902

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1023 :
    Nat :=
  Nat.add ec83087_6347_1_949 ec83087_6347_1_833

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1024 :
    Nat :=
  Nat.add ec83087_6347_1_838 ec83087_6347_1_950

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1025 :
    Nat :=
  Nat.add ec83087_6347_1_926 ec83087_6347_1_878

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1026 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_288) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_288 ec83087_6347_1_587 (ec83087_6347_1_988 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1027 :
    Nat :=
  Nat.add ec83087_6347_1_874 ec83087_6347_1_940

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1028 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_244 (ec83087_6347_1_342 p) (ec83087_6347_1_1004 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1029 :
    Nat :=
  Nat.add ec83087_6347_1_903 ec83087_6347_1_928

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1030 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_269 (ec83087_6347_1_342 p) (ec83087_6347_1_1007 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1031 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_240 (ec83087_6347_1_355 p) (ec83087_6347_1_1009 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1033 :
    Nat :=
  Nat.add ec83087_6347_1_814 ec83087_6347_1_987

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1034 :
    Nat :=
  Nat.add ec83087_6347_1_969 ec83087_6347_1_872

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1035 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_245 (ec83087_6347_1_394 p) (ec83087_6347_1_1013 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1036 :
    Nat :=
  Nat.add ec83087_6347_1_893 ec83087_6347_1_964

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1037 :
    Nat :=
  Nat.add ec83087_6347_1_927 ec83087_6347_1_945

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1038 :
    Nat :=
  Nat.add ec83087_6347_1_953 ec83087_6347_1_925

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1039 :
    Nat :=
  Nat.add ec83087_6347_1_901 ec83087_6347_1_967

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1041 :
    Nat :=
  Nat.add ec83087_6347_1_938 ec83087_6347_1_954

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1042 :
    Nat :=
  Nat.add ec83087_6347_1_769 ec83087_6347_1_1003

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1043 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_249 (ec83087_6347_1_390 p) (ec83087_6347_1_1021 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1044 :
    Nat :=
  Nat.add ec83087_6347_1_965 ec83087_6347_1_937

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1046 :
    Nat :=
  Nat.add ec83087_6347_1_588 ec83087_6347_1_1024

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1047 :
    Nat :=
  Nat.add ec83087_6347_1_817 ec83087_6347_1_1001

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1048 :
    Nat :=
  Nat.add ec83087_6347_1_727 ec83087_6347_1_1014

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1049 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_282 (ec83087_6347_1_108 p) (ec83087_6347_1_1035 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1050 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_290 (ec83087_6347_1_355 p) (ec83087_6347_1_1028 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1051 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_308) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_308 (ec83087_6347_1_394 p) (ec83087_6347_1_1026 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1052 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_287) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_287 (ec83087_6347_1_417 p) (ec83087_6347_1_1030 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1053 :
    Nat :=
  Nat.add ec83087_6347_1_984 ec83087_6347_1_943

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1054 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_283 (ec83087_6347_1_394 p) (ec83087_6347_1_1031 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1055 :
    Nat :=
  Nat.add ec83087_6347_1_990 ec83087_6347_1_936

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1057 :
    Nat :=
  Nat.add ec83087_6347_1_932 ec83087_6347_1_991

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1058 :
    Nat :=
  Nat.add ec83087_6347_1_956 ec83087_6347_1_983

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1059 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_289) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_289 (ec83087_6347_1_103 p) (ec83087_6347_1_1043 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1060 :
    Nat :=
  Nat.add ec83087_6347_1_963 ec83087_6347_1_982

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1061 :
    Nat :=
  Nat.add ec83087_6347_1_770 ec83087_6347_1_1025

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1062 :
    Nat :=
  Nat.add ec83087_6347_1_921 ec83087_6347_1_997

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1063 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_231) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_231 (ec83087_6347_1_873 p) (ec83087_6347_1_1006 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1066 :
    Nat :=
  Nat.add ec83087_6347_1_861 ec83087_6347_1_1019

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1067 :
    Nat :=
  Nat.add ec83087_6347_1_850 ec83087_6347_1_1022

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1068 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) ec83087_6347_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) ec83087_6347_1_325 (ec83087_6347_1_108 p) (ec83087_6347_1_1051 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1069 :
    Nat :=
  Nat.add ec83087_6347_1_834 ec83087_6347_1_1027

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1070 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) ec83087_6347_1_304) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) ec83087_6347_1_304 (ec83087_6347_1_108 p) (ec83087_6347_1_1054 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1071 :
    Nat :=
  Nat.add ec83087_6347_1_971 ec83087_6347_1_995

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1072 :
    Nat :=
  Nat.add ec83087_6347_1_899 ec83087_6347_1_1018

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1073 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_302 (ec83087_6347_1_390 p) (ec83087_6347_1_1049 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1074 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_310) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_310 (ec83087_6347_1_417 p) (ec83087_6347_1_1050 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1075 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_297 (ec83087_6347_1_358 p) (ec83087_6347_1_1052 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1076 :
    Nat :=
  Nat.add ec83087_6347_1_998 ec83087_6347_1_977

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1080 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1088 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1092 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_303 (ec83087_6347_1_353 p) (ec83087_6347_1_1059 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1097 :
    Nat :=
  Nat.add ec83087_6347_1_1005 ec83087_6347_1_985

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1105 :
    Nat :=
  Nat.add ec83087_6347_1_889 ec83087_6347_1_1033

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1106 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_320 (ec83087_6347_1_103 p) (ec83087_6347_1_1073 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1108 :
    Nat :=
  Nat.add ec83087_6347_1_993 ec83087_6347_1_1010

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1111 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_328) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_328 (ec83087_6347_1_358 p) (ec83087_6347_1_1074 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1112 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_317 (ec83087_6347_1_394 p) (ec83087_6347_1_1075 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1113 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_252 (ec83087_6347_1_730 p) (ec83087_6347_1_1063 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1114 :
    Nat :=
  Nat.add ec83087_6347_1_919 ec83087_6347_1_1048

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1115 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) ec83087_6347_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) ec83087_6347_1_321 (ec83087_6347_1_402 p) (ec83087_6347_1_1092 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1117 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) ec83087_6347_1_350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) ec83087_6347_1_350 (ec83087_6347_1_43 p) (ec83087_6347_1_1111 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1118 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_347 (ec83087_6347_1_43 p) (ec83087_6347_1_1112 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1119 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_351) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_351 (ec83087_6347_1_402 p) (ec83087_6347_1_1106 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1121 :
    Nat :=
  Nat.add ec83087_6347_1_914 ec83087_6347_1_1066

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_6347_1_1122 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec83087_6347_1_284) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec83087_6347_1_284 (ec83087_6347_1_318 p) (ec83087_6347_1_1113 p)

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

@[reducible] noncomputable def ec41470_3400_1g1_1553 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1549

@[reducible] noncomputable def ec41470_3400_1g1_1554 :
    Nat :=
  ec41470_3400_1g1_32 ec41470_3400_1g1_1550

@[reducible] noncomputable def ec41470_3400_1g1_1776 :
    Nat :=
  Nat.add ec41470_3400_1g1_1039 ec41470_3400_1g1_1552

@[reducible] noncomputable def ec41470_3400_1g1_1789 :
    Nat :=
  ec41470_3400_1g1_8 ec41470_3400_1g1_1776

@[reducible] noncomputable def ec41470_3400_1g1_1878 :
    Nat :=
  Nat.add ec41470_3400_1g1_1464 ec41470_3400_1g1_1547

@[reducible] noncomputable def ec41470_4703_1_239 :
    Nat :=
  ec41470_4703_1_200 ec41470_4703_1_72

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end


