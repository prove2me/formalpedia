-- Prove2me | Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
-- name    : Lc_LiCriterion_Pringsheim
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:56:56.451523+00:00
-- url     : https://prove2.me/theorems/a4433aa5-d7b6-4fdf-9eab-69287057b545
-- title:
--   Pringsheim
-- statement:
--   Definitions and structural lemmas for Pringsheim, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Pringsheim.lean

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
namespace LiCriterion
section CompletedZetaConj
open MeasureTheory
end CompletedZetaConj
end LiCriterion


