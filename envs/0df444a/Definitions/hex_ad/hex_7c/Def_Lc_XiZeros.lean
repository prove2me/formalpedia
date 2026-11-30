-- Prove2me | Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
-- name    : Lc_XiZeros
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:56:55.119296+00:00
-- url     : https://prove2.me/theorems/ad7ce48d-7e63-4cf8-93de-29c98600a4ff
-- title:
--   Xi Zeros
-- statement:
--   Definitions and structural lemmas for Xi Zeros, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
set_option autoImplicit false
open Complex
open scoped BigOperators
namespace XiZeros
def NontrivialZero : Type :=
  {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)
end XiZeros


