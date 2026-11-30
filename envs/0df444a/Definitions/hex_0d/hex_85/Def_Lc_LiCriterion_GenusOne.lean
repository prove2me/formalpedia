-- Prove2me | Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
-- name    : Lc_LiCriterion_GenusOne
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:56:53.326512+00:00
-- url     : https://prove2.me/theorems/0d8506b2-bb54-4acf-972e-564396494006
-- title:
--   Genus One
-- statement:
--   Definitions and structural lemmas for Genus One, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
open scoped BigOperators
namespace LiCriterion
noncomputable section
def core (m : ℕ) (w : ℂ) : ℂ := (2 : ℂ) - (w ^ m + (w ^ m)⁻¹)
def liTerm (m : ℕ) (w : ℂ) : ℂ := (1 : ℂ) - w ^ (-(m : ℤ))
end
end LiCriterion


