-- Prove2me | Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
-- name    : ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:29:31.003805+00:00
-- url     : https://prove2.me/theorems/4637b80b-c11f-48e9-b0cc-57e4c8ea8507
-- title:
--   Defect St
-- statement:
--   Definitions and structural lemmas for Defect St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/AsymptoticSequences/DefectSt.lean

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
def hsDefect (D : ℕ) (chi : ℕ → ℝ) (top : ℝ) (n : ℕ) : ℝ :=
  chi n - top * (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)
end ReciprocityTheory.GeometryOfNumbersTheory


