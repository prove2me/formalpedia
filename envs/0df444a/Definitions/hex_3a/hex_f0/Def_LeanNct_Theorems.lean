-- Prove2me | Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
-- name    : LeanNct_Theorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:25:04.598012+00:00
-- url     : https://prove2.me/theorems/3af08585-ff86-5932-83f3-d077dbd6965e
-- title:
--   Theorems
-- statement:
--   Definitions and structural lemmas for Theorems, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Theorems.lean

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
set_option autoImplicit true
@[expose] public section
namespace nCT
@[expose] public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
def C_main_ergodic_theorem (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal <| if n = 2 then 2 ^ 344
  else 2 ^ (4 * n + 337) * ((r / (r - (2 : ℝ) ^ ((n : ℝ) - 1))) ^ r⁻¹)
end
end
end nCT


