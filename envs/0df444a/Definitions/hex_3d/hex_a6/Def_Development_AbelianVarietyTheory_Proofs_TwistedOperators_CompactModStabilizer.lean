-- Prove2me | Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:01:16.313908+00:00
-- url     : https://prove2.me/theorems/3da6ff68-e449-48f5-9280-0e7e1b537360
-- title:
--   Compact Mod Stabilizer
-- statement:
--   Definitions and structural lemmas for Compact Mod Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactModStabilizer.lean

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
namespace GlobalTheory.PairingOne
section Alg
variable {k : Type*} [Field k] {m : Type*} [Fintype m] [DecidableEq m]
def rowMat (o j : m) (l y : m → k) : Matrix m m k := fun r c =>
  if r = o then l c else (if Equiv.swap o j r = c then 1 else 0) - y (Equiv.swap o j r) * l c
def colMat (o j : m) (l y : m → k) : Matrix m m k := fun c r =>
  if r = o then y c else
    (if Equiv.swap o j r = c then 1 else 0) - (if j = c then 1 else 0) * (l (Equiv.swap o j r) / l j)
end Alg
variable {k : Type*} [Field k] [ValuativeRel k] {m : Type*} [Fintype m] [DecidableEq m]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.PairingOne


