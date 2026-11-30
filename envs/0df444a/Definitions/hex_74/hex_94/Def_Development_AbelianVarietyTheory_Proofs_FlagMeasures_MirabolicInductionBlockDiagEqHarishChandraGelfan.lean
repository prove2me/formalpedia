-- Prove2me | Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T20:36:21.018438+00:00
-- url     : https://prove2.me/theorems/749428fc-0636-488c-9539-59e87f59d3e1
-- title:
--   Mirabolic Induction Block Diag Eq Harish Chandra Gelfan
-- statement:
--   Definitions and structural lemmas for Mirabolic Induction Block Diag Eq Harish Chandra Gelfan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
def fR (ψ : AddChar (ZMod g) ℂ) (i : ℕ) (ρ : Gn g i → ℂ) {n : ℕ} (z : Gn g n) : ℂ :=
  if InR i (z : Mt g n) then ρ (toG (tl i (z : Mt g n))) * ψ (supFrom i (z : Mt g n)) else 0
def fU (ψ : AddChar (ZMod g) ℂ) {n : ℕ} (z : Gn g n) : ℂ :=
  if IsUniUp (z : Mt g n) then ψ (∑ i ∈ Finset.range (n - 1), entN (z : Mt g n) i (i + 1)) else 0
def dM {k : ℕ} (h : Mt g k) : Mt g (k + 1) := fun i j =>
  if (i : ℕ) < k ∧ (j : ℕ) < k then entN h i j else (1 : Mt g (k + 1)) i j
end GlobalTheory.GLm.ResInd
namespace GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm.ResInd
open scoped Classical
end GlobalTheory.GLm


