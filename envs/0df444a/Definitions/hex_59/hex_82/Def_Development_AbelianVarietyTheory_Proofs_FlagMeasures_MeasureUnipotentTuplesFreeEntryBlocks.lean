-- Prove2me | Definitions.hex_59.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureUnipotentTuplesFreeEntryBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureUnipotentTuplesFreeEntryBlocks
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:29.735254+00:00
-- url     : https://prove2.me/theorems/5982a416-aa17-5ec5-b41f-d3075615ec67
-- title:
--   Measure Unipotent Tuples Free Entry Blocks
-- statement:
--   Definitions and structural lemmas for Measure Unipotent Tuples Free Entry Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureUnipotentTuplesFreeEntryBlocks.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinatesStatement
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
namespace GlobalTheory.SnMass.VolN.BlockMeas
abbrev Yf (k r : ℕ) : Type := (NEntry.Idx k r → ℂ) × (UTr r → ℂ) × (Fin r → ℝ)
abbrev Ys (k r : ℕ) : Type :=
  ((UTr r → ℂ) × (Fin r → Fin (k + 1) → ℂ)) × ((UTr r → ℂ) × (Fin r → ℝ))
abbrev Zb (ι : Type) (k r : ℕ) : Type :=
  (UTr r → ι → ℂ) × (Fin r → ι → Fin (k + 1) → ℂ) × (UTr r → ι → ℂ) × (Fin r → ι → ℝ)
def sp (ι : Type) (k r : ℕ) (y : ι → Yf k r) : Zb ι k r :=
  (fun p w => (y w).1 (NEntry.idx k r (.inl p)), fun a w j => (y w).1 (NEntry.idx k r (.inr (a, j))),
    fun p w => (y w).2.1 p, fun a w => (y w).2.2 a)
def sq (ι : Type) (k r : ℕ) (y : ι → Ys k r) : Zb ι k r :=
  (fun p w => (y w).1.1 p, fun a w => (y w).1.2 a, fun p w => (y w).2.1 p, fun a w => (y w).2.2 a)
end GlobalTheory.SnMass.VolN.BlockMeas


