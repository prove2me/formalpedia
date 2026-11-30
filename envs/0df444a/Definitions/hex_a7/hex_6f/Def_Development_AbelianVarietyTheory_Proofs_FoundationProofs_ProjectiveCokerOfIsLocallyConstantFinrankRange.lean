-- Prove2me | Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:44:32.22147+00:00
-- url     : https://prove2.me/theorems/a76f33cd-cfcd-4f6f-8e76-d65bd1553447
-- title:
--   Projective Coker Of Is Locally Constant Finrank Range
-- statement:
--   Definitions and structural lemmas for Projective Coker Of Is Locally Constant Finrank Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_baseChange_range
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
namespace GlobalTheory
open Semicont
section FiniteModule
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
end FiniteModule
section Map
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
universe u v
end Map
universe u v w
example (p : PrimeSpectrum ℤ) : finrank p.asIdeal.ResidueField (LinearMap.range
    (((LinearMap.lsmul ℤ ℤ 2).coprod (LinearMap.lsmul ℤ ℤ 3)).baseChange
      p.asIdeal.ResidueField)) = 1 := by
  have hs : Surjective ((LinearMap.lsmul ℤ ℤ 2).coprod (LinearMap.lsmul ℤ ℤ 3)) :=
    fun z => ⟨(-z, z), by simp; ring⟩
  rw [← baseChange_range, LinearMap.range_eq_top.2 hs, Submodule.baseChange_top, finrank_top,
    Module.finrank_baseChange, Module.finrank_self]
end GlobalTheory


