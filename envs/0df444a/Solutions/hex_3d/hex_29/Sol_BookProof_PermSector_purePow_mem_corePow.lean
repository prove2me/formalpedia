-- Prove2me | solution 1 for BookProof.PermSector.purePow_mem_corePow
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T17:17:15.321635+00:00
-- url     : https://prove2.me/submissions/5f53b3f4-6337-4919-80bc-66a12f1f2ae8

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.purePow_mem_corePow
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_fd.hex_58.Thm_BookProof_TensorCore_tmul_mem_corePow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution : ∀ (n : ℕ) (f : Fin n → D₂),
    (∀ i, ((f i : Hs.carrier)) ∈ D) →
      purePow (domSpace Hs D₂) n f ∈ corePow Hs D₂ D n := by

  intro n
  induction n with
  | zero => intro f _; trivial
  | succ n ih =>
      intro f hf
      rw [purePow_succ]
      exact tmul_mem_corePow Hs D₂ D (hf 0) (ih (Fin.tail f) (fun i => hf i.succ))
