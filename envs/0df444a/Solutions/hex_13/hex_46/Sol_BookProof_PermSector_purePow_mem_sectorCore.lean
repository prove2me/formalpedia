-- Prove2me | solution 1 for BookProof.PermSector.purePow_mem_sectorCore
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T17:17:16.651702+00:00
-- url     : https://prove2.me/submissions/b623039b-9e60-4bb6-9154-7eb5cf4dacfb

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.purePow_mem_sectorCore
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_f2.hex_40.Thm_BookProof_PermSector_inclPow_purePow
import Theorems.hex_3d.hex_29.Thm_BookProof_PermSector_purePow_mem_corePow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (f : Fin n → Hs.carrier) (hD : D ≤ D₂)
    (hf : ∀ i, f i ∈ D) : purePow Hs n f ∈ sectorCore Hs D₂ D n := by

  refine ⟨purePow (domSpace Hs D₂) n (fun i => ⟨f i, hD (hf i)⟩),
    purePow_mem_corePow Hs D₂ D n _ (fun i => hf i), ?_⟩
  simpa using inclPow_purePow Hs D₂ n (fun i => ⟨f i, hD (hf i)⟩)
