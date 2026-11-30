-- Prove2me | solution 1 for BookProof.PermSector.signRep_mem_sectorCore
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T17:17:13.687237+00:00
-- url     : https://prove2.me/submissions/f14e9ada-479e-45b9-aeef-a8d8938083d6

-- Generated from ChapterPermutationSectorEsa.lean — solution of BookProof.PermSector.signRep_mem_sectorCore
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_db.hex_83.Thm_BookProof_PermSector_permOp_mem_sectorCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
open BookProof.PermSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : (Hs.pow n).carrier)
    (hx : x ∈ sectorCore Hs D₂ D n) : (signRep Hs n).act σ x ∈ sectorCore Hs D₂ D n := Submodule.smul_mem _ _ (permOp_mem_sectorCore Hs D₂ D n σ⁻¹ hx)
