-- Prove2me | solution 1 for BookProof.FockStatistics.bosonicFockOp_single
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-10T14:38:48.938994+00:00
-- url     : https://prove2.me/submissions/afc59724-8402-403e-b3b7-c700cc671544

-- Generated from ChapterFockStatisticsEsa.lean — solution of BookProof.FockStatistics.bosonicFockOp_single
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Theorems.hex_cd.hex_fe.Thm_BookProof_DirectSumEsa_dsOp_single
import Theorems.hex_62.hex_25.Thm_BookProof_DirectSumEsa_single_mem_dsCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
open BookProof.FockStatistics




open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.EsaOneParticle BookProof.DirectSumEsa
open BookProof.TensorCore

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {Hs : IPSpace} [CompleteSpace Hs.carrier] {D : Submodule ℂ Hs.carrier}
  (A : D →ₗ[ℂ] Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) (hsym : SymmetricOn D A)
  (hesa : EssentiallySelfAdjointOn D A)
variable (D₀ : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ)
    (u : redDom (bosonicProj Hs n) (sectorDom Hs D n)) :
    (bosonicFockOp Hs D A ⟨lp.single 2 n ((u : sector (bosonicProj Hs n))),
        single_mem_dsCore (D := fun n : ℕ => redDom (bosonicProj Hs n) (sectorDom Hs D n))
          n u⟩ : bosonicFock Hs)
      = lp.single 2 n (bosonicSectorOp Hs D A n u) := dsOp_single (fun n : ℕ => bosonicSectorOp Hs D A n) n u
