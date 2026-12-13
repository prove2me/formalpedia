-- Prove2me | solution 1 for BookProof.TwoParticleSector.essentiallySelfAdjointOn_fermionic
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:11.725643+00:00
-- url     : https://prove2.me/submissions/5173fb28-a235-43d6-be3d-9adb08d64f23

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Theorems.hex_40.hex_86.Thm_BookProof_TwoParticleSector_isReducingProjection_fermionicProj
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_92.hex_b0.Thm_BookProof_ReducedEsa_commutes_asymProj
import Theorems.hex_3f.hex_8c.Thm_BookProof_TwoParticleSector_swapH_mem_sectorDom
import Theorems.hex_c7.hex_c8.Thm_BookProof_TwoParticleSector_sectorOp_swapH
import Theorems.hex_50.hex_9e.Thm_BookProof_ReducedEsa_essentiallySelfAdjointOn_red
open BookProof.TensorCore
open BookProof.TwoParticleSector

open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

theorem solution
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ 2) (sectorOp Hs D₂ A 2)) :
    EssentiallySelfAdjointOn (F := sector (fermionicProj Hs))
      (redDom (fermionicProj Hs) (sectorDom Hs D₂ 2))
      (redOp (sectorOp Hs D₂ A 2) (isReducingProjection_fermionicProj Hs)
        (commutes_asymProj (T := sectorOp Hs D₂ A 2)
          (hUD := fun _ hx => swapH_mem_sectorDom Hs D₂ hx) (sectorOp_swapH Hs D₂ A))) :=
  essentiallySelfAdjointOn_red _ _ hesa
