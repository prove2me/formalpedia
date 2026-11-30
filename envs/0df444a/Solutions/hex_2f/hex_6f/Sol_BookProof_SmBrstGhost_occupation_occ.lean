-- Prove2me | solution 1 for BookProof.SmBrstGhost.occupation_occ
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:55:30.658134+00:00
-- url     : https://prove2.me/submissions/70a24238-caf9-45e3-b6b1-71240d98c1dd

-- Generated from ChapterSmBrstGhost.lean — solution of BookProof.SmBrstGhost.occupation_occ
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Theorems.hex_aa.hex_06.Thm_BookProof_SmCar_occupation_apply
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmBrstGhost




open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {N : ℕ} (i : Fin N) (S : Finset (Fin N)) :
    creat i (annih i (occ S)) = if i ∈ S then occ S else 0 := by

  ext T
  rw [occupation_apply]
  by_cases h : i ∈ S <;> by_cases hT : T = S <;>
    simp [h, hT, occ, EuclideanSpace.single_apply]
