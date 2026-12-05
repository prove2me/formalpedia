-- Prove2me | solution 1 for GlobalTheory.MinorTri.det_block_mul_uni
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:17.252848+00:00
-- url     : https://prove2.me/submissions/95ff4bcb-3b83-4bb4-b63f-d9d0951b3434

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingLeadingMinorEqOfUnitriangularChanges
import Theorems.hex_6b.hex_44.Thm_GlobalTheory_MinorTri_block_mul_uni
import Theorems.hex_51.hex_04.Thm_GlobalTheory_MinorTri_det_block_uni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.MinorTri
theorem solution {E : Type} [CommRing E] {n l : ℕ} (hl : l ≤ n) (Z A : Matrix (Fin n) (Fin n) E)
    (hA : Uni A) : ((Z * A).submatrix (Fin.castLE hl) (Fin.castLE hl)).det =
      (Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det := by
  rw [block_mul_uni hl Z A hA, Matrix.det_mul, det_block_uni hl A hA, mul_one]
