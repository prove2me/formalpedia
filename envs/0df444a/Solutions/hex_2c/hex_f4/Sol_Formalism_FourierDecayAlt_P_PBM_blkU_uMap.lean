-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.blkU_uMap
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:36:34.971721+00:00
-- url     : https://prove2.me/submissions/2008c454-402e-42a8-a9aa-1ad8f96d0fe0

import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) :
    blkU (C2.uMap k r z g) = Matrix.of fun a b => g (eI k r a) (eI k r b)  := by
  ext a b
  have ha := a.isLt
  simp only [blkU, Matrix.submatrix_apply, Matrix.of_apply, C2.uMap, fvec, Fin.coe_castSucc, a.isLt, b.isLt, dif_pos]
  simp [herm, bvec, Matrix.mulVec, dotProduct, Pi.single_apply, esI, eI]
  rw [Finset.sum_eq_single (⟨(a : ℕ), by omega⟩ : Fin (2 * r + k + 1))]
  · have h1 : Hpk k r ⟨2 * r + k - (a : ℕ), by omega⟩ ⟨(a : ℕ), by omega⟩ = 1 := by
      unfold Hpk
      rw [if_neg (by simp; omega), if_pos (by simp; omega)]
    rw [h1, one_mul]
  · intro l _ hl
    have h0 : Hpk k r ⟨2 * r + k - (a : ℕ), by omega⟩ l = 0 := by
      unfold Hpk
      split_ifs <;> first | rfl | (exfalso; simp [Fin.ext_iff] at *; omega)
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

