-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.nN_blk
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:37.310992+00:00
-- url     : https://prove2.me/submissions/e86094e7-fa60-4761-9864-c8bb2c32494d

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_c1.hex_b8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_eI_blk
import Theorems.hex_e2.hex_c8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_esI_blk
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_c2.hex_c9.Thm_Formalism_FourierDecayAlt_P_Ux4_ext_eB
import Theorems.hex_63.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
import Theorems.hex_cf.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22
import Theorems.hex_70.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
theorem solution (hj : j + 1 ≤ r) (a : Fin j → ℂ) :
    nN k r j hj a = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 (-∑ b : Fin j, conj (a b) • Matrix.single b.castSucc (Fin.last j) 1) 0 0 0 0 0 0 0
        (∑ b : Fin j, a b • Matrix.single (Fin.last j).rev b.castSucc.rev 1)) := by
  unfold nN
  have e1 : ∀ b : Fin j, Matrix.single (esI k r ⟨j, by omega⟩) (esI k r ⟨b, by omega⟩) (1 : ℂ) =
      Matrix.single (esI k r ⟨(Fin.last j).val, by simp; omega⟩) (esI k r ⟨(b.castSucc : Fin (j + 1)).val, by simp; omega⟩) 1 :=
    fun b => rfl
  have e2 : ∀ b : Fin j, Matrix.single (eI k r ⟨b, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ) =
      Matrix.single (eI k r ⟨(b.castSucc : Fin (j + 1)).val, by simp; omega⟩) (eI k r ⟨(Fin.last j).val, by simp; omega⟩) 1 :=
    fun b => rfl
  simp_rw [e1, e2, single_eI_blk hj, single_esI_blk hj, ← castM_smul', ← castM_sub', ← castM_sum']
  congr 1
  refine Ux4.ext_eB fun p q => ?_
  rw [Ux3.block3_apply, Matrix.sum_apply]
  simp_rw [Matrix.sub_apply, Matrix.smul_apply, Ux3.block3_apply]
  rcases p with ((c | c) | c) <;> rcases q with ((d | d) | d) <;>
    simp [Matrix.sum_apply, Matrix.single_apply]
