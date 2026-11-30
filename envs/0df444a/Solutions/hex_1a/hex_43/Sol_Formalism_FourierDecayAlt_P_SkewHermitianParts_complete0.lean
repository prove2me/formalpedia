-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SkewHermitianParts.complete0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:20.977055+00:00
-- url     : https://prove2.me/submissions/af504e92-0a87-4aaf-81bd-2c3d33732e55

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_b2.hex_33.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_bcol_inWb
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_a1.hex_2e.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_sum_last
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_be.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx2_exists_posL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.SkewHermitianParts
open AnisotropicColumnSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SkewHermitianParts
theorem _root_.solution {x : Fin (2 * r + k + 1) → ℂ} {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hx : inWb k r x)
    (hxx : herm (Hpk k r) x x ≠ 0) (hB : IsFrameOf k r [x] Bs) {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) :
    v = ∑ j, (herm (Hpk k r) v (bcol k r x Bs j) * nrm k r x j) • bcol k r x Bs j := by
  set P : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun c j => bcol k r x Bs j (posL k r (Fin.last r) c) with hP
  set Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun j d => herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (bcol k r x Bs j) * nrm k r x j with hQ
  have hQP : Q * P = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply, ← gram hxx hB j j', ← sum_last (bcol_inWb hx hB j'), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [hP, hQ, Matrix.of_apply]
    ring
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  funext p
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hp : Qx2.inV k r (Fin.last r) p
  · obtain ⟨c, rfl⟩ := Qx2.exists_posL hp
    calc v (posL k r (Fin.last r) c) = ∑ d, (P * Q) c d * v (posL k r (Fin.last r) d) := by
          simp [hPQ, Matrix.one_apply]
      _ = ∑ d, ∑ j, P c j * Q j d * v (posL k r (Fin.last r) d) := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ j, ∑ d, P c j * Q j d * v (posL k r (Fin.last r) d) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sum_last hv, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [hP, hQ, Matrix.of_apply]
          ring
  · have hp' : p.val < r ∨ r + k < p.val := by
      unfold Qx2.inV at hp
      simp only [Fin.val_last] at hp
      omega
    rw [hv p hp']
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [bcol_inWb hx hB j p hp', mul_zero]
end Formalism.FourierDecayAlt.P.SkewHermitianParts
