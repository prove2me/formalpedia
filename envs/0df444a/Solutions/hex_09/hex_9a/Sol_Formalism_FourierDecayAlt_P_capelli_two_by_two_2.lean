-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.capelli_two_by_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:04.312733+00:00
-- url     : https://prove2.me/submissions/593bf9a0-1e36-4b64-b1b6-dc636e862d0a

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Theorems.hex_72.hex_d7.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_capelli_two_general_frame
import Theorems.hex_d1.hex_04.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_capelli_two_eval
import Theorems.hex_36.hex_05.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_normSq_zero
import Theorems.hex_5f.hex_c1.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_bc_inWb
import Theorems.hex_26.hex_75.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_qrow_sum
import Theorems.hex_64.hex_c8.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_bc_herm
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_mdim_last
import Theorems.hex_a1.hex_2e.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_sum_last
import Theorems.hex_4b.hex_eb.Thm_Formalism_FourierDecayAlt_P_FrameEntries_glev_inv
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_inv
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_self
import Theorems.hex_55.hex_5a.Thm_Formalism_FourierDecayAlt_P_FrameEntries_uC_last
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_93.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_star
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_36.hex_d0.Thm_Formalism_FourierDecayAlt_P_Qx8_glev_inv
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_91.hex_f7.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_star
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_d9.hex_c5.Thm_Formalism_FourierDecayAlt_P_capelli_right_good
import Theorems.hex_7d.hex_61.Thm_Formalism_FourierDecayAlt_P_frame_minor
import Theorems.hex_3f.hex_d0.Thm_Formalism_FourierDecayAlt_P_relation_representation
import Theorems.hex_37.hex_5e.Thm_Formalism_FourierDecayAlt_P_transfer_representation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open CapelliTwoByTwo
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.CapelliIdentityEntry := by
  intro E _ _ k r z z' D f hz hz' hD hf g hg hGG Bs hB Y
  have hgi := FrameEntries.glev_inv hg.1
  have hy : inWb k r (g⁻¹ *ᵥ z) := Qx8.inWb_mulVec hgi hz
  have hk : 1 ≤ k := by
    by_contra hk
    obtain rfl : k = 0 := by omega
    apply hGG
    unfold GGl zetaL
    rw [Qx8.fvec_last, Qx8.fvec_last, normSq_zero (Qx8.inWb_mulVec hg.1 hz') hz]
    unfold Tz
    rw [Qx2.herm_uh hg.1.1]
    ring
  have hδ : gd k r (g⁻¹ *ᵥ z) z' = -((GGl k r z z' g : ℝ) : ℂ) := by
    unfold gd GGl zetaL
    rw [Qx8.fvec_last, Qx8.fvec_last, Qx2.herm_uh hgi.1, FrameEntries.herm_self, FrameEntries.herm_self, FrameEntries.herm_inv hg.1.1,
      ← Qx2.herm_star z' (g⁻¹ *ᵥ z)]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  have hd : gd k r (g⁻¹ *ᵥ z) z' ≠ 0 := by
    rw [hδ, neg_ne_zero, Complex.ofReal_ne_zero]
    exact hGG
  set y : Fin (2 * r + k + 1) → ℂ := g⁻¹ *ᵥ z with hydef
  set P : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun c j => bc k r y z' Bs j (posL k r (Fin.last r) c) with hP
  set Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun j d => qrow k r y z' Bs j (bvec (posL k r (Fin.last r) d)) with hQ
  have hQP : Q * P = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply, ← gram hd hB j j', ← qrow_sum y z' Bs j (bc_inWb hy hz' hB.1 j')]
    rfl
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  let i0 : Fin (mdim k r (Fin.last r)) := ⟨0, by rw [AnisotropicColumnSums.mdim_last]; omega⟩
  let i1 : Fin (mdim k r (Fin.last r)) := ⟨1, by rw [AnisotropicColumnSums.mdim_last]; omega⟩
  let ι : Fin (k - 1) → Fin (mdim k r (Fin.last r)) := fun a => ⟨a.val + 2, by
    have := a.isLt
    rw [AnisotropicColumnSums.mdim_last]; omega⟩
  have hβP : ∀ w ∈ [y, z'], ∀ j, ((fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) w) ᵥ* P) j =
      if j.val = 0 then herm (Hpk k r) y w else if j.val = 1 then herm (Hpk k r) z' w else 0 := by
    intro w hw j
    rw [← bc_herm hB j w hw, ← AnisotropicColumnSums.sum_last (bc_inWb hy hz' hB.1 j)]
    rfl
  have e1 : yv k r z (Fin.last r) g = fun p => P p i0 := by
    funext j; simp [yv, Qx8.fvec_last, hP, bc, i0, hydef]
  have e2 : ybv k r z (Fin.last r) g = fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) y := by
    funext j; simp only [ybv, Qx8.fvec_last]; exact FrameEntries.herm_inv hg.1.1 _ _
  have e4 : xv k r z' (Fin.last r) = fun p => P p i1 := by
    funext j; simp [xv, Qx8.fvec_last, hP, bc, i1]
  have e5 : xbv k r z' (Fin.last r) = fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) z' := by
    funext j; simp only [xbv, Qx8.fvec_last]
  have key := capelli_two_general_frame (mdim k r (Fin.last r)) (k - 1) (by rw [AnisotropicColumnSums.mdim_last]; omega)
    (Module.End ℂ (SV k r (Fin.last r) D E)) (EV k r (Fin.last r) D E) P Q i0 i1 rfl rfl ι (fun _ => rfl)
    (relation_representation E k r 0 (Fin.last r) D hD).1 hQP hPQ (uC k r (Fin.last r) Y - 1)
    (fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) y)
    (fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) z') (by
      intro j hj
      rw [hβP y (by simp), hβP z' (by simp), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact ⟨rfl, rfl⟩)
  have hm := frame_minor E k r (k - 1) D hD Bs hB.1 P Q ι
    (fun a b e => Fin.ext (by have e' : a.val + 2 = b.val + 2 := congrArg Fin.val e; omega))
    (by
      intro a c
      simp [hP, bc, ι])
    (by
      intro b d
      simp [hQ, qrow, ι])
    (uC k r (Fin.last r) Y - 1) (mkV hD f hf) g hg
  rw [(transfer_representation E k r z z' (Fin.last r) D hD f hf Y 1 1).2 g hg]
  show -((ch2 (EV k r (Fin.last r) D E) (uC k r (Fin.last r) Y - 1) (yV k r z (Fin.last r) D E) (xv k r z' (Fin.last r))
    (etaV k r z (Fin.last r) D E) (xbv k r z' (Fin.last r)) (mkV hD f hf)).1 g) = _
  rw [capelli_two_eval hD z _ _ _ _ hg, e1, e2, e4, e5, key, hβP y (by simp), hβP y (by simp), hβP z' (by simp),
    hβP z' (by simp)]
  show -((herm (Hpk k r) y y * herm (Hpk k r) z' z' - herm (Hpk k r) z' y * herm (Hpk k r) y z') •
    (qminor (Econj (EV k r (Fin.last r) D E) P Q) ι ι (uC k r (Fin.last r) Y - 1) (mkV hD f hf)).1 g) = _
  rw [hm, ← neg_smul]
  have hs : -(herm (Hpk k r) y y * herm (Hpk k r) z' z' - herm (Hpk k r) z' y * herm (Hpk k r) y z') =
      ((GGl k r z z' g : ℝ) : ℂ) := by
    have := hδ
    unfold gd at this
    rw [this, neg_neg]
  have hu : uC k r (Fin.last r) Y - 1 = Y + ((k : ℂ) - 2) / 2 := by
    rw [FrameEntries.uC_last]; ring
  rw [hs, hu]
  congr 1
  exact (capelli_right_good E k r (k - 1) (Fin.last r) D hD Bs hB.1 _).loc _ _ (fun x hx => cutF_of_mem hx) g hg
end Formalism.FourierDecayAlt.P
