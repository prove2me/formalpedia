-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.capelli_two_by_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:30:01.71603+00:00
-- url     : https://prove2.me/submissions/29501250-1d45-4e8c-8d49-487f5f47d592

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Theorems.hex_3f.hex_75.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_representation_capelli_two
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_sum
import Theorems.hex_c2.hex_e1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_prod
import Theorems.hex_ae.hex_e1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_algebraMap
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_cb.hex_0d.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ite
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3f.hex_47.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_EV
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_c3.hex_a5.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_zero
import Theorems.hex_d1.hex_04.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_capelli_two_eval
import Theorems.hex_72.hex_d7.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_capelli_two_general_frame
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_64.hex_c8.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_bc_herm
import Theorems.hex_26.hex_75.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_qrow_sum
import Theorems.hex_5f.hex_c1.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_bc_inWb
import Theorems.hex_36.hex_05.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_normSq_zero
import Theorems.hex_10.hex_6c.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_rep_tm
import Theorems.hex_a2.hex_57.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_glev_inWb
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_36.hex_d0.Thm_Formalism_FourierDecayAlt_P_Qx8_glev_inv
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_inv_uh
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_13.hex_65.Thm_qnEabGl
import Theorems.hex_4f.hex_d5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_sum
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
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
lemma ct_sum {k r : ℕ} (v w : Fin (2 * r + k + 1) → ℂ) (hv : inWb k r v) :
    ∑ c : Fin (mdim k r (Fin.last r)), herm (Hpk k r) (bvec (posL k r (Fin.last r) c)) w * v (posL k r (Fin.last r) c) =
      herm (Hpk k r) v w := by
  rw [← Formalism.FourierDecayAlt.P.Qx8.herm_sum (Hpk k r) v w]
  refine Fintype.sum_of_injective (posL k r (Fin.last r)) ?_ _ _ ?_ (fun _ => rfl)
  · intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp [posL] at this; omega
  · intro p hp
    have : v p = 0 := by
      apply hv
      by_contra hc; push_neg at hc
      apply hp
      refine ⟨⟨p.val - r, ?_⟩, ?_⟩
      · simp only [mdim, Fin.val_last, Nat.sub_self, mul_zero, zero_add]; omega
      · apply Fin.ext; simp [posL]; omega
    rw [this, mul_zero]
theorem solution : Formalism.FourierDecayAlt.Q.CapelliIdentityEntry := by
  intro E _ _ k r z z' D f hz hz' hD hf g hg hG Bs hBs Y
  have hgL : g ∈ Glev k r (Fin.last r) := hg.1
  have hgU : g ∈ UH (Hpk k r) := hgL.1
  have hgiL := Formalism.FourierDecayAlt.P.Qx8.glev_inv hgL
  set y : Fin (2 * r + k + 1) → ℂ := g⁻¹ *ᵥ z with hydef
  have hy : inWb k r y := (Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.glev_inWb hgL hz).2
  have hyz : g *ᵥ y = z := by
    rw [hydef, Matrix.mulVec_mulVec, Formalism.FourierDecayAlt.P.Qx8.mul_inv_uh hgU, Matrix.one_mulVec]
  have hUy : ∀ v, herm (Hpk k r) (g *ᵥ v) z = herm (Hpk k r) v y := fun v => by
    rw [← hyz, Formalism.FourierDecayAlt.P.Qx8.herm_UH hgU]
  have hzeta : zetaL k r z z' (Fin.last r) g = herm (Hpk k r) z' y := by
    simp only [zetaL, Formalism.FourierDecayAlt.P.Qx8.fvec_last]; exact hUy z'
  have hyy : herm (Hpk k r) y y = herm (Hpk k r) z z := by
    rw [← hyz, Formalism.FourierDecayAlt.P.Qx8.herm_UH hgU]
  have hreal : ∀ v : Fin (2 * r + k + 1) → ℂ, herm (Hpk k r) v v = -((Tz k r v : ℝ) : ℂ) := by
    intro v
    have h := Formalism.FourierDecayAlt.P.Qx8.herm_conj (k := k) (r := r) v v
    apply Complex.ext
    · simp [Tz]
    · simp only [Tz, Complex.neg_im, Complex.ofReal_im, neg_zero]
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
  have hgd : gd k r y z' = -((GGl k r z z' g : ℝ) : ℂ) := by
    rw [Formalism.FourierDecayAlt.P.Qx5.GGl_cast, hzeta]
    unfold gd
    rw [← Formalism.FourierDecayAlt.P.Qx8.herm_conj (k := k) (r := r) z' y, hyy, hreal z, hreal z']
    push_cast; ring
  have hd : gd k r y z' ≠ 0 := by
    rw [hgd]; intro h; apply hG; exact_mod_cast neg_eq_zero.mp h
  -- k ≥ 1
  have hk : 1 ≤ k := by
    by_contra hk0; push_neg at hk0
    obtain rfl : k = 0 := by omega
    apply hd
    rw [hgd]
    have h1 := Formalism.FourierDecayAlt.P.CapelliTwoByTwo.normSq_zero hz' hy
    have h2 : Tz 0 r y = Tz 0 r z := by simp only [Tz, hyy]
    simp only [GGl, zetaL, Formalism.FourierDecayAlt.P.Qx8.fvec_last, hUy, h1, h2]
    push_cast; ring
  have hmd : mdim k r (Fin.last r) = (k - 1) + 2 := by simp only [mdim, Fin.val_last, Nat.sub_self]; omega
  let i0 : Fin (mdim k r (Fin.last r)) := ⟨0, by omega⟩
  let i1 : Fin (mdim k r (Fin.last r)) := ⟨1, by omega⟩
  let ι : Fin (k - 1) → Fin (mdim k r (Fin.last r)) := fun a => ⟨a.val + 2, by omega⟩
  let Pm : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    fun c j => bc k r y z' Bs j (posL k r (Fin.last r) c)
  let Qm : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    fun j d => qrow k r y z' Bs j (bvec (posL k r (Fin.last r) d))
  have hbcW : ∀ j, inWb k r (bc k r y z' Bs j) :=
    Formalism.FourierDecayAlt.P.CapelliTwoByTwo.bc_inWb hy hz' hBs.1
  have hQP : Qm * Pm = 1 := by
    ext j j'
    rw [Matrix.mul_apply]
    simp only [Qm, Pm]
    rw [Formalism.FourierDecayAlt.P.CapelliTwoByTwo.qrow_sum y z' Bs j (hbcW j'),
      Formalism.FourierDecayAlt.P.CapelliTwoByTwo.gram hd hBs j j', Matrix.one_apply]
  have hPQ : Pm * Qm = 1 := mul_eq_one_comm.mp hQP
  have hvm : ∀ (w : Fin (2 * r + k + 1) → ℂ) j,
      ((fun c => herm (Hpk k r) (bvec (posL k r (Fin.last r) c)) w) ᵥ* Pm) j = herm (Hpk k r) (bc k r y z' Bs j) w := by
    intro w j
    simp only [Matrix.vecMul, dotProduct, Pm]
    exact ct_sum _ w (hbcW j)
  have hβ0 : ybv k r z (Fin.last r) g = fun c => herm (Hpk k r) (bvec (posL k r (Fin.last r) c)) y := by
    funext c; simp only [ybv, Formalism.FourierDecayAlt.P.Qx8.fvec_last]; exact hUy _
  have hβ1 : xbv k r z' (Fin.last r) = fun c => herm (Hpk k r) (bvec (posL k r (Fin.last r) c)) z' := by
    funext c; simp only [xbv, Formalism.FourierDecayAlt.P.Qx8.fvec_last]
  have hya : yv k r z (Fin.last r) g = fun p => Pm p i0 := by
    funext c; simp [yv, Pm, bc, i0, Formalism.FourierDecayAlt.P.Qx8.fvec_last, hydef]
  have hxa : xv k r z' (Fin.last r) = fun p => Pm p i1 := by
    funext c; simp [xv, Pm, bc, i1, Formalism.FourierDecayAlt.P.Qx8.fvec_last]
  have hbc0 : bc k r y z' Bs i0 = y := by simp [bc, i0]
  have hbc1 : bc k r y z' Bs i1 = z' := by simp [bc, i1]
  have hβ : ∀ j : Fin (mdim k r (Fin.last r)), 2 ≤ j.val →
      (ybv k r z (Fin.last r) g ᵥ* Pm) j = 0 ∧ (xbv k r z' (Fin.last r) ᵥ* Pm) j = 0 := by
    intro j hj
    rw [hβ0, hβ1, hvm, hvm,
      Formalism.FourierDecayAlt.P.CapelliTwoByTwo.bc_herm hBs j y (by simp),
      Formalism.FourierDecayAlt.P.CapelliTwoByTwo.bc_herm hBs j z' (by simp)]
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    simp [h0, h1]
  have hGl : GlRel (EV k r (Fin.last r) D E) := by
    intro a b c d
    refine Formalism.FourierDecayAlt.P.OperatorRepresentations.Rep.ext
      (((Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD a b).mul
        (Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD c d)).sub
        ((Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD c d).mul
        (Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD a b)))
      (((Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD a d).ite _).sub
        ((Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_EV hD c b).ite _)) ?_
    intro φ x hx
    exact qnEabGl E k r (Fin.last r) D a b c d φ.1 hD φ.2.1 x hx
  set u : ℂ := uC k r (Fin.last r) Y - 1 with hudef
  have hCF := Formalism.FourierDecayAlt.P.CapelliTwoByTwo.capelli_two_general_frame (mdim k r (Fin.last r)) (k - 1) hmd
    (Module.End ℂ (SV k r (Fin.last r) D E)) (EV k r (Fin.last r) D E) Pm Qm i0 i1 rfl rfl ι (fun a => rfl)
    hGl hQP hPQ u (ybv k r z (Fin.last r) g) (xbv k r z' (Fin.last r)) hβ
  -- representation of the minor
  have hRq : Formalism.FourierDecayAlt.P.OperatorRepresentations.Rep
      (qminor (Econj (EV k r (Fin.last r) D E) Pm Qm) ι ι u) (fun f => capR k r Bs u f) := by
    have hιinj : Function.Injective ι := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp only [ι] at this; omega)
    have hP : ∀ a c, Pm c (ι a) = Bs a (posL k r (Fin.last r) c) := by
      intro a c
      simp only [Pm, bc, ι]
      rw [dif_neg (by omega), dif_neg (by omega)]
      congr 2
    have hQ : ∀ b d, Qm (ι b) d = herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (Bs b) := by
      intro b d
      simp only [Qm, qrow, ι]
      rw [dif_neg (by omega), dif_neg (by omega)]
      congr 2
    have hrep : ∀ σ : Equiv.Perm (Fin (k - 1)),
        Formalism.FourierDecayAlt.P.OperatorRepresentations.Rep
          (((Equiv.Perm.sign σ : ℤ) : Module.End ℂ (SV k r (Fin.last r) D E)) *
            (List.ofFn fun l : Fin (k - 1) => Tm (Econj (EV k r (Fin.last r) D E) Pm Qm) (u - (l : ℂ)) (ι (σ l)) (ι l)).prod)
          (fun f x => ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (List.ofFn fun l : Fin (k - 1) => fun y : Mx k r → E =>
              (if id (σ l) = id l then (u - (l : ℂ)) • y else 0) +
                RZ (Hpk k r) (unitB (Hpk k r) Bs (id (σ l)) (id l)) y).foldr (fun T h => T h) f x) := by
      intro σ
      have h1 := Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_algebraMap
        (k := k) (r := r) (i := Fin.last r) (D := D) (E := E) (((Equiv.Perm.sign σ : ℤ) : ℂ))
      rw [map_intCast] at h1
      exact h1.mul (Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_prod _ _ _
        (fun l => Formalism.FourierDecayAlt.P.CapelliCoordinates.rep_tm hD Bs hBs.1 Pm Qm ι hιinj hP hQ
          (u - (l : ℂ)) (σ l) l))
    have hs := Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_sum Finset.univ _ _
      (fun σ _ => hrep σ)
    convert hs using 1
    all_goals first
      | rfl
      | (funext f x; simp only [capR, qmF, Finset.sum_apply, Pi.smul_apply]; try rfl)
  have hψ := Formalism.FourierDecayAlt.P.OperatorRepresentations.Rep.mkV hD
    (Formalism.FourierDecayAlt.P.OperatorRepresentations.representation_capelli_two (E := E) hD z u
      (xv k r z' (Fin.last r)) (xbv k r z' (Fin.last r))) hf hg
  have hev := Formalism.FourierDecayAlt.P.CapelliTwoByTwo.capelli_two_eval hD z u
      (xv k r z' (Fin.last r)) (xbv k r z' (Fin.last r)) (mkV hD f hf) hg
  have hq := Formalism.FourierDecayAlt.P.OperatorRepresentations.Rep.mkV hD hRq hf hg
  have htl : tL k r z z' (Fin.last r) Y 1 1 f g = -(chat2L (EH k r) (posL k r (Fin.last r)) u
      (yv k r z (Fin.last r)) (fun _ => xv k r z' (Fin.last r)) (ybv k r z (Fin.last r))
      (fun _ => xbv k r z' (Fin.last r)) f g) := rfl
  have hu : u = Y + ((k : ℂ) - 2) / 2 := by
    rw [hudef]; simp only [uC, mdim, Fin.val_last, Nat.sub_self, mul_zero, zero_add]; push_cast; ring
  rw [htl, ← hψ, hev, hya, hxa, hCF, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, hq, ← hu]
  rw [hβ0, hβ1, hvm, hvm, hvm, hvm, hbc0, hbc1]
  have hco : herm (Hpk k r) y y * herm (Hpk k r) z' z' - herm (Hpk k r) z' y * herm (Hpk k r) y z' = gd k r y z' := rfl
  rw [hco, hgd, neg_smul, neg_neg]

