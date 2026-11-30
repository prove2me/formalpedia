-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.w1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:31.040052+00:00
-- url     : https://prove2.me/submissions/88a6ef5b-d1a3-4e1a-819c-fffb6f4beeb4

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_02.hex_5b.Thm_Formalism_RepresentationBoundsCohomology_JW_Q_pow_inj
import Theorems.hex_fe.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_sum
import Theorems.hex_48.hex_74.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_single
import Theorems.hex_43.hex_f2.Thm_Formalism_RepresentationBoundsCohomology_JW_BasisN_coords
import Theorems.hex_9f.hex_5a.Thm_Formalism_RepresentationBoundsCohomology_JW_BasisN_uniq
import Theorems.hex_42.hex_07.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_single
import Theorems.hex_ee.hex_28.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_smul_family
import Theorems.hex_78.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_vecMul
import Theorems.hex_b0.hex_a7.Thm_Formalism_RepresentationBoundsCohomology_JW_mat_of_coords
import Theorems.hex_5e.hex_01.Thm_Formalism_RepresentationBoundsCohomology_JW_mul_comm_of_regular
import Theorems.hex_cb.hex_a0.Thm_Formalism_RepresentationBoundsCohomology_JW_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution : HeightBoundFromFinite := by
  classical
  intro ℓ _ O A _ _ _ S ι _ pr D _ _ _ _ W As AA WC _ _ _ _ jS φs jA io φ Gg _ H act r ρ πs C b M h
    M0 h0 Xi hπ hφs hG hb hP5 hM hh inv1 inv2
  cases nonempty_fintype ι
  obtain ⟨-, hQ, -, -⟩ := xi O A S ι As jS πs hπ
  set ξ := xiOf S.ℓ S.s πs with hξ
  have hQp : ∀ n i, jS (ξ ^ n) i = S.Q ^ n := by
    intro n i
    rw [map_pow, Pi.pow_apply, hQ]

  have hy : ∀ k, InN W (jS (ξ ^ M0) • Phi W (b k)) := by
    intro k i
    have h1 := hP5.1 i (b k (pr i)) (hb.mem k (pr i))
    have : (jS (ξ ^ M0) • Phi W (b k)) i
        = S.Q ^ (M0 - M i) • (S.Q ^ M i • W.φ i (b k (pr i))) := by
      rw [Pi.smul_apply', hQp, smul_smul, ← pow_add, Nat.sub_add_cancel (hM i)]
      rfl
    rw [this]
    exact (W.N i).smul_mem _ h1
  obtain ⟨P1, hP1⟩ := hb.coords _ hy

  have hz : ∀ k, SpPhi W jS b (jS (ξ ^ h0) • b k) := by
    intro k
    have : jS (ξ ^ h0) • b k = ∑ i, Pi.single i (S.Q ^ h0 • b k i) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Pi.smul_apply', hQp]
      · intro i' _ hi'
        exact Pi.single_eq_of_ne (Ne.symm hi') _
      · simp
    rw [this]
    refine SpPhi.sum _ _ fun i _ => SpPhi.single φs hφs hG hb i _ ?_
    have h2 := hP5.2 i (b k i) (hb.mem k i)
    have : S.Q ^ h0 • b k i = S.Q ^ (h0 - h i) • (S.Q ^ h i • b k i) := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (hh i)]
    rw [this]
    exact Submodule.smul_mem _ _ h2
  choose Cm hCm using hz
  have hCP : (Matrix.of Cm) * P1 = (ξ ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) As) := by
    apply Matrix.ext_row
    intro k
    show (Matrix.of Cm * P1) k = ((ξ ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) As)) k
    apply hb.uniq
    rw [Matrix.mul_apply_eq_vecMul, lc_vecMul]
    have e1 : (fun l => lc jS b (P1 l)) = fun l => jS (ξ ^ M0) • Phi W (b l) := by
      funext l
      exact (hP1 l).symm
    rw [e1, lc_smul_family]
    have e2 : lc jS (fun l => Phi W (b l)) (Matrix.of Cm k) = jS (ξ ^ h0) • b k := (hCm k).symm
    rw [e2, smul_smul, ← map_mul, ← pow_add]
    have e3 : ((ξ ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) As)) k = Pi.single k (ξ ^ (M0 + h0)) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl, Matrix.one_apply_ne (Ne.symm hl)]
    rw [e3, lc_single]
  have hPC : P1 * (Matrix.of Cm) = (ξ ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) As) := by
    by_cases hr : r = 0
    · subst hr
      ext i
      exact i.elim0
    · have k0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      refine mul_comm_of_regular _ _ _ (fun a ha => ?_) hCP
      have h1 : jS a • b k0 = 0 := by
        funext i
        apply Q_pow_inj W (M0 + h0)
        have := congrFun (congrArg (fun t => jS t • b k0) ha) i
        simp only [map_mul, map_zero, zero_smul, Pi.zero_apply, mul_smul] at this
        rw [Pi.smul_apply', hQp] at this
        exact this
      have h2 := hb.ind (Pi.single k0 a) (by
        have := lc_single jS b k0 a
        rw [h1] at this
        exact this)
      have := congrFun h2 k0
      simpa using this

  have hmat : (P1.map jA).map io * xMat C b = (io (jA ξ)) ^ M0 • (xMat C b).map φ := by
    rw [← mat_of_coords C b _ P1 hP1]
    ext k j
    rw [Matrix.of_apply, C.smul, C.phi, Matrix.smul_apply, Matrix.map_apply, Pi.smul_apply, map_pow,
      map_pow]
    rfl
  refine ⟨(xMat C b).map φ * Xi, P1, Matrix.of Cm, ?_, ?_, hPC⟩
  · rw [Matrix.mul_assoc, inv2, Matrix.mul_one]
  · rw [← Matrix.smul_mul, ← hmat, Matrix.mul_assoc, inv1, Matrix.mul_one]
end Formalism.RepresentationBoundsCohomology.JW
