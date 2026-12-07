-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_cannot_cross_linear_root_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:01:08.938454+00:00
-- url     : https://prove2.me/submissions/9acc8fc4-8728-44bf-b400-0ee3027dd666

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_bc.hex_ef.Thm_Kyprianou_Ch10_Grey_continuous_path_crosses_strip_on_subinterval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {r b t C : ℝ}
    (ht : 0 ≤ t) (hrb : r < b) (hbθ : b ≤ (θ : ℝ))
    (hψ : ∀ v ∈ Icc r b, Mechanism.psi T (Real.toNNReal v) ≤ C * (v - r)) :
    r < u t θ := by
  by_contra! hn
  have hcont : ContinuousOn (fun a => u a θ) (Icc 0 t) :=
    fun a ha => ((hu.2 a ha.1 θ).2.continuousWithinAt).mono (fun _ h => h.1)
  obtain ⟨s,v,hs,hsv,hvt,hfs,hfv,hstrip⟩ :=
    Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval
      (fun a => -u a θ) ht hcont.neg (by rw [hu.1]; exact neg_le_neg hbθ)
      (neg_lt_neg hrb) (neg_le_neg hn)
  have hstrip' (a : ℝ) (ha : a ∈ Icc s v) : u a θ ∈ Icc r b :=
    ⟨neg_le_neg_iff.mp (hstrip a ha).2,neg_le_neg_iff.mp (hstrip a ha).1⟩
  let F := fun a : ℝ => Real.exp (C * a) * (u a θ - r)
  let d := fun a : ℝ => Real.exp (C * a) *
    (C * (u a θ - r) - Mechanism.psi T (Real.toNNReal (u a θ)))
  have hm : MonotoneOn F (Icc s v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc s v)
    · exact (by fun_prop : Continuous (fun a : ℝ => Real.exp (C * a))).continuousOn.mul
        ((hcont.mono (Icc_subset_Icc hs hvt)).sub continuousOn_const)
    · rw [interior_Icc]
      intro a ha
      have ha0 : 0 < a := hs.trans_lt ha.1
      have h1 := ((hasDerivAt_id a).const_mul C).exp
      have h2 := ((hu.2 a ha0.le θ).2.hasDerivAt (Ici_mem_nhds ha0)).sub_const r
      refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
      dsimp [d]
      ring
    · rw [interior_Icc]
      intro a ha
      exact mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (hψ _ (hstrip' a (Ioo_subset_Icc_self ha))))
  have H := hm ⟨le_rfl,hsv.le⟩ ⟨hsv.le,le_rfl⟩ hsv.le
  change Real.exp (C * s) * (u s θ - r) ≤ Real.exp (C * v) * (u v θ - r) at H
  rw [neg_injective hfs,neg_injective hfv,sub_self,mul_zero] at H
  exact (not_le_of_gt (mul_pos (Real.exp_pos _) (sub_pos.mpr hrb))) H
