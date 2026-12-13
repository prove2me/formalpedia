-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialRootSimple
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:23.004711+00:00
-- url     : https://prove2.me/submissions/3996c4f6-50b6-4873-bb2d-52f50e23cc0c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_79.hex_9a.Thm_RefractedLevy2010_Bridges_hyperExponentialReducedRoots

open Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem solution {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hl : 0 < l) (hq : 0 < q)
    (hsum : ∑ i, A i = 1)
    (t : ℝ) (hp : ∀ i, t ≠ -α i) (h : hyperExponent c l A α t = q) :
    t ≠ 0 ∧ deriv (hyperExponent c l A α) t ≠ 0 := by
  have h0 : hyperExponent c l A α 0 = 0 := by
    unfold hyperExponent
    have he (i : Fin (n+1)) : A i*α i/(α i+0) = A i := by simp [(hα i).ne']
    simp only [he,hsum,mul_zero,mul_one,zero_sub,neg_add_cancel]
  have ht : t ≠ 0 := fun H => hq.ne' (h.symm.trans (H ▸ h0))
  let F (s : ℝ) := c-l*(∑ i,A i/(α i+s))-q/s
  let D := l*(∑ i,A i/(α i+t)^2)+q/t^2
  obtain ⟨hE,hD,hpos⟩ := Bridges.hyperExponentialReducedRoots c l q A α hA hl hq hsum t ht hp
  change HasDerivAt F D t at hD
  change 0 < D at hpos
  change hyperExponent c l A α t-q=t*F t at hE
  have hz : F t = 0 := by
    rw [h,sub_self] at hE
    exact (mul_eq_zero.mp hE.symm).resolve_left ht
  have hEq : (hyperExponent c l A α) =ᶠ[𝓝 t] fun s => s*F s+q := by
    have H0 : ∀ᶠ s in 𝓝 t, s ≠ 0 := eventually_ne_nhds ht
    have HP : ∀ᶠ s in 𝓝 t, ∀ i, s ≠ -α i :=
      eventually_all.mpr (fun i => eventually_ne_nhds (hp i))
    filter_upwards [H0,HP] with s hs hsp
    have H := (Bridges.hyperExponentialReducedRoots c l q A α hA hl hq hsum s hs hsp).1
    change hyperExponent c l A α s-q=s*F s at H
    linarith
  refine ⟨ht,?_⟩
  have HH : HasDerivAt (hyperExponent c l A α) (t*D) t := by
    have H := (((hasDerivAt_id t).mul hD).add_const q).congr_of_eventuallyEq hEq
    simpa only [id_eq,hz,one_mul,mul_zero,add_zero,zero_add] using H
  rw [HH.deriv]
  exact mul_ne_zero ht hpos.ne'
