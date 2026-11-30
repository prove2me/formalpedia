-- Prove2me | solution 1 for NonlinearICAAux.jacobian_cross_terms_vanish
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:56:31.319076+00:00
-- url     : https://prove2.me/submissions/6f2dd351-75dd-45d0-a4c2-2ff6eb5bcd69

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m : ℕ} (q : Fin n → ℝ → (Fin m → ℝ) → ℝ)
    (hq : ∀ i u, ContDiff ℝ 2 (fun s => q i s u)) (hvar : Variability q)
    (v : (Fin n → ℝ) → (Fin n → ℝ)) (hv : ContDiff ℝ 2 v)
    (ψ : Fin n → ℝ → (Fin m → ℝ) → ℝ) (qbar : (Fin n → ℝ) → ℝ)
    (h17 : ∀ y u, ∑ i, ψ i (y i) u = ∑ i, q i (v y i) u - qbar y) :
    ∀ (y : Fin n → ℝ) (i j j' : Fin n), j ≠ j' →
      partialDeriv (fun y => v y i) j y * partialDeriv (fun y => v y i) j' y = 0 ∧
      partialDeriv (fun y' => partialDeriv (fun y => v y i) j y') j' y = 0 := by
  classical
  let V := Fin n → ℝ
  have hc (i : Fin n) : ContDiff ℝ 2 (fun y => v y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hv
  have dp (F : V → ℝ) (g : ℝ → ℝ) (y : V) (j : Fin n)
      (hF : DifferentiableAt ℝ F y) (hg : DifferentiableAt ℝ g (F y)) :
      partialDeriv (fun z => g (F z)) j y = deriv g (F y) * partialDeriv F j y := by
    unfold partialDeriv
    change fderiv ℝ (g ∘ F) y _ = _
    rw [(hg.hasDerivAt.comp_hasFDerivAt y hF.hasFDerivAt).fderiv]
    rfl
  have ds (F : Fin n → V → ℝ) (y : V) (j : Fin n) (hF : ∀ i, DifferentiableAt ℝ (F i) y) :
      partialDeriv (fun z => ∑ i, F i z) j y = ∑ i, partialDeriv (F i) j y := by
    unfold partialDeriv
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hF i).hasFDerivAt)).fderiv]
    simp
  intro y i j k hjk
  obtain ⟨u₀, us, hli⟩ := hvar (v y)
  let D := fun (u : Fin m → ℝ) (a : Fin n) (s : ℝ) => q a s u - q a s u₀
  let P := fun (u : Fin m → ℝ) (a : Fin n) (s : ℝ) => ψ a s u - ψ a s u₀
  have hD u a : ContDiff ℝ 2 (D u a) := (hq a u).sub (hq a u₀)
  have heq u (z : V) : ∑ a, P u a (z a) = ∑ a, D u a (v z a) := by
    simp only [P, D, Finset.sum_sub_distrib, h17]
    ring
  have hP u a : ContDiff ℝ 2 (P u a) := by
    let e := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) a
    have hslice (t : ℝ) : P u a t =
        (∑ b, D u b (v (e t) b)) - ∑ b ∈ Finset.univ.erase a, P u b 0 := by
      have H := heq u (e t)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at H
      have he : ∀ b ∈ Finset.univ.erase a, P u b (e t b) = P u b 0 := by
        intro b hb
        simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb)]
      rw [Finset.sum_congr rfl he] at H
      simpa [e, Pi.single_eq_same] using eq_sub_of_add_eq' H
    rw [show P u a = _ from funext hslice]
    exact (ContDiff.sum fun b _ => (hD u b).comp ((hc b).comp e.contDiff)).sub contDiff_const
  have hfirst u (z : V) : deriv (P u j) (z j) =
      ∑ a, deriv (D u a) (v z a) * partialDeriv (fun z => v z a) j z := by
    have H := congrArg (fun F : V → ℝ => partialDeriv F j z) (funext (heq u))
    rw [ds, ds] at H
    · have hp (a : Fin n) : partialDeriv (fun z : V => P u a (z a)) j z =
            deriv (P u a) (z a) * (Pi.single j (1 : ℝ) : Fin n → ℝ) a := by
          rw [dp _ _ _ _ (differentiableAt_apply a z) ((hP u a).differentiable (by decide) _)]
          unfold partialDeriv
          rw [(hasFDerivAt_apply a z).fderiv]
          rfl
      have hd (a : Fin n) : partialDeriv (fun z => D u a (v z a)) j z = _ :=
        dp (fun z => v z a) (D u a) z j ((hc a).differentiable (by decide) z)
          ((hD u a).differentiable (by decide) _)
      have HE : deriv (P u j) (z j) = ∑ a, partialDeriv (fun x => D u a (v x a)) j z := by
        simpa [hp, Pi.single_apply] using H
      exact HE.trans (Finset.sum_congr rfl (fun a _ => hd a))
    · intro a
      exact ((hD u a).comp (hc a)).differentiable (by decide) z
    · intro a
      exact ((hP u a).comp (ContinuousLinearMap.proj (R := ℝ) a).contDiff).differentiable (by decide) z
  let A := fun a : Fin n => partialDeriv (partialDeriv (fun z => v z a) j) k y
  let B := fun a : Fin n => partialDeriv (fun z => v z a) j y * partialDeriv (fun z => v z a) k y
  let L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ a : Fin n, (A a • LinearMap.proj (Sum.inl a) + B a • LinearMap.proj (Sum.inr a))
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_pi, two_mul])
  have hprod (F G : V → ℝ) (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
      partialDeriv (fun z => F z * G z) k y =
      F y * partialDeriv G k y + G y * partialDeriv F k y := by
    unfold partialDeriv
    change fderiv ℝ (F * G) y _ = _
    rw [(hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
    rfl
  have hpd a : Differentiable ℝ (partialDeriv (fun z => v z a) j) :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin n → ℝ)).contDiff.comp
      ((hc a).fderiv_right (m := 1) (by decide))).differentiable (by decide)
  have hdD u a : Differentiable ℝ (deriv (D u a)) := by
    simpa only [iteratedDeriv_one] using (hD u a).differentiable_iteratedDeriv 1 (by decide)
  have eq0 u : ∑ a, (A a * deriv (D u a) (v y a) + B a * deriv (deriv (D u a)) (v y a)) = 0 := by
    have H := congrArg (fun F : V → ℝ => partialDeriv F k y) (funext (hfirst u))
    have hdP : Differentiable ℝ (deriv (P u j)) := by
      simpa only [iteratedDeriv_one] using (hP u j).differentiable_iteratedDeriv 1 (by decide)
    rw [dp _ _ _ _ (differentiableAt_apply j y) (hdP _), ds] at H
    · have hp0 : partialDeriv (fun z : V => z j) k y = 0 := by
        unfold partialDeriv
        rw [(hasFDerivAt_apply (𝕜 := ℝ) j y).fderiv]
        exact Pi.single_eq_of_ne hjk _
      rw [hp0, mul_zero] at H
      rw [H]
      apply Finset.sum_congr rfl
      intro a _
      rw [hprod (fun z => deriv (D u a) (v z a)) _ (((hdD u a).comp ((hc a).differentiable (by decide))) y) (hpd a y),
        dp _ _ _ _ ((hc a).differentiable (by decide) y) (hdD u a _)]
      dsimp [A, B]
      ring
    · intro a
      exact ((((hdD u a).comp ((hc a).differentiable (by decide))).mul (hpd a)) y)
  have hd1 u a s : deriv (D u a) s =
      deriv (fun t => q a t u) s - deriv (fun t => q a t u₀) s :=
    ((((hq a u).differentiable (by decide) s).hasDerivAt).sub
      (((hq a u₀).differentiable (by decide) s).hasDerivAt)).deriv
  have hdq u a : Differentiable ℝ (deriv (fun t => q a t u)) := by
    simpa only [iteratedDeriv_one] using (hq a u).differentiable_iteratedDeriv 1 (by decide)
  have hd2 u a s : deriv (deriv (D u a)) s =
      deriv (deriv (fun t => q a t u)) s - deriv (deriv (fun t => q a t u₀)) s := by
    rw [show deriv (D u a) = _ from funext (hd1 u a)]
    exact ((hdq u a s).hasDerivAt.sub (hdq u₀ a s).hasDerivAt).deriv
  have hkL : Submodule.span ℝ (Set.range fun l => wVec q (v y) (us l) - wVec q (v y) u₀) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change L _ = 0
    have H := eq0 (us l)
    simp only [hd1, hd2] at H
    simpa [L, LinearMap.sum_apply, wVec, iteratedDeriv_succ, iteratedDeriv_zero] using H
  rw [hspan] at hkL
  have Hz (t : Fin n ⊕ Fin n) : L (Pi.single t 1) = 0 := hkL (by trivial)
  constructor
  · simpa [L, B, LinearMap.sum_apply, Pi.single_apply] using Hz (Sum.inr i)
  · simpa [L, A, LinearMap.sum_apply, Pi.single_apply] using Hz (Sum.inl i)

end NonlinearICAAux
