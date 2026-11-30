-- Prove2me | solution 1 for JEPAGeneralization.tuple_risk_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:23:55.00804+00:00
-- url     : https://prove2.me/submissions/86904029-65cb-4056-b981-96b9cd7d817a

import Mathlib
import Definitions.hex_c3.hex_6b.Def_JEPAGeneralization_Basic

open Finset

namespace JEPAGeneralization

theorem _root_.solution {X A : Type*} [Fintype X] {k : ℕ}
    (pX : X → ℝ) (w : X → X → A → ℝ) (hw : IsCoOccurrence pX w)
    (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) (a : A) (m : ℕ) (hm : 1 ≤ m)
    (D : Fin (2 * m) → X) :
    expEmpRiskS pX w f g a D = empRiskN pX w f g a D := by
  classical
  have ht (x : X) : ∑ y, transProb pX w a x y = 1 := by
    simp [transProb, ← Finset.sum_div, hw.2.2.2.1, (hw.2.2.1 x).ne']
  have integrate (p : Fin m → X → ℝ) (hp : ∀ j, ∑ y, p j y = 1)
      (i : Fin m) (H : X → ℝ) :
      ∑ v : Fin m → X, (∏ j, p j (v j)) * H (v i) = ∑ y, p i y * H y := by
    have e (v : Fin m → X) : (∏ j, p j (v j)) * H (v i) =
        ∏ j, (p j (v j) * (if j = i then H (v j) else 1)) := by
      rw [Finset.prod_mul_distrib]
      simp
    simp_rw [e]
    rw [← Fintype.prod_sum (fun (j : Fin m) (y : X) => p j y * (if j = i then H y else 1))]
    have q (j : Fin m) : (∑ y, p j y * (if j = i then H y else 1)) =
        if j = i then ∑ y, p i y * H y else 1 := by
      split_ifs with h
      · subst j; simp
      · simp [h, hp]
    simp_rw [q]
    simp
  let I := Fin (2*m)
  have orbit (H : I → I → ℝ) (i j u v : I) (hij : i ≠ j) (huv : u ≠ v) :
      (∑ π : Equiv.Perm I, H (π i) (π j)) = ∑ π : Equiv.Perm I, H (π u) (π v) := by
    let s := Equiv.swap i u
    have hs : s i = u := Equiv.swap_apply_left _ _
    have hsj : s j ≠ u := fun h => hij (s.injective (hs.trans h.symm))
    let t := s.trans (Equiv.swap (s j) v)
    have ht1 : t i = u := by simp [t, hs, Equiv.swap_apply_of_ne_of_ne hsj.symm huv]
    have ht2 : t j = v := by simp [t]
    let e : Equiv.Perm I ≃ Equiv.Perm I :=
      ⟨fun π => t.trans π, fun π => t.symm.trans π, by intro π; ext; simp,
       by intro π; ext; simp⟩
    simpa [e, ht1, ht2] using
      ((e.sum_comp (fun π : Equiv.Perm I => H (π i) (π j))).symm)
  have permMean (H : I → I → ℝ) (hd : ∀ i, H i i = 0)
      (i j : I) (hij : i ≠ j) :
      (∑ π : Equiv.Perm I, H (π i) (π j)) * ((2*m : ℕ) : ℝ) * (((2*m : ℕ) : ℝ)-1) =
        ((2*m).factorial : ℝ) * ∑ u, ∑ v, H u v := by
    let P := ∑ π : Equiv.Perm I, H (π i) (π j)
    have h (u v : I) : (∑ π : Equiv.Perm I, H (π u) (π v)) = if u = v then 0 else P := by
      split_ifs with huv
      · subst v; simp [hd]
      · exact (orbit H i j u v hij huv).symm
    have total (π : Equiv.Perm I) : (∑ u, ∑ v, H (π u) (π v)) = ∑ u, ∑ v, H u v := by
      simp_rw [Equiv.sum_comp π (H _)]
      exact Equiv.sum_comp π (fun u : I => ∑ v, H u v)
    have row (u : I) : (∑ v : I, if u = v then 0 else P) = (((2*m : ℕ) : ℝ)-1)*P := by
      have h' (v : I) : (if u = v then 0 else P) = P - (if u = v then P else 0) := by
        split_ifs <;> simp
      simp_rw [h']
      simp [Finset.sum_sub_distrib, I]
      <;> ring
    have e : (∑ u, ∑ v, ∑ π : Equiv.Perm I, H (π u) (π v)) =
        ∑ π : Equiv.Perm I, ∑ u, ∑ v, H (π u) (π v) := by
      conv_lhs => enter [2,u]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [h, row, total] at e
    simp [I, Fintype.card_perm] at e
    dsimp [P] at *
    push_cast
    linear_combination e
  let p (u : I) := transProb pX w a (D u)
  let d (u : I) (y : X) := dot (g (f (D u)) a) (f y)
  let L (u : I) := ∑ y, p u y * d u y
  let Q (u v : I) := ∑ y, p v y * d u y ^ 2
  let H (u v : I) := if u = v then 0 else Q u v - 2 * L u
  have mass (r : Fin m → X → ℝ) (hr : ∀ i, ∑ y, r i y = 1) :
      (∑ V : Fin m → X, ∏ j, r j (V j)) = 1 := by rw [← Fintype.prod_sum]; simp [hr]
  have one (r s : Fin m → X → ℝ) (hr : ∀ i, ∑ y, r i y = 1)
      (hs : ∀ i, ∑ y, s i y = 1) (i : Fin m) (d' : X → ℝ) :
      (∑ U : Fin m → X, ∑ V : Fin m → X,
        ((∏ j, r j (U j)) * ∏ j, s j (V j)) * (d' (V i)^2 - 2*d' (U i))) =
      (∑ y, s i y * d' y ^ 2) - 2 * ∑ y, r i y * d' y := by
    have h (U V : Fin m → X) :
        ((∏ j, r j (U j)) * ∏ j, s j (V j)) * (d' (V i)^2 - 2*d' (U i)) =
        (∏ j, r j (U j)) * ((∏ j, s j (V j)) * d' (V i)^2) -
        (2*((∏ j, r j (U j))*d' (U i))) * ∏ j, s j (V j) := by ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, mass s hs, mul_one,
      integrate s hs i (fun y => d' y ^ 2), ← Finset.sum_mul, mass r hr, one_mul,
      ← Finset.mul_sum, integrate r hr i d']
  have hpair (π : Equiv.Perm I) (i : Fin m) : (pairIdx π i).1 ≠ (pairIdx π i).2 := by
    intro h
    have h' := congrArg Fin.val (π.injective h)
    dsimp at h'
    omega
  have inner (π : Equiv.Perm I) :
      (∑ U : Fin m → X, ∑ V : Fin m → X,
        (∏ i, p (pairIdx π i).1 (U i) * p (pairIdx π i).2 (V i)) *
        empRiskS f g a (fun i => (D (pairIdx π i).1,U i,V i))) =
      (1/(m:ℝ)) * ∑ i, H (pairIdx π i).1 (pairIdx π i).2 := by
    simp only [empRiskS, tupleLoss, Finset.prod_mul_distrib]
    simp_rw [mul_left_comm _ (1/(m:ℝ)), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    conv_lhs => enter [2,U]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [H, hpair, Q, L, d] using
      one (fun j => p (pairIdx π j).1) (fun j => p (pairIdx π j).2)
        (fun j => ht _) (fun j => ht _) i (d (pairIdx π i).1)
  let n : ℝ := ((2*m : ℕ) : ℝ)
  have hn : 1 < n := by dsimp [n]; push_cast; exact_mod_cast (show 1 < 2*m by omega)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have fp : 0 < ((2*m).factorial : ℝ) := by positivity
  have slot (i : Fin m) :
      (∑ π : Equiv.Perm I, H (pairIdx π i).1 (pairIdx π i).2) =
      ((2*m).factorial : ℝ) * (∑ u, ∑ v, H u v) / (n*(n-1)) := by
    apply (eq_div_iff (mul_pos (by linarith) (by linarith) : 0 < n*(n-1)).ne').2
    rw [← mul_assoc]
    apply permMean H (by simp [H])
    intro he
    have := congrArg Fin.val he
    dsimp at this
    omega
  have rowL (u : I) : (∑ v : I, if u = v then 0 else 2*L u) = (n-1)*(2*L u) := by
    have e (v : I) : (if u = v then 0 else 2*L u) = 2*L u - (if u = v then 2*L u else 0) := by
      split_ifs <;> simp
    simp_rw [e]
    simp [Finset.sum_sub_distrib, I, n] <;> ring
  have totalH : (∑ u, ∑ v, H u v) =
      (∑ u, ∑ v, if u = v then 0 else Q u v) - ((n-1)*2) * ∑ u, L u := by
    have e (u v : I) : H u v = (if u = v then 0 else Q u v) - (if u = v then 0 else 2 * L u) := by
      by_cases h : u = v <;> simp [H, h]
    simp_rw [e, Finset.sum_sub_distrib, rowL, ← mul_assoc, ← Finset.mul_sum]
  unfold expEmpRiskS
  change 1 / _ * (∑ π : Equiv.Perm I, ∑ U : Fin m → X, ∑ V : Fin m → X, (∏ i, p (pairIdx π i).1 (U i) * p (pairIdx π i).2 (V i)) * empRiskS f g a (fun i => (D (pairIdx π i).1,U i,V i))) = _
  simp_rw [inner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [slot]
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [totalH]
  change _ = -2 * ((1 / n) * ∑ u, L u) + (1 / (n*(n-1))) * ∑ u, ∑ v, if u = v then 0 else Q u v
  field_simp [mp.ne', fp.ne', (by linarith : n ≠ 0), (by linarith : n-1 ≠ 0)]
  <;> ring

end JEPAGeneralization
