-- Prove2me | solution 1 for SmallSecretLWE.Classical.observations_4_2_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:34:33.239932+00:00
-- url     : https://prove2.me/submissions/37fbed68-5f52-4422-8f81-8e44f2c8b0d4

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open scoped Classical
open SmallSecretLWE.Classical

namespace SSL4243

lemma cabs_le {q : ℕ} [NeZero q] (x : ZMod q) (y : ℤ) (h : ((y : ℤ) : ZMod q) = x) :
    cabs x ≤ |(y : ℝ)| := by
  unfold cabs
  have h1 : x.valMinAbs.natAbs ≤ y.natAbs :=
    ZMod.natAbs_min_of_le_div_two q x.valMinAbs y (by rw [ZMod.coe_valMinAbs, h])
      (ZMod.natAbs_valMinAbs_le x)
  rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h1

lemma cabs_add {q : ℕ} [NeZero q] (a b : ZMod q) : cabs (a + b) ≤ cabs a + cabs b := by
  refine (cabs_le (a + b) (a.valMinAbs + b.valMinAbs) (by simp [ZMod.coe_valMinAbs])).trans ?_
  push_cast
  exact abs_add_le _ _

lemma cabs_zero {q : ℕ} : cabs (0 : ZMod q) = 0 := by simp [cabs, ZMod.valMinAbs_zero]

lemma cabs_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    cabs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cabs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cabs_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cabs_add _ _).trans (by linarith)

lemma cabs_sgn {q : ℕ} [NeZero q] (b : Bool) : cabs (sgn b : ZMod q) ≤ 1 := by
  cases b
  · refine (cabs_le _ (-1) (by simp [sgn])).trans (by simp)
  · refine (cabs_le _ 1 (by simp [sgn])).trans (by simp)

lemma telescope {G : Type*} [AddCommGroup G] : ∀ (T : ℕ) (w : Fin (T + 1) → G),
    ∑ r : Fin T, (w r.succ - w r.castSucc) = w (Fin.last T) - w 0
  | 0, w => by simp
  | T + 1, w => by
    rw [Fin.sum_univ_castSucc]
    have := telescope T (fun i => w i.castSucc)
    have e : ∀ i : Fin T, w i.castSucc.succ - w i.castSucc.castSucc =
        w i.succ.castSucc - w i.castSucc.castSucc := fun i => by rw [Fin.succ_castSucc]
    rw [Finset.sum_congr rfl (fun i _ => e i), this, Fin.succ_last, Fin.castSucc_zero]
    abel

end SSL4243

open SSL4243 in
theorem solution {m n q : ℕ} [NeZero q] (k l : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (hA : HasKSparseRows k A)
    (hl₁ : (k + 1) / 2 ≤ l) (hl₂ : l ≤ n) (T : ℕ) (u₀ : KVert n q l) (p : Fin T → KEdge A l)
    (hp : (kikuchi A l).IsWalk u₀ p) :
    l1 (constrC p) ≤ T ∧
    A.transpose.mulVec (constrC p) =
      ((kikuchi A l).walkVtx u₀ p (Fin.last T)).val - u₀.val := by
  constructor
  · unfold l1 constrC
    calc ∑ i, cabs (∑ r, if (p r).1.1 = i then (sgn (p r).1.2.1 : ZMod q) else 0)
        ≤ ∑ i, ∑ r, cabs (if (p r).1.1 = i then (sgn (p r).1.2.1 : ZMod q) else 0) :=
          Finset.sum_le_sum fun i _ => cabs_sum _ _
      _ = ∑ r, ∑ i, cabs (if (p r).1.1 = i then (sgn (p r).1.2.1 : ZMod q) else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin T, cabs (sgn (p r).1.2.1 : ZMod q) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (p r).1.1]
          · simp
          · intro b _ hb; rw [if_neg (Ne.symm hb), cabs_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ _r : Fin T, (1 : ℝ) := Finset.sum_le_sum fun r _ => cabs_sgn _
      _ = T := by simp
  · -- each step adds `σ a_i`
    have hstep : ∀ r : Fin T, ((kikuchi A l).walkVtx u₀ p r.succ).val =
        ((kikuchi A l).walkVtx u₀ p r.castSucc).val + (sgn (p r).1.2.1 : ZMod q) • A (p r).1.1 := by
      intro r
      have h1 : (kikuchi A l).walkVtx u₀ p r.succ = kHead (p r) := by
        simp [MultiDigraph.walkVtx, kikuchi]
      rw [h1, ← hp r]
      rfl
    have htel := telescope T (fun i => ((kikuchi A l).walkVtx u₀ p i).val)
    simp only [hstep, add_sub_cancel_left] at htel
    have h0 : ((kikuchi A l).walkVtx u₀ p 0).val = u₀.val := by simp [MultiDigraph.walkVtx]
    rw [h0] at htel
    rw [← htel]
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, constrC, Finset.mul_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (p r).1.1]
    · simp [mul_comm]
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
