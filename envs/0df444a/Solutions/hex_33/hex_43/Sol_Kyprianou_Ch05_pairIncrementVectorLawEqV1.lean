-- Prove2me | solution 1 for Kyprianou.Ch05.pairIncrementVectorLawEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:16:41.943886+00:00
-- url     : https://prove2.me/submissions/a2a727f2-4aee-4634-811a-4d6ef7191b1f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hsX : ∀ s t : NNReal, P.map (fun w => X (s+t) w - X s w) = P.map (X t))
    (hsY : ∀ s t : NNReal, Q.map (fun w => Y (s+t) w - Y s w) = Q.map (Y t))
    (hiX : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => X (t i.succ) w - X (t i.castSucc) w) P)
    (hiY : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => Y (t i.succ) w - Y (t i.castSucc) w) Q)
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (t : ℕ → NNReal) (ht : Monotone t) (n : ℕ) :
    P.map (fun w => fun i : Fin n => X (t (i.val+1)) w - X (t i.val) w) =
    Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w - Y (t i.val) w) := by
  let U (i : Fin n) := fun w => X (t (i.val+1)) w - X (t i.val) w
  let V (i : Fin n) := fun w => Y (t (i.val+1)) w - Y (t i.val) w
  have hU (i : Fin n) : AEMeasurable (U i) P := (hX _).sub (hX _)
  have hV (i : Fin n) : AEMeasurable (V i) Q := (hY _).sub (hY _)
  have hu : iIndepFun U P := hiX n (fun k => t k.val) (fun i j hij => ht hij)
  have hv : iIndepFun V Q := hiY n (fun k => t k.val) (fun i j hij => ht hij)
  change P.map (fun w i => U i w) = Q.map (fun w i => V i w)
  rw [iIndepFun.map_fun_eq_pi_map hU hu, iIndepFun.map_fun_eq_pi_map hV hv]
  congr 1
  funext i
  have hh : t i.val + (t (i.val+1)-t i.val) = t (i.val+1) :=
    add_tsub_cancel_of_le (ht (Nat.le_succ i.val))
  have h1 := hsX (t i.val) (t (i.val+1)-t i.val)
  have h2 := hsY (t i.val) (t (i.val+1)-t i.val)
  rw [hh] at h1 h2
  exact h1.trans ((hLaw _).trans h2.symm)

