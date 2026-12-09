-- Prove2me | solution 1 for TernaryCapSetCore.perron_cone_iteration
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:03:35.792067+00:00
-- url     : https://prove2.me/submissions/7e6f1d5c-69e0-4e85-be58-7b90f2fd878e

import Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1

open TernaryCapSetCore

theorem solution {n : Nat} (M : Fin n → Fin n → Int) (lam : Int) (v : Fin n → Int)
    (hM : ∀ i j, 0 ≤ M i j) (hlam : 0 ≤ lam)
    (hstep : ∀ i, lam * v i ≤ matVec M v i) :
    ∀ (k : Nat) (i : Fin n), ipow lam k * v i ≤ matPowVec M k v i := by
  have hmono : ∀ (u w : Fin n → Int), (∀ j, u j ≤ w j) → ∀ i, matVec M u i ≤ matVec M w i := by
    have hle : ∀ {r : Nat} (f g : Fin r → Int), (∀ j, f j ≤ g j) → sumFin f ≤ sumFin g := by
      intro r; induction r with
      | zero => intro f g _; unfold sumFin; omega
      | succ r ih =>
        intro f g hfg; unfold sumFin
        have h1 := ih (fun j => f j.castSucc) (fun j => g j.castSucc) (fun j => hfg j.castSucc)
        have h2 := hfg (Fin.last r); omega
    intro u w huw i
    unfold matVec
    apply hle
    intro j
    have hd : 0 ≤ M i j * (w j - u j) := Int.mul_nonneg (hM i j) (by have := huw j; omega)
    rw [Int.mul_sub] at hd; omega
  have hscale : ∀ (c : Int) (u : Fin n → Int) (i : Fin n),
      matVec M (fun j => c * u j) i = c * matVec M u i := by
    have hmul : ∀ {r : Nat} (c : Int) (f : Fin r → Int), sumFin (fun j => c * f j) = c * sumFin f := by
      intro r; induction r with
      | zero => intro c _; unfold sumFin; exact (Int.mul_zero c).symm
      | succ r ih => intro c f; unfold sumFin; rw [ih c (fun j => f j.castSucc), Int.mul_add]
    intro c u i
    unfold matVec
    rw [← hmul]
    congr 1; funext j
    calc M i j * (c * u j) = (M i j * c) * u j := (Int.mul_assoc _ _ _).symm
      _ = (c * M i j) * u j := by rw [Int.mul_comm (M i j) c]
      _ = c * (M i j * u j) := Int.mul_assoc _ _ _
  have hipow_nn : ∀ k : Nat, 0 ≤ ipow lam k := by
    intro k; induction k with
    | zero => unfold ipow; omega
    | succ k ih => unfold ipow; exact Int.mul_nonneg hlam ih
  intro k
  induction k with
  | zero =>
    intro i; unfold ipow matPowVec; rw [Int.one_mul]; omega
  | succ k ih =>
    intro i
    change (lam * ipow lam k) * v i ≤ matVec M (matPowVec M k v) i
    have h1 : matVec M (fun j => ipow lam k * v j) i ≤ matVec M (matPowVec M k v) i :=
      hmono _ _ ih i
    rw [hscale] at h1
    have h2 : ipow lam k * (lam * v i) ≤ ipow lam k * matVec M v i := by
      have hd : 0 ≤ ipow lam k * (matVec M v i - lam * v i) :=
        Int.mul_nonneg (hipow_nn k) (by have := hstep i; omega)
      rw [Int.mul_sub] at hd; omega
    have h3 : (lam * ipow lam k) * v i = ipow lam k * (lam * v i) := by
      calc (lam * ipow lam k) * v i = (ipow lam k * lam) * v i := by rw [Int.mul_comm lam]
        _ = ipow lam k * (lam * v i) := Int.mul_assoc _ _ _
    omega
