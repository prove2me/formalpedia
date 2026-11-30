-- Prove2me | solution 1 for PvsNP.CofactorSignatureRank.card_residuals_of_identity_minor
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T17:03:51.206114+00:00
-- url     : https://prove2.me/submissions/4f02f89b-8492-4e2a-80e6-47fa903dd79a

import Mathlib

set_option autoImplicit false

namespace CofactorIdentityMinorProof

/-- If an observable high-coefficient signature varies affinely with the
fixed prefix, an identity submatrix gives independently detectable prefix
coordinates. The output objects may already be quotient classes. -/
theorem card_residuals_of_identity_minor
    {R Left Right Residual : Type} [Ring R] [Fintype R] [Fintype Left]
    (residual : (Left → R) → Residual) (read : Residual → Right → R)
    (constant : Right → R) (matrix : Left → Right → R)
    (signature : ∀ a j, read (residual a) j = constant j + ∑ i : Left, a i * matrix i j)
    (r : ℕ) (rows : Fin r ↪ Left) (columns : Fin r ↪ Right)
    (minor : ∀ i j : Fin r, matrix (rows i) (columns j) = if i = j then 1 else 0) :
    (Fintype.card R)^r ≤ Nat.card (Set.range residual) := by
  classical
  let sparse (x : Fin r → R) : Left → R := Function.extend rows x (fun _ => 0)
  have active (x : Fin r → R) (i : Fin r) : sparse x (rows i) = x i :=
    rows.injective.extend_apply x (fun _ => 0) i
  have inactive (x : Fin r → R) (i : Left) (outside : i ∉ (Finset.univ.map rows)) :
      sparse x i = 0 := by
    apply Function.extend_apply' (f := (rows : Fin r → Left)) x (fun _ => 0) i
    rintro ⟨j, rfl⟩
    exact outside (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have select (x : Fin r → R) (j : Fin r) :
      read (residual (sparse x)) (columns j) = constant (columns j) + x j := by
    rw [signature]
    congr 1
    calc
      _ = ∑ i ∈ Finset.univ.map rows, sparse x i * matrix i (columns j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ outside
        rw [inactive x i outside, zero_mul]
      _ = ∑ i : Fin r, x i * (if i = j then 1 else 0) := by
        rw [Finset.sum_map]
        simp only [active, minor]
      _ = _ := by simp [mul_ite]
  let encode (x : Fin r → R) : Set.range residual := ⟨residual (sparse x), ⟨sparse x,rfl⟩⟩
  have injective : Function.Injective encode := by
    intro a b same
    have objects := congrArg Subtype.val same
    have sameValue : residual (sparse a) = residual (sparse b) := objects
    funext i
    have step := congrArg (fun v => read v (columns i)) sameValue
    rw [select, select] at step
    exact add_left_cancel step
  calc
    _ = Nat.card (Fin r → R) := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.card_le_card_of_injective encode injective

end CofactorIdentityMinorProof


theorem solution {R Left Right Residual : Type} [Ring R] [Fintype R] [Fintype Left]
    (residual : (Left → R) → Residual) (read : Residual → Right → R)
    (constant : Right → R) (matrix : Left → Right → R)
    (signature : ∀ a j, read (residual a) j = constant j + ∑ i : Left, a i * matrix i j)
    (r : ℕ) (rows : Fin r ↪ Left) (columns : Fin r ↪ Right)
    (minor : ∀ i j : Fin r, matrix (rows i) (columns j) = if i = j then 1 else 0) :
    (Fintype.card R)^r ≤ Nat.card (Set.range residual) :=
  CofactorIdentityMinorProof.card_residuals_of_identity_minor
    residual read constant matrix signature r rows columns minor
