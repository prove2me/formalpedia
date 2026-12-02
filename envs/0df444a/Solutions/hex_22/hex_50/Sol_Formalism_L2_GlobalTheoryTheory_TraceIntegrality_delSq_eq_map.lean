-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.delSq_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:49:02.694268+00:00
-- url     : https://prove2.me/submissions/f78e9689-ca0e-4369-9520-8bc65f08c55b

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality
private theorem rowDiv_colEmb {R : Type} [CommRing R] {r n : ℕ}
    (a b : Fin r) (k : ℕ) (f : MvPolynomial (Fin r × Fin n) R) :
    rename (colEmb r n) (rowDiv R a b k f) =
      rowDiv R a b k (rename (colEmb r n) f) := by
  have hh : (Polynomial.mapAlgHom (rename (colEmb r n) :
      MvPolynomial (Fin r × Fin n) R →ₐ[R] _)).comp (rowGen R a b) =
      (rowGen R a b).comp (rename (colEmb r n)) := by
    apply MvPolynomial.algHom_ext
    intro v
    by_cases hv : v.1 = b <;> simp [rowGen, colEmb, hv]
  have hv := congrArg (fun F : MvPolynomial (Fin r × Fin n) R →ₐ[R]
      Polynomial (MvPolynomial (Fin r × Fin (n + 1)) R) => (F f).coeff k) hh
  simpa [rowDiv] using hv

private theorem lpMinor_colEmb {R : Type} [CommRing R] {r n : ℕ}
    (k : ℕ) (hr : k ≤ r) (hn : k ≤ n) :
    rename (colEmb r n) (lpMinor R k hr hn) =
      lpMinor R k hr (hn.trans (Nat.le_succ n)) := by
  unfold lpMinor
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [colEmb]

private theorem nuNext_castSucc {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (hν : ν (Fin.last n) = 0) (i : Fin n) :
    nuNext (fun s => ν s.castSucc) i = nuNext ν i.castSucc := by
  unfold nuNext
  simp only [Fin.val_castSucc]
  have hbig : i.val + 1 < n + 1 := by omega
  by_cases h : i.val + 1 < n
  · simp only [dif_pos h, dif_pos hbig]
    rfl
  · simp only [dif_neg h, dif_pos hbig]
    have hi : (⟨i.val + 1, hbig⟩ : Fin (n + 1)) = Fin.last n := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [hi, hν]

private theorem hw_colEmb {R : Type} [CommRing R] {r n : ℕ}
    (hr : n + 1 ≤ r) (ν : Fin (n + 1) → ℕ) (hν : ν (Fin.last n) = 0) :
    rename (colEmb r n) (hw R ((Nat.le_succ n).trans hr) (fun s => ν s.castSucc)) =
      hw R hr ν := by
  unfold hw
  rw [map_prod, Fin.prod_univ_castSucc]
  simp only [hν, Nat.zero_sub, pow_zero, mul_one]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_pow, lpMinor_colEmb, nuNext_castSucc ν hν i]
  rfl

private theorem applyWord_colEmb {R : Type} [CommRing R] {r n : ℕ}
    (w : List (Fin r × Fin r × ℕ)) (f : MvPolynomial (Fin r × Fin n) R) :
    rename (colEmb r n) (applyWord R w f) =
      applyWord R w (rename (colEmb r n) f) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [applyWord, List.foldr_cons] using
      (rowDiv_colEmb a.1 a.2.1 a.2.2 (applyWord R w f)).trans
        (congrArg (rowDiv R a.1 a.2.1 a.2.2) ih)

theorem solution (R : Type) [CommRing R] {n : ℕ} (lam : DomWeight (n + 1)) :
    delSq R (n + 1) lam =
      (weyl R (n + 1) n (Nat.le_succ n) (fun s => lam.natW s.castSucc)).map
        (rename (colEmb (n + 1) n) : MvPolynomial (Fin (n + 1) × Fin n) R →ₐ[R] _).toLinearMap := by
  have hlast : lam.natW (Fin.last n) = 0 := by
    simp [DomWeight.natW, DomWeight.detShift, Fin.last]
  unfold delSq weyl
  rw [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span R)
  apply congrArg Set.range
  funext w
  change applyWord R w (hw R le_rfl lam.natW) =
    rename (colEmb (n + 1) n) (applyWord R w (hw R (Nat.le_succ n) _))
  rw [applyWord_colEmb, hw_colEmb le_rfl lam.natW hlast]

#check solution
#print axioms solution
