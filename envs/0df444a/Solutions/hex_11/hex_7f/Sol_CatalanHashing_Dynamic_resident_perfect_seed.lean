-- Prove2me | solution 1 for CatalanHashing.Dynamic.resident_perfect_seed
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:37:50.693147+00:00
-- url     : https://prove2.me/submissions/04d1d723-934a-4501-9fbe-6305571701fd

import Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed

open CatalanHashing.Dynamic CatalanHashing.Dynamic.ResidentSeed Polynomial
open scoped Polynomial

namespace PerfectSeed

private theorem poly_spec {K : Type} [Field K] (xs : List K) :
    keyPoly xs ≠ 0 ∧ (keyPoly xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [keyPoly]
  | cons a xs ih =>
    have h1 : (X * keyPoly xs).natDegree = xs.length+1 := by simp [ih.1,ih.2]
    have lt : (C a).natDegree < (X * keyPoly xs).natDegree := by simp [h1]
    have h := natDegree_add_eq_right_of_natDegree_lt lt
    refine ⟨?_,by simpa [keyPoly,h,h1]⟩
    intro hz
    change C a + X * keyPoly xs = 0 at hz
    rw [hz,natDegree_zero,h1] at h
    omega

private theorem poly_inj {K : Type} [Field K] : Function.Injective (keyPoly (K:=K)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have l := congrArg Polynomial.natDegree h
    simpa [poly_spec] using l.symm
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have l := congrArg Polynomial.natDegree h
      simp [poly_spec] at l
    | cons b ys =>
      change C a + X * keyPoly xs = C b + X * keyPoly ys at h
      have v := congrArg (fun p => coeff p 0) h
      simp at v
      subst b
      have same := (mul_right_inj' (X_ne_zero (R:=K))).mp (add_left_cancel h)
      rw [ih same]

end PerfectSeed

open PerfectSeed

theorem solution {w n : ℕ} (hw : 0 < w) (s : Finset (Key w))
    (len : ∀ k ∈ s, k.val.length ≤ n) (room : s.card*s.card*n < 2^w) :
    Set.InjOn (fingerprint (seedFor s)) (s : Set (Key w)) := by
  classical
  let K := GaloisField 2 w
  letI : Fintype K := Fintype.ofFinite _
  let e := fieldWord hw
  let p (k : Key w) := keyPoly (k.val.map e)
  have inj : Function.Injective p := by
    intro x y h
    exact Subtype.ext (List.map_injective_iff.mpr e.injective (poly_inj h))
  let bad (xy : Key w × Key w) : Finset K := (p xy.1 - p xy.2).roots.toFinset
  let forbidden := (s ×ˢ s).biUnion bad
  have each (xy : Key w × Key w) (h : xy ∈ s ×ˢ s) : (bad xy).card ≤ n := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simpa [p,poly_spec] using len xy.1 hx) (by simpa [p,poly_spec] using len xy.2 hy)
  have bound : forbidden.card ≤ s.card*s.card*n := by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _ ∈ s ×ˢ s, n := Finset.sum_le_sum each
      _ = _ := by simp
  have size : Fintype.card K = 2^w := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 2 w hw.ne'
  have small : forbidden.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ,size]
    exact bound.trans_lt room
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have ok : Set.InjOn (fingerprint (e.symm z)) (s : Set (Key w)) := by
    intro x hx y hy same
    by_contra ne
    have neq : p x - p y ≠ 0 := sub_ne_zero.mpr (inj.ne ne)
    have ev : (p x).eval z = (p y).eval z := by simpa [fingerprint,hw,e,p] using same
    have root : z ∈ bad (x,y) := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots neq).mpr
      (by simp [Polynomial.IsRoot,ev]))
    exact hz (Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,root⟩)
  have ex : ∃ seed, Set.InjOn (fingerprint seed) (s : Set (Key w)) := ⟨_,ok⟩
  simpa only [seedFor,dif_pos ex] using ex.choose_spec
