-- Prove2me | solution 1 for P09BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:26:38.22788+00:00
-- url     : https://prove2.me/submissions/78d9541a-398e-44de-b450-6287e91e0d50

import Definitions.hex_bc.hex_29.Def_P09BResult
import Mathlib.Data.Fintype.EquivFin
namespace RankPullback
open Finset
variable {n m : ℕ} (A : Bits n →ₗ[F] Bits m)
private theorem ready (k : ℕ) : consumed A k ≤ m ∧ Ready A k (consumed A k) := by
  classical
  let S := (range (m+1)).filter (Ready A k)
  have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,fun i h => (Nat.not_lt_zero _ h).elim⟩⟩
  obtain ⟨d,hd,e⟩ := S.exists_mem_eq_sup ne id
  change consumed A k = d at e
  rw [e];obtain ⟨l,h⟩ := mem_filter.mp hd
  exact ⟨Nat.le_of_lt_succ (mem_range.mp l),h⟩
private theorem maxReady {k d : ℕ} (h : d≤m) (u : Ready A k d) : d ≤ consumed A k := by
  classical
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),u⟩)
private theorem stepReady (k : ℕ) : consumed A k ≤ consumed A (k+1) := by
  apply maxReady A (ready A k).1
  intro i hi x
  have e : front k (front (k+1) x) = front k x := by
    funext j;by_cases h : j.val<k
    · simp [front,h,not_lt_of_ge h.le]
    · simp [front,h]
  rw [← (ready A k).2 i hi (front (k+1) x),e,(ready A k).2 i hi x]
private theorem allReady : consumed A n = m := by
  refine le_antisymm (ready A n).1 (maxReady A le_rfl ?_)
  intro i _ x
  have e : front n x = x := by funext j;simp [front,j.isLt]
  rw [e]

private theorem cardBound (W r k : ℕ) (h : Module.finrank F (residual A k).range ≤ r) :
    Nonempty ((Fin W × (residual A k).range) ↪ Fin (W*2^r)) := by
  classical
  letI : Fintype (residual A k).range := LinearMap.fintypeRange _
  refine ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ?_)⟩
  rw [Fintype.card_prod,Fintype.card_fin,
    Module.card_eq_pow_finrank (K:=F) (V:=(residual A k).range),show Fintype.card F=2 by decide]
  exact Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide) h)

private theorem advance {W : ℕ} (s : ℕ → Bits m → Fin W)
    (step : ∀ (i : Fin m) x y, s i.val x=s i.val y → x i=y i → s (i.val+1) x=s (i.val+1) y)
    (x y : Bits m) {a b : ℕ} (ab : a≤b) (bm : b≤m) (e : s a x=s a y)
    (h : ∀ i : Fin m, a ≤ i.val → i.val < b → x i=y i) : s b x=s b y := by
  induction b with
  | zero => have : a=0 := by omega
            subst a;exact e
  | succ b ih =>
    by_cases w : a=b+1
    · subst a;exact e
    exact step ⟨b,by omega⟩ x y (ih (by omega) (by omega) (fun i l u => h i l (by omega)))
      (h ⟨b,by omega⟩ (by simp;omega) (by simp))

private theorem rebase (i : Fin n) (x y : Bits n) (e : residual A i.val x=residual A i.val y)
    (bit : x i=y i) : ∀ j : Fin m, consumed A i.val ≤ j.val →
      A (front (i.val+1) x) j = A (front (i.val+1) y) j := by
  intro j hj
  have c := congrFun e j
  simp [residual,back,not_lt_of_ge hj] at c
  have d : front (i.val+1) x + front i.val y = front (i.val+1) y + front i.val x := by
    funext l
    rcases lt_trichotomy l.val i.val with w|w|w
    · have lt : l < i := w
      simp [front,lt,lt.le,add_comm]
    · have : l=i := Fin.ext w
      subst l;simp [front,bit]
    · have lt : i < l := w
      simp [front,not_le.mpr lt,not_lt.mpr lt.le]
  have t := congrArg (fun p => A p j) d
  simp only [map_add,Pi.add_apply] at t
  rw [c] at t
  exact add_right_cancel t

private theorem lift : Transfer := by
  classical
  rintro n m W r A c f ⟨s,h0,hs,hf⟩ rank
  let enc (k : ℕ) (hk : k ≤ n) := (cardBound A W r k (rank k hk)).some
  let z := fun x => A x + c
  let pair (k) (x : Bits n) : Fin W × (residual A k).range :=
    (s (consumed A k) (z x),⟨residual A k x,⟨x,rfl⟩⟩)
  let u (k : ℕ) (x : Bits n) := enc (min k n) (min_le_right ..) (pair (min k n) x)
  have U (k) (hk : k≤n) (x y : Bits n) : u k x=u k y ↔ pair k x=pair k y := by
    unfold u
    rw [EmbeddingLike.apply_eq_iff_eq]
    exact congrArg (fun t => pair t x = pair t y) (min_eq_left hk) |>.to_iff
  refine ⟨u,?_,?_,?_⟩
  · intro x y
    rw [U 0 (Nat.zero_le n)]
    have zero (x : Bits n) : front 0 x = 0 := by funext i;simp [front]
    refine Prod.ext (advance s hs (z x) (z y) (Nat.zero_le _) (ready A 0).1 (h0 _ _) ?_) ?_
    · intro j _ hj;unfold z;rw [Pi.add_apply,Pi.add_apply,←(ready A 0).2 j hj x,←(ready A 0).2 j hj y,zero,zero]
    · apply Subtype.ext;change residual A 0 x=residual A 0 y;simp [residual,zero]
  · intro i x y eq bit
    rw [U _ i.isLt.le] at eq;rw [U _ i.isLt]
    have prior := congrArg Prod.fst eq
    have ev : residual A i.val x=residual A i.val y := congrArg Subtype.val (congrArg Prod.snd eq)
    have changeAt := rebase A i x y ev bit
    refine Prod.ext (advance s hs (z x) (z y) (stepReady A _) (ready A _).1 prior ?_) ?_
    · intro j hj upper;unfold z;rw [Pi.add_apply,Pi.add_apply,
        ←(ready A (i.val+1)).2 j upper x,←(ready A (i.val+1)).2 j upper y,changeAt j hj]
    · apply Subtype.ext;change residual A (i.val+1) x = residual A (i.val+1) y
      funext j
      by_cases h : j.val < consumed A (i.val+1)
      · simp [residual,back,h]
      · simpa [residual,back,h] using changeAt j ((stepReady A _).trans (le_of_not_gt h))
  · intro x y e;rw [U _ le_rfl] at e
    apply hf
    simpa [pair,allReady,z] using congrArg Prod.fst e
end RankPullback

theorem solution : RankPullback.Transfer := by
  exact RankPullback.lift
