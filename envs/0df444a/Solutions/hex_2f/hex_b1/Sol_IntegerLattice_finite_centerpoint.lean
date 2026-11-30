-- Prove2me | solution 1 for IntegerLattice.finite_centerpoint
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:46:16.161169+00:00
-- url     : https://prove2.me/submissions/787d43c5-32a9-450b-9c32-d43d84389fca

import Mathlib

/-! Finite integer centerpoints for a separation query. The parity argument for
the integer Helly number specializes the centerpoint bound of Basu and Oertel,
"Centerpoints: a link between optimization and convex geometry" (2017).
The hypotheses only require closure under same-parity midpoints. -/

open Finset Function

namespace IntegerCenterpoint
noncomputable section

private def Compatible {X ι : Type} (S : Finset X) (v : ι → X → ℚ)
    (orig h : ι → Finset X) : Prop :=
  (∀ i, h i ⊆ orig i) ∧
  (∀ i, ∀ x ∈ h i, ∀ y ∈ S, v i x ≤ v i y → y ∈ h i) ∧
  ∀ x ∈ S, ∃ i, x ∈ h i

private theorem sparseCover {X ι C : Type} [Fintype ι] [Fintype C] (S : Finset X)
    (color : X → C) (v : ι → X → ℚ) (orig : ι → Finset X)
    (sub : ∀ i, orig i ⊆ S) (upper : ∀ i, ∀ x ∈ orig i, ∀ y ∈ S, v i x ≤ v i y → y ∈ orig i)
    (cov : ∀ x ∈ S, ∃ i, x ∈ orig i)
    (mid : ∀ x ∈ S, ∀ y ∈ S, color x = color y →
      ∃ z ∈ S, ∀ i, 2*v i z = v i x+v i y) :
    ∃ A : Finset ι, A.card ≤ Fintype.card C ∧ ∀ x ∈ S, ∃ i ∈ A, x ∈ orig i := by
  classical
  let attainable := fun n : ℕ => ∃ h : ι → Finset X, Compatible S v orig h ∧ (∑ i, (h i).card)=n
  have inhabited : ∃ n, attainable n := ⟨_,orig,⟨fun _ => Finset.Subset.rfl,upper,cov⟩,rfl⟩
  obtain ⟨h,gh,hmass⟩ := Nat.find_spec inhabited
  obtain ⟨hs,hu,hc⟩ := gh
  have witness (i : ι) (hn : (h i).Nonempty) :
      ∃ x∈h i, (∀ y∈h i, v i x ≤ v i y) ∧ ∀ j, j≠i → x ∉ h j := by
    obtain ⟨m,hmi,hmin⟩ := (h i).exists_min_image (v i) hn
    by_contra absent
    let R := (h i).filter (fun x => v i m < v i x)
    let t := update h i R
    have hsub : R ⊆ h i := Finset.filter_subset _ _
    have remove : R.card < (h i).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun e => by
        have hm : m∈R := e.symm ▸ hmi
        exact (lt_irrefl _) (Finset.mem_filter.mp hm).2⟩
    have ht : Compatible S v orig t := by
      refine ⟨?_,?_,?_⟩
      · intro j
        by_cases a : j=i
        · subst j; simpa [t] using hsub.trans (hs i)
        · simpa [t,a] using hs j
      · intro j x hx y hy hxy
        by_cases a : j=i
        · subst j
          have hx' : x∈R := by simpa [t] using hx
          obtain ⟨hx',hl⟩ := Finset.mem_filter.mp hx'
          have hy' := hu i x hx' y hy hxy
          simpa [t,R] using (show y ∈ (h i).filter (fun z => v i m < v i z) from
            Finset.mem_filter.mpr ⟨hy',hl.trans_le hxy⟩)
        · simp only [t,update_of_ne a] at hx ⊢
          exact hu j x hx y hy hxy
      · intro x hx
        obtain ⟨j,hj⟩ := hc x hx
        by_cases a : j=i
        · subst j
          by_cases inR : x∈R
          · exact ⟨i,by simpa [t] using inR⟩
          · have heq : v i x = v i m := le_antisymm
              (le_of_not_gt (fun h => inR (Finset.mem_filter.mpr ⟨hj,h⟩))) (hmin x hj)
            have other : ∃ j, j≠i ∧ x∈h j := by
              by_contra honly
              apply absent
              exact ⟨x,hj,fun y hy => heq ▸ hmin y hy,fun j ne hj' => honly ⟨j,ne,hj'⟩⟩
            obtain ⟨j,ne,hj⟩ := other
            exact ⟨j,by simpa [t,ne] using hj⟩
        · exact ⟨j,by simpa [t,a] using hj⟩
    have less : (∑ j, (t j).card) < ∑ j, (h j).card := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases a : j=i
        · subst j; simpa [t] using remove.le
        · simp [t,a]
      · exact ⟨i,Finset.mem_univ _,by simpa [t] using remove⟩
    have hle : Nat.find inhabited ≤ ∑ j,(t j).card := Nat.find_min' inhabited ⟨t,ht,rfl⟩
    omega
  let A := Finset.univ.filter (fun i => (h i).Nonempty)
  have active (i : A) : (h i.val).Nonempty := (Finset.mem_filter.mp i.property).2
  choose f mem least exclusive using fun i : A => witness i.val (active i)
  have inS (i : A) : f i ∈ S := sub i.val (hs i.val (mem i))
  have inj : Injective (fun i : A => color (f i)) := by
    intro i j eq
    by_contra ne
    obtain ⟨z,hz,midpoint⟩ := mid (f i) (inS i) (f j) (inS j) eq
    obtain ⟨k,hk⟩ := hc z hz
    have lt (t : A) (a : k≠t.val) : v k (f t) < v k z :=
      lt_of_not_ge (fun g => exclusive t k a (hu k z hk (f t) (inS t) g))
    have le (t : A) : v k (f t) ≤ v k z := by
      by_cases e : k=t.val
      · subst k; exact least t z hk
      · exact (lt t e).le
    have hmid := midpoint k
    by_cases ek : k=i.val
    · have ej : k≠j.val := fun eb => ne (Subtype.ext (ek.symm.trans eb))
      linarith [le i,lt j ej]
    · linarith [lt i ek,le j]
  refine ⟨A,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ inj
  · intro x hx
    obtain ⟨i,hi⟩ := hc x hx
    exact ⟨i,by simp [A]; exact ⟨x,hi⟩,hs i hi⟩

private abbrev dot {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℤ) := ∑ i, a i * (x i : ℚ)
private def parity {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : Bool := decide (x i % 2=0)

private theorem integerCenter {n : ℕ} (S : Finset (Fin n → ℤ)) (hn : S.Nonempty)
    (closed : ∀ x∈S, ∀ y∈S, (∀ i, x i%2=y i%2) → (fun i => (x i+y i)/2) ∈ S) :
    ∃ x∈S, ∀ (a : Fin n → ℚ) (b : ℚ), b < dot a x →
      S.card ≤ 2^n * (S.filter fun z => b<dot a z).card := by
  classical
  by_contra no
  push_neg at no
  choose a b viol small using fun x : S => no x.val x.property
  let D := fun i : S => S.filter fun z => b i < dot (a i) z
  let v := fun (i : S) (x : Fin n → ℤ) => dot (a i) x
  obtain ⟨A,hA,cover⟩ := sparseCover S parity v D (fun _ => Finset.filter_subset ..)
    (fun i x hx y hy hxy => Finset.mem_filter.mpr ⟨hy,(Finset.mem_filter.mp hx).2.trans_le hxy⟩)
    (fun x hx => ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨hx,viol ⟨x,hx⟩⟩⟩)
    (fun x hx y hy ep => by
      have same (i : Fin n) : x i%2=y i%2 := by
        have hh := congrFun ep i
        by_cases a : x i%2=0 <;> by_cases b : y i%2=0 <;> simp [parity,a,b] at hh <;> omega
      refine ⟨_,closed x hx y hy same,?_⟩
      intro j
      change 2*(∑ i, a j i * (((x i+y i)/2 : ℤ) : ℚ))= _+_
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h : (2:ℤ)*((x i+y i)/2)=x i+y i := by have := same i; omega
      have hq : (2:ℚ)*(((x i+y i)/2:ℤ):ℚ)=(x i:ℚ)+(y i:ℚ) := by exact_mod_cast h
      linear_combination (a j i)*hq)
  have hnA : A.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,_⟩ := cover x hx
    exact ⟨i,hi⟩
  obtain ⟨i,hi,maxi⟩ := A.exists_max_image (fun j => (D j).card) hnA
  have covered : S ⊆ A.biUnion D := by
    intro x hx
    exact Finset.mem_biUnion.mpr (cover x hx)
  have bound := (Finset.card_le_card covered).trans (Finset.card_biUnion_le_card_mul A D (D i).card maxi)
  have ncol : A.card ≤ 2^n := by simpa [Fintype.card_fun] using hA
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right _ ncol))) (small i)

end
end IntegerCenterpoint

theorem solution {n : ℕ} (S : Finset (Fin n → ℤ)) (hn : S.Nonempty)
    (closed : ∀ x∈S, ∀ y∈S, (∀ i, x i%2=y i%2) → (fun i => (x i+y i)/2) ∈ S) :
    ∃ x∈S, ∀ (a : Fin n → ℚ) (b : ℚ), b < ∑ i, a i*(x i : ℚ) →
      S.card ≤ 2^n * (S.filter fun z => b < ∑ i, a i*(z i : ℚ)).card := by
  exact IntegerCenterpoint.integerCenter S hn closed
