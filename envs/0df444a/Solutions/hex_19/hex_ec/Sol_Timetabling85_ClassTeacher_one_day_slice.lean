-- Prove2me | solution 1 for Timetabling85.ClassTeacher.one_day_slice
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:02:29.234325+00:00
-- url     : https://prove2.me/submissions/499706ab-f05c-4a8e-8227-62df44de047c

import Definitions.hex_61.hex_fa.Def_Timetabling85_ClassTeacher_Problems
import Mathlib
import Definitions.hex_d0.hex_03.Def_CombOpt_Circulation_IsSolution38
import Definitions.hex_0b.hex_24.Def_CombOpt_Circulation_delta
import Definitions.hex_f3.hex_da.Def_CombOpt_Circulation_IsIntegralVector

open Finset CombOpt.Circulation
namespace GaleConstruction
noncomputable section
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Trim a nonnegative vector to any smaller prescribed total, without division. -/
private theorem trim {I : Type*} [DecidableEq I] (S : Finset I) (a : I → K) (ha : ∀ i, 0 ≤ a i)
    (t : K) (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ S, a i) :
    ∃ b : I → K, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧ ∑ i ∈ S, b i = t := by
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨0, fun i => ⟨le_rfl, ha i⟩, by simpa using le_antisymm (by simpa using hs) ht |>.symm⟩
  | @insert k S hk ih =>
    rw [sum_insert hk] at hs
    let d := min t (a k)
    have hd : 0 ≤ d := le_min ht (ha k)
    have h₁ : 0 ≤ t - d := sub_nonneg.mpr (min_le_left ..)
    have h₂ : t - d ≤ ∑ i ∈ S, a i := by
      dsimp [d]; rcases le_total t (a k) with h|h
      · rw [min_eq_left h, sub_self]; exact sum_nonneg fun i _ => ha i
      · rw [min_eq_right h]; linarith
    obtain ⟨b, hb, he⟩ := ih (t-d) h₁ h₂
    refine ⟨Function.update b k d, fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst i; rw [Function.update_self]; exact ⟨hd, min_le_right ..⟩
      · simpa [hi] using hb i
    · rw [sum_insert hk, Function.update_self, sum_congr rfl (g := b) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hk) ..), he]; ring

/-- Fractional Hall allocation: fill one row against a submodular slack function.
Increasing a site by its minimum remaining slack makes a cut containing it tight. -/
private theorem fill {I : Type*} [Fintype I] [DecidableEq I] (f : Finset I → K)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → K, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K) (S : Finset I) : K :=
  ∑ T ∈ ts, if scope T ⊆ S then c T else 0

private theorem demand_super {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand scope ts c A + demand scope ts c B ≤ demand scope ts c (A ∪ B) + demand scope ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : scope T ⊆ A) : scope T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : scope T ⊆ B) : scope T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : scope T ⊆ A <;> by_cases h₂ : scope T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → K)
    (cuts : ∀ S, demand scope ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : J → I → K,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ scope T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand scope ts c S
    have hcut (S : Finset I) : (if scope T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if scope T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super scope ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub (scope T)
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    obtain ⟨b, hbnd, bsum⟩ := trim (univ : Finset I) a ha (c T) ht (htotal.symm ▸ hcB)
    have hb (i : I) := (hbnd i).1
    have hba (i : I) := (hbnd i).2
    have remcut (S) : demand scope ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : J) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp only [res, if_true]; exact le_antisymm ((hba i).trans_eq (supp i hi)) (hb i)
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

end
end GaleConstruction

namespace GaleConstruction
open Finset CombOpt.Circulation
variable {K V E : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype E] [DecidableEq V]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] in
private theorem sumEnd (p : E → V) (w : E → K) (S : Finset V) :
    (∑ v ∈ S, ∑ e, if p e = v then w e else 0) = ∑ e, if p e ∈ S then w e else 0 := by
  rw [sum_comm]; simp

private theorem construct (G : MultiDigraph V E) (u : E → K) (hu : ∀ e, 0 ≤ u e)
    (b : V → K) (h0 : ∑ v, b v = 0)
    (cuts : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e) :
    ∃ x : E → K, (∀ v, (∑ e, if G.head e = v then x e else 0) -
      (∑ e, if G.tail e = v then x e else 0) = b v) ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e := by
  classical
  let scope (e : E) : Finset V := {G.head e, G.tail e}
  let y (v : V) := (∑ e, if G.head e = v then u e else 0) - b v
  have hc (S : Finset V) : demand scope univ u S ≤ ∑ v ∈ S, y v := by
    simp only [y, sum_sub_distrib, sumEnd, demand]
    have splitSum : (∑ e, if scope e ⊆ S then u e else 0) + (∑ e ∈ delta G Sᶜ, u e) =
        ∑ e, if G.head e ∈ S then u e else 0 := by
      unfold delta; rw [sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro e _
      by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [scope, insert_subset_iff, hh, ht]
    linarith [cuts S]
  obtain ⟨a, hn, hoff, hr, hcol⟩ := allocate scope univ u (fun e _ => hu e) y hc
  have row (e) : ∑ v, a e v = u e := hr e (mem_univ _)
  have col (v) : ∑ e, a e v = y v := by
    apply le_antisymm (hcol v); by_contra! h
    have H := sum_lt_sum (s := (univ : Finset V)) (f := fun v => ∑ e, a e v) (g := y)
      (fun i _ => hcol i) ⟨v, mem_univ _, h⟩
    rw [sum_comm] at H
    simp only [row, y, sum_sub_distrib, sumEnd, mem_univ, if_true, h0, sub_zero] at H
    exact lt_irrefl _ H
  let x (e : E) := a e (G.tail e)
  have ends (e) : ∑ v ∈ scope e, a e v = u e := by
    rw [← row]; exact sum_subset (subset_univ _) fun i _ hi => hoff e (mem_univ _) i hi
  have expr (e v) : a e v = (if G.head e = v then u e else 0) -
      (if G.head e = v then x e else 0) + (if G.tail e = v then x e else 0) := by
    have he := ends e
    by_cases eq : G.head e = G.tail e
    · simp [scope, eq] at he
      by_cases h : G.tail e = v
      · subst v; simp [eq, he]
      · have hz := hoff e (mem_univ _) v (by simp [scope, eq, Ne.symm h]); simp [eq, h, hz]
    · simp [scope, eq] at he
      by_cases h : G.head e = v <;> by_cases t : G.tail e = v
      · exact (eq (h.trans t.symm)).elim
      · subst v; simp [t,x]; linarith
      · subst v; simp [eq,x]
      · have hz := hoff e (mem_univ _) v (by simp [scope, Ne.symm h, Ne.symm t]); simp [h,t,hz]
  refine ⟨x, ?_, fun e => ⟨hn e (mem_univ _) _, ?_⟩⟩
  · intro v; have h := col v; simp only [expr, sum_add_distrib, sum_sub_distrib, y] at h; linarith
  · rw [← row]; exact single_le_sum (f := a e) (fun i _ => hn e (mem_univ _) i) (mem_univ (G.tail e))

private theorem suff (G : MultiDigraph V E) (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (b : V → ℝ)
    (hcond : (∑ v, b v = 0) ∧ ∀ A : Finset V, ∑ v ∈ A, b v ≤ ∑ e ∈ delta G Aᶜ, u e) :
    (∃ x, IsSolution38 G u b x) ∧ (IsIntegralVector b → IsIntegralVector u → ∃ x, IsIntegralVector x ∧ IsSolution38 G u b x) := by
  classical
  constructor
  · obtain ⟨x,h,hx⟩ := construct G u hu b hcond.1 hcond.2
    exact ⟨x, fun v => by simpa [excess,sum_filter] using h v, hx⟩
  · intro hb hi
    choose bz hB using hb; choose uz hU using hi
    simp only [hB,hU] at hcond hu
    obtain ⟨x,h,hx⟩ := construct G uz (fun e => by exact_mod_cast hu e) bz
      (by exact_mod_cast hcond.1) (fun S => by exact_mod_cast hcond.2 S)
    refine ⟨fun e => (x e : ℝ), fun e => ⟨x e,rfl⟩, fun v => ?_, fun e => ?_⟩
    · rw [hB]; simp only [excess,sum_filter]; exact_mod_cast h v
    · rw [hU]; dsimp only; constructor <;> [exact_mod_cast (hx e).1; exact_mod_cast (hx e).2]

end GaleConstruction
open GaleConstruction

namespace GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem necessary (G : MultiDigraph V E) (u x : E → ℝ) (b : V → ℝ)
    (h : IsSolution38 G u b x) : (∑ v, b v = 0) ∧
    ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e := by
  classical
  have mass (S : Finset V) : ∑ v ∈ S, b v = ∑ e,
      ((if G.head e ∈ S then x e else 0) - (if G.tail e ∈ S then x e else 0)) := by
    simp only [← h.1, excess, sum_filter, sum_sub_distrib, sumEnd]
  refine ⟨by rw [mass]; simp, fun S => ?_⟩
  rw [mass, delta, sum_filter]; apply sum_le_sum; intro e _
  by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [hh,ht,(h.2 e).1,(h.2 e).2]

end GaleConstruction

namespace DaySlice
open CombOpt.Circulation Finset GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem roundCirculation (G : MultiDigraph V E) (L U : E → ℕ) (w : E → ℝ)
    (hw : ∀ e, (L e : ℝ) ≤ w e ∧ w e ≤ U e) (balance : ∀ v, excess G w v = 0) :
    ∃ z : E → ℕ, (∀ e, L e ≤ z e ∧ z e ≤ U e) ∧ ∀ v, excess G (fun e => (z e : ℝ)) v = 0 := by
  classical
  let l (e : E) : ℝ := L e
  let u (e : E) : ℝ := (U e : ℝ) - l e
  let b (v : V) := -excess G l v
  have shift (f : E → ℝ) (v : V) : excess G (fun e => f e - l e) v = excess G f v - excess G l v := by
    simp only [excess, sum_sub_distrib]; ring
  have f : IsSolution38 G u b (fun e => w e - l e) := by
    constructor
    · intro v; rw [shift,balance]; simp [b]
    · intro e; dsimp [l,u]; constructor <;> linarith [(hw e).1,(hw e).2]
  have hu (e : E) : 0 ≤ u e := by dsimp [u,l]; linarith [(hw e).1,(hw e).2]
  have hIu : IsIntegralVector u := by intro e; exact ⟨(U e : ℤ) - L e, by simp [u,l]⟩
  have hIb : IsIntegralVector b := by
    intro v
    refine ⟨-((∑ e ∈ univ.filter (fun e => G.head e = v), (L e : ℤ)) - ∑ e ∈ univ.filter (fun e => G.tail e = v), (L e : ℤ)), ?_⟩
    simp [b, excess, l]
  obtain ⟨x,hi,hx⟩ := (suff G u hu b (necessary G u _ b f)).2 hIb hIu
  choose k hk using hi
  let z (e : E) : ℕ := (k e).toNat + L e
  have castZ (e) : (z e : ℝ) = x e + l e := by
    have pos := (hx.2 e).1; rw [hk] at pos
    have pos' : 0 ≤ k e := by exact_mod_cast pos
    simp only [z, Nat.cast_add,l,hk]; congr 1; exact_mod_cast Int.toNat_of_nonneg pos'
  refine ⟨z, fun e => ?_, fun v => ?_⟩
  · have h₁ : (L e : ℝ) ≤ z e := by rw [castZ]; dsimp [l]; linarith [(hx.2 e).1]
    have h₂ : (z e : ℝ) ≤ U e := by rw [castZ]; have := (hx.2 e).2; dsimp [u] at this; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have he := shift (fun e => (z e : ℝ)) v
    simp only [castZ, add_sub_cancel_right] at he
    have h := hx.1 v; dsimp [b] at h; simp only [castZ]; linarith

end DaySlice

namespace DaySlice
open Finset CombOpt.Circulation Timetabling85.ClassTeacher
variable {m n : ℕ}
private abbrev Node (m n : ℕ) := Option (Fin m ⊕ Fin n)
private abbrev Arc (m n : ℕ) := Fin m ⊕ ((Fin m × Fin n) ⊕ Fin n)
private def school (m n : ℕ) : MultiDigraph (Node m n) (Arc m n) where
  tail := Sum.elim (fun _ => none) (Sum.elim (fun ij => some (.inl ij.1)) (fun j => some (.inr j)))
  head := Sum.elim (fun i => some (.inl i)) (Sum.elim (fun ij => some (.inr ij.2)) (fun _ => none))
private def tally (R : Fin m → Fin n → ℕ) : Arc m n → ℕ :=
  Sum.elim (rowSum R) (Sum.elim (fun ij => R ij.1 ij.2) (colSum R))

private theorem net {V E : Type*} [Fintype E] [DecidableEq V] (G : MultiDigraph V E) (f : E → ℝ) (v : V) :
    excess G f v = (∑ e, if G.head e = v then f e else 0) - ∑ e, if G.tail e = v then f e else 0 := by
  simp only [excess, sum_filter]

private theorem atClass (f : Arc m n → ℝ) (i : Fin m) :
    excess (school m n) f (some (.inl i)) = f (.inl i) - ∑ j, f (.inr (.inl (i,j))) := by
  classical
  rw [net]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [school, Finset.sum_ite_irrel]

private theorem atTeacher (f : Arc m n → ℝ) (j : Fin n) :
    excess (school m n) f (some (.inr j)) = (∑ i, f (.inr (.inl (i,j)))) - f (.inr (.inr j)) := by
  classical
  rw [net]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [school]

private theorem atHub (f : Arc m n → ℝ) : excess (school m n) f none =
    (∑ j, f (.inr (.inr j))) - ∑ i, f (.inl i) := by
  classical
  rw [net]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [school]
end DaySlice

open Finset DaySlice Timetabling85.ClassTeacher

theorem solution {m n : ℕ} (R : Fin m → Fin n → ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ y : Fin m → Fin n → ℕ,
      (∀ i j, lo (R i j) p ≤ y i j ∧ y i j ≤ hi (R i j) p) ∧
      (∀ i, lo (rowSum R i) p ≤ ∑ j, y i j ∧ ∑ j, y i j ≤ hi (rowSum R i) p) ∧
      (∀ j, lo (colSum R j) p ≤ ∑ i, y i j ∧ ∑ i, y i j ≤ hi (colSum R j) p) := by
  classical
  let w (e : Arc m n) := ((tally R e : ℕ) : ℝ) / p
  have bounds (e : Arc m n) : ((lo (tally R e) p : ℕ) : ℝ) ≤ w e ∧ w e ≤ hi (tally R e) p := by
    let q := (tally R e : ℚ) / p
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have low := Nat.floor_le hq; have high := Nat.le_ceil q
    have h₁ := (Rat.cast_le (K := ℝ)).2 low; have h₂ := (Rat.cast_le (K := ℝ)).2 high
    constructor <;> [simpa [lo,w,q] using h₁; simpa [hi,w,q] using h₂]
  have bal (v : Node m n) : excess (school m n) w v = 0 := by
    rcases v with _ | (i | j)
    · rw [atHub]; simp only [w,tally,Sum.elim_inl,Sum.elim_inr,rowSum,colSum,Nat.cast_sum,← sum_div]; rw [sum_comm]; exact sub_self _
    · rw [atClass]; simp [w,tally,rowSum,sum_div]
    · rw [atTeacher]; simp [w,tally,colSum,sum_div]
  obtain ⟨z,hz,hbal⟩ := roundCirculation (school m n) _ _ w bounds bal
  let y (i : Fin m) (j : Fin n) := z (.inr (.inl (i,j)))
  refine ⟨y,fun i j => hz (.inr (.inl (i,j))),fun i => ?_, fun j => ?_⟩
  · have h := hbal (some (.inl i)); rw [atClass,sub_eq_zero] at h
    have h' : z (.inl i) = ∑ j, y i j := by exact_mod_cast h
    rw [← h']; exact hz (.inl i)
  · have h := hbal (some (.inr j)); rw [atTeacher,sub_eq_zero] at h
    have h' : (∑ i, y i j) = z (.inr (.inr j)) := by exact_mod_cast h
    rw [h']; exact hz (.inr (.inr j))
