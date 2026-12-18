-- Prove2me | solution 1 for Prove2MeThreeDifferences.exact_density
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:14:30.277195+00:00
-- url     : https://prove2.me/submissions/24baec11-3085-4fae-93f1-0c04ed54dcd6

import Definitions.hex_13.hex_c0.Def_Prove2MeThreeDifferences

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/HaralambisOrientation.lean, lean/Conjectures/HaralambisFaces.lean, lean/Conjectures/HaralambisDefects.lean, lean/Conjectures/HaralambisPeriods.lean, lean/Conjectures/Loneliness.lean, lean/Conjectures/LonelinessFiveFamily.lean, lean/Conjectures/LonelinessCriticalBase.lean, lean/Conjectures/HaralambisIntervals.lean, lean/Conjectures/LonelinessContinuity.lean, lean/Conjectures/LonelinessRational.lean, lean/Conjectures/NonmixedGapDensity.lean, lean/Conjectures/NonmixedGapPeriodic.lean, lean/Conjectures/LonelinessPacking.lean, lean/Conjectures/HaralambisCounting.lean, lean/Conjectures/LonelinessCriticalSecond.lean, lean/Conjectures/LonelinessCriticalFamilies.lean, lean/Conjectures/LonelinessNormalization.lean, lean/Conjectures/NonmixedGapResidues.lean, lean/Conjectures/HaralambisDensity.lean, lean/Conjectures/HaralambisPairSum.lean, lean/Conjectures/HaralambisTheorem.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.HaralambisOrientation.lean

namespace Haralambis

open Finset

/-- Edges have independent identities, so parallel edges and loops are
retained. The two endpoint incidences both contribute to the degree. -/
def edgeDegree {E V : Type*} [Fintype E] [DecidableEq V] (lo hi : E → V) (v : V) : ℕ := by
  exact (univ.filter (fun e => lo e=v)).card+(univ.filter (fun e => hi e=v)).card

theorem degree_sum_on {E V : Type*} [Fintype E] [DecidableEq V]
    (lo hi : E → V) (S : Finset V) :
    ∑ v ∈ S, edgeDegree lo hi v =
      (univ.filter (fun e => lo e ∈ S)).card+(univ.filter (fun e => hi e ∈ S)).card := by
  simp only [edgeDegree,sum_add_distrib]
  exact congrArg₂ (·+·) (sum_card_fiberwise_eq_card_filter univ S lo)
    (sum_card_fiberwise_eq_card_filter univ S hi)

def slotNeighbors {E V : Type*} [Fintype E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (s : Σ v, Fin (q v)) : Finset E := by
  exact univ.filter (fun e => lo e=s.1 ∨ hi e=s.1)

theorem half_degree_hall {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v)
    (S : Finset (Σ v, Fin (q v))) :
    S.card ≤ (S.biUnion (slotNeighbors lo hi q)).card := by
  let VS : Finset V := S.image Sigma.fst
  let N : Finset E := S.biUnion (slotNeighbors lo hi q)
  have hs : S ⊆ VS.sigma (fun v => (univ : Finset (Fin (q v)))) := by
    intro s hs
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨s,hs,rfl⟩,mem_univ _⟩
  have hslots : S.card ≤ ∑ v ∈ VS, q v := by
    have hh := card_le_card hs
    simpa only [card_sigma,card_univ,Fintype.card_fin] using hh
  have hLo : (univ.filter (fun e => lo e ∈ VS)).card ≤ N.card := by
    apply card_le_card
    intro e he
    obtain ⟨s,hs,hsv⟩ := mem_image.mp (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inl hsv.symm⟩
  have hHi : (univ.filter (fun e => hi e ∈ VS)).card ≤ N.card := by
    apply card_le_card
    intro e he
    obtain ⟨s,hs,hsv⟩ := mem_image.mp (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inr hsv.symm⟩
  have hsum : 2*(∑ v ∈ VS, q v) = ∑ v ∈ VS, edgeDegree lo hi v := by
    simp only [hq,mul_sum]
  rw [degree_sum_on] at hsum
  have hh : 2*S.card ≤ 2*N.card := by omega
  change S.card ≤ N.card
  omega

theorem slots_card {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v) :
    Fintype.card (Σ v, Fin (q v)) = Fintype.card E := by
  have hh := degree_sum_on lo hi (univ : Finset V)
  simp only [hq,mem_univ,filter_true,card_univ,←mul_sum] at hh
  have hsum : ∑ v, q v = Fintype.card E := by omega
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hsum

theorem signed_incidence_identity {V : Type*} [DecidableEq V] (a b c v : V)
    (hc : c=a ∨ c=b) :
    (if c=a then (1:ℤ) else -1)*((if a=v then 1 else 0)-(if b=v then 1 else 0)) =
      2*(if c=v then 1 else 0)-(if a=v then 1 else 0)-(if b=v then 1 else 0) := by
  rcases hc with hc | hc <;> subst c <;> split_ifs <;> simp_all

/-- Every finite multigraph of even degree has a balanced orientation. The
proof matches half-degree vertex slots to incident edge IDs using finite
Hall marriage, rather than assuming an Euler tour or an embedded surface. -/
theorem exists_balanced_signs_of_half_degree {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v) :
    ∃ s : E → ℤ, (∀ e, s e=1 ∨ s e= -1) ∧
      ∀ v, ∑ e, s e*((if lo e=v then 1 else 0)-(if hi e=v then 1 else 0))=0 := by
  obtain ⟨f,hfinj,hfmem⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (slotNeighbors lo hi q)).mp
      (half_degree_hall lo hi q hq)
  have hfbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj,slots_card lo hi q hq⟩
  let e : (Σ v, Fin (q v)) ≃ E := Equiv.ofBijective f hfbij
  let assigned : E → V := fun x => (e.symm x).1
  have hincident : ∀ x, assigned x=lo x ∨ assigned x=hi x := by
    intro x
    have hh := hfmem (e.symm x)
    have he : f (e.symm x)=x := e.apply_symm_apply x
    simp only [slotNeighbors,mem_filter,mem_univ,true_and,he] at hh
    exact hh.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  let s : E → ℤ := fun x => if assigned x=lo x then 1 else -1
  refine ⟨s,?_,?_⟩
  · intro x
    dsimp [s]
    split_ifs <;> simp
  · intro v
    have hassigned : (∑ x : E, if assigned x=v then (1:ℤ) else 0) = q v := by
      calc
        _ = ∑ t : (Σ w, Fin (q w)), if t.1=v then (1:ℤ) else 0 := by
          symm
          apply Fintype.sum_equiv e
          intro t
          simp only [assigned,e.symm_apply_apply]
        _ = _ := by
          rw [Fintype.sum_sigma]
          calc
            _ = ∑ w : V, if w=v then (q w:ℤ) else 0 := by
              apply sum_congr rfl
              intro w hw
              by_cases hwv : w=v <;> simp [hwv]
            _ = _ := by simp
    have hlo : (∑ x : E, if lo x=v then (1:ℤ) else 0) =
        ((univ.filter (fun x => lo x=v)).card:ℤ) := by simp
    have hhi : (∑ x : E, if hi x=v then (1:ℤ) else 0) =
        ((univ.filter (fun x => hi x=v)).card:ℤ) := by simp
    have hdegree : ((univ.filter (fun x => lo x=v)).card:ℤ)+
        ((univ.filter (fun x => hi x=v)).card:ℤ) = 2*(q v:ℤ) := by
      have hh := hq v
      unfold edgeDegree at hh
      exact_mod_cast hh
    calc
      _ = ∑ x : E, (2*(if assigned x=v then (1:ℤ) else 0)-
          (if lo x=v then 1 else 0)-(if hi x=v then 1 else 0)) := by
        apply sum_congr rfl
        intro x hx
        exact signed_incidence_identity (lo x) (hi x) (assigned x) v (hincident x)
      _ = 0 := by
        rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,hassigned,hlo,hhi]
        omega

theorem exists_balanced_signs {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (hdeg : ∀ v, Even (edgeDegree lo hi v)) :
    ∃ s : E → ℤ, (∀ e, s e=1 ∨ s e= -1) ∧
      ∀ v, ∑ e, s e*((if lo e=v then 1 else 0)-(if hi e=v then 1 else 0))=0 := by
  choose q hq using hdeg
  apply exists_balanced_signs_of_half_degree lo hi q
  intro v
  have hh := hq v
  omega

end Haralambis
-- from Conjectures.HaralambisFaces.lean

namespace Haralambis

def nextAxis (i : Fin 3) : Fin 3 := i+1
def prevAxis (i : Fin 3) : Fin 3 := i+2

@[simp] theorem next_zero : nextAxis 0=1 := rfl
@[simp] theorem next_one : nextAxis 1=2 := rfl
@[simp] theorem next_two : nextAxis 2=0 := rfl
@[simp] theorem prev_zero : prevAxis 0=2 := rfl
@[simp] theorem prev_one : prevAxis 1=0 := rfl
@[simp] theorem prev_two : prevAxis 2=1 := rfl
@[simp] theorem next_prev (i : Fin 3) : nextAxis (prevAxis i)=i := by fin_cases i <;> rfl
@[simp] theorem prev_next (i : Fin 3) : prevAxis (nextAxis i)=i := by fin_cases i <;> rfl
@[simp] theorem next_next (i : Fin 3) : nextAxis (nextAxis i)=prevAxis i := by fin_cases i <;> rfl
@[simp] theorem prev_prev (i : Fin 3) : prevAxis (prevAxis i)=nextAxis i := by fin_cases i <;> rfl
theorem next_ne_prev (i : Fin 3) : nextAxis i ≠ prevAxis i := by fin_cases i <;> decide
@[simp] theorem fin_three_mk_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

def windowLength (d : Fin 3 → ℕ) : ℕ := d 0+d 1+d 2
def edgeLength (d : Fin 3 → ℕ) (i : Fin 3) : ℕ := d (nextAxis i)+d (prevAxis i)
abbrev SurfaceEdge (d : Fin 3 → ℕ) := Σ i : Fin 3, Fin (edgeLength d i)
abbrev SurfaceFace (d : Fin 3 → ℕ) := Σ k : Fin 3, Fin (d k)

instance (d : Fin 3 → ℕ) : Fintype (SurfaceEdge d) := inferInstanceAs (Fintype (Σ i, Fin (edgeLength d i)))
instance (d : Fin 3 → ℕ) : Fintype (SurfaceFace d) := inferInstanceAs (Fintype (Σ k, Fin (d k)))
instance (d : Fin 3 → ℕ) : DecidableEq (SurfaceEdge d) := inferInstanceAs (DecidableEq (Σ i, Fin (edgeLength d i)))
instance (d : Fin 3 → ℕ) : DecidableEq (SurfaceFace d) := inferInstanceAs (DecidableEq (Σ k, Fin (d k)))

theorem edge_window (d : Fin 3 → ℕ) (i : Fin 3) (t : ℕ) :
    t < edgeLength d i ↔ t+d i < windowLength d := by
  fin_cases i <;> simp only [Fin.mk_zero,Fin.mk_one,fin_three_mk_two,edgeLength,windowLength,next_zero,next_one,next_two,
    prev_zero,prev_one,prev_two] <;> omega

def positiveFace (d : Fin 3 → ℕ) (e : SurfaceEdge d) : SurfaceFace d :=
  if h : e.2.val < d (prevAxis e.1) then ⟨prevAxis e.1,⟨e.2.val,h⟩⟩
  else ⟨nextAxis e.1,⟨e.2.val-d (prevAxis e.1),by
    have hh := e.2.isLt
    dsimp [edgeLength] at hh
    omega⟩⟩

def negativeFace (d : Fin 3 → ℕ) (e : SurfaceEdge d) : SurfaceFace d :=
  if h : e.2.val < d (nextAxis e.1) then ⟨nextAxis e.1,⟨e.2.val,h⟩⟩
  else ⟨prevAxis e.1,⟨e.2.val-d (nextAxis e.1),by
    have hh := e.2.isLt
    dsimp [edgeLength] at hh
    omega⟩⟩

def facePositiveLower (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨nextAxis v.1,⟨v.2.val,by
    have hh := v.2.isLt
    simp only [edgeLength,next_next,prev_next]
    omega⟩⟩

def facePositiveUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨prevAxis v.1,⟨v.2.val+d (nextAxis v.1),by
    have hh := v.2.isLt
    simp only [edgeLength,next_prev,prev_prev]
    omega⟩⟩

def faceNegativeUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨nextAxis v.1,⟨v.2.val+d (prevAxis v.1),by
    have hh := v.2.isLt
    simp only [edgeLength,next_next,prev_next]
    omega⟩⟩

def faceNegativeLower (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨prevAxis v.1,⟨v.2.val,by
    have hh := v.2.isLt
    simp only [edgeLength,next_prev,prev_prev]
    omega⟩⟩

theorem face_positive_ne (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    facePositiveLower d v ≠ facePositiveUpper d v := by
  intro hh
  have hx := congrArg Sigma.fst hh
  exact next_ne_prev v.1 hx

theorem face_negative_ne (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    faceNegativeUpper d v ≠ faceNegativeLower d v := by
  intro hh
  have hx := congrArg Sigma.fst hh
  exact next_ne_prev v.1 hx

theorem sigma_fin_eq_iff {α : Type*} {n : α → ℕ} (x y : Σ i, Fin (n i)) :
    x=y ↔ x.1=y.1 ∧ x.2.val=y.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    rintro ⟨rfl,h⟩
    exact congrArg (fun z => Sigma.mk i z) (Fin.ext h)

@[simp] theorem positiveFace_facePositiveLower (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    positiveFace d (facePositiveLower d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold facePositiveLower positiveFace
  simp only [prev_next]
  rw [dite_eq_left ht]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem positiveFace_facePositiveUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    positiveFace d (facePositiveUpper d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold facePositiveUpper positiveFace
  simp only [prev_prev]
  rw [dite_eq_right (show ¬ t+d (nextAxis k) < d (nextAxis k) by omega)]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem negativeFace_faceNegativeUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    negativeFace d (faceNegativeUpper d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold faceNegativeUpper negativeFace
  simp only [next_next]
  rw [dite_eq_right (show ¬ t+d (prevAxis k) < d (prevAxis k) by omega)]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem negativeFace_faceNegativeLower (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    negativeFace d (faceNegativeLower d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold faceNegativeLower negativeFace
  simp only [next_prev]
  rw [dite_eq_left ht]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

theorem positiveFace_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (e : SurfaceEdge d) :
    positiveFace d e=v ↔ e=facePositiveLower d v ∨ e=facePositiveUpper d v := by
  constructor
  · intro he
    rw [←he]
    unfold positiveFace
    split_ifs with h
    · left
      apply (sigma_fin_eq_iff _ _).mpr
      simp [facePositiveLower]
    · right
      apply (sigma_fin_eq_iff _ _).mpr
      simp only [facePositiveUpper,prev_next,next_next]
      exact ⟨True.intro,by omega⟩
  · rintro (rfl | rfl) <;> simp

theorem negativeFace_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (e : SurfaceEdge d) :
    negativeFace d e=v ↔ e=faceNegativeUpper d v ∨ e=faceNegativeLower d v := by
  constructor
  · intro he
    rw [←he]
    unfold negativeFace
    split_ifs with h
    · right
      apply (sigma_fin_eq_iff _ _).mpr
      simp [faceNegativeLower]
    · left
      apply (sigma_fin_eq_iff _ _).mpr
      simp only [faceNegativeUpper,next_prev,prev_prev]
      exact ⟨True.intro,by omega⟩
  · rintro (rfl | rfl) <;> simp

theorem sum_positive_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (f : SurfaceEdge d → ℤ) :
    (∑ e, if positiveFace d e=v then f e else 0) =
      f (facePositiveLower d v)+f (facePositiveUpper d v) := by
  classical
  have hset : Finset.univ.filter (fun e => positiveFace d e=v) =
      {facePositiveLower d v,facePositiveUpper d v} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,positiveFace_fiber]
  rw [←Finset.sum_filter,hset,Finset.sum_pair (face_positive_ne d v)]

theorem sum_negative_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (f : SurfaceEdge d → ℤ) :
    (∑ e, if negativeFace d e=v then f e else 0) =
      f (faceNegativeUpper d v)+f (faceNegativeLower d v) := by
  classical
  have hset : Finset.univ.filter (fun e => negativeFace d e=v) =
      {faceNegativeUpper d v,faceNegativeLower d v} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,negativeFace_fiber]
  rw [←Finset.sum_filter,hset,Finset.sum_pair (face_negative_ne d v)]

end Haralambis
-- from Conjectures.HaralambisDefects.lean

namespace Haralambis

def IsDefect (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : Prop :=
  occ e.2.val=0 ∧ occ (e.2.val+d e.1)=0

instance (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : Decidable (IsDefect d occ e) :=
  inferInstanceAs (Decidable (occ e.2.val=0 ∧ occ (e.2.val+d e.1)=0))

def defectWeight (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : ℤ :=
  if IsDefect d occ e then 1 else 0

theorem defect_weight_eq (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1)
    (e : SurfaceEdge d) : defectWeight d occ e=1-occ e.2.val-occ (e.2.val+d e.1) := by
  have hA := havoid e.1 e.2.val ((edge_window d _ _).mp e.2.isLt)
  rcases hbinary e.2.val with h0 | h1 <;>
    rcases hbinary (e.2.val+d e.1) with h0' | h1' <;>
    simp_all [defectWeight,IsDefect]

theorem sum_subtype_support {E : Type*} [Fintype E] (P : E → Prop) [DecidablePred P]
    (f : E → ℤ) :
    (∑ e : {e : E // P e}, f e.val) = ∑ e : E, if P e then f e else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm

theorem defect_incident_sum (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (g : SurfaceEdge d → SurfaceFace d) (v : SurfaceFace d) :
    (∑ e : {e : SurfaceEdge d // IsDefect d occ e}, if g e.val=v then (1:ℤ) else 0) =
      ∑ e : SurfaceEdge d, if g e=v then defectWeight d occ e else 0 := by
  rw [sum_subtype_support (IsDefect d occ) (fun e : SurfaceEdge d => if g e=v then (1:ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hD : IsDefect d occ e <;> by_cases hgv : g e=v <;>
    simp [hD,hgv,defectWeight]

theorem defect_degree_formula (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (v : SurfaceFace d) :
    (edgeDegree
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val)
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val) v : ℤ) =
      defectWeight d occ (facePositiveLower d v)+defectWeight d occ (facePositiveUpper d v)+
      defectWeight d occ (faceNegativeUpper d v)+defectWeight d occ (faceNegativeLower d v) := by
  simp only [edgeDegree,Nat.cast_add,Finset.natCast_card_filter]
  rw [defect_incident_sum,defect_incident_sum,sum_positive_fiber,sum_negative_fiber]
  ring

theorem defect_degree_even (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1)
    (v : SurfaceFace d) :
    Even (edgeDegree
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val)
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val) v) := by
  apply (Int.even_coe_nat _).mp
  refine ⟨2-occ v.2.val-occ (v.2.val+d (nextAxis v.1))-
    occ (v.2.val+d (prevAxis v.1))-
    occ (v.2.val+d (nextAxis v.1)+d (prevAxis v.1)),?_⟩
  rw [defect_degree_formula]
  simp only [defect_weight_eq d occ hbinary havoid,
    facePositiveLower,facePositiveUpper,faceNegativeUpper,faceNegativeLower]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  ring

/-- The finite, explicitly indexed surface has a closed integer edge field
whose absolute value is exactly the indicator of two empty endpoints. -/
theorem exists_surface_signs (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1) :
    ∃ f : SurfaceEdge d → ℤ,
      (∀ e, |f e|=1-occ e.2.val-occ (e.2.val+d e.1)) ∧
      ∀ v, f (facePositiveLower d v)+f (facePositiveUpper d v)=
        f (faceNegativeUpper d v)+f (faceNegativeLower d v) := by
  let lo := fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val
  let hi := fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val
  obtain ⟨s,hs,hbalance⟩ := exists_balanced_signs lo hi (defect_degree_even d occ hbinary havoid)
  let f : SurfaceEdge d → ℤ := fun e => if h : IsDefect d occ e then s ⟨e,h⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro e
    have habs : |f e|=defectWeight d occ e := by
      by_cases hD : IsDefect d occ e
      · simp only [f,dite_eq_left hD,defectWeight,ite_true,hD]
        rcases hs ⟨e,hD⟩ with hh | hh <;> rw [hh] <;> norm_num
      · simp only [f,dite_eq_right hD,defectWeight,ite_false,hD,abs_zero]
    exact habs.trans (defect_weight_eq d occ hbinary havoid e)
  · intro v
    let c : SurfaceEdge d → ℤ := fun e =>
      (if positiveFace d e=v then 1 else 0)-(if negativeFace d e=v then 1 else 0)
    have hb : (∑ e : SurfaceEdge d, f e*c e)=0 := by
      have hh := sum_subtype_support (IsDefect d occ) (fun e => f e*c e)
      have he : (∑ e : SurfaceEdge d, if IsDefect d occ e then f e*c e else 0)=
          ∑ e : SurfaceEdge d, f e*c e := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hD : IsDefect d occ e <;> simp [hD,f]
      rw [he] at hh
      rw [←hh]
      simpa only [f,c,lo,hi,dite_eq_left,Subtype.property] using hbalance v
    have he : (∑ e : SurfaceEdge d, f e*c e) =
        (∑ e : SurfaceEdge d, if positiveFace d e=v then f e else 0)-
        (∑ e : SurfaceEdge d, if negativeFace d e=v then f e else 0) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e he
      dsimp [c]
      split_ifs <;> ring
    rw [he,sum_positive_fiber,sum_negative_fiber] at hb
    omega

def extendSurfaceFunction (d : Fin 3 → ℕ) (f : SurfaceEdge d → ℤ)
    (i : Fin 3) (t : ℕ) : ℤ :=
  if h : t < edgeLength d i then f ⟨i,⟨t,h⟩⟩ else 0

theorem extendSurfaceFunction_apply (d : Fin 3 → ℕ) (f : SurfaceEdge d → ℤ) (e : SurfaceEdge d) :
    extendSurfaceFunction d f e.1 e.2.val=f e := by
  obtain ⟨i,⟨t,ht⟩⟩ := e
  simp only [extendSurfaceFunction,dite_eq_left ht]

theorem parity_of_defect_absolute {x c c' : ℤ} (h : |x|=1-c-c') :
    x%2=(1+c+c')%2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    omega
  · rw [abs_of_nonpos hx] at h
    omega

/-- The finite certificate used by the density argument. No primitive-gcd,
topological, or orientation hypothesis is assumed. -/
theorem finite_signed_edges (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < d 0+d 1+d 2 → occ t+occ (t+d i) ≤ 1) :
    ∃ F : Fin 3 → ℕ → ℤ,
      (∀ i t, t+d i < d 0+d 1+d 2 → |F i t|=1-occ t-occ (t+d i)) ∧
      (∀ t, t < d 2 → F 0 t+F 1 (t+d 0)=F 1 t+F 0 (t+d 1)) ∧
      (∀ t, t < d 0 → F 1 t+F 2 (t+d 1)=F 2 t+F 1 (t+d 2)) ∧
      (∀ t, t < d 1 → F 2 t+F 0 (t+d 2)=F 0 t+F 2 (t+d 0)) := by
  obtain ⟨f,habs,hclosed⟩ := exists_surface_signs d occ hbinary havoid
  let F := extendSurfaceFunction d f
  have hsquare : ∀ k t, t < d k →
      F (nextAxis k) t+F (prevAxis k) (t+d (nextAxis k))=
      F (prevAxis k) t+F (nextAxis k) (t+d (prevAxis k)) := by
    intro k t ht
    let v : SurfaceFace d := ⟨k,⟨t,ht⟩⟩
    have hh := hclosed v
    rw [←extendSurfaceFunction_apply d f (facePositiveLower d v),
      ←extendSurfaceFunction_apply d f (facePositiveUpper d v),
      ←extendSurfaceFunction_apply d f (faceNegativeUpper d v),
      ←extendSurfaceFunction_apply d f (faceNegativeLower d v)] at hh
    change F (nextAxis k) t+F (prevAxis k) (t+d (nextAxis k))=
      F (nextAxis k) (t+d (prevAxis k))+F (prevAxis k) t at hh
    omega
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i t ht
    have he : t < edgeLength d i := (edge_window d i t).mpr ht
    simpa only [F,extendSurfaceFunction,dite_eq_left he] using habs ⟨i,⟨t,he⟩⟩
  · intro t ht
    simpa only [next_two,prev_two] using hsquare 2 t ht
  · intro t ht
    simpa only [next_zero,prev_zero] using hsquare 0 t ht
  · intro t ht
    simpa only [next_one,prev_one] using hsquare 1 t ht

end Haralambis
-- from Conjectures.HaralambisPeriods.lean

/-! A finite algebraic period argument for the three-difference problem.
Weighted sums of the closed square equations give the only compatibility
relation needed by the three pair cycles. No extension to an infinite lattice
or topological path-independence theorem is assumed. -/

namespace Haralambis

def prefixSum (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ t ∈ Finset.range n, f t

def weightedSum (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, ((n : ℤ)-t)*f t

theorem prefixSum_add (f : ℕ → ℤ) (a b : ℕ) :
    prefixSum f (a+b) = prefixSum f a + prefixSum (fun t => f (a+t)) b := by
  exact Finset.sum_range_add f a b

theorem weightedSum_sub (f g : ℕ → ℤ) (n : ℕ) :
    weightedSum (fun t => f t-g t) n = weightedSum f n-weightedSum g n := by
  simp only [weightedSum, mul_sub, Finset.sum_sub_distrib]

theorem weightedSum_add (f : ℕ → ℤ) (a b : ℕ) :
    weightedSum f (a+b) = weightedSum f a + (b : ℤ)*prefixSum f a +
      weightedSum (fun t => f (a+t)) b := by
  unfold weightedSum prefixSum
  rw [Finset.sum_range_add]
  simp only [Nat.cast_add]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    ring
  · apply Finset.sum_congr rfl
    intro t ht
    ring

theorem weighted_rectangle (f : ℕ → ℤ) (a b : ℕ) :
    weightedSum (fun t => f (b+t)-f t) a +
      weightedSum (fun t => f t-f (a+t)) b =
        (b : ℤ)*prefixSum f a-(a : ℤ)*prefixSum f b := by
  rw [weightedSum_sub,weightedSum_sub]
  have hab := weightedSum_add f a b
  have hba := weightedSum_add f b a
  rw [Nat.add_comm b a] at hba
  linarith

def periodMinor (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ) (i j : Fin 3) : ℤ :=
  prefixSum (F i) (d j)-prefixSum (F j) (d i)

theorem periodMinor_self (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ) (i : Fin 3) :
    periodMinor d F i i = 0 := by simp [periodMinor]

theorem periodMinor_swap (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ) (i j : Fin 3) :
    periodMinor d F i j = -periodMinor d F j i := by unfold periodMinor; ring

/-- A weighted finite Stokes identity. The three summands use only faces
inside the original window of length `d 0+d 1+d 2`. -/
theorem weighted_face_identity (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ) :
    weightedSum (fun t => F 0 t+F 1 (t+d 0)-F 1 t-F 0 (t+d 1)) (d 2) +
      weightedSum (fun t => F 1 t+F 2 (t+d 1)-F 2 t-F 1 (t+d 2)) (d 0) +
      weightedSum (fun t => F 2 t+F 0 (t+d 2)-F 0 t-F 2 (t+d 0)) (d 1) =
        (d 2 : ℤ)*periodMinor d F 0 1 - (d 1 : ℤ)*periodMinor d F 0 2 +
          (d 0 : ℤ)*periodMinor d F 1 2 := by
  have h0 := weighted_rectangle (F 0) (d 1) (d 2)
  have h1 := weighted_rectangle (F 1) (d 2) (d 0)
  have h2 := weighted_rectangle (F 2) (d 0) (d 1)
  simp only [weightedSum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Nat.add_comm] at h0 h1 h2 ⊢
  dsimp [periodMinor]
  linarith

theorem period_relation_of_closed (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ)
    (h01 : ∀ t, t < d 2 → F 0 t+F 1 (t+d 0) = F 1 t+F 0 (t+d 1))
    (h12 : ∀ t, t < d 0 → F 1 t+F 2 (t+d 1) = F 2 t+F 1 (t+d 2))
    (h20 : ∀ t, t < d 1 → F 2 t+F 0 (t+d 2) = F 0 t+F 2 (t+d 0)) :
    (d 2 : ℤ)*periodMinor d F 0 1 - (d 1 : ℤ)*periodMinor d F 0 2 +
      (d 0 : ℤ)*periodMinor d F 1 2 = 0 := by
  have hz01 : weightedSum
      (fun t => F 0 t+F 1 (t+d 0)-F 1 t-F 0 (t+d 1)) (d 2) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hh := h01 t (Finset.mem_range.mp ht)
    have he : F 0 t+F 1 (t+d 0)-F 1 t-F 0 (t+d 1) = 0 := by omega
    simp only [he,mul_zero]
  have hz12 : weightedSum
      (fun t => F 1 t+F 2 (t+d 1)-F 2 t-F 1 (t+d 2)) (d 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hh := h12 t (Finset.mem_range.mp ht)
    have he : F 1 t+F 2 (t+d 1)-F 2 t-F 1 (t+d 2) = 0 := by omega
    simp only [he,mul_zero]
  have hz20 : weightedSum
      (fun t => F 2 t+F 0 (t+d 2)-F 0 t-F 2 (t+d 0)) (d 1) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hh := h20 t (Finset.mem_range.mp ht)
    have he : F 2 t+F 0 (t+d 2)-F 0 t-F 2 (t+d 0) = 0 := by omega
    simp only [he,mul_zero]
  have hh := weighted_face_identity d F
  rw [hz01,hz12,hz20] at hh
  omega

theorem prefixSum_sub (f g : ℕ → ℤ) (n : ℕ) :
    prefixSum (fun t => f t-g t) n = prefixSum f n-prefixSum g n := by
  simp only [prefixSum,Finset.sum_sub_distrib]

theorem prefixSum_one (n : ℕ) : prefixSum (fun _ => 1) n = (n : ℤ) := by
  simp [prefixSum]

theorem prefixSum_abs_mod_two (f : ℕ → ℤ) (n : ℕ) :
    prefixSum (fun t => |f t|) n % 2 = prefixSum f n % 2 := by
  calc
    _ = (∑ t ∈ Finset.range n, |f t| % 2) % 2 := Finset.sum_int_mod _ _ _
    _ = (∑ t ∈ Finset.range n, f t % 2) % 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : 0 ≤ f t
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (by omega : f t < 0)]
        omega
    _ = _ := (Finset.sum_int_mod _ _ _).symm

/-- The two arcs of a pair cycle count each occupied site exactly twice. -/
theorem pair_defect_sum (occ : ℕ → ℤ) (a b : ℕ) :
    prefixSum (fun t => 1-occ t-occ (t+a)) b +
      prefixSum (fun t => 1-occ t-occ (t+b)) a =
        (a : ℤ)+b-2*prefixSum occ (a+b) := by
  have hab := prefixSum_add occ a b
  have hba := prefixSum_add occ b a
  simp only [Nat.add_comm] at hab hba ⊢
  simp only [prefixSum_sub,prefixSum_one]
  linarith

/-- The finite signed cycle has the prescribed defect bound and parity. -/
theorem pair_cycle_data (occ f g : ℕ → ℤ) (a b : ℕ)
    (hf : ∀ t, t < b → |f t| = 1-occ t-occ (t+a))
    (hg : ∀ t, t < a → |g t| = 1-occ t-occ (t+b)) :
    |prefixSum f b-prefixSum g a| ≤ (a : ℤ)+b-2*prefixSum occ (a+b) ∧
      (prefixSum f b-prefixSum g a) % 2 = ((a : ℤ)+b) % 2 := by
  have hfa : prefixSum (fun t => |f t|) b =
      prefixSum (fun t => 1-occ t-occ (t+a)) b := by
    apply Finset.sum_congr rfl
    intro t ht
    exact hf t (Finset.mem_range.mp ht)
  have hga : prefixSum (fun t => |g t|) a =
      prefixSum (fun t => 1-occ t-occ (t+b)) a := by
    apply Finset.sum_congr rfl
    intro t ht
    exact hg t (Finset.mem_range.mp ht)
  have hsum : prefixSum (fun t => |f t|) b + prefixSum (fun t => |g t|) a =
      (a : ℤ)+b-2*prefixSum occ (a+b) := by
    rw [hfa,hga,pair_defect_sum]
  constructor
  · calc
      |prefixSum f b-prefixSum g a| ≤ |prefixSum f b|+|prefixSum g a| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (prefixSum f b) (-prefixSum g a)
      _ ≤ prefixSum (fun t => |f t|) b+prefixSum (fun t => |g t|) a :=
        add_le_add (Finset.abs_sum_le_sum_abs f _) (Finset.abs_sum_le_sum_abs g _)
      _ = _ := hsum
  · have hfm := prefixSum_abs_mod_two f b
    have hgm := prefixSum_abs_mod_two g a
    omega

theorem pair_lt_total (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (i j : Fin 3) (hij : i ≠ j) : d i+d j < d 0+d 1+d 2 := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have htwo (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    simp only [Fin.mk_zero,Fin.mk_one,htwo] <;> omega

theorem periodMinor_data (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (occ : ℕ → ℤ) (F : Fin 3 → ℕ → ℤ)
    (hF : ∀ i t, t+d i < d 0+d 1+d 2 → |F i t| = 1-occ t-occ (t+d i))
    (i j : Fin 3) (hij : i ≠ j) :
    |periodMinor d F i j| ≤ (d i : ℤ)+d j-2*prefixSum occ (d i+d j) ∧
      periodMinor d F i j % 2 = ((d i : ℤ)+d j) % 2 := by
  have hp := pair_lt_total d hd i j hij
  apply pair_cycle_data occ (F i) (F j) (d i) (d j)
  · intro t ht
    exact hF i t (by omega)
  · intro t ht
    exact hF j t (by omega)

theorem bezout_three (d : Fin 3 → ℕ)
    (hprim : Nat.gcd (Nat.gcd (d 0) (d 1)) (d 2) = 1) :
    ∃ c : Fin 3 → ℤ, ∑ i, c i*(d i : ℤ) = 1 := by
  let u := Nat.gcdA (Nat.gcd (d 0) (d 1)) (d 2)
  let v := Nat.gcdB (Nat.gcd (d 0) (d 1)) (d 2)
  have hh := Nat.gcd_eq_gcd_ab (Nat.gcd (d 0) (d 1)) (d 2)
  rw [hprim,Nat.cast_one,Nat.gcd_eq_gcd_ab] at hh
  refine ⟨![Nat.gcdA (d 0) (d 1)*u,Nat.gcdB (d 0) (d 1)*u,v],?_⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  dsimp [u,v]
  nlinarith only [hh]

theorem minor_compatibility (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ)
    (hrel : (d 2 : ℤ)*periodMinor d F 0 1 - (d 1 : ℤ)*periodMinor d F 0 2 +
      (d 0 : ℤ)*periodMinor d F 1 2 = 0) (i j k : Fin 3) :
    (d j : ℤ)*periodMinor d F i k-(d i : ℤ)*periodMinor d F j k =
      (d k : ℤ)*periodMinor d F i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    dsimp [periodMinor] at * <;> nlinarith only [hrel]

/-- The primitive height vector splits integrally. The parity correction
uses its Bezout coefficients and produces three odd integers simultaneously. -/
theorem odd_vector_of_minors (d : Fin 3 → ℕ) (F : Fin 3 → ℕ → ℤ)
    (hprim : Nat.gcd (Nat.gcd (d 0) (d 1)) (d 2) = 1)
    (hrel : (d 2 : ℤ)*periodMinor d F 0 1 - (d 1 : ℤ)*periodMinor d F 0 2 +
      (d 0 : ℤ)*periodMinor d F 1 2 = 0)
    (hpar : ∀ i j, periodMinor d F i j % 2 = ((d i : ℤ)+d j) % 2) :
    ∃ w : Fin 3 → ℤ, (∀ i, w i % 2 = 1) ∧
      ∀ i j, (d j : ℤ)*w i-(d i : ℤ)*w j = periodMinor d F i j := by
  obtain ⟨c,hc⟩ := bezout_three d hprim
  let S : ℤ := ∑ j, c j
  let w : Fin 3 → ℤ := fun i => (∑ j, c j*periodMinor d F i j)+(d i : ℤ)*S
  refine ⟨w,?_,?_⟩
  · intro i
    have hm : Int.ModEq 2 (∑ j, c j*periodMinor d F i j)
        (∑ j, c j*((d i : ℤ)+d j)) := by
      apply Int.ModEq.sum
      intro j hj
      exact (show Int.ModEq 2 (periodMinor d F i j) ((d i : ℤ)+d j) from hpar i j).mul_left (c j)
    have he : (∑ j, c j*((d i : ℤ)+d j))+(d i : ℤ)*S = 1+2*((d i : ℤ)*S) := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,hc]
      dsimp [S]
      ring
    have hm' := hm.add_right ((d i : ℤ)*S)
    rw [he] at hm'
    change w i % 2 = (1+2*((d i : ℤ)*S)) % 2 at hm'
    omega
  · intro i j
    have hrewrite : (∑ k, c k*((d j : ℤ)*periodMinor d F i k-
        (d i : ℤ)*periodMinor d F j k)) =
        (d j : ℤ)*(∑ k, c k*periodMinor d F i k)-
          (d i : ℤ)*(∑ k, c k*periodMinor d F j k) := by
      simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        ring
      · apply Finset.sum_congr rfl
        intro k hk
        ring
    calc
      (d j : ℤ)*w i-(d i : ℤ)*w j =
          ∑ k, c k*((d j : ℤ)*periodMinor d F i k-(d i : ℤ)*periodMinor d F j k) := by
        rw [hrewrite]
        dsimp [w]
        ring
      _ = ∑ k, c k*((d k : ℤ)*periodMinor d F i j) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [minor_compatibility d F hrel i j k]
      _ = (∑ k, c k*(d k : ℤ))*periodMinor d F i j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = periodMinor d F i j := by rw [hc,one_mul]

/-- The complete finite odd-period certificate. Every hypothesis refers
only to the finite window, and its three determinant bounds hold together. -/
theorem odd_period_certificate (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (hprim : Nat.gcd (Nat.gcd (d 0) (d 1)) (d 2) = 1)
    (occ : ℕ → ℤ) (F : Fin 3 → ℕ → ℤ)
    (hF : ∀ i t, t+d i < d 0+d 1+d 2 → |F i t| = 1-occ t-occ (t+d i))
    (h01 : ∀ t, t < d 2 → F 0 t+F 1 (t+d 0) = F 1 t+F 0 (t+d 1))
    (h12 : ∀ t, t < d 0 → F 1 t+F 2 (t+d 1) = F 2 t+F 1 (t+d 2))
    (h20 : ∀ t, t < d 1 → F 2 t+F 0 (t+d 2) = F 0 t+F 2 (t+d 0)) :
    ∃ w : Fin 3 → ℤ, (∀ i, w i % 2 = 1) ∧
      ∀ i j, i ≠ j → |(d j : ℤ)*w i-(d i : ℤ)*w j| ≤
        (d i : ℤ)+d j-2*prefixSum occ (d i+d j) := by
  have hrel := period_relation_of_closed d F h01 h12 h20
  have hpar : ∀ i j, periodMinor d F i j % 2 = ((d i : ℤ)+d j) % 2 := by
    intro i j
    by_cases hij : i=j
    · subst j
      rw [periodMinor_self]
      omega
    · exact (periodMinor_data d hd occ F hF i j hij).2
  obtain ⟨w,hw,hperiod⟩ := odd_vector_of_minors d F hprim hrel hpar
  refine ⟨w,hw,?_⟩
  intro i j hij
  rw [hperiod]
  exact (periodMinor_data d hd occ F hF i j hij).1

end Haralambis
-- from Conjectures.Loneliness.lean

/-!
# Exact real-time loneliness certificates

The distance is the distance to the nearest integer. `clearance` takes the
minimum over a finite speed list; its value on an empty list is one half.
`value` is the supremum over the real unit interval.

The upper certificate consists of rational intervals, each with a speed and
an integer that is close throughout the interval. A checked overlapping
chain covers every real time in the unit interval. The lower certificate is
one rational time, with exact bounds between consecutive integers. Thus a
certificate proves the actual real-time maximum, not a sampled maximum.
-/

namespace Loneliness

noncomputable section

def distance (x : ℝ) : ℝ := |x - (round x : ℝ)|

def clearance : List ℕ → ℝ → ℝ
  | [], _ => 1 / 2
  | d :: ds, t => min (distance (d * t)) (clearance ds t)

def value (ds : List ℕ) : ℝ :=
  sSup (clearance ds '' Set.Icc (0 : ℝ) 1)

theorem distance_nonneg (x : ℝ) : 0 ≤ distance x := abs_nonneg _

theorem distance_le_half (x : ℝ) : distance x ≤ 1 / 2 := abs_sub_round x

theorem distance_le_int (x : ℝ) (k : ℤ) : distance x ≤ |x - k| := round_le x k

theorem clearance_nonneg (ds : List ℕ) (t : ℝ) : 0 ≤ clearance ds t := by
  induction ds with
  | nil => norm_num [clearance]
  | cons d ds ih => exact le_min (distance_nonneg _) ih

theorem clearance_le_half (ds : List ℕ) (t : ℝ) : clearance ds t ≤ 1 / 2 := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => exact (min_le_left _ _).trans (distance_le_half _)

theorem clearance_le_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) (t : ℝ) :
    clearance ds t ≤ distance (d * t) := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem le_clearance {ds : List ℕ} {t r : ℝ} (hr : r ≤ 1 / 2)
    (h : ∀ d ∈ ds, r ≤ distance (d * t)) : r ≤ clearance ds t := by
  induction ds with
  | nil => exact hr
  | cons d ds ih =>
    exact le_min (h d (by simp)) (ih (fun e he => h e (by simp [he])))

theorem image_nonempty (ds : List ℕ) :
    (clearance ds '' Set.Icc (0 : ℝ) 1).Nonempty := by
  exact ⟨clearance ds 0, 0, by norm_num, rfl⟩

theorem image_bddAbove (ds : List ℕ) :
    BddAbove (clearance ds '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact clearance_le_half ds t

theorem value_le {ds : List ℕ} {r : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t ≤ r) : value ds ≤ r := by
  apply csSup_le (image_nonempty ds)
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

theorem le_value {ds : List ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearance ds t ≤ value ds :=
  le_csSup (image_bddAbove ds) ⟨t, ht, rfl⟩

theorem distance_lower_of_cell {x r : ℝ} {k : ℤ}
    (hl : r ≤ x - k) (hu : x - k ≤ 1 - r) : r ≤ distance x := by
  rcases le_or_gt (round x) k with hk | hk
  · have hk' : (round x : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith : r ≤ x - round x) (le_abs_self _)
  · have hki : k + 1 ≤ round x := by omega
    have hk' : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hki
    exact le_trans (by linarith : r ≤ -(x - round x)) (neg_le_abs _)

end

structure Segment where
  left : ℚ
  right : ℚ
  speed : ℕ
  shift : ℤ
  deriving DecidableEq, Repr

def Segment.Valid (ds : List ℕ) (r : ℚ) (c : Segment) : Prop :=
  c.speed ∈ ds ∧
    -r ≤ (c.speed : ℚ) * c.left - c.shift ∧
    (c.speed : ℚ) * c.right - c.shift ≤ r

instance (ds : List ℕ) (r : ℚ) (c : Segment) : Decidable (c.Valid ds r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coversFrom : ℚ → List Segment → Prop
  | x, [] => 1 ≤ x
  | x, c :: cs => c.left ≤ x ∧ x ≤ c.right ∧ coversFrom c.right cs

instance (x : ℚ) (cs : List Segment) : Decidable (coversFrom x cs) := by
  induction cs generalizing x with
  | nil => exact inferInstanceAs (Decidable (1 ≤ x))
  | cons c cs ih =>
    unfold coversFrom
    exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih _))

def LowerCertificate : List ℕ → ℚ → ℚ → List ℤ → Prop
  | [], _, _, [] => True
  | d :: ds, r, t, k :: ks =>
    r ≤ (d : ℚ) * t - k ∧ (d : ℚ) * t - k ≤ 1 - r ∧ LowerCertificate ds r t ks
  | _, _, _, _ => False

instance (ds : List ℕ) (r t : ℚ) (ks : List ℤ) :
    Decidable (LowerCertificate ds r t ks) := by
  induction ds generalizing ks with
  | nil => cases ks <;> simp only [LowerCertificate] <;> infer_instance
  | cons d ds ih =>
    cases ks with
    | nil => exact isFalse id
    | cons k ks =>
      unfold LowerCertificate
      exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih ks))

theorem segment_upper {ds : List ℕ} {r : ℚ} {c : Segment}
    (hc : c.Valid ds r) {t : ℝ} (hl : (c.left : ℝ) ≤ t) (hu : t ≤ c.right) :
    clearance ds t ≤ (r : ℝ) := by
  rcases hc with ⟨hm, h₁, h₂⟩
  have h₁' : -(r : ℝ) ≤ (c.speed : ℝ) * c.left - c.shift := by exact_mod_cast h₁
  have h₂' : (c.speed : ℝ) * c.right - c.shift ≤ (r : ℝ) := by exact_mod_cast h₂
  have hs : (0 : ℝ) ≤ c.speed := Nat.cast_nonneg _
  have hx₁ := mul_le_mul_of_nonneg_left hl hs
  have hx₂ := mul_le_mul_of_nonneg_left hu hs
  apply (clearance_le_of_mem hm t).trans
  apply (distance_le_int _ c.shift).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coversFrom_upper {ds : List ℕ} {r x : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom x cs)
    {t : ℝ} (hl : (x : ℝ) < t) (hu : t ≤ 1) : clearance ds t ≤ (r : ℝ) := by
  induction cs generalizing x with
  | nil =>
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast hcover
    linarith
  | cons c cs ih =>
    rcases hcover with ⟨hc₁, hc₂, htail⟩
    by_cases htc : t ≤ (c.right : ℝ)
    · have hc₁' : (c.left : ℝ) ≤ x := by exact_mod_cast hc₁
      exact segment_upper (hvalid c (by simp)) (hc₁'.trans hl.le) htc
    · exact ih (fun a ha => hvalid a (by simp [ha])) htail (lt_of_not_ge htc)

theorem cover_upper {ds : List ℕ} {r : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clearance ds t ≤ (r : ℝ) := by
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · cases cs with
    | nil => norm_num [coversFrom] at hcover
    | cons c cs =>
      rcases hcover with ⟨hl, hu, _⟩
      apply segment_upper (hvalid c (by simp))
      · rw [← ht0]
        exact_mod_cast hl
      · rw [← ht0]
        exact_mod_cast hu
  · exact coversFrom_upper hvalid hcover (by simpa using ht0) ht.2

theorem lowerCertificate_sound {ds : List ℕ} {r t : ℚ} {ks : List ℤ}
    (h : LowerCertificate ds r t ks) :
    ∀ d ∈ ds, (r : ℝ) ≤ distance (d * (t : ℝ)) := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rcases h with ⟨hl, hu, htail⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · apply distance_lower_of_cell (k := k)
        · exact_mod_cast hl
        · exact_mod_cast hu
      · exact ih htail e he

theorem certified_value {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) : value ds = (r : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  apply le_antisymm
  · exact value_le (fun u hu => cover_upper hvalid hcover hu)
  · exact (le_clearance hr' (lowerCertificate_sound hlower)).trans
      (le_value ht')

theorem certified_maximum {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    clearance ds (t : ℝ) = (r : ℝ) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, clearance ds u ≤ clearance ds (t : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  have heq : clearance ds (t : ℝ) = (r : ℝ) := le_antisymm
    (cover_upper hvalid hcover ht')
    (le_clearance hr' (lowerCertificate_sound hlower))
  refine ⟨heq, fun u hu => ?_⟩
  rw [heq]
  exact cover_upper hvalid hcover hu

end Loneliness
-- from Conjectures.LonelinessFiveFamily.lean

/-! An unconditional realization of every proposed five-speed spectrum value.
For every positive integer `s`, the speeds `1,2,3,4,5*s` have loneliness
exactly `s/(5*s+1)`. The proof bounds all real times by six explicit intervals
on the half-period and reflection. -/

namespace Loneliness

theorem distance_int_sub (n : ℤ) (x : ℝ) : distance ((n : ℝ) - x) = distance x := by
  have bound (n : ℤ) (x : ℝ) : distance ((n : ℝ) - x) ≤ distance x := by
    calc
      distance ((n : ℝ) - x) ≤ |(n : ℝ) - x - ((n - round x : ℤ) : ℝ)| :=
        distance_le_int _ _
      _ = |-(x - (round x : ℝ))| := by congr 1; push_cast; ring
      _ = distance x := by rw [abs_neg]; rfl
  apply le_antisymm (bound n x)
  have h := bound n ((n : ℝ) - x)
  have heq : (n : ℝ) - ((n : ℝ) - x) = x := by ring
  rw [heq] at h
  exact h

theorem clearance_reflection (ds : List ℕ) (t : ℝ) :
    clearance ds (1 - t) = clearance ds t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [clearance, ih]
    congr 1
    have heq : (d : ℝ) * (1 - t) = (d : ℝ) - d * t := by ring
    rw [heq]
    exact distance_int_sub (d : ℤ) ((d : ℝ) * t)

theorem clearance_le_if_near {ds : List ℕ} {d : ℕ} (hd : d ∈ ds)
    {t r : ℝ} {k : ℤ} (hl : (k : ℝ) - r ≤ (d : ℝ) * t)
    (hu : (d : ℝ) * t ≤ (k : ℝ) + r) : clearance ds t ≤ r := by
  apply (clearance_le_of_mem hd t).trans
  apply (distance_le_int _ k).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem five_family_upper_half (s : ℕ) (hs : 1 ≤ s) (r : ℝ)
    (hr : (5 * (s : ℝ) + 1) * r = s)
    (hlo : 1 / 6 ≤ r) (_hhi : r ≤ 1 / 5)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    clearance [1, 2, 3, 4, 5 * s] t ≤ r := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsn : 0 ≤ 5 * (s : ℝ) := by positivity
  have hrn : 0 ≤ r := by linarith
  by_cases h₁ : t ≤ r
  · apply clearance_le_if_near (d := 1) (by simp) (k := 0) <;> norm_num <;> linarith
  by_cases h₂ : t ≤ (1 - r) / 4
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₁) hsn
    have htu := mul_le_mul_of_nonneg_left h₂ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_cases h₃ : t ≤ (1 + r) / 4
  · apply clearance_le_if_near (d := 4) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₄ : t ≤ (1 + r) / 3
  · apply clearance_le_if_near (d := 3) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₅ : t ≤ (1 - r) / 2
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₄) hsn
    have htu := mul_le_mul_of_nonneg_left h₅ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := 2 * (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  · apply clearance_le_if_near (d := 2) (by simp) (k := 1) <;>
      norm_num <;> linarith

theorem five_family_value (s : ℕ) (hs : 1 ≤ s) :
    value [1, 2, 3, 4, 5 * s] = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  let r : ℝ := (s : ℝ) / (5 * (s : ℝ) + 1)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  have hr : (5 * (s : ℝ) + 1) * r = s := by dsimp [r]; field_simp
  have hlo : 1 / 6 ≤ r := by dsimp [r]; apply (le_div_iff₀ hd).mpr; linarith
  have hhi : r ≤ 1 / 5 := by dsimp [r]; apply (div_le_iff₀ hd).mpr; linarith
  have hrn : 0 ≤ r := by linarith
  have ht : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrn, by linarith⟩
  have hlower : r ≤ clearance [1, 2, 3, 4, 5 * s] r := by
    apply le_clearance (by linarith)
    intro d hdmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl
    · apply distance_lower_of_cell (k := 0)
      · norm_num
      · norm_num; linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := (s : ℤ) - 1) <;> push_cast <;> nlinarith
  apply le_antisymm
  · apply value_le
    intro t ht
    by_cases hth : t ≤ 1 / 2
    · exact five_family_upper_half s hs r hr hlo hhi ht.1 hth
    · rw [← clearance_reflection _ t]
      apply five_family_upper_half s hs r hr hlo hhi <;> linarith [ht.2]
  · exact hlower.trans (le_value ht)

theorem five_family_below_threshold (s : ℕ) (hs : 1 ≤ s) :
    value [1, 2, 3, 4, 5 * s] < 1 / 5 := by
  rw [five_family_value s hs]
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  apply (div_lt_iff₀ hd).mpr
  linarith

theorem five_family_distinct (s : ℕ) (_hs : 1 ≤ s) :
    ([1, 2, 3, 4, 5 * s] : List ℕ).Nodup := by
  simp [List.nodup_cons]
  omega

theorem five_family_positive (s : ℕ) (hs : 1 ≤ s) :
    ∀ d ∈ ([1, 2, 3, 4, 5 * s] : List ℕ), 0 < d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

theorem five_family_primitive (s : ℕ) :
    ([1, 2, 3, 4, 5 * s] : List ℕ).foldr Nat.gcd 0 = 1 := by simp

/-- Every proposed spectrum value is attained by a primitive set of exactly
five distinct positive integer speeds. Exhaustion is a separate theorem. -/
theorem five_family_realizes (s : ℕ) (hs : 1 ≤ s) :
    ∃ ds : List ℕ, ds.length = 5 ∧ ds.Nodup ∧
      (∀ d ∈ ds, 0 < d) ∧ ds.foldr Nat.gcd 0 = 1 ∧
      value ds = (s : ℝ) / (5 * (s : ℝ) + 1) ∧ value ds < 1 / 5 := by
  exact ⟨[1, 2, 3, 4, 5 * s], rfl, five_family_distinct s hs,
    five_family_positive s hs, five_family_primitive s, five_family_value s hs,
    five_family_below_threshold s hs⟩

end Loneliness
-- from Conjectures.LonelinessCriticalBase.lean

/-! Periodicity, permutation invariance, and modular witnesses used to classify
five-speed lists containing a dilation of a critical four-speed list. -/

namespace Loneliness.CriticalFamilies

theorem distance_neg (x : ℝ) : distance (-x) = distance x := by
  simpa using distance_int_sub 0 x

theorem distance_add_int (x : ℝ) (n : ℤ) : distance (x + n) = distance x := by
  calc
    distance (x + n) = distance ((n : ℝ) - (-x)) := by congr 1; ring
    _ = distance (-x) := distance_int_sub n (-x)
    _ = distance x := distance_neg x

theorem clearance_add_int (ds : List ℕ) (t : ℝ) (n : ℤ) :
    clearance ds (t + n) = clearance ds t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [clearance, ih]
    congr 1
    have heq : (d : ℝ) * (t + n) = (d : ℝ) * t + ((d : ℤ) * n : ℤ) := by
      push_cast
      ring
    rw [heq, distance_add_int]

theorem le_value_any (ds : List ℕ) (t : ℝ) : clearance ds t ≤ value ds := by
  have ht₀ := Int.floor_le t
  have ht₁ := Int.lt_floor_add_one t
  have ht : t - (⌊t⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have heq := clearance_add_int ds (t - (⌊t⌋ : ℝ)) ⌊t⌋
  have ht' : t - (⌊t⌋ : ℝ) + (⌊t⌋ : ℝ) = t := by ring
  rw [ht'] at heq
  rw [heq]
  exact le_value ht

theorem clearance_eq_of_mem {ds es : List ℕ}
    (hmem : ∀ d, d ∈ ds ↔ d ∈ es) (t : ℝ) : clearance ds t = clearance es t := by
  apply le_antisymm
  · exact le_clearance (clearance_le_half ds t)
      (fun d hd => clearance_le_of_mem ((hmem d).mpr hd) t)
  · exact le_clearance (clearance_le_half es t)
      (fun d hd => clearance_le_of_mem ((hmem d).mp hd) t)

theorem value_eq_of_mem {ds es : List ℕ}
    (hmem : ∀ d, d ∈ ds ↔ d ∈ es) : value ds = value es := by
  unfold value
  congr 2
  funext t
  exact clearance_eq_of_mem hmem t

theorem value_perm {ds es : List ℕ} (h : ds.Perm es) : value ds = value es :=
  value_eq_of_mem (fun _ => h.mem_iff)

theorem fifth_distance (m : ℕ) (hm : m % 5 ≠ 0) (j : ℤ) :
    (1 / 5 : ℝ) ≤ distance ((m : ℝ) * ((j : ℝ) + 1 / 5)) := by
  have hmodlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  have hmodlo : 1 ≤ m % 5 := by omega
  have hdecomp : (m : ℝ) = (m % 5 : ℕ) + 5 * (m / 5 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div m 5).symm
  have hmodlo' : (1 : ℝ) ≤ (m % 5 : ℕ) := by exact_mod_cast hmodlo
  have hmodhi' : ((m % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show m % 5 ≤ 4 by omega)
  have hcell : (m : ℝ) * ((j : ℝ) + 1 / 5) -
      (((m : ℤ) * j + (m / 5 : ℕ) : ℤ) : ℝ) = (m % 5 : ℕ) / 5 := by
    norm_num only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith
  apply distance_lower_of_cell (k := (m : ℤ) * j + (m / 5 : ℕ))
  · rw [hcell]; linarith
  · rw [hcell]; linarith

theorem fifth_of_all_nonzero_residues (ds : List ℕ)
    (hres : ∀ m ∈ ds, m % 5 ≠ 0) : (1 / 5 : ℝ) ≤ value ds := by
  apply le_trans (b := clearance ds (1 / 5))
  · apply le_clearance (by norm_num)
    intro m hm
    simpa using fifth_distance m (hres m hm) 0
  · exact le_value (by norm_num)

theorem modular_witness (a d : ℕ) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    ∃ (t : ℝ) (j : ℤ), (d : ℝ) * t = (j : ℝ) + 1 / 5 ∧
      (1 / 5 : ℝ) ≤ distance ((a : ℝ) * t) := by
  let δ : ℤ := ((d : ℤ) - (a : ℤ) + 4) / 5
  let n : ℤ := (a : ℤ) + 5 * δ
  let j : ℤ := δ * Nat.gcdA a d
  let k : ℤ := -δ * Nat.gcdB a d
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hnlo : (d : ℤ) ≤ n := by dsimp [n, δ]; omega
  have hnhi : n ≤ 4 * (d : ℤ) := by dsimp [n, δ]; omega
  have hbezout : (1 : ℤ) = (a : ℤ) * Nat.gcdA a d + (d : ℤ) * Nat.gcdB a d := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a d
  have hmul : (a : ℤ) * j = δ + (d : ℤ) * k := by
    dsimp [j, k]
    nlinarith [congrArg (fun z : ℤ => δ * z) hbezout]
  have hmul' : (a : ℝ) * (j : ℝ) = (δ : ℝ) + (d : ℝ) * (k : ℝ) := by
    exact_mod_cast hmul
  have hn' : (n : ℝ) = (a : ℝ) + 5 * (δ : ℝ) := by dsimp [n]; push_cast; rfl
  have hnlo' : (d : ℝ) ≤ n := by exact_mod_cast hnlo
  have hnhi' : (n : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hnhi
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let t : ℝ := (5 * (j : ℝ) + 1) / (5 * (d : ℝ))
  have hdt : (d : ℝ) * t = (j : ℝ) + 1 / 5 := by
    dsimp [t]
    field_simp
  have hat : (a : ℝ) * t - (k : ℝ) = (n : ℝ) / (5 * (d : ℝ)) := by
    dsimp [t]
    apply (eq_div_iff (by positivity : (5 * (d : ℝ)) ≠ 0)).mpr
    field_simp
    nlinarith
  refine ⟨t, j, hdt, ?_⟩
  apply distance_lower_of_cell (k := k)
  · rw [hat]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  · rw [hat]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

theorem fifth_of_dilation (base : List ℕ)
    (hbase : ∀ m ∈ base, m % 5 ≠ 0)
    (a d : ℕ) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) :
    (1 / 5 : ℝ) ≤ value ((base.map (fun m => d * m)) ++ [a]) := by
  obtain ⟨t, j, hdt, hat⟩ := modular_witness a d hd hcop
  apply le_trans (b := clearance ((base.map (fun m => d * m)) ++ [a]) t)
  · apply le_clearance (by norm_num)
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      have heq : ((d * b : ℕ) : ℝ) * t = (b : ℝ) * ((j : ℝ) + 1 / 5) := by
        push_cast
        rw [mul_comm (d : ℝ), mul_assoc, hdt]
      rw [heq]
      exact fifth_distance b (hbase b hb) j
    · have hma : m = a := List.mem_singleton.mp hm
      subst m
      exact hat
  · exact le_value_any _ t

theorem subset_four_completion {base ds : List ℕ}
    (hbase : base.Nodup) (hlen : base.length = 4)
    (hds : ds.length = 5) (hsub : base ⊆ ds) :
    ∃ a : ℕ, ds.Perm (base ++ [a]) := by
  obtain ⟨xs, hperm, hlist⟩ := List.subperm_iff.mp (hbase.subperm hsub)
  obtain ⟨rest, hr⟩ := hlist.exists_perm_append
  have hp := hperm.symm.trans hr
  have hrl : rest.length = 1 := by
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hrl
  exact ⟨a, hp⟩

theorem dvd_gcd_fold {g : ℕ} (ds : List ℕ) (hdiv : ∀ m ∈ ds, g ∣ m) :
    g ∣ ds.foldr Nat.gcd 0 := by
  induction ds with
  | nil => simp
  | cons m ds ih =>
    apply Nat.dvd_gcd (hdiv m (by simp))
    exact ih (fun n hn => hdiv n (by simp [hn]))

theorem primitive_coprime {ds base : List ℕ} {a d : ℕ}
    (hperm : ds.Perm ((base.map (fun m => d * m)) ++ [a]))
    (hprim : ds.foldr Nat.gcd 0 = 1) : Nat.Coprime a d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  rw [← hprim]
  apply dvd_gcd_fold
  intro m hm
  have hm' := hperm.mem_iff.mp hm
  rcases List.mem_append.mp hm' with hm' | hm'
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm'
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) b
  · have hma : m = a := List.mem_singleton.mp hm'
    subst m
    exact Nat.gcd_dvd_left a d

end Loneliness.CriticalFamilies
-- from Conjectures.HaralambisIntervals.lean

/-! A simultaneous odd period vector gives one rotation with the required
clearance. This is the interval-intersection step of the three-difference
argument; its determinant inequalities are explicit hypotheses here. -/

namespace Haralambis

def speeds (d : Fin 3 → ℕ) : List ℕ := [d 0, d 1, d 2]

theorem clearance_of_odd_vector (d : Fin 3 → ℕ) (w : Fin 3 → ℤ) (δ : ℝ)
    (hd : ∀ i, 0 < d i) (hw : ∀ i, w i % 2 = 1)
    (hdet : ∀ i j, i ≠ j →
      |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤
        ((d i : ℝ) + d j) * (1 - 2 * δ)) :
    ∃ t : ℝ, δ ≤ Loneliness.clearance (speeds d) t := by
  have hdR : ∀ i, 0 < (d i : ℝ) := fun i => by exact_mod_cast hd i
  have h01 := hdet 0 1 (by decide)
  have hp : 0 < (d 0 : ℝ) + d 1 := add_pos (hdR 0) (hdR 1)
  have hE : 0 ≤ 1 - 2 * δ :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h01) hp
  have hδ : δ ≤ 1 / 2 := by linarith only [hE]
  have hb : ∀ i j,
      |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤
        ((d i : ℝ) + d j) * (1 - 2 * δ) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [sub_self, abs_zero]
      exact mul_nonneg (le_of_lt (add_pos (hdR i) (hdR i))) hE
    · exact hdet i j hij
  let lo (i : Fin 3) : ℝ := ((w i : ℝ) - (1 - 2 * δ)) / d i
  let hi (i : Fin 3) : ℝ := ((w i : ℝ) + (1 - 2 * δ)) / d i
  have hpair : ∀ i j, lo i ≤ hi j := by
    intro i j
    dsimp [lo, hi]
    apply (div_le_div_iff₀ (hdR i) (hdR j)).2
    have h := (le_abs_self _).trans (hb i j)
    nlinarith only [h]
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    lo (by simp)
  let x := lo k
  have hx : ∀ i, lo i ≤ x ∧ x ≤ hi i := by
    intro i
    exact ⟨hmax i (by simp), hpair k i⟩
  have hclear : ∀ i, δ ≤ Loneliness.distance ((d i : ℝ) * (x / 2)) := by
    intro i
    have hl := (div_le_iff₀ (hdR i)).mp (hx i).1
    have hu := (le_div_iff₀ (hdR i)).mp (hx i).2
    obtain ⟨z, hz⟩ := Int.odd_iff.mpr (hw i)
    have hzR : (w i : ℝ) = 2 * (z : ℝ) + 1 := by exact_mod_cast hz
    apply Loneliness.distance_lower_of_cell (k := z)
    · linarith only [hl, hzR]
    · linarith only [hu, hzR]
  refine ⟨x / 2, Loneliness.le_clearance hδ ?_⟩
  intro v hv
  simp only [speeds, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact hclear 0
  · exact hclear 1
  · exact hclear 2

theorem value_ge_of_odd_vector (d : Fin 3 → ℕ) (w : Fin 3 → ℤ) (δ : ℝ)
    (hd : ∀ i, 0 < d i) (hw : ∀ i, w i % 2 = 1)
    (hdet : ∀ i j, i ≠ j →
      |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤
        ((d i : ℝ) + d j) * (1 - 2 * δ)) :
    δ ≤ Loneliness.value (speeds d) := by
  obtain ⟨t, ht⟩ := clearance_of_odd_vector d w δ hd hw hdet
  exact ht.trans (Loneliness.CriticalFamilies.le_value_any (speeds d) t)

end Haralambis
-- from Conjectures.LonelinessContinuity.lean

/-! Continuity, attainment, and rational approximation for the loneliness
functional. These statements apply to every finite natural speed list. -/

namespace Loneliness

theorem distance_le_add (x y : ℝ) : distance x ≤ |x - y| + distance y := by
  calc
    distance x ≤ |x - (round y : ℝ)| := distance_le_int x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

theorem lipschitz_distance : LipschitzWith 1 distance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hxy := distance_le_add x y
  have hyx := distance_le_add y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_distance : Continuous distance := lipschitz_distance.continuous

theorem continuous_clearance (ds : List ℕ) : Continuous (clearance ds) := by
  induction ds with
  | nil => exact continuous_const
  | cons d ds ih =>
    exact (continuous_distance.comp (continuous_const.mul continuous_id)).min ih

theorem clearance_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) (t : ℝ) : clearance ds t ≤ r := by
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).induction
    (P := fun x => clearance ds x ≤ r) ?_ ?_ t
  · rintro x ⟨q, rfl⟩
    exact h q
  · exact isClosed_le (continuous_clearance ds) continuous_const

theorem value_le_of_rat {ds : List ℕ} {r : ℝ}
    (h : ∀ q : ℚ, clearance ds (q : ℝ) ≤ r) : value ds ≤ r :=
  value_le (fun t _ => clearance_le_of_rat h t)

theorem value_max (ds : List ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t = value ds := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (continuous_clearance ds).continuousOn
  exact ⟨t, ht, le_antisymm (le_value ht) (value_le hm)⟩

theorem value_nonneg (ds : List ℕ) : 0 ≤ value ds :=
  (clearance_nonneg ds 0).trans (le_value (by norm_num))

theorem value_le_half (ds : List ℕ) : value ds ≤ 1 / 2 :=
  value_le (fun t _ => clearance_le_half ds t)

end Loneliness
-- from Conjectures.LonelinessRational.lean

namespace Loneliness

theorem clearance_eq_member {ds : List ℕ} (hne : ds ≠ []) (t : ℝ) :
    ∃ d ∈ ds, clearance ds t = distance (d * t) := by
  induction ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds ih =>
    by_cases he : ds = []
    · subst ds
      exact ⟨d, by simp, min_eq_left (distance_le_half _)⟩
    · obtain ⟨e, he, heq⟩ := ih he
      by_cases hd : distance (d * t) ≤ clearance ds t
      · exact ⟨d, by simp, min_eq_left hd⟩
      · exact ⟨e, by simp [he], (min_eq_right (le_of_not_ge hd)).trans heq⟩

theorem distance_int_div (p n : ℤ) (hn : 0 < n) :
    distance ((p : ℝ) / n) =
      ((min (p % n) (n - p % n) : ℤ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfract : Int.fract ((p : ℝ) / n) = ((p % n : ℤ) : ℝ) / n := by
    have hnN : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hnC : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnN
    have h := (Int.fract_div_intCast_eq_div_intCast_mod (m := p) (n := n.toNat) :
      Int.fract ((p : ℝ) / n.toNat) = ((p % (n.toNat : ℤ) : ℤ) : ℝ) / n.toNat)
    simpa only [hnN, hnC] using h
  rw [distance, abs_sub_round_eq_min, hfract]
  have hsub : (1 : ℝ) - ((p % n : ℤ) : ℝ) / n =
      ((n - p % n : ℤ) : ℝ) / n := by
    push_cast
    rw [sub_div, div_self hnR.ne']
  rw [hsub, Int.cast_min]
  exact min_div_div_right hnR.le _ _

end Loneliness
-- from Conjectures.NonmixedGapDensity.lean

/-! Integer interval counts, symmetric upper/lower densities, and periodic sets.
These definitions are shared by the packing formalizations. -/

open Filter
open scoped Topology

namespace NonmixedGap

noncomputable def occupied (A : Set ℤ) (u v : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico u v).filter (· ∈ A)

@[simp] theorem mem_occupied {A : Set ℤ} {u v t : ℤ} :
    t ∈ occupied A u v ↔ u ≤ t ∧ t < v ∧ t ∈ A := by
  classical
  simp only [occupied,Finset.mem_filter,Finset.mem_Ico,and_assoc]

noncomputable def count (A : Set ℤ) (u v : ℤ) : ℕ := (occupied A u v).card

theorem count_le_length (A : Set ℤ) {u v : ℤ} (huv : u ≤ v) :
    (count A u v : ℤ) ≤ v-u := by
  classical
  have hh : count A u v ≤ (Finset.Ico u v).card := Finset.card_filter_le _ _
  have hh' : (count A u v : ℤ) ≤ ((Finset.Ico u v).card : ℤ) := by exact_mod_cast hh
  simpa only [Int.card_Ico_of_le u v huv] using hh'

theorem count_mono (A : Set ℤ) {u v w z : ℤ} (hwu : w ≤ u) (hvz : v ≤ z) :
    count A u v ≤ count A w z := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hu,hv,htA⟩ := mem_occupied.mp ht
  exact mem_occupied.mpr ⟨by omega,by omega,htA⟩

theorem count_add (A : Set ℤ) {u v w : ℤ} (huv : u ≤ v) (hvw : v ≤ w) :
    count A u w = count A u v+count A v w := by
  classical
  have hset : occupied A u w = occupied A u v ∪ occupied A v w := by
    ext t
    simp only [Finset.mem_union,mem_occupied]
    constructor
    · rintro ⟨htu,htw,htA⟩
      by_cases htv : t < v
      · exact Or.inl ⟨htu,htv,htA⟩
      · exact Or.inr ⟨by omega,htw,htA⟩
    · rintro (⟨htu,htv,htA⟩ | ⟨htv,htw,htA⟩)
      · exact ⟨htu,lt_of_lt_of_le htv hvw,htA⟩
      · exact ⟨le_trans huv htv,htw,htA⟩
  have hdis : Disjoint (occupied A u v) (occupied A v w) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have hh := mem_occupied.mp ht
    have hh' := mem_occupied.mp ht'
    omega
  unfold count
  rw [hset,Finset.card_union_of_disjoint hdis]

@[simp] theorem count_self (A : Set ℤ) (u : ℤ) : count A u u = 0 := by
  simp [count,occupied]

theorem count_unit (A : Set ℤ) [DecidablePred (· ∈ A)] (u : ℤ) :
    count A u (u+1) = if u ∈ A then 1 else 0 := by
  classical
  have hI : Finset.Ico u (u+1) = {u} := by
    ext t
    simp only [Finset.mem_Ico,Finset.mem_singleton]
    omega
  by_cases hu : u ∈ A
  · have hs : occupied A u (u+1) = {u} := by
      ext t
      simp only [mem_occupied,Finset.mem_singleton]
      constructor
      · intro hh; omega
      · intro hh; subst t; exact ⟨by omega,by omega,hu⟩
    simp only [count,hs,Finset.card_singleton,hu,ite_true]
  · have hs : occupied A u (u+1) = ∅ := by
      ext t
      simp only [mem_occupied,Finset.notMem_empty,iff_false]
      intro hh
      have ht : t=u := by omega
      subst t
      exact hu hh.2.2
    simp only [count,hs,Finset.card_empty,hu,ite_false]

/-- An adaptive bounded-length block estimate controls every interval. Empty
sites use singleton blocks, so no positive-density assumption is needed. -/
theorem local_block_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ (N : ℕ) (u : ℤ), (count A u (u+(N:ℤ)) : ℝ) ≤ δ*(N:ℝ)+(B:ℝ) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u
    by_cases hN : N=0
    · subst N
      simp only [Nat.cast_zero,add_zero,count_self,mul_zero]
      positivity
    have hNp : 0 < N := by omega
    by_cases hu : u ∈ A
    · obtain ⟨L,hL,hLB,hlocal⟩ := hblocks u hu
      by_cases hLN : L ≤ N
      · have hshort : N-L < N := by omega
        have htail := ih (N-L) hshort (u+(L:ℤ))
        have hjoin : (u+(L:ℤ))+((N-L:ℕ):ℤ) = u+(N:ℤ) := by omega
        have hcount := count_add A (show u ≤ u+(L:ℤ) by omega)
          (show u+(L:ℤ) ≤ u+(N:ℤ) by omega)
        rw [hjoin] at htail
        have hcountR : (count A u (u+(N:ℤ)) : ℝ) =
            (count A u (u+(L:ℤ)) : ℝ)+(count A (u+(L:ℤ)) (u+(N:ℤ)) : ℝ) := by
          exact_mod_cast hcount
        have hsplit : ((N-L:ℕ):ℝ)+(L:ℝ) = N := by exact_mod_cast Nat.sub_add_cancel hLN
        have hδsplit := congrArg (fun x : ℝ => δ*x) hsplit
        nlinarith only [hlocal,htail,hcountR,hδsplit]
      · have hlen := count_le_length A (show u ≤ u+(N:ℤ) by omega)
        have hlen' : (count A u (u+(N:ℤ)) : ℤ) ≤ N := by omega
        have hlenR : (count A u (u+(N:ℤ)) : ℝ) ≤ N := by exact_mod_cast hlen'
        have hNB : (N:ℝ) ≤ B := by exact_mod_cast (show N ≤ B by omega)
        have hmul : 0 ≤ δ*(N:ℝ) := mul_nonneg hδ (Nat.cast_nonneg N)
        linarith only [hlenR,hNB,hmul]
    · have htail := ih (N-1) (by omega) (u+1)
      have hjoin : (u+1)+((N-1:ℕ):ℤ) = u+(N:ℤ) := by omega
      rw [hjoin] at htail
      have hcount := count_add A (show u ≤ u+1 by omega)
        (show u+1 ≤ u+(N:ℤ) by omega)
      rw [count_unit,ite_eq_right hu,zero_add] at hcount
      have hsplit : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ N by omega)
      rw [hcount]
      nlinarith only [htail,hsplit,hδ]

theorem local_block_uniform_upper (A : Set ℤ) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℕ)
    (hblocks : ∀ t ∈ A, ∃ L : ℕ, 0 < L ∧ L ≤ B ∧
      (count A t (t+(L:ℤ)) : ℝ) ≤ δ*(L:ℝ)) :
    ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+(B:ℝ) := by
  intro u v huv
  have hh := local_block_upper A δ hδ B hblocks (v-u).toNat u
  have hcast : ((v-u).toNat:ℤ) = v-u := Int.toNat_of_nonneg (by omega)
  have hcastR : ((v-u).toNat:ℝ) = (v:ℝ)-(u:ℝ) := by exact_mod_cast hcast
  simpa only [hcast,hcastR,add_sub_cancel] using hh

noncomputable def densitySeq (A : Set ℤ) (N : ℕ) : ℝ :=
  (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)

noncomputable def upperDensity (A : Set ℤ) : ℝ := limsup (densitySeq A) atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := liminf (densitySeq A) atTop

theorem densitySeq_nonneg (A : Set ℤ) (N : ℕ) : 0 ≤ densitySeq A N := by
  unfold densitySeq
  positivity

theorem densitySeq_le_one (A : Set ℤ) (N : ℕ) : densitySeq A N ≤ 1 := by
  have hh := count_le_length A (show -(N:ℤ) ≤ (N:ℤ)+1 by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ 2*(N:ℝ)+1 := by
    have hh'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ ((N:ℝ)+1)-(-(N:ℝ)) := by
      exact_mod_cast hh
    linarith only [hh'']
  unfold densitySeq
  apply (div_le_one (by positivity : 0 < 2*(N:ℝ)+1)).mpr
  exact hh'

theorem densitySeq_bounded_below (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≥ ·) (densitySeq A) := by
  refine ⟨0,?_⟩
  change ∀ᶠ N : ℕ in atTop, 0 ≤ densitySeq A N
  exact Eventually.of_forall (densitySeq_nonneg A)

theorem densitySeq_bounded_above (A : Set ℤ) :
    atTop.IsBoundedUnder (· ≤ ·) (densitySeq A) := by
  refine ⟨1,?_⟩
  change ∀ᶠ N : ℕ in atTop, densitySeq A N ≤ 1
  exact Eventually.of_forall (densitySeq_le_one A)

theorem density_error_tendsto (C : ℝ) :
    Tendsto (fun N : ℕ => C/(2*(N:ℝ)+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => 2*N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega : ∀ N : ℕ, N ≤ 2*N+1) tendsto_id
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp ht

/-- A uniform finite-interval upper bound implies the asserted upper density. -/
theorem uniform_count_upper (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → (count A u v : ℝ) ≤ δ*(v-u)+C) :
    upperDensity A ≤ δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le (densitySeq_bounded_below A).isCoboundedUnder_le
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
    push_cast at hh
    nlinarith only [hh]
  change (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤ δ+ε
  rw [div_le_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

/-- The corresponding lower bound is used for coverings. -/
theorem uniform_count_lower (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → δ*(v-u)-C ≤ (count A u v : ℝ)) :
    δ ≤ lowerDensity A := by
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  have hε : 0 < δ-y := by linarith
  apply Filter.le_liminf_of_le (densitySeq_bounded_above A).isCoboundedUnder_ge
  have he := (density_error_tendsto C).eventually (gt_mem_nhds hε)
  filter_upwards [he] with N hN
  have hn : 0 < 2*(N:ℝ)+1 := by positivity
  have hh := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
  have hh' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
    push_cast at hh
    nlinarith only [hh]
  change y ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1)
  rw [le_div_iff₀ hn]
  have he' := (div_lt_iff₀ hn).mp hN
  nlinarith only [hh',he']

def IsPeriodic (A : Set ℤ) (P : ℤ) : Prop := ∀ t, t+P ∈ A ↔ t ∈ A

theorem periodic_mod_iff {A : Set ℤ} {P : ℤ} (h : IsPeriodic A P) (t : ℤ) :
    t%P ∈ A ↔ t ∈ A := by
  have hf : Function.Periodic (fun t => t ∈ A) P := fun t => propext (h t)
  have hh : (t-(t/P)*P ∈ A) = (t ∈ A) := by
    simpa using hf.sub_int_mul_eq (x := t) (t/P)
  have he : t-(t/P)*P = t%P := by
    have he' := Int.emod_add_mul_ediv t P
    nlinarith only [he']
  rw [he] at hh
  exact iff_of_eq hh

/-- Every full period has exactly the same number of centers, including periods
beginning at negative integers. -/
theorem count_period {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) (u : ℤ) :
    count A u (u+P) = count A 0 P := by
  classical
  have himage0 := Int.image_Ico_emod u P (le_of_lt hP)
  have hinj : Set.InjOn (fun t : ℤ => t%P) (Finset.Ico u (u+P) : Set ℤ) := by
    apply Finset.card_image_iff.mp
    rw [himage0,Int.card_Ico,Int.card_Ico]
    congr 1
    ring
  have himage : (occupied A u (u+P)).image (fun t => t%P) = occupied A 0 P := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,_,hvA⟩ := mem_occupied.mp hv
      exact mem_occupied.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hP,
        (periodic_mod_iff hA v).mpr hvA⟩
    · intro ht
      obtain ⟨ht0,htP,htA⟩ := mem_occupied.mp ht
      have htI : t ∈ (Finset.Ico u (u+P)).image (fun t => t%P) := by
        rw [himage0]
        exact Finset.mem_Ico.mpr ⟨ht0,htP⟩
      obtain ⟨v,hv,hvt⟩ := Finset.mem_image.mp htI
      refine Finset.mem_image.mpr ⟨v,?_,hvt⟩
      obtain ⟨hvu,hvP⟩ := Finset.mem_Ico.mp hv
      refine mem_occupied.mpr ⟨hvu,hvP,?_⟩
      apply (periodic_mod_iff hA v).mp
      rwa [hvt]
  unfold count
  rw [←himage]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact hinj (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hx).1,(mem_occupied.mp hx).2.1⟩)
    (Finset.mem_Ico.mpr ⟨(mem_occupied.mp hy).1,(mem_occupied.mp hy).2.1⟩) he

theorem count_periods {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P)
    (u : ℤ) (q : ℕ) : count A u (u+(q:ℤ)*P) = q*count A 0 P := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : u+((q+1:ℕ):ℤ)*P = (u+(q:ℤ)*P)+P := by push_cast; ring
    have huq : u ≤ u+(q:ℤ)*P := by
      have hh : 0 ≤ (q:ℤ)*P := mul_nonneg (Int.natCast_nonneg q) (le_of_lt hP)
      omega
    rw [he,count_add A huq (by omega),ih,count_period hP hA]
    ring

/-- A periodic set differs from its period average by at most one period in
every finite integer interval. -/
theorem periodic_interval_bounds {A : Set ℤ} {P : ℤ}
    (hP : 0 < P) (hA : IsPeriodic A P) (u v : ℤ) (huv : u ≤ v) :
    (count A 0 P : ℝ)/(P:ℝ)*(v-u)-(P:ℝ) ≤ (count A u v : ℝ) ∧
    (count A u v : ℝ) ≤ (count A 0 P : ℝ)/(P:ℝ)*(v-u)+(P:ℝ) := by
  let q : ℕ := ((v-u)/P).toNat
  have hq0 : 0 ≤ (v-u)/P := Int.ediv_nonneg (by omega) (le_of_lt hP)
  have hq : (q:ℤ) = (v-u)/P := Int.toNat_of_nonneg hq0
  have hrem := Int.emod_nonneg (v-u) (ne_of_gt hP)
  have hremP := Int.emod_lt_of_pos (v-u) hP
  have hdiv := Int.emod_add_mul_ediv (v-u) P
  have hlo : u+(q:ℤ)*P ≤ v := by rw [hq]; nlinarith only [hrem,hdiv]
  have hhi : v ≤ u+((q+1:ℕ):ℤ)*P := by
    push_cast
    rw [hq]
    nlinarith only [hremP,hdiv]
  have hclo := count_mono A (le_refl u) hlo
  have hchi := count_mono A (le_refl u) hhi
  rw [count_periods hP hA u q] at hclo
  rw [count_periods hP hA u (q+1)] at hchi
  have hcloR : (q:ℝ)*(count A 0 P : ℝ) ≤ (count A u v : ℝ) := by exact_mod_cast hclo
  have hchiR : ((q:ℝ)+1)*(count A 0 P : ℝ) ≥ (count A u v : ℝ) := by exact_mod_cast hchi
  have hloInt : (q:ℤ)*P ≤ v-u := by omega
  have hhiInt : v-u ≤ ((q:ℤ)+1)*P := by push_cast at hhi; omega
  have hloR : (q:ℝ)*(P:ℝ) ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast hloInt
  have hhiR : (v:ℝ)-(u:ℝ) ≤ ((q:ℝ)+1)*(P:ℝ) := by exact_mod_cast hhiInt
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hCP : (count A 0 P : ℝ) ≤ P := by
    have hCP' : (count A 0 P : ℤ) ≤ P := by simpa only [sub_zero] using count_le_length A (le_of_lt hP)
    exact_mod_cast hCP'
  let δ : ℝ := (count A 0 P : ℝ)/(P:ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδP : δ*(P:ℝ) = (count A 0 P : ℝ) := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (ne_of_gt hPR)
  have hδq := congrArg (fun x : ℝ => (q:ℝ)*x) hδP
  have hlow := mul_le_mul_of_nonneg_left hloR hδ
  have hhigh := mul_le_mul_of_nonneg_left hhiR hδ
  constructor <;> nlinarith only [hcloR,hchiR,hCP,hδq,hδP,hlow,hhigh]

/-- Matching interval bounds give an actual density limit. -/
theorem uniform_count_tendsto (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-C ≤ (count A u v : ℝ) ∧ (count A u v : ℝ) ≤ δ*(v-u)+C) :
    Tendsto (densitySeq A) atTop (𝓝 δ) := by
  apply (tendsto_iff_norm_sub_tendsto_zero (f := densitySeq A) (b := δ)).mpr
  apply squeeze_zero (g := fun N : ℕ => C/(2*(N:ℝ)+1)) (fun N => norm_nonneg _)
  · intro N
    have hn : 0 < 2*(N:ℝ)+1 := by positivity
    obtain ⟨hlo,hhi⟩ := h (-(N:ℤ)) ((N:ℤ)+1) (by omega)
    have hlo' : δ*(2*(N:ℝ)+1)-C ≤ (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) := by
      push_cast at hlo
      nlinarith only [hlo]
    have hhi' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ) ≤ δ*(2*(N:ℝ)+1)+C := by
      push_cast at hhi
      nlinarith only [hhi]
    rw [Real.norm_eq_abs,abs_le]
    unfold densitySeq
    have hlo'' : δ-C/(2*(N:ℝ)+1) ≤
        (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) := by
      simpa only [sub_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hlo'
    have hhi'' : (count A (-(N:ℤ)) ((N:ℤ)+1) : ℝ)/(2*(N:ℝ)+1) ≤
        δ+C/(2*(N:ℝ)+1) := by
      simpa only [add_div,mul_div_cancel_right₀ _ (ne_of_gt hn)] using
        (div_le_div_iff_of_pos_right hn).mpr hhi'
    constructor <;> linarith only [hlo'',hhi'']
  · exact density_error_tendsto C

theorem periodic_density {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    Tendsto (densitySeq A) atTop (𝓝 ((count A 0 P : ℝ)/(P:ℝ))) := by
  exact uniform_count_tendsto A _ P (periodic_interval_bounds hP hA)

theorem periodic_upperDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    upperDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).limsup_eq

theorem periodic_lowerDensity {A : Set ℤ} {P : ℤ} (hP : 0 < P) (hA : IsPeriodic A P) :
    lowerDensity A = (count A 0 P : ℝ)/(P:ℝ) :=
  (periodic_density hP hA).liminf_eq

end NonmixedGap
-- from Conjectures.NonmixedGapPeriodic.lean

namespace NonmixedGap

theorem count_translate (A : Set ℤ) (c u v : ℤ) :
    count {t | c+t ∈ A} u v = count A (c+u) (c+v) := by
  classical
  unfold count
  apply Finset.card_bij (fun t _ => c+t)
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    exact mem_occupied.mpr ⟨by omega,by omega,htA⟩
  · intro t ht t' ht' he
    omega
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    refine ⟨t-c,?_,by omega⟩
    apply mem_occupied.mpr
    refine ⟨by omega,by omega,?_⟩
    change c+(t-c) ∈ A
    simpa only [add_sub_cancel] using htA

def modularWindow (P p H : ℤ) : Set ℤ := {t | (p*t)%P < H}

theorem window_periodic (P p H : ℤ) : IsPeriodic (modularWindow P p H) P := by
  intro t
  change (p*(t+P))%P < H ↔ (p*t)%P < H
  rw [mul_add,Int.add_mul_emod_self_right]

theorem inv_mul_mod {P p U V : ℤ} (hbez : U*p+V*P=1) (x : ℤ) :
    (U*((p*x)%P))%P = x%P := by
  have hunit : U*p ≡ 1 [ZMOD P] := by
    apply Int.modEq_of_dvd
    refine ⟨V,?_⟩
    nlinarith only [hbez]
  have hh := hunit.mul_right x
  change (U*((p*x)%P))%P = x%P
  calc
    _ = (U*(p*x))%P := by simp only [Int.mul_emod,Int.emod_emod]
    _ = ((U*p)*x)%P := by congr 1; ring
    _ = x%P := by simpa only [Int.ModEq,one_mul] using hh

/-- Coprime modular multiplication permutes the residue interval. -/
theorem window_count {P p H U V : ℤ} (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hbez : U*p+V*P=1) : (count (modularWindow P p H) 0 P : ℤ) = H := by
  classical
  have hcard : count (modularWindow P p H) 0 P = (Finset.Ico 0 H).card := by
    unfold count
    apply Finset.card_bij (fun t _ => (p*t)%P)
    · intro t ht
      obtain ⟨ht0,htP,htW⟩ := mem_occupied.mp ht
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hP),htW⟩
    · intro t ht t' ht' he
      obtain ⟨ht0,htP,_⟩ := mem_occupied.mp ht
      obtain ⟨ht'0,ht'P,_⟩ := mem_occupied.mp ht'
      have hh := congrArg (fun z => (U*z)%P) he
      rw [inv_mul_mod hbez,inv_mul_mod hbez,Int.emod_eq_of_lt ht0 htP,
        Int.emod_eq_of_lt ht'0 ht'P] at hh
      exact hh
    · intro r hr
      obtain ⟨hr0,hrH⟩ := Finset.mem_Ico.mp hr
      have hrP : r < P := lt_of_lt_of_le hrH hHP
      have hbez' : p*U+V*P=1 := by nlinarith only [hbez]
      have hinv : (p*((U*r)%P))%P = r := by
        rw [inv_mul_mod hbez',Int.emod_eq_of_lt hr0 hrP]
      refine ⟨(U*r)%P,?_,hinv⟩
      apply mem_occupied.mpr
      refine ⟨Int.emod_nonneg _ (ne_of_gt hP),Int.emod_lt_of_pos _ hP,?_⟩
      change (p*((U*r)%P))%P < H
      rw [hinv]
      exact hrH
  rw [hcard,Int.card_Ico_of_le 0 H hH,sub_zero]

theorem window_upperDensity {P p H U V : ℤ} (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hbez : U*p+V*P=1) : upperDensity (modularWindow P p H) = (H:ℝ)/(P:ℝ) := by
  rw [periodic_upperDensity hP (window_periodic P p H)]
  have hc := window_count hP hH hHP hbez
  have hcR : (count (modularWindow P p H) 0 P : ℝ) = H := by exact_mod_cast hc
  rw [hcR]

/-- If a forbidden step lands outside the two end windows, its two endpoints
cannot both lie in the character packing. -/
theorem window_avoids_step {P p H d t : ℤ} (hP : 0 < P)
    (hdlo : H ≤ (p*d)%P) (hdhi : (p*d)%P ≤ P-H)
    (ht : t ∈ modularWindow P p H) : t+d ∉ modularWindow P p H := by
  intro htd
  change (p*t)%P < H at ht
  change (p*(t+d))%P < H at htd
  have hx0 := Int.emod_nonneg (p*t) (ne_of_gt hP)
  have hy0 := Int.emod_nonneg (p*(t+d)) (ne_of_gt hP)
  have hd0 := Int.emod_nonneg (p*d) (ne_of_gt hP)
  have hdP := Int.emod_lt_of_pos (p*d) hP
  have hxy : (p*(t+d))%P = ((p*t)%P+(p*d)%P)%P := by
    rw [mul_add,Int.add_emod]
  have hsum : (p*t)%P+(p*d)%P < P := by omega
  rw [hxy,Int.emod_eq_of_lt (by omega) hsum] at htd
  omega

theorem gcd_dvd_residue (P p d : ℤ) : (Int.gcd p P : ℤ) ∣ (p*d)%P := by
  have hg1 := Int.gcd_dvd_left p P
  have hg2 := Int.gcd_dvd_right p P
  rw [Int.emod_def]
  exact dvd_sub (dvd_mul_of_dvd_left hg1 d) (dvd_mul_of_dvd_left hg2 ((p*d)/P))

theorem gcd_dvd_distance_numerator (P p d : ℤ) :
    (Int.gcd p P : ℤ) ∣ min ((p*d)%P) (P-(p*d)%P) := by
  have h1 := gcd_dvd_residue P p d
  have h2 := dvd_sub (Int.gcd_dvd_right p P) h1
  by_cases h : (p*d)%P ≤ P-(p*d)%P
  · rwa [min_eq_left h]
  · rwa [min_eq_right (le_of_lt (lt_of_not_ge h))]

/-- A nonprimitive character has the same density formula whenever its kernel
size divides the window length. This includes the explicit optimal character. -/
theorem window_upperDensity_of_gcd_dvd {P p H : ℤ}
    (hP : 0 < P) (hH : 0 ≤ H) (hHP : H ≤ P)
    (hgH : (Int.gcd p P : ℤ) ∣ H) :
    upperDensity (modularWindow P p H) = (H:ℝ)/(P:ℝ) := by
  have hg : 0 < Int.gcd p P := Int.gcd_pos_of_ne_zero_right p (ne_of_gt hP)
  let g : ℤ := Int.gcd p P
  have hgZ : 0 < g := by dsimp [g]; exact_mod_cast hg
  obtain ⟨p',P',hcop,hp',hP'⟩ := Int.exists_gcd_one hg
  change p = p'*g at hp'
  change P = P'*g at hP'
  obtain ⟨H',hH'⟩ := hgH
  change H = g*H' at hH'
  have hPpos : 0 < P' := by
    apply pos_of_mul_pos_left (b:=g)
    · simpa only [←hP'] using hP
    · exact le_of_lt hgZ
  have hHnonneg : 0 ≤ H' := by
    apply (mul_nonneg_iff_of_pos_left hgZ).mp
    rwa [←hH']
  have hHP' : H' ≤ P' := by
    apply (mul_le_mul_iff_of_pos_left hgZ).mp
    nlinarith only [hHP,hH',hP']
  obtain ⟨U,V,hbez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hmod : ∀ x : ℤ, (p*x)%P = g*((p'*x)%P') := by
    intro x
    rw [hp',hP']
    calc
      (p'*g*x)%(P'*g) = (g*(p'*x))%(g*P') := by congr 1 <;> ring
      _ = g*((p'*x)%P') := Int.mul_emod_mul_of_pos _ _ hgZ
  have hsets : modularWindow P p H = modularWindow P' p' H' := by
    ext x
    change (p*x)%P < H ↔ (p'*x)%P' < H'
    rw [hmod,hH',mul_lt_mul_iff_of_pos_left hgZ]
  rw [hsets,window_upperDensity hPpos hHnonneg hHP' hbez,hH',hP']
  push_cast
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hgZ)
  field_simp

end NonmixedGap
-- from Conjectures.LonelinessPacking.lean

/-! The character lower bound for any nonempty finite list of integer
differences. Every rational-time clearance is attained by an actual periodic
avoiding set, with the original denominator as a period. -/

namespace Loneliness.Packing

def Avoids (ds : List ℕ) (A : Set ℤ) : Prop :=
  ∀ d ∈ ds, ∀ t ∈ A, t + (d : ℤ) ∉ A

noncomputable def density (ds : List ℕ) : ℝ :=
  sSup {x : ℝ | ∃ A : Set ℤ, Avoids ds A ∧ NonmixedGap.upperDensity A = x}

theorem avoids_empty (ds : List ℕ) : Avoids ds ∅ := by
  intro d hd t ht
  exact False.elim ht

theorem upperDensity_le_one (A : Set ℤ) : NonmixedGap.upperDensity A ≤ 1 := by
  apply NonmixedGap.uniform_count_upper A 1 0
  intro u v huv
  have h := NonmixedGap.count_le_length A huv
  simp only [one_mul, add_zero]
  exact_mod_cast h

theorem density_range_nonempty (ds : List ℕ) :
    {x : ℝ | ∃ A : Set ℤ, Avoids ds A ∧ NonmixedGap.upperDensity A = x}.Nonempty := by
  exact ⟨NonmixedGap.upperDensity ∅, ∅, avoids_empty ds, rfl⟩

theorem density_range_bddAbove (ds : List ℕ) :
    BddAbove {x : ℝ | ∃ A : Set ℤ, Avoids ds A ∧ NonmixedGap.upperDensity A = x} := by
  refine ⟨1, ?_⟩
  rintro x ⟨A, _, rfl⟩
  exact upperDensity_le_one A

theorem upperDensity_le_density {ds : List ℕ} {A : Set ℤ} (hA : Avoids ds A) :
    NonmixedGap.upperDensity A ≤ density ds :=
  le_csSup (density_range_bddAbove ds) ⟨A, hA, rfl⟩

theorem density_le {ds : List ℕ} {r : ℝ}
    (h : ∀ A : Set ℤ, Avoids ds A → NonmixedGap.upperDensity A ≤ r) :
    density ds ≤ r := by
  apply csSup_le (density_range_nonempty ds)
  rintro x ⟨A, hA, rfl⟩
  exact h A hA

theorem rational_packing_fraction (ds : List ℕ) (hne : ds ≠ []) (P p : ℤ)
    (hP : 0 < P) :
    ∃ A : Set ℤ, NonmixedGap.IsPeriodic A P ∧ Avoids ds A ∧
      NonmixedGap.upperDensity A = clearance ds ((p : ℝ) / P) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hdistance : ∀ d : ℕ, distance ((d : ℝ) * ((p : ℝ) / P)) =
      ((min ((p * (d : ℤ)) % P) (P - (p * (d : ℤ)) % P) : ℤ) : ℝ) / P := by
    intro d
    have he : (d : ℝ) * ((p : ℝ) / P) = ((p * (d : ℤ) : ℤ) : ℝ) / P := by
      push_cast
      ring
    rw [he, distance_int_div _ _ hP]
  obtain ⟨d, hd, heq⟩ := clearance_eq_member hne ((p : ℝ) / P)
  let H : ℤ := min ((p * (d : ℤ)) % P) (P - (p * (d : ℤ)) % P)
  have hratio : clearance ds ((p : ℝ) / P) = (H : ℝ) / P := by
    rw [heq, hdistance]
  have hr0 := Int.emod_nonneg (p * (d : ℤ)) (ne_of_gt hP)
  have hrP := Int.emod_lt_of_pos (p * (d : ℤ)) hP
  have hH : 0 ≤ H := le_min hr0 (by omega)
  have hHP : H ≤ P := by
    have hh : H ≤ (p * (d : ℤ)) % P := min_le_left _ _
    omega
  refine ⟨NonmixedGap.modularWindow P p H, NonmixedGap.window_periodic P p H, ?_, ?_⟩
  · intro e he t ht
    have hc := clearance_le_of_mem he ((p : ℝ) / P)
    rw [hratio, hdistance] at hc
    have hmin : H ≤ min ((p * (e : ℤ)) % P) (P - (p * (e : ℤ)) % P) := by
      exact_mod_cast (div_le_div_iff_of_pos_right hPR).mp hc
    have hlow := hmin.trans (min_le_left _ _)
    have hhigh : (p * (e : ℤ)) % P ≤ P - H := by
      have hh := hmin.trans (min_le_right _ _)
      omega
    exact NonmixedGap.window_avoids_step hP hlow hhigh ht
  · rw [NonmixedGap.window_upperDensity_of_gcd_dvd hP hH hHP
      (NonmixedGap.gcd_dvd_distance_numerator P p d), hratio]

theorem rational_packing (ds : List ℕ) (hne : ds ≠ []) (q : ℚ) :
    ∃ (A : Set ℤ) (P : ℤ), 0 < P ∧ NonmixedGap.IsPeriodic A P ∧
      Avoids ds A ∧ NonmixedGap.upperDensity A = clearance ds (q : ℝ) := by
  have hP : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  obtain ⟨A, hp, ha, hv⟩ := rational_packing_fraction ds hne q.den q.num hP
  refine ⟨A, q.den, hP, hp, ha, ?_⟩
  simpa only [Rat.cast_def, Int.cast_natCast] using hv

theorem value_le_density (ds : List ℕ) (hne : ds ≠ []) : value ds ≤ density ds := by
  apply value_le_of_rat
  intro q
  obtain ⟨A, P, _, _, hA, hval⟩ := rational_packing ds hne q
  rw [←hval]
  exact upperDensity_le_density hA

theorem avoids_translate {ds : List ℕ} {A : Set ℤ} (hA : Avoids ds A) (u : ℤ) :
    Avoids ds {t : ℤ | u + t ∈ A} := by
  intro d hd t ht htd
  apply hA d hd (u + t) ht
  change u + (t + (d : ℤ)) ∈ A at htd
  simpa only [add_assoc] using htd

end Loneliness.Packing
-- from Conjectures.HaralambisCounting.lean

namespace Haralambis

noncomputable def occupancy (A : Set ℤ) (t : ℕ) : ℤ := by
  classical
  exact if (t : ℤ) ∈ A then 1 else 0

theorem occupancy_zero_or_one (A : Set ℤ) (t : ℕ) :
    occupancy A t = 0 ∨ occupancy A t = 1 := by
  classical
  by_cases h : (t : ℤ) ∈ A <;> simp [occupancy, h]

theorem occupancy_sum_count (A : Set ℤ) (n : ℕ) :
    (∑ t ∈ Finset.range n, occupancy A t) = (NonmixedGap.count A 0 n : ℤ) := by
  classical
  have hc : ((Finset.range n).filter (fun t : ℕ => (t : ℤ) ∈ A)).card =
      NonmixedGap.count A 0 n := by
    unfold NonmixedGap.count
    apply Finset.card_bij (fun (t : ℕ) _ => (t : ℤ))
    · intro t ht
      obtain ⟨htn, htA⟩ := Finset.mem_filter.mp ht
      have hlt := Finset.mem_range.mp htn
      exact NonmixedGap.mem_occupied.mpr ⟨by positivity, by exact_mod_cast hlt, htA⟩
    · intro t ht u hu he
      exact_mod_cast he
    · intro t ht
      obtain ⟨ht0, htn, htA⟩ := NonmixedGap.mem_occupied.mp ht
      have hcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
      refine ⟨t.toNat, ?_, hcast⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · simpa only [hcast] using htA
  simp only [occupancy, Finset.sum_boole, hc]

theorem mem_speeds (d : Fin 3 → ℕ) (i : Fin 3) : d i ∈ speeds d := by
  fin_cases i <;> simp [speeds]

theorem occupancy_avoids {d : Fin 3 → ℕ} {A : Set ℤ}
    (hA : Loneliness.Packing.Avoids (speeds d) A) (i : Fin 3) (t : ℕ) :
    occupancy A t + occupancy A (t + d i) ≤ 1 := by
  classical
  have hn := hA (d i) (mem_speeds d i) (t : ℤ)
  by_cases ht : (t : ℤ) ∈ A
  · have hnt : ((t + d i : ℕ) : ℤ) ∉ A := by
      simpa only [Nat.cast_add] using hn ht
    simp only [occupancy, ite_eq_left ht, ite_eq_right hnt, add_zero, le_refl]
  · simp only [occupancy, ite_eq_right ht, zero_add]
    split_ifs <;> omega

noncomputable def pairCount (d : Fin 3 → ℕ) (A : Set ℤ) (i j : Fin 3) : ℕ :=
  NonmixedGap.count A 0 ((d i + d j : ℕ) : ℤ)

noncomputable def pairRatio (d : Fin 3 → ℕ) (A : Set ℤ) (i j : Fin 3) : ℝ :=
  (pairCount d A i j : ℝ) / (d i + d j : ℕ)

noncomputable def minRatio (d : Fin 3 → ℕ) (A : Set ℤ) : ℝ :=
  min (pairRatio d A 0 1) (min (pairRatio d A 0 2) (pairRatio d A 1 2))

theorem pairRatio_comm (d : Fin 3 → ℕ) (A : Set ℤ) (i j : Fin 3) :
    pairRatio d A i j = pairRatio d A j i := by
  simp only [pairRatio, pairCount, Nat.add_comm]

theorem minRatio_nonneg (d : Fin 3 → ℕ) (A : Set ℤ) : 0 ≤ minRatio d A := by
  dsimp [minRatio, pairRatio]
  positivity

theorem minRatio_le_pair (d : Fin 3 → ℕ) (A : Set ℤ) (i j : Fin 3) (hij : i ≠ j) :
    minRatio d A ≤ pairRatio d A i j := by
  have h01 : minRatio d A ≤ pairRatio d A 0 1 := min_le_left _ _
  have h02 : minRatio d A ≤ pairRatio d A 0 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h12 : minRatio d A ≤ pairRatio d A 1 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact h01
    | exact h02
    | exact h12
    | exact h01.trans_eq (pairRatio_comm d A 0 1)
    | exact h02.trans_eq (pairRatio_comm d A 0 2)
    | exact h12.trans_eq (pairRatio_comm d A 1 2)

theorem minRatio_le_value_of_periods (d : Fin 3 → ℕ) (A : Set ℤ)
    (hd : ∀ i, 0 < d i)
    (hperiods : ∃ w : Fin 3 → ℤ, (∀ i, w i % 2 = 1) ∧
      ∀ i j, i ≠ j → |(d j : ℤ) * w i - (d i : ℤ) * w j| ≤
        (d i : ℤ) + d j - 2 * ∑ t ∈ Finset.range (d i + d j), occupancy A t) :
    minRatio d A ≤ Loneliness.value (speeds d) := by
  obtain ⟨w, hw, hb⟩ := hperiods
  apply value_ge_of_odd_vector d w (minRatio d A) hd hw
  intro i j hij
  have hbound := hb i j hij
  rw [occupancy_sum_count] at hbound
  have hboundR : |(d j : ℝ) * w i - (d i : ℝ) * w j| ≤
      (d i : ℝ) + d j - 2 * (pairCount d A i j : ℝ) := by
    dsimp [pairCount]
    exact_mod_cast hbound
  have hpos : (0 : ℝ) < (d i + d j : ℕ) := by
    have hi := hd i
    have hj := hd j
    positivity
  have hratio := (le_div_iff₀ hpos).mp (minRatio_le_pair d A i j hij)
  push_cast at hratio
  nlinarith only [hboundR, hratio]

theorem short_interval_of_minRatio (d : Fin 3 → ℕ) (A : Set ℤ) (δ : ℝ)
    (hd : ∀ i, 0 < d i) (h : minRatio d A ≤ δ) :
    ∃ i j : Fin 3, i ≠ j ∧
      (pairCount d A i j : ℝ) ≤ δ * (d i + d j : ℕ) := by
  have hconvert : ∀ i j : Fin 3, pairRatio d A i j ≤ δ →
      (pairCount d A i j : ℝ) ≤ δ * (d i + d j : ℕ) := by
    intro i j hij
    apply (div_le_iff₀ ?_).mp hij
    have hi := hd i
    have hj := hd j
    positivity
  rcases min_le_iff.mp h with h01 | hrest
  · exact ⟨0, 1, by decide, hconvert 0 1 h01⟩
  · rcases min_le_iff.mp hrest with h02 | h12
    · exact ⟨0, 2, by decide, hconvert 0 2 h02⟩
    · exact ⟨1, 2, by decide, hconvert 1 2 h12⟩

end Haralambis
-- from Conjectures.LonelinessCriticalSecond.lean

/-! Exact values for the second critical four-speed family with a fifth speed
divisible by five. The uniform proof uses seven intervals on a half-period. -/

namespace Loneliness

theorem second_family_upper_half (s : ℕ) (hs : 2 ≤ s) (r : ℝ)
    (hr : (5 * (s : ℝ) + 1) * r = s)
    (hlo : 2 / 11 ≤ r) (_hhi : r ≤ 1 / 5)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    clearance [1, 3, 4, 7, 5 * s] t ≤ r := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsn : 0 ≤ 5 * (s : ℝ) := by positivity
  have hrn : 0 ≤ r := by linarith
  by_cases h₁ : t ≤ r
  · apply clearance_le_if_near (d := 1) (by simp) (k := 0) <;> norm_num <;> linarith
  by_cases h₂ : t ≤ (1 - r) / 4
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₁) hsn
    have htu := mul_le_mul_of_nonneg_left h₂ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_cases h₃ : t ≤ (1 + r) / 4
  · apply clearance_le_if_near (d := 4) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₄ : t ≤ (1 + r) / 3
  · apply clearance_le_if_near (d := 3) (by simp) (k := 1) <;>
      norm_num <;> linarith
  by_cases h₅ : t ≤ (3 - r) / 7
  · have htl := mul_le_mul_of_nonneg_left (le_of_not_ge h₄) hsn
    have htu := mul_le_mul_of_nonneg_left h₅ hsn
    apply clearance_le_if_near (d := 5 * s) (by simp) (k := 2 * (s : ℤ))
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_cases h₆ : t ≤ (3 + r) / 7
  · apply clearance_le_if_near (d := 7) (by simp) (k := 3) <;>
      norm_num <;> linarith
  · apply clearance_le_if_near (d := 4) (by simp) (k := 2) <;>
      norm_num <;> linarith

theorem second_family_value (s : ℕ) (hs : 2 ≤ s) :
    value [1, 3, 4, 7, 5 * s] = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  let r : ℝ := (s : ℝ) / (5 * (s : ℝ) + 1)
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < 5 * (s : ℝ) + 1 := by positivity
  have hr : (5 * (s : ℝ) + 1) * r = s := by dsimp [r]; field_simp
  have hlo : 2 / 11 ≤ r := by dsimp [r]; apply (le_div_iff₀ hd).mpr; linarith
  have hhi : r ≤ 1 / 5 := by dsimp [r]; apply (div_le_iff₀ hd).mpr; linarith
  have hrn : 0 ≤ r := by linarith
  have ht : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrn, by linarith⟩
  have hlower : r ≤ clearance [1, 3, 4, 7, 5 * s] r := by
    apply le_clearance (by linarith)
    intro d hdmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl
    · apply distance_lower_of_cell (k := 0)
      · norm_num
      · norm_num; linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 0) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := 1) <;> norm_num <;> linarith
    · apply distance_lower_of_cell (k := (s : ℤ) - 1) <;> push_cast <;> nlinarith
  apply le_antisymm
  · apply value_le
    intro t ht
    by_cases hth : t ≤ 1 / 2
    · exact second_family_upper_half s hs r hr hlo hhi ht.1 hth
    · rw [← clearance_reflection _ t]
      apply second_family_upper_half s hs r hr hlo hhi <;> linarith [ht.2]
  · exact hlower.trans (le_value ht)

def second_family_one_cover : List Segment := [
  ⟨-2 / 11, 2 / 11, 1, 0⟩,
  ⟨9 / 55, 13 / 55, 5, 1⟩,
  ⟨9 / 44, 13 / 44, 4, 1⟩,
  ⟨3 / 11, 13 / 33, 3, 1⟩,
  ⟨4 / 11, 24 / 55, 5, 2⟩,
  ⟨31 / 77, 5 / 11, 7, 3⟩,
  ⟨5 / 11, 6 / 11, 4, 2⟩,
  ⟨6 / 11, 46 / 77, 7, 4⟩,
  ⟨31 / 55, 7 / 11, 5, 3⟩,
  ⟨20 / 33, 8 / 11, 3, 2⟩,
  ⟨31 / 44, 35 / 44, 4, 3⟩,
  ⟨42 / 55, 46 / 55, 5, 4⟩,
  ⟨9 / 11, 13 / 11, 1, 1⟩]

theorem second_family_one_value : value [1, 3, 4, 7, 5] = (2 / 11 : ℝ) := by
  have h := certified_value (ds := [1, 3, 4, 7, 5]) (r := 2 / 11)
    (cs := second_family_one_cover) (t := 5 / 11) (ks := [0, 1, 1, 3, 2])
    (by norm_num [second_family_one_cover, Segment.Valid])
    (by norm_num [second_family_one_cover, coversFrom])
    (by norm_num [LowerCertificate]) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem second_family_spectrum (s : ℕ) (hs : 1 ≤ s) :
    ∃ k : ℕ, 1 ≤ k ∧ value [1, 3, 4, 7, 5 * s] =
      (k : ℝ) / (5 * (k : ℝ) + 1) := by
  by_cases hs₁ : s = 1
  · subst s
    refine ⟨2, by omega, ?_⟩
    norm_num [second_family_one_value]
  · exact ⟨s, hs, second_family_value s (by omega)⟩

end Loneliness
-- from Conjectures.LonelinessCriticalFamilies.lean

/-! Classification of both critical families of primitive five-speed lists.
Every such list either has loneliness at least one fifth, or has exactly
`s/(5*s+1)` for a positive integer `s`. No external classification result is
assumed. -/

namespace Loneliness.CriticalFamilies

def SpectrumForm (ds : List ℕ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1)

def ContainsCriticalQuadruple (ds : List ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧
    (([1, 2, 3, 4].map (fun m => d * m)) ⊆ ds ∨
      ([1, 3, 4, 7].map (fun m => d * m)) ⊆ ds)

theorem append_classification (base : List ℕ)
    (hbase : ∀ m ∈ base, m % 5 ≠ 0)
    (hspec : ∀ s : ℕ, 1 ≤ s → SpectrumForm (base ++ [5 * s]))
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    (1 / 5 : ℝ) ≤ value ((base.map (fun m => d * m)) ++ [a]) ∨
      SpectrumForm ((base.map (fun m => d * m)) ++ [a]) := by
  by_cases hd₁ : d = 1
  · subst d
    have hmap : base.map (fun m => 1 * m) = base := by simp
    rw [hmap]
    by_cases hres : a % 5 = 0
    · have haseq : a = 5 * (a / 5) := by omega
      have has : 1 ≤ a / 5 := by omega
      rw [haseq]
      exact Or.inr (hspec (a / 5) has)
    · apply Or.inl
      apply fifth_of_all_nonzero_residues
      intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hbase m hm
      · have hma : m = a := List.mem_singleton.mp hm
        simpa [hma] using hres
  · exact Or.inl (fifth_of_dilation base hbase a d (by omega) hcop)

theorem classification_of_base {base ds : List ℕ}
    (hbase : base.Nodup) (hbase_len : base.length = 4)
    (hres : ∀ m ∈ base, m % 5 ≠ 0)
    (hspec : ∀ s : ℕ, 1 ≤ s → SpectrumForm (base ++ [5 * s]))
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1)
    (d : ℕ) (hd : 0 < d) (hsub : (base.map (fun m => d * m)) ⊆ ds) :
    (1 / 5 : ℝ) ≤ value ds ∨ SpectrumForm ds := by
  have hscaled : (base.map (fun m => d * m)).Nodup :=
    List.Nodup.map (mul_right_injective₀ (ne_of_gt hd)) hbase
  obtain ⟨a, hperm⟩ := subset_four_completion hscaled (by simpa using hbase_len) hlen hsub
  have ha : 0 < a := hpos a (hperm.mem_iff.mpr (by simp))
  have hcop : Nat.Coprime a d := primitive_coprime hperm hprim
  have hv := value_perm hperm
  simp only [SpectrumForm, hv]
  exact append_classification base hres hspec a d ha hd hcop

theorem critical_family_classification {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1) (hcrit : ContainsCriticalQuadruple ds) :
    (1 / 5 : ℝ) ≤ value ds ∨ SpectrumForm ds := by
  obtain ⟨d, hd, hsub | hsub⟩ := hcrit
  · apply classification_of_base (base := [1, 2, 3, 4])
      (by decide) (by rfl) ?_ ?_ hlen hpos hprim d hd hsub
    · norm_num
    · intro s hs
      exact ⟨s, hs, five_family_value s hs⟩
  · apply classification_of_base (base := [1, 3, 4, 7])
      (by decide) (by rfl) ?_ ?_ hlen hpos hprim d hd hsub
    · norm_num
    · intro s hs
      exact second_family_spectrum s hs

theorem critical_family_below_threshold {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ m ∈ ds, 0 < m)
    (hprim : ds.foldr Nat.gcd 0 = 1) (hcrit : ContainsCriticalQuadruple ds)
    (hbelow : value ds < 1 / 5) :
    ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  rcases critical_family_classification hlen hpos hprim hcrit with hge | hspec
  · exact False.elim (not_lt_of_ge hge hbelow)
  · exact hspec

end Loneliness.CriticalFamilies
-- from Conjectures.LonelinessNormalization.lean

/-! Dilation invariance and gcd normalization of finite integer-speed lists. -/

namespace Loneliness.Normalization

def gcd (ds : List ℕ) : ℕ := ds.foldr Nat.gcd 0

def normalize (ds : List ℕ) : List ℕ := ds.map (fun a => a / gcd ds)

theorem clearance_scale (ds : List ℕ) (d : ℕ) (t : ℝ) :
    clearance (ds.map (fun a => d * a)) t = clearance ds ((d : ℝ) * t) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.map_cons, clearance, ih]
    congr 1
    congr 1
    push_cast
    ring

theorem value_scale (ds : List ℕ) (d : ℕ) (hd : 0 < d) :
    value (ds.map (fun a => d * a)) = value ds := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  apply le_antisymm
  · apply value_le
    intro t ht
    rw [clearance_scale]
    exact CriticalFamilies.le_value_any ds ((d : ℝ) * t)
  · apply value_le
    intro t ht
    have htu : t / (d : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg ht.1 hd'.le, ?_⟩
      apply (div_le_one hd').mpr
      exact ht.2.trans hd₁
    have hdu : (d : ℝ) * (t / d) = t := by field_simp
    have heq := clearance_scale ds d (t / (d : ℝ))
    rw [hdu] at heq
    rw [← heq]
    exact le_value htu

theorem gcd_dvd_mem {ds : List ℕ} {a : ℕ} (ha : a ∈ ds) : gcd ds ∣ a := by
  induction ds with
  | nil => simp at ha
  | cons b ds ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right b (gcd ds)).trans (ih ha)

theorem gcd_pos {ds : List ℕ} (hne : ds ≠ []) (hpos : ∀ a ∈ ds, 0 < a) :
    0 < gcd ds := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons a ds => exact Nat.gcd_pos_of_pos_left (gcd ds) (hpos a (by simp))

theorem gcd_scale (ds : List ℕ) (d : ℕ) :
    gcd (ds.map (fun a => d * a)) = d * gcd ds := by
  induction ds with
  | nil => simp [gcd]
  | cons a ds ih =>
    change Nat.gcd (d * a) (gcd (ds.map (fun a => d * a))) = d * Nat.gcd a (gcd ds)
    rw [ih, Nat.gcd_mul_left]

theorem rescale_normalize (ds : List ℕ) :
    (normalize ds).map (fun a => gcd ds * a) = ds := by
  unfold normalize
  rw [List.map_map]
  calc
    _ = ds.map id := by
      apply List.map_congr_left
      intro a ha
      exact Nat.mul_div_cancel' (gcd_dvd_mem ha)
    _ = ds := List.map_id ds

theorem value_normalize (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) : value (normalize ds) = value ds := by
  have h := value_scale (normalize ds) (gcd ds) (gcd_pos hne hpos)
  rw [rescale_normalize] at h
  exact h.symm

theorem normalize_primitive (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) : gcd (normalize ds) = 1 := by
  have hg := gcd_pos hne hpos
  have h := gcd_scale (normalize ds) (gcd ds)
  rw [rescale_normalize] at h
  apply (mul_right_injective₀ (ne_of_gt hg))
  simpa using h.symm

@[simp] theorem normalize_length (ds : List ℕ) : (normalize ds).length = ds.length := by
  simp [normalize]

theorem normalize_positive (ds : List ℕ) (hpos : ∀ a ∈ ds, 0 < a) :
    ∀ a ∈ normalize ds, 0 < a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hcancel := Nat.mul_div_cancel' (gcd_dvd_mem hb)
  have hbpos := hpos b hb
  by_contra hn
  have hz : b / gcd ds = 0 := Nat.eq_zero_of_not_pos hn
  rw [hz, Nat.mul_zero] at hcancel
  omega

theorem normalize_nodup {ds : List ℕ} (hdistinct : ds.Nodup) :
    (normalize ds).Nodup := by
  apply List.Nodup.map_on ?_ hdistinct
  intro a ha b hb hab
  calc
    a = gcd ds * (a / gcd ds) := (Nat.mul_div_cancel' (gcd_dvd_mem ha)).symm
    _ = gcd ds * (b / gcd ds) := congrArg (fun n => gcd ds * n) hab
    _ = b := Nat.mul_div_cancel' (gcd_dvd_mem hb)

theorem primitive_representative (ds : List ℕ) (hne : ds ≠ [])
    (hpos : ∀ a ∈ ds, 0 < a) (hdistinct : ds.Nodup) :
    ∃ ns : List ℕ, ns.length = ds.length ∧ ns.Nodup ∧
      (∀ a ∈ ns, 0 < a) ∧ ns.foldr Nat.gcd 0 = 1 ∧ value ns = value ds := by
  exact ⟨normalize ds, normalize_length ds, normalize_nodup hdistinct,
    normalize_positive ds hpos, normalize_primitive ds hne hpos,
    value_normalize ds hne hpos⟩

theorem normalize_dilation_subset {base ds : List ℕ} (h₁ : 1 ∈ base)
    (hpos : ∀ a ∈ ds, 0 < a) (d : ℕ)
    (hsub : base.map (fun m => d * m) ⊆ ds) :
    base.map (fun m => (d / gcd ds) * m) ⊆ normalize ds := by
  have hdmem : d ∈ ds := hsub (List.mem_map.mpr ⟨1, h₁, by simp⟩)
  have hgne : 0 < gcd ds := gcd_pos (by intro h; simp [h] at hdmem) hpos
  have hgdd := gcd_dvd_mem hdmem
  intro a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  apply List.mem_map.mpr
  refine ⟨d * m, hsub (List.mem_map.mpr ⟨m, hm, rfl⟩), ?_⟩
  apply (mul_right_injective₀ (ne_of_gt hgne))
  calc
    gcd ds * (d * m / gcd ds) = d * m :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_left hgdd m)
    _ = (gcd ds * (d / gcd ds)) * m := by rw [Nat.mul_div_cancel' hgdd]
    _ = gcd ds * (d / gcd ds * m) := by ring

theorem normalize_critical {ds : List ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (hcrit : CriticalFamilies.ContainsCriticalQuadruple ds) :
    CriticalFamilies.ContainsCriticalQuadruple (normalize ds) := by
  obtain ⟨d, hd, hsub | hsub⟩ := hcrit
  · have hdmem : d ∈ ds := hsub (by simp)
    have hnd : 0 < d / gcd ds :=
      normalize_positive ds hpos _ (List.mem_map.mpr ⟨d, hdmem, rfl⟩)
    exact ⟨d / gcd ds, hnd, Or.inl (normalize_dilation_subset (by simp) hpos d hsub)⟩
  · have hdmem : d ∈ ds := hsub (by simp)
    have hnd : 0 < d / gcd ds :=
      normalize_positive ds hpos _ (List.mem_map.mpr ⟨d, hdmem, rfl⟩)
    exact ⟨d / gcd ds, hnd, Or.inr (normalize_dilation_subset (by simp) hpos d hsub)⟩

theorem critical_family_below_threshold {ds : List ℕ}
    (hlen : ds.length = 5) (hpos : ∀ a ∈ ds, 0 < a)
    (hcrit : CriticalFamilies.ContainsCriticalQuadruple ds)
    (hbelow : value ds < 1 / 5) :
    ∃ s : ℕ, 1 ≤ s ∧ value ds = (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hv := value_normalize ds hne hpos
  have h := CriticalFamilies.critical_family_below_threshold
    (ds := normalize ds) (by simpa using hlen) (normalize_positive ds hpos)
    (normalize_primitive ds hne hpos) (normalize_critical hpos hcrit)
    (by simpa [hv] using hbelow)
  simpa only [hv] using h

end Loneliness.Normalization
-- from Conjectures.NonmixedGapResidues.lean

namespace NonmixedGap

def residueSlice (A : Set ℤ) (g r : ℤ) : Set ℤ := {t | r+g*t ∈ A}

/-- Exact decomposition into the residue classes of a positive scale. -/
theorem count_residue_blocks (A : Set ℤ) {g : ℤ} (hg : 0 < g) (u v : ℤ) :
    count A (g*u) (g*v) =
      ∑ r ∈ Finset.Ico 0 g, count (residueSlice A g r) u v := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s:=occupied A (g*u) (g*v)) (t:=Finset.Ico 0 g) (f:=fun x : ℤ => x%g)
    (by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt hg),Int.emod_lt_of_pos _ hg⟩)
  change (occupied A (g*u) (g*v)).card = _
  rw [hcard]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
  symm
  unfold count
  apply Finset.card_bij (fun t _ => r+g*t)
  · intro t ht
    obtain ⟨htu,htv,htA⟩ := mem_occupied.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_occupied.mpr ⟨?_,?_,htA⟩,?_⟩
    · have hh := mul_le_mul_of_nonneg_left htu (le_of_lt hg)
      linarith only [hh,hr0]
    · have hh := mul_le_mul_of_nonneg_left (show t+1 ≤ v by omega) (le_of_lt hg)
      nlinarith only [hh,hrg]
    · simp only [Int.add_emod,Int.mul_emod,Int.emod_self,zero_mul,Int.zero_emod,add_zero,
        Int.emod_eq_of_lt hr0 hrg]
  · intro t ht t' ht' he
    have hh : g*t=g*t' := by omega
    exact mul_left_cancel₀ (ne_of_gt hg) hh
  · intro x hx
    obtain ⟨hx,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu,hxv,hxA⟩ := mem_occupied.mp hx
    have hxsplit := Int.emod_add_mul_ediv x g
    rw [hxr] at hxsplit
    refine ⟨x/g,mem_occupied.mpr ⟨?_,?_,?_⟩,by omega⟩
    · apply (Int.le_ediv_iff_mul_le hg).mpr
      nlinarith only [hxu]
    · apply (Int.ediv_lt_iff_lt_mul hg).mpr
      nlinarith only [hxv]
    · change r+g*(x/g) ∈ A
      rwa [hxsplit]

/-- Uniform estimates on every residue class give a uniform estimate on the
whole set. The error is independent of the interval's location and length. -/
theorem uniform_count_from_residues (A : Set ℤ) {g : ℤ} (hg : 0 < g)
    (δ C : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      (count (residueSlice A g r) u v : ℝ) ≤ δ*(v-u)+C) :
    ∀ u v : ℤ, u ≤ v →
      (count A u v : ℝ) ≤ δ*(v-u)+(g:ℝ)*(2*δ+C) := by
  intro u v huv
  have hum := Int.emod_nonneg u (ne_of_gt hg)
  have hvm := Int.emod_lt_of_pos v hg
  have hug := Int.emod_lt_of_pos u hg
  have hvg := Int.emod_nonneg v (ne_of_gt hg)
  have huq := Int.emod_add_mul_ediv u g
  have hvq := Int.emod_add_mul_ediv v g
  have hulo : g*(u/g) ≤ u := by omega
  have hvhi : v ≤ g*(v/g+1) := by nlinarith only [hvq,hvm]
  have hqq : u/g ≤ v/g+1 := by
    have hh := Int.ediv_le_ediv hg huv
    omega
  have hlen : g*(v/g+1-u/g) ≤ v-u+2*g := by nlinarith only [huq,hvq,hug,hvg]
  have hmono : (count A u v : ℝ) ≤ (count A (g*(u/g)) (g*(v/g+1)) : ℝ) := by
    exact_mod_cast count_mono A hulo hvhi
  have hc : ((Finset.Ico 0 g).card : ℝ) = (g:ℝ) := by
    have hh := Int.card_Ico_of_le 0 g (le_of_lt hg)
    simp only [sub_zero] at hh
    exact_mod_cast hh
  have hsum : (count A (g*(u/g)) (g*(v/g+1)) : ℝ) ≤
      (g:ℝ)*(δ*((v/g+1-u/g:ℤ):ℝ)+C) := by
    rw [count_residue_blocks A hg]
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ r ∈ Finset.Ico 0 g, (δ*((v/g+1-u/g:ℤ):ℝ)+C) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
        simpa only [Int.cast_sub] using h r hr0 hrg _ _ hqq
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hc]
  have hlenR : (g:ℝ)*((v/g+1-u/g:ℤ):ℝ) ≤ (v:ℝ)-(u:ℝ)+2*(g:ℝ) := by
    exact_mod_cast hlen
  have hm := mul_le_mul_of_nonneg_left hlenR hδ
  nlinarith only [hmono,hsum,hm]

def blowUp (A : Set ℤ) (g : ℤ) : Set ℤ := {x | x/g ∈ A}

theorem residueSlice_blowUp (A : Set ℤ) {g r : ℤ} (hg : 0 < g)
    (hr0 : 0 ≤ r) (hrg : r < g) : residueSlice (blowUp A g) g r = A := by
  ext t
  change (r+g*t)/g ∈ A ↔ t ∈ A
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt hg),Int.ediv_eq_zero_of_lt hr0 hrg,zero_add]

theorem blowUp_periodic {A : Set ℤ} {P g : ℤ} (hg : 0 < g)
    (hA : IsPeriodic A P) : IsPeriodic (blowUp A g) (g*P) := by
  intro x
  change (x+g*P)/g ∈ A ↔ x/g ∈ A
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  exact hA (x/g)

theorem count_blowUp (A : Set ℤ) {g : ℤ} (hg : 0 < g) (u v : ℤ) :
    count (blowUp A g) (g*u) (g*v) = g.toNat*count A u v := by
  rw [count_residue_blocks _ hg]
  calc
    _ = ∑ r ∈ Finset.Ico 0 g, count A u v := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
      rw [residueSlice_blowUp A hg hr0 hrg]
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero,Nat.cast_id]

theorem blowUp_upperDensity {A : Set ℤ} {P g : ℤ}
    (hg : 0 < g) (hP : 0 < P) (hA : IsPeriodic A P) :
    upperDensity (blowUp A g) = upperDensity A := by
  have hcount : (count (blowUp A g) 0 (g*P) : ℝ) = (g:ℝ)*(count A 0 P : ℝ) := by
    have hh := count_residue_blocks (blowUp A g) hg 0 P
    simp only [mul_zero] at hh
    rw [hh]
    push_cast
    have hs : ∑ r ∈ Finset.Ico 0 g, (count (residueSlice (blowUp A g) g r) 0 P : ℝ) =
        ∑ r ∈ Finset.Ico 0 g, (count A 0 P : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr0,hrg⟩ := Finset.mem_Ico.mp hr
      rw [residueSlice_blowUp A hg hr0 hrg]
    rw [hs,Finset.sum_const,nsmul_eq_mul]
    congr 1
    have hh := Int.card_Ico_of_le 0 g (le_of_lt hg)
    simp only [sub_zero] at hh
    exact_mod_cast hh
  rw [periodic_upperDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    periodic_upperDensity hP hA,hcount]
  push_cast
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hg
  exact mul_div_mul_left _ _ hgR

theorem blowUp_lowerDensity {A : Set ℤ} {P g : ℤ}
    (hg : 0 < g) (hP : 0 < P) (hA : IsPeriodic A P) :
    lowerDensity (blowUp A g) = lowerDensity A := by
  rw [periodic_lowerDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    periodic_lowerDensity hP hA]
  rw [←periodic_upperDensity (mul_pos hg hP) (blowUp_periodic hg hA),
    ←periodic_upperDensity hP hA]
  exact blowUp_upperDensity hg hP hA

theorem count_compl (A : Set ℤ) {u v : ℤ} (huv : u ≤ v) :
    (count A u v : ℝ)+(count Aᶜ u v : ℝ) = (v:ℝ)-(u:ℝ) := by
  classical
  have hh : count A u v+count Aᶜ u v = (Finset.Ico u v).card := by
    simpa only [count,occupied,Set.mem_compl_iff] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.Ico u v) (fun x : ℤ => x ∈ A))
  have hlen := Int.card_Ico_of_le u v huv
  have hhI : (count A u v : ℤ)+(count Aᶜ u v : ℤ) = v-u := by
    have hh' : (count A u v : ℤ)+(count Aᶜ u v : ℤ) = ((Finset.Ico u v).card:ℤ) := by
      exact_mod_cast hh
    exact hh'.trans hlen
  exact_mod_cast hhI

theorem uniform_count_from_residues_lower (A : Set ℤ) {g : ℤ} (hg : 0 < g)
    (δ C : ℝ) (hδ : δ ≤ 1)
    (h : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-C ≤ (count (residueSlice A g r) u v : ℝ)) :
    ∀ u v : ℤ, u ≤ v →
      δ*(v-u)-(g:ℝ)*(2*(1-δ)+C) ≤ (count A u v : ℝ) := by
  have hcompl : ∀ r : ℤ, 0 ≤ r → r < g → ∀ u v : ℤ, u ≤ v →
      (count (residueSlice Aᶜ g r) u v : ℝ) ≤ (1-δ)*(v-u)+C := by
    intro r hr0 hrg u v huv
    have hlo := h r hr0 hrg u v huv
    have hh := count_compl (residueSlice A g r) huv
    have he : residueSlice Aᶜ g r = (residueSlice A g r)ᶜ := rfl
    rw [he]
    nlinarith only [hh,hlo]
  have hup := uniform_count_from_residues Aᶜ hg (1-δ) C (by linarith) hcompl
  intro u v huv
  have hh := count_compl A huv
  have hb := hup u v huv
  nlinarith only [hh,hb]

end NonmixedGap
-- from Conjectures.HaralambisDensity.lean

/-! Uniform interval bounds and common-divisor reduction. The primitive local
inequality is an explicit input here, to be supplied by the finite defect and
period certificates in the final theorem module. -/

namespace Haralambis

def lengthBound (d : Fin 3 → ℕ) : ℕ := d 0 + d 1 + d 2

theorem pair_le_lengthBound (d : Fin 3 → ℕ) (i j : Fin 3) (hij : i ≠ j) :
    d i + d j ≤ lengthBound d := by
  fin_cases i <;> fin_cases j <;> simp_all [lengthBound] <;> omega

theorem uniform_count_of_local (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hlocal : ∀ A : Set ℤ, Loneliness.Packing.Avoids (speeds d) A →
      ∃ i j : Fin 3, i ≠ j ∧
        (pairCount d A i j : ℝ) ≤ δ * (d i + d j : ℕ))
    (A : Set ℤ) (hA : Loneliness.Packing.Avoids (speeds d) A) :
    ∀ u v : ℤ, u ≤ v →
      (NonmixedGap.count A u v : ℝ) ≤ δ * (v-u) + (lengthBound d : ℝ) := by
  apply NonmixedGap.local_block_uniform_upper A δ hδ (lengthBound d)
  intro t _
  obtain ⟨i, j, hij, hcount⟩ := hlocal {x : ℤ | t+x ∈ A}
    (Loneliness.Packing.avoids_translate hA t)
  refine ⟨d i+d j, by have hi := hd i; omega, pair_le_lengthBound d i j hij, ?_⟩
  dsimp [pairCount] at hcount
  rw [NonmixedGap.count_translate, add_zero] at hcount
  exact hcount

theorem positive_speeds (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ a ∈ speeds d, 0 < a := by
  intro a ha
  simp only [speeds, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hd 0
  · exact hd 1
  · exact hd 2

def commonDivisor (d : Fin 3 → ℕ) : ℕ := Nat.gcd (Nat.gcd (d 0) (d 1)) (d 2)

def reduced (d : Fin 3 → ℕ) (i : Fin 3) : ℕ := d i / commonDivisor d

theorem commonDivisor_eq_gcd (d : Fin 3 → ℕ) :
    commonDivisor d = Loneliness.Normalization.gcd (speeds d) := by
  simp [commonDivisor, Loneliness.Normalization.gcd, speeds, Nat.gcd_assoc]

theorem commonDivisor_pos (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    0 < commonDivisor d := by
  rw [commonDivisor_eq_gcd]
  exact Loneliness.Normalization.gcd_pos (by simp [speeds]) (positive_speeds d hd)

theorem normalize_speeds (d : Fin 3 → ℕ) :
    Loneliness.Normalization.normalize (speeds d) = speeds (reduced d) := by
  simp [Loneliness.Normalization.normalize, Loneliness.Normalization.gcd,
    speeds, reduced, commonDivisor, Nat.gcd_assoc]

theorem reduced_positive (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    ∀ i, 0 < reduced d i := by
  intro i
  apply Loneliness.Normalization.normalize_positive (speeds d) (positive_speeds d hd)
  rw [normalize_speeds]
  exact mem_speeds (reduced d) i

theorem reduced_primitive (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    commonDivisor (reduced d) = 1 := by
  rw [commonDivisor_eq_gcd, ←normalize_speeds]
  exact Loneliness.Normalization.normalize_primitive (speeds d) (by simp [speeds])
    (positive_speeds d hd)

theorem reconstruct (d : Fin 3 → ℕ) (i : Fin 3) :
    commonDivisor d * reduced d i = d i := by
  have hdiv := Loneliness.Normalization.gcd_dvd_mem (mem_speeds d i)
  rw [←commonDivisor_eq_gcd] at hdiv
  exact Nat.mul_div_cancel' hdiv

theorem scaled_reduced_speeds (d : Fin 3 → ℕ) :
    (speeds (reduced d)).map (fun a => commonDivisor d * a) = speeds d := by
  change [commonDivisor d * reduced d 0, commonDivisor d * reduced d 1,
    commonDivisor d * reduced d 2] = [d 0, d 1, d 2]
  rw [reconstruct, reconstruct, reconstruct]

theorem value_reduced (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    Loneliness.value (speeds (reduced d)) = Loneliness.value (speeds d) := by
  rw [←normalize_speeds]
  exact Loneliness.Normalization.value_normalize (speeds d) (by simp [speeds])
    (positive_speeds d hd)

theorem avoids_residueSlice {ds : List ℕ} {A : Set ℤ} (g : ℕ)
    (hA : Loneliness.Packing.Avoids (ds.map (fun a => g*a)) A) (r : ℤ) :
    Loneliness.Packing.Avoids ds (NonmixedGap.residueSlice A g r) := by
  intro a ha t ht hn
  apply hA (g*a) (List.mem_map.mpr ⟨a, ha, rfl⟩) (r+(g:ℤ)*t) ht
  change r+(g:ℤ)*(t+(a:ℤ)) ∈ A at hn
  convert hn using 1
  push_cast
  ring

theorem scaled_upperDensity (ds : List ℕ) (g : ℕ) (hg : 0 < g) (C : ℝ)
    (hcount : ∀ B : Set ℤ, Loneliness.Packing.Avoids ds B →
      ∀ u v : ℤ, u ≤ v → (NonmixedGap.count B u v : ℝ) ≤
        Loneliness.value ds * (v-u) + C)
    (A : Set ℤ) (hA : Loneliness.Packing.Avoids (ds.map (fun a => g*a)) A) :
    NonmixedGap.upperDensity A ≤ Loneliness.value ds := by
  apply NonmixedGap.uniform_count_upper A _ ((g:ℝ)*(2*Loneliness.value ds+C))
  apply NonmixedGap.uniform_count_from_residues A (by exact_mod_cast hg) _ C
    (Loneliness.value_nonneg ds)
  intro r hr0 hrg u v huv
  exact hcount _ (avoids_residueSlice g hA r) u v huv

theorem upperDensity_of_primitive_local
    (hprimitive : ∀ d : Fin 3 → ℕ, (∀ i, 0 < d i) → commonDivisor d = 1 →
      ∀ A : Set ℤ, Loneliness.Packing.Avoids (speeds d) A →
        minRatio d A ≤ Loneliness.value (speeds d))
    (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (A : Set ℤ) (hA : Loneliness.Packing.Avoids (speeds d) A) :
    NonmixedGap.upperDensity A ≤ Loneliness.value (speeds d) := by
  let e := reduced d
  have hepos := reduced_positive d hd
  have heprim := reduced_primitive d hd
  have hlocal : ∀ B : Set ℤ, Loneliness.Packing.Avoids (speeds e) B →
      ∃ i j : Fin 3, i ≠ j ∧ (pairCount e B i j : ℝ) ≤
        Loneliness.value (speeds e) * (e i + e j : ℕ) := by
    intro B hB
    exact short_interval_of_minRatio e B _ hepos (hprimitive e hepos heprim B hB)
  have hcount := uniform_count_of_local e hepos _
    (Loneliness.value_nonneg (speeds e)) hlocal
  have hscaled : Loneliness.Packing.Avoids
      ((speeds e).map (fun a => commonDivisor d * a)) A := by
    simpa only [e, scaled_reduced_speeds] using hA
  have hu := scaled_upperDensity (speeds e) (commonDivisor d) (commonDivisor_pos d hd)
    (lengthBound e) hcount A hscaled
  rwa [value_reduced d hd] at hu

end Haralambis
-- from Conjectures.HaralambisPairSum.lean

/-! A three-speed maximum occurs at a rational time whose denominator is a
pair sum. The proof uses intersecting affine intervals at a genuine maximizer,
including the value-one-half case. -/

namespace Haralambis

theorem distance_cell_bounds (x r : ℝ) (h : r ≤ Loneliness.distance x) :
    r ≤ x - (⌊x⌋ : ℝ) ∧ x - (⌊x⌋ : ℝ) ≤ 1-r := by
  have hf := Int.floor_le x
  have hc := Int.lt_floor_add_one x
  have hl := Loneliness.distance_le_int x ⌊x⌋
  rw [abs_of_nonneg (by linarith only [hf])] at hl
  have hu := Loneliness.distance_le_int x (⌊x⌋+1)
  rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith only [hc])] at hu
  exact ⟨h.trans hl, by linarith only [h, hu]⟩

theorem pair_sum_maximum (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ m : ℤ,
      Loneliness.value (speeds d) =
        Loneliness.clearance (speeds d) ((m : ℝ) / (d i + d j : ℕ)) := by
  obtain ⟨t, _, hval⟩ := Loneliness.value_max (speeds d)
  let M := Loneliness.value (speeds d)
  let k (i : Fin 3) : ℤ := ⌊(d i : ℝ)*t⌋
  have hdR : ∀ i, 0 < (d i : ℝ) := fun i => by exact_mod_cast hd i
  have hcell : ∀ i, M ≤ (d i : ℝ)*t-k i ∧ (d i : ℝ)*t-k i ≤ 1-M := by
    intro i
    apply distance_cell_bounds
    change Loneliness.value (speeds d) ≤ _
    rw [←hval]
    exact Loneliness.clearance_le_of_mem (mem_speeds d i) t
  let lo (i : Fin 3) : ℝ := ((k i : ℝ)+M)/d i
  let hi (i : Fin 3) : ℝ := ((k i : ℝ)+1-M)/d i
  have htime : ∀ i, lo i ≤ t ∧ t ≤ hi i := by
    intro i
    constructor
    · apply (div_le_iff₀ (hdR i)).2
      linarith only [(hcell i).1]
    · apply (le_div_iff₀ (hdR i)).2
      linarith only [(hcell i).2]
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) lo (by simp)
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) hi (by simp)
  let x := lo i
  let y := hi j
  have hxy : x ≤ y := (htime i).1.trans (htime j).2
  have heq : x = y := by
    by_contra hne
    have hgap : 0 < y-x := sub_pos.mpr (lt_of_le_of_ne hxy hne)
    let η := (y-x)/2
    let z := (x+y)/2
    have hη : 0 < η := div_pos hgap (by norm_num)
    have hphase : ∀ a, M+η ≤ (d a : ℝ)*z-k a ∧
        (d a : ℝ)*z-k a ≤ 1-(M+η) := by
      intro a
      have hl := (div_le_iff₀ (hdR a)).mp (hmax a (by simp))
      have hu := (le_div_iff₀ (hdR a)).mp (hmin a (by simp))
      have hd1 : (1 : ℝ) ≤ d a := by exact_mod_cast hd a
      have hp : 0 ≤ ((d a : ℝ)-1)*(y-x) :=
        mul_nonneg (by linarith only [hd1]) (le_of_lt hgap)
      change (k a : ℝ)+M ≤ x*(d a : ℝ) at hl
      change y*(d a : ℝ) ≤ (k a : ℝ)+1-M at hu
      constructor <;> dsimp [z, η] <;> nlinarith only [hl, hu, hp]
    have hhalf : M+η ≤ 1/2 := by
      have h0 := hphase 0
      linarith only [h0.1, h0.2]
    have hbetter : M+η ≤ Loneliness.clearance (speeds d) z := by
      apply Loneliness.le_clearance hhalf
      intro v hv
      simp only [speeds, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Loneliness.distance_lower_of_cell (hphase 0).1 (hphase 0).2
      · exact Loneliness.distance_lower_of_cell (hphase 1).1 (hphase 1).2
      · exact Loneliness.distance_lower_of_cell (hphase 2).1 (hphase 2).2
    have hbound := hbetter.trans (Loneliness.CriticalFamilies.le_value_any (speeds d) z)
    change M+η ≤ M at hbound
    linarith only [hbound, hη]
  have hxt : x = t := le_antisymm (htime i).1 (by rw [heq]; exact (htime j).2)
  have hyt : y = t := heq.symm.trans hxt
  have hiEq : (k i : ℝ)+M = t*(d i : ℝ) :=
    (div_eq_iff (ne_of_gt (hdR i))).mp hxt
  have hjEq : (k j : ℝ)+1-M = t*(d j : ℝ) :=
    (div_eq_iff (ne_of_gt (hdR j))).mp hyt
  have hfinish : ∀ a b : Fin 3, a ≠ b →
      (k a : ℝ)+(k b : ℝ)+1 = t*((d a+d b : ℕ) : ℝ) →
      ∃ a b : Fin 3, a ≠ b ∧ ∃ m : ℤ,
        Loneliness.value (speeds d) =
          Loneliness.clearance (speeds d) ((m : ℝ)/(d a+d b : ℕ)) := by
    intro a b hab hsum
    refine ⟨a, b, hab, k a+k b+1, ?_⟩
    have hpos : (0 : ℝ) < (d a+d b : ℕ) := by
      have ha := hd a
      positivity
    have hf : ((k a+k b+1 : ℤ) : ℝ)/((d a+d b : ℕ) : ℝ) = t := by
      apply (div_eq_iff (ne_of_gt hpos)).2
      push_cast
      simpa only [Nat.cast_add] using hsum
    rw [hf]
    exact hval.symm
  by_cases hij : i=j
  · subst j
    have hM : M=1/2 := by linarith only [hiEq, hjEq]
    have h0 : (d 0 : ℝ)*t = (k 0 : ℝ)+1/2 := by
      have h0 := hcell 0
      linarith only [h0.1, h0.2, hM]
    have h1 : (d 1 : ℝ)*t = (k 1 : ℝ)+1/2 := by
      have h1 := hcell 1
      linarith only [h1.1, h1.2, hM]
    apply hfinish 0 1 (by decide)
    push_cast
    nlinarith only [h0, h1]
  · apply hfinish i j hij
    push_cast
    nlinarith only [hiEq, hjEq]

theorem pair_sum_packing (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ A : Set ℤ,
      NonmixedGap.IsPeriodic A (d i+d j : ℕ) ∧
      Loneliness.Packing.Avoids (speeds d) A ∧
      NonmixedGap.upperDensity A = Loneliness.value (speeds d) := by
  obtain ⟨i,j,hij,m,hm⟩ := pair_sum_maximum d hd
  have hp : (0 : ℤ) < (d i+d j : ℕ) := by
    have hi := hd i
    positivity
  obtain ⟨A,hP,hA,hv⟩ := Loneliness.Packing.rational_packing_fraction (speeds d)
    (by simp [speeds]) (d i+d j : ℕ) m hp
  exact ⟨i,j,hij,A,hP,hA,hv.trans hm.symm⟩

end Haralambis
-- from Conjectures.HaralambisTheorem.lean

/-! The complete three-difference theorem: arbitrary avoiding sets have upper
density at most the actual circle maximum, and a pair-sum-periodic set attains
it. The primitive local input and common-divisor reduction are both discharged. -/

namespace Haralambis

theorem minRatio_le_value (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (hprim : commonDivisor d = 1) (A : Set ℤ)
    (hA : Loneliness.Packing.Avoids (speeds d) A) :
    minRatio d A ≤ Loneliness.value (speeds d) := by
  obtain ⟨F, hF, h01, h12, h20⟩ := finite_signed_edges d (occupancy A)
    (occupancy_zero_or_one A) (fun i t _ => occupancy_avoids hA i t)
  apply minRatio_le_value_of_periods d A hd
  simpa only [prefixSum] using
    odd_period_certificate d hd hprim (occupancy A) F hF h01 h12 h20

theorem upperDensity_le_circle (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (A : Set ℤ) (hA : Loneliness.Packing.Avoids (speeds d) A) :
    NonmixedGap.upperDensity A ≤ Loneliness.value (speeds d) :=
  upperDensity_of_primitive_local minRatio_le_value d hd A hA

theorem density_eq_value (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    Loneliness.Packing.density (speeds d) = Loneliness.value (speeds d) := by
  apply le_antisymm
  · exact Loneliness.Packing.density_le (upperDensity_le_circle d hd)
  · exact Loneliness.Packing.value_le_density (speeds d) (by simp [speeds])

/-- Haralambis's equality and pair-sum periodic attainment. The proof works
even if some positive differences repeat; distinct triples are included. -/
theorem three_difference_theorem (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) :
    Loneliness.Packing.density (speeds d) = Loneliness.value (speeds d) ∧
      ∃ i j : Fin 3, i ≠ j ∧ 0 < d i+d j ∧ ∃ A : Set ℤ,
        NonmixedGap.IsPeriodic A (d i+d j : ℕ) ∧
        Loneliness.Packing.Avoids (speeds d) A ∧
        NonmixedGap.upperDensity A = Loneliness.Packing.density (speeds d) := by
  refine ⟨density_eq_value d hd, ?_⟩
  obtain ⟨i,j,hij,A,hP,hA,hv⟩ := pair_sum_packing d hd
  refine ⟨i,j,hij,by have hi := hd i; omega,A,hP,hA,?_⟩
  rw [density_eq_value d hd]
  exact hv

end Haralambis

/-! ## Bridge to the platform definitions (added for this submission) -/

namespace ThreeBridge

open Filter Topology

open Classical in
theorem prefixCount_eq (A : Set ℤ) (n : ℕ) :
    Prove2MeThreeDifferences.prefixCount A n = NonmixedGap.count A 0 n := by
  unfold Prove2MeThreeDifferences.prefixCount NonmixedGap.count NonmixedGap.occupied
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.bind_def, Finset.mem_sup, Finset.mem_range,
    Finset.mem_Ico, Finset.pure_def, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hA⟩
    exact ⟨⟨by positivity, by exact_mod_cast ha⟩, hA⟩
  · rintro ⟨⟨h0, h1⟩, hA⟩
    exact ⟨⟨k.toNat, by omega, by omega⟩, hA⟩

theorem ratio_nonneg (A : Set ℤ) (n : ℕ) :
    0 ≤ (Prove2MeThreeDifferences.prefixCount A n : ℝ) / n := by positivity

theorem ratio_le_one (A : Set ℤ) (n : ℕ) :
    (Prove2MeThreeDifferences.prefixCount A n : ℝ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [div_le_one (by exact_mod_cast hn), prefixCount_eq]
  have := NonmixedGap.count_le_length A (show (0:ℤ) ≤ n by omega)
  have h2 : ((NonmixedGap.count A 0 n : ℤ) : ℝ) ≤ ((n : ℤ) - 0 : ℤ) := by exact_mod_cast this
  push_cast at h2
  linarith

theorem upper_le (A : Set ℤ) (δ C : ℝ)
    (h : ∀ u v : ℤ, u ≤ v → (NonmixedGap.count A u v : ℝ) ≤ δ*(v-u)+C) :
    Prove2MeThreeDifferences.upperDensity A ≤ δ := by
  unfold Prove2MeThreeDifferences.upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (Prove2MeThreeDifferences.prefixCount A n : ℝ) / n) :=
    isCoboundedUnder_le_of_le atTop (fun n => ratio_nonneg A n)
  apply Filter.limsup_le_of_le hcob
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ε)
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := h 0 n (by omega)
  rw [← prefixCount_eq] at hb
  push_cast at hb
  rw [div_le_iff₀ hnpos]
  have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hC : C ≤ ε * n := by
    have h1 : |C| / ε < n := by linarith
    rw [div_lt_iff₀ hε] at h1
    have := le_abs_self C
    nlinarith
  nlinarith

theorem periodic_eq (A : Set ℤ) {P : ℤ} (hP : 0 < P) (hA : NonmixedGap.IsPeriodic A P) :
    Prove2MeThreeDifferences.upperDensity A = (NonmixedGap.count A 0 P : ℝ) / (P : ℝ) := by
  unfold Prove2MeThreeDifferences.upperDensity
  apply Tendsto.limsup_eq
  set δ := (NonmixedGap.count A 0 P : ℝ) / (P : ℝ) with hδ
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero' (g := fun n : ℕ => (P : ℝ) / n)
  · exact Eventually.of_forall (fun n => norm_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hlo, hhi⟩ := NonmixedGap.periodic_interval_bounds hP hA 0 n (by omega)
    rw [← prefixCount_eq] at hlo hhi
    rw [← hδ] at hlo hhi
    push_cast at hlo hhi
    simp only [sub_zero] at hlo hhi
    have hr : (Prove2MeThreeDifferences.prefixCount A n : ℝ)/n - δ =
        ((Prove2MeThreeDifferences.prefixCount A n : ℝ) - δ*n)/n := by
      field_simp
    rw [Real.norm_eq_abs, hr, abs_div, abs_of_pos hnpos]
    apply div_le_div_of_nonneg_right _ hnpos.le
    rw [abs_le]; constructor <;> linarith
  · exact tendsto_const_div_atTop_nhds_zero_nat (P : ℝ)

theorem avoids_to_repo {d : Fin 3 → ℕ} {A : Set ℤ}
    (h : Prove2MeThreeDifferences.Avoids d A) :
    Loneliness.Packing.Avoids (Haralambis.speeds d) A := by
  intro a ha t ht hta
  simp only [Haralambis.speeds, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h t ht _ hta 0 (by ring)
  · exact h t ht _ hta 1 (by ring)
  · exact h t ht _ hta 2 (by ring)

theorem avoids_of_repo {d : Fin 3 → ℕ} {A : Set ℤ}
    (h : Loneliness.Packing.Avoids (Haralambis.speeds d) A) :
    Prove2MeThreeDifferences.Avoids d A := by
  intro x hx y hy i hxy
  apply h (d i) (Haralambis.mem_speeds d i) x hx
  have : y = x + (d i : ℤ) := by omega
  rw [← this]; exact hy

theorem uniform_bound (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (A : Set ℤ)
    (hA : Loneliness.Packing.Avoids (Haralambis.speeds d) A) :
    ∃ C : ℝ, ∀ u v : ℤ, u ≤ v →
      (NonmixedGap.count A u v : ℝ) ≤ Loneliness.value (Haralambis.speeds d) * (v-u) + C := by
  let e := Haralambis.reduced d
  have hepos := Haralambis.reduced_positive d hd
  have heprim := Haralambis.reduced_primitive d hd
  have hlocal : ∀ B : Set ℤ, Loneliness.Packing.Avoids (Haralambis.speeds e) B →
      ∃ i j : Fin 3, i ≠ j ∧ (Haralambis.pairCount e B i j : ℝ) ≤
        Loneliness.value (Haralambis.speeds e) * (e i + e j : ℕ) := by
    intro B hB
    exact Haralambis.short_interval_of_minRatio e B _ hepos
      (Haralambis.minRatio_le_value e hepos heprim B hB)
  have hcount := Haralambis.uniform_count_of_local e hepos _
    (Loneliness.value_nonneg (Haralambis.speeds e)) hlocal
  have hscaled : Loneliness.Packing.Avoids
      ((Haralambis.speeds e).map (fun a => Haralambis.commonDivisor d * a)) A := by
    simpa only [e, Haralambis.scaled_reduced_speeds] using hA
  have hg := Haralambis.commonDivisor_pos d hd
  have hu := NonmixedGap.uniform_count_from_residues A
    (g := (Haralambis.commonDivisor d : ℤ)) (by exact_mod_cast hg) _ _
    (Loneliness.value_nonneg (Haralambis.speeds e))
    (fun r _ _ u v huv => hcount _ (Haralambis.avoids_residueSlice _ hscaled r) u v huv)
  rw [Haralambis.value_reduced d hd] at hu
  exact ⟨_, hu⟩

theorem circle_eq (d : Fin 3 → ℕ) :
    Prove2MeThreeDifferences.circleValue d = Loneliness.value (Haralambis.speeds d) := by
  unfold Prove2MeThreeDifferences.circleValue Loneliness.value
  congr 1
  apply Set.image_congr
  intro t _
  have hd : ∀ x : ℝ, Prove2MeThreeDifferences.distToInteger x = Loneliness.distance x := by
    intro x
    unfold Prove2MeThreeDifferences.distToInteger Loneliness.distance
    rw [abs_sub_round_eq_min]
  simp only [Haralambis.speeds, Loneliness.clearance, hd]
  have h2 := Loneliness.distance_le_half ((d 2 : ℝ) * t)
  rw [min_eq_left h2]
  apply le_antisymm
  · apply le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    apply le_min (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.inf'_le _ (Finset.mem_univ 2))
  · apply Finset.le_inf'
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

end ThreeBridge

open Prove2MeThreeDifferences in
theorem solution (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (hdist : Function.Injective d) :
    packingDensity d = circleValue d ∧
    ∃ (i j : Fin 3) (_ : i ≠ j) (A : Set ℤ),
      Avoids d A ∧
      (∀ x : ℤ, x ∈ A ↔ x + (d i : ℤ) + (d j : ℤ) ∈ A) ∧
      upperDensity A = packingDensity d := by
  obtain ⟨i, j, hij, A, hP, hA, hv⟩ := Haralambis.pair_sum_packing d hd
  have hPpos : (0 : ℤ) < ((d i + d j : ℕ) : ℤ) := by
    have := hd i; positivity
  have hAeq : upperDensity A = Loneliness.value (Haralambis.speeds d) := by
    rw [ThreeBridge.periodic_eq A hPpos hP, ← NonmixedGap.periodic_upperDensity hPpos hP, hv]
  have hpack : packingDensity d = Loneliness.value (Haralambis.speeds d) := by
    unfold packingDensity
    apply le_antisymm
    · refine csSup_le ⟨upperDensity A, A, ThreeBridge.avoids_of_repo hA, rfl⟩ ?_
      rintro ρ ⟨B, hB, rfl⟩
      obtain ⟨C, hC⟩ := ThreeBridge.uniform_bound d hd B (ThreeBridge.avoids_to_repo hB)
      exact ThreeBridge.upper_le B _ C hC
    · apply le_csSup
      · refine ⟨Loneliness.value (Haralambis.speeds d), ?_⟩
        rintro ρ ⟨B, hB, rfl⟩
        obtain ⟨C, hC⟩ := ThreeBridge.uniform_bound d hd B (ThreeBridge.avoids_to_repo hB)
        exact ThreeBridge.upper_le B _ C hC
      · exact ⟨A, ThreeBridge.avoids_of_repo hA, hAeq⟩
  refine ⟨by rw [hpack, ThreeBridge.circle_eq], i, j, hij, A, ThreeBridge.avoids_of_repo hA, ?_, by rw [hAeq, hpack]⟩
  intro x
  have := hP x
  push_cast at this
  rw [add_assoc]; exact this.symm
