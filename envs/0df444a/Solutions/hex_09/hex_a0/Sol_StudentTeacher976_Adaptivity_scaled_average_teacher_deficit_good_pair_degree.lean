-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.scaled_average_teacher_deficit_good_pair_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:48:20.25362+00:00
-- url     : https://prove2.me/submissions/8a0d4844-c813-4129-b892-f2320ef7854c

import Theorems.hex_19.hex_ce.Thm_StudentTeacher976_Adaptivity_fixed_teacher_good_pair_count
import Theorems.hex_68.hex_c3.Thm_StudentTeacher976_Adaptivity_weighted_good_pair_degree_bound
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.ScaledAverageTeacherDeficitDegree

/-- Rational average deficits provide a scaled good-pair degree bound. -/
theorem bound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d s : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (haverage : U.card.choose k*d ≤ s *
      (∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length))) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1) ≤ s * k *(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := by
  classical
  let G := GoodPair W n k q f
  let credit := fun V : Finset Word => k-(fixedTrace W f q (V.sort (·≤·)) k).length
  have hc : ∀ V ⊆ U, V.card=k → credit V ≤ (V.filter fun x => G (V.erase x) x).card := by
    intro V hVU hVk
    have he := (fixed_teacher_good_pair_count W f n k q hq hs V (fun x hx => hU x (hVU hx)) hVk).2
    change credit V ≤ (V.filter fun x => GoodPair W n k q f (V.erase x) x).card
    dsimp only [credit]
    convert he.ge using 1 <;> congr 6
  obtain ⟨S,hSU,hScard,hbound⟩ := weighted_good_pair_degree_bound U k hk hku G credit hc
  have hcount : U.card.choose k*d ≤ s*(U.card.choose (k-1)*(U.filter fun x => x∉S ∧ G S x).card) :=
    haverage.trans (Nat.mul_le_mul_left s hbound)
  have hid : U.card.choose k*k=U.card.choose (k-1)*(U.card-k+1) := by
    have hc := Nat.choose_succ_right_eq U.card (k-1)
    rw [show U.card-(k-1)=U.card-k+1 by omega] at hc
    simpa [Nat.sub_add_cancel hk] using hc
  have hpos : 0<U.card.choose (k-1) := Nat.choose_pos (by omega)
  refine ⟨S,hSU,hScard,?_⟩
  have hm := Nat.mul_le_mul_right k hcount
  have he : U.card.choose (k-1)*(d*(U.card-k+1))≤
      U.card.choose (k-1)*(s*k*(U.filter fun x=>x∉S ∧ G S x).card) := by
    calc
      _=(U.card.choose k*k)*d := by rw [hid];ac_rfl
      _=(U.card.choose k*d)*k := by ac_rfl
      _≤_ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm
  exact Nat.le_of_mul_le_mul_left he hpos
end StudentTeacher976.Adaptivity.ScaledAverageTeacherDeficitDegree
end

section
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d s : ℕ) (hk : 0<k) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n) (hku : k≤U.card)
    (haverage : U.card.choose k*d ≤ s *
      (∑ V ∈ U.powersetCard k, (k-(fixedTrace W f q (V.sort (·≤·)) k).length))) :
    ∃S⊆U,S.card=k-1 ∧
      d*(U.card-k+1) ≤ s * k *(U.filter fun x=>x∉S ∧ GoodPair W n k q f S x).card := ScaledAverageTeacherDeficitDegree.bound W f n k q d s hk hq hs U hU hku haverage
end
