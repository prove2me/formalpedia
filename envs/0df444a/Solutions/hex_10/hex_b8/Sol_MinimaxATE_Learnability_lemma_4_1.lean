-- Prove2me | solution 1 for MinimaxATE.Learnability.lemma_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-08T02:24:43.205664+00:00
-- url     : https://prove2.me/submissions/2c08e006-65d2-40b3-8827-6f12eca98399

import Mathlib.Order.Partition.Finpartition
import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims

open BartlettNN.Margin
open scoped ENat BigOperators
namespace MinimaxATE.Learnability
universe u

private noncomputable def p0 : ULift.{u} Bool → ℝ := fun _ => 1/4
private noncomputable def p1 : ULift.{u} Bool → ℝ := fun x => if x.down then 1/4 else 3/4
private def m0 : ULift.{u} Bool → ℝ := fun _ => 0
private def m1 : ULift.{u} Bool → ℝ := fun x => if x.down then 1 else 0
private def PP : Set (ULift.{u} Bool → ℝ) := {p0, p1}
private def MM : Set (ULift.{u} Bool → ℝ) := {m0, m1}

private theorem mut_zero : mutFat PP.{u} MM (1/4) (1/4) = 0 := by
  apply le_antisymm _ zero_le
  unfold mutFat
  refine iSup_le fun k => iSup_le fun x => iSup_le fun h => ?_
  by_cases hk : k = 0
  · simp [hk]
  exfalso
  obtain ⟨a, r, h⟩ := h.2
  obtain ⟨pT, hpT, mT, hmT, ht⟩ := h (fun _ => true)
  obtain ⟨pF, hpF, mF, hmF, hf⟩ := h (fun _ => false)
  let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  cases hx : (x i).down with
  | false =>
    have eqm (m : ULift.{u} Bool → ℝ) (hm : m ∈ MM) : m (x i) = 0 := by
      rcases (show m = m0 ∨ m = m1 by simpa [MM] using hm) with rfl | rfl <;>
        simp [m0, m1, hx]
    have h1 := (ht i).2
    have h2 := (hf i).2
    simp [pm, eqm _ hmT] at h1
    simp [pm, eqm _ hmF] at h2
    linarith
  | true =>
    have eqp (p : ULift.{u} Bool → ℝ) (hp : p ∈ PP) : p (x i) = 1/4 := by
      rcases (show p = p0 ∨ p = p1 by simpa [PP] using hp) with rfl | rfl <;>
        simp [p0, p1, hx]
    have h1 := (ht i).1
    have h2 := (hf i).1
    simp [pm, eqp _ hpT] at h1
    simp [pm, eqp _ hpF] at h2
    linarith

private theorem fat_one {X I : Type*} (H : Set (X → ℝ)) (x : I → X) (i : I)
    (lo hi : X → ℝ) (hl : lo ∈ H) (hh : hi ∈ H) (r : ℝ)
    (hd : (1/4 : ℝ) ≤ r - lo (x i)) (hu : (1/4 : ℝ) ≤ hi (x i) - r) :
    1 ≤ fat (proj H x) (1/4) := by
  let f : Fin 1 → I := fun _ => i
  have hs : GammaShatters (proj H x) (1/4) f := by
    refine ⟨fun _ => r, fun b => ?_⟩
    cases hb : b 0 with
    | false =>
      refine ⟨lo ∘ x, ⟨lo, hl, rfl⟩, fun j => ?_⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [f, pm, hb, sub_neg_eq_add, add_comm, sub_eq_add_neg] using hd
    | true =>
      refine ⟨hi ∘ x, ⟨hi, hh, rfl⟩, fun j => ?_⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [f, pm, hb] using hu
  unfold fat
  exact le_iSup_of_le 1 (le_iSup_of_le f (le_iSup_of_le hs (by norm_num)))

end MinimaxATE.Learnability

open MinimaxATE.Learnability

theorem solution : ¬ (∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∀ (X : Type 0) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (a : ℝ), 0 < a → ∀ (n : ℕ),
      ∃ part : (Fin n → X) → Finpartition (Finset.univ : Finset (Fin n)),
        (∀ π, MeasurableSet {x : Fin n → X | part x = π}) ∧
        ∀ x : Fin n → X,
          (((part x).parts.card : ℕ) : ℝ) ≤
              C * (1 + (if mutFat P M a a = ⊤ then 0 else
                max (Real.log ((n : ℝ) / ((mutFat P M a a).toNat : ℝ))) 0)) ∧
          ∀ R ∈ (part x).parts,
            fat (proj P (fun i : R => x i)) a * fat (proj M (fun i : R => x i)) a ≤
              2 * mutFat P M a a * (R.card : ℕ∞)) := by
  classical
  rintro ⟨C, hC, h⟩
  rcases exists_nat_gt C with ⟨n, hn⟩
  letI : MeasurableSpace (ULift.{0} Bool) := ⊥
  have hrp : ∀ p ∈ PP.{0}, ∀ x, p x ∈ Set.Icc (1/4 : ℝ) (1 - 1/4) := by
    intro p hp x
    rcases (show p = p0 ∨ p = p1 by simpa [PP] using hp) with rfl | rfl
    · norm_num [p0, Set.mem_Icc]
    · cases hx : x.down <;> norm_num [p1, hx, Set.mem_Icc]
  have hrm : ∀ m ∈ MM.{0}, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm x
    rcases (show m = m0 ∨ m = m1 by simpa [MM] using hm) with rfl | rfl
    · norm_num [m0, Set.mem_Icc]
    · cases hx : x.down <;> norm_num [m1, hx, Set.mem_Icc]
  obtain ⟨part, hp, hall⟩ := h (1/4) (by norm_num) (by norm_num)
    (ULift.{0} Bool) PP MM hrp hrm (1/4) (by norm_num) n
  let base : Fin n → ULift.{0} Bool := fun _ => ⟨false⟩
  have hpi : (inferInstance : MeasurableSpace (Fin n → ULift.{0} Bool)) = ⊥ := by
    change (⨆ i : Fin n, MeasurableSpace.comap (fun f : Fin n → ULift.{0} Bool => f i) ⊥) = ⊥
    simp [MeasurableSpace.comap_bot]
  have hset : @MeasurableSet _ ⊥ {x : Fin n → ULift.{0} Bool | part x = part base} :=
    hpi ▸ hp (part base)
  have hevery (x : Fin n → ULift.{0} Bool) : part x = part base := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hempty | huniv
    · have hbase : base ∈ {x : Fin n → ULift.{0} Bool | part x = part base} := rfl
      rw [hempty] at hbase
      exact False.elim hbase
    · show x ∈ {x : Fin n → ULift.{0} Bool | part x = part base}
      rw [huniv]
      trivial
  have hsingle (R : Finset (Fin n)) (hR : R ∈ (part base).parts) : R.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    let x : Fin n → ULift.{0} Bool := fun k => ⟨decide (k = j)⟩
    have hxi : (x i).down = false := by simp [x, hij]
    have hxj : (x j).down = true := by simp [x]
    have hP : 1 ≤ fat (proj PP (fun i : R => x i)) (1/4) :=
      fat_one PP (fun i : R => x i) ⟨i, hi⟩ p0 p1 (by simp [PP]) (by simp [PP])
        (1/2) (by norm_num [p0]) (by norm_num [p1, hxi])
    have hM : 1 ≤ fat (proj MM (fun i : R => x i)) (1/4) :=
      fat_one MM (fun i : R => x i) ⟨j, hj⟩ m0 m1 (by simp [MM]) (by simp [MM])
        (1/2) (by norm_num [m0]) (by norm_num [m1, hxj])
    have hprod := (hall x).2 R (by rwa [hevery x])
    rw [mut_zero, mul_zero, zero_mul] at hprod
    have hh := (mul_le_mul' hP hM).trans hprod
    norm_num at hh
  have hnP : n ≤ (part base).parts.card := by
    calc
      n = ∑ R ∈ (part base).parts, R.card := by rw [(part base).sum_card_parts]; simp
      _ ≤ ∑ R ∈ (part base).parts, 1 := Finset.sum_le_sum hsingle
      _ = _ := by simp
  have hbound := (hall base).1
  rw [mut_zero] at hbound
  simp at hbound
  exact (not_lt_of_ge ((Nat.cast_le.mpr hnP).trans hbound)) hn


#print axioms solution
