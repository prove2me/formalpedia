-- Prove2me | solution 1 for ContiguousCake597.Approximate.encInput_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:26:30.794848+00:00
-- url     : https://prove2.me/submissions/1356bcfb-10fb-4a89-acfa-a1017f29d405

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search

namespace ContiguousCake597.Approximate.RUInj
open ContiguousCake597.Approximate QAlgorithms.LocalHamiltonian

def PF {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b (x y : List Bool), enc a ++ x = enc b ++ y → a = b ∧ x = y

theorem bits_eq_nil : ∀ n : ℕ, n.bits = [] → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have h2 := Nat.bodd_eq_bits_head n
    have h4 := Nat.div2_bits_eq_tail n
    have hb := Nat.bodd_add_div2 n
    rw [h] at h2 h4
    simp only [List.headI_nil, List.tail_nil] at h2 h4
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact h0
    · have := ih n.div2 (by rw [Nat.div2_val]; omega) h4
      rw [this, h2] at hb; simp at hb; omega

theorem bits_inj : ∀ a b : ℕ, a.bits = b.bits → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    have h1 := Nat.bodd_eq_bits_head a
    have h2 := Nat.bodd_eq_bits_head b
    have h3 := Nat.div2_bits_eq_tail a
    have h4 := Nat.div2_bits_eq_tail b
    have ha := Nat.bodd_add_div2 a
    have hb := Nat.bodd_add_div2 b
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [Nat.zero_bits] at h
      exact (bits_eq_nil b h.symm).symm
    · have hd : a.div2 = b.div2 := by
        apply ih a.div2 (by rw [Nat.div2_val]; omega)
        rw [h3, h4, h]
      have he : a.bodd = b.bodd := by rw [h1, h2, h]
      rw [← ha, ← hb, hd, he]

private def pr (β : Bool) : List Bool := [true, β]

theorem core : ∀ (l1 l2 : List Bool) (x y : List Bool),
    l1.flatMap pr ++ ([false, false] ++ x) = l2.flatMap pr ++ ([false, false] ++ y) →
      l1 = l2 ∧ x = y := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 x y h
    cases l2 with
    | nil => simpa using h
    | cons b l2 => simp [pr] at h
  | cons a l1 ih =>
    intro l2 x y h
    cases l2 with
    | nil => simp [pr] at h
    | cons b l2 =>
      simp only [List.flatMap_cons, pr, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih l2 x y h
      exact ⟨rfl, rfl⟩

theorem pf_encBin : PF encBin := by
  intro a b x y h
  simp only [encBin, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := core _ _ x y h
  exact ⟨bits_inj a b h1, h2⟩

theorem pf_encInt : PF encInt := by
  intro a b x y h
  simp only [encInt, List.append_assoc] at h
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb] at h
  · obtain ⟨h1, h2⟩ := pf_encBin _ _ _ _ h
    refine ⟨?_, h2⟩
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3 <;> omega
  · obtain ⟨h1, h2⟩ := pf_encBin _ _ _ _ h
    refine ⟨?_, h2⟩
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h3 | h3 <;> omega

theorem pf_encRat : PF encRat := by
  intro a b x y h
  simp only [encRat, List.append_assoc] at h
  obtain ⟨h1, h⟩ := pf_encInt _ _ _ _ h
  obtain ⟨h2, h⟩ := pf_encBin _ _ _ _ h
  exact ⟨Rat.ext h1 h2, h⟩

theorem pf_flatMap {α : Type} {f : α → List Bool} (hf : PF f) :
    ∀ (l1 l2 : List α) (x y : List Bool), l1.length = l2.length →
      l1.flatMap f ++ x = l2.flatMap f ++ y → l1 = l2 ∧ x = y := by
  intro l1
  induction l1 with
  | nil => intro l2 x y hl h; cases l2 <;> simp_all
  | cons a l1 ih =>
    intro l2 x y hl h
    cases l2 with
    | nil => simp at hl
    | cons b l2 =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := hf _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := ih l2 x y (by simpa using hl) h'
      exact ⟨rfl, rfl⟩

theorem pf_encRats : PF encRats := by
  intro a b x y h
  simp only [encRats, List.append_assoc] at h
  obtain ⟨h1, h⟩ := pf_encBin _ _ _ _ h
  exact pf_flatMap pf_encRat _ _ _ _ h1 h

theorem pf_encDensity : PF encDensity := by
  intro a b x y h
  simp only [encDensity, List.append_assoc] at h
  obtain ⟨h1, h⟩ := pf_encRats _ _ _ _ h
  obtain ⟨h2, h⟩ := pf_encRats _ _ _ _ h
  cases a; cases b
  simp_all

theorem pf_encCake : PF encCake := by
  intro a b x y h
  obtain ⟨n, da⟩ := a
  obtain ⟨m, db⟩ := b
  simp only [encCake, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := pf_encBin _ _ _ _ h
  have e : ∀ d : Fin n → StepDensity,
      (List.finRange n).flatMap (fun i => encDensity (d i)) = (List.ofFn d).flatMap encDensity := by
    intro d
    rw [List.ofFn_eq_map, List.flatMap_map]
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := pf_flatMap pf_encDensity _ _ _ _ (by simp) h
  refine ⟨?_, h2⟩
  have := List.ofFn_injective h1
  subst this; rfl

theorem pf_encUnary : PF encUnary := by
  intro a
  induction a with
  | zero => intro b x y h; cases b <;> simp_all [encUnary, List.replicate_succ]
  | succ a ih =>
    intro b x y h
    cases b with
    | zero => simp [encUnary, List.replicate_succ] at h
    | succ b =>
      simp only [encUnary, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih b x y (by simpa [encUnary] using h)
      exact ⟨by rw [h1], h2⟩

theorem encInput_injective (mode : Precision) (D D' : CakeData) (p q p' q' : ℕ)
    (h : encInput mode D p q = encInput mode D' p' q') :
    D = D' ∧ (mode ≠ .exact → p = p' ∧ q = q') := by
  cases mode with
  | exact =>
    simp only [encInput] at h
    exact ⟨(pf_encCake _ _ _ _ h).1, fun h' => absurd rfl h'⟩
  | binary =>
    simp only [encInput] at h
    obtain ⟨h1, h⟩ := pf_encCake _ _ _ _ h
    obtain ⟨h2, h⟩ := pf_encBin _ _ _ _ h
    obtain ⟨h3, -⟩ := pf_encBin _ _ [] [] (by simpa using h)
    exact ⟨h1, fun _ => ⟨h2, h3⟩⟩
  | unary =>
    simp only [encInput] at h
    obtain ⟨h1, h⟩ := pf_encCake _ _ _ _ h
    obtain ⟨h2, h⟩ := pf_encUnary _ _ _ _ h
    obtain ⟨h3, -⟩ := pf_encUnary _ _ [] [] (by simpa using h)
    exact ⟨h1, fun _ => ⟨h2, h3⟩⟩

end ContiguousCake597.Approximate.RUInj

open ContiguousCake597.Approximate

theorem solution (mode : Precision) (D D' : CakeData) (p q p' q' : ℕ)
    (h : encInput mode D p q = encInput mode D' p' q') :
    D = D' ∧ (mode ≠ .exact → p = p' ∧ q = q') :=
  ContiguousCake597.Approximate.RUInj.encInput_injective mode D D' p q p' q' h
