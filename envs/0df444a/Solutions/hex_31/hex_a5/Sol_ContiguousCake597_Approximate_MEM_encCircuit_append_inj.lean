-- Prove2me | solution 1 for ContiguousCake597.Approximate.MEM.encCircuit_append_inj
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:38.928415+00:00
-- url     : https://prove2.me/submissions/5939e8f6-6267-4e70-913c-7e6d8a133f6e

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MXInj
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


theorem pf_encGate : PF ConstrSOSP.encGate := by
  intro a b x y h
  cases a <;> cases b <;> simp only [ConstrSOSP.encGate, List.append_assoc, List.cons_append,
    List.nil_append, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
    and_false, true_and] at h
  all_goals first
    | (obtain ⟨h1, h⟩ := pf_encBin _ _ _ _ h
       obtain ⟨h2, h⟩ := pf_encBin _ _ _ _ h
       exact ⟨by rw [h1, h2], h⟩)
    | (obtain ⟨h1, h⟩ := pf_encBin _ _ _ _ h
       exact ⟨by rw [h1], h⟩)

theorem pf_encCircuit : PF ConstrSOSP.encCircuit := by
  intro a b x y h
  obtain ⟨n1, g1, o1⟩ := a
  obtain ⟨n2, g2, o2⟩ := b
  simp only [ConstrSOSP.encCircuit, List.append_assoc] at h
  obtain ⟨e1, h⟩ := pf_encBin n1 n2 _ _ h
  obtain ⟨hl, h⟩ := pf_encBin g1.length g2.length _ _ h
  obtain ⟨e2, h⟩ := pf_flatMap pf_encGate g1 g2 _ _ hl h
  obtain ⟨hl2, h⟩ := pf_encBin o1.length o2.length _ _ h
  obtain ⟨e3, e4⟩ := pf_flatMap pf_encBin o1 o2 _ _ hl2 h
  subst e1 e2 e3 e4
  exact ⟨rfl, rfl⟩

theorem len_mem_flatMap {α : Type} (f : α → List Bool) :
    ∀ (l : List α) (x : α), x ∈ l → (f x).length ≤ (l.flatMap f).length := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih x hx; omega

theorem encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
  simp [List.map_const', List.sum_replicate]
  ring

theorem lt_encBin (m : ℕ) : m < 2 ^ (encBin m).length := by
  have h1 := Nat.lt_size_self m
  rw [← Nat.size_eq_bits_len] at h1
  rw [encBin_length]
  calc m < 2 ^ m.bits.length := h1
    _ ≤ 2 ^ (2 * m.bits.length + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem level_le (D : CakeData) (hD : D.Valid) (i : Fin D.n) (r : ℚ)
    (hr : r ∈ (D.densities i).levels) : r ≤ (2 : ℚ) ^ (encCake D).length := by
  have h0 : 0 ≤ r := (hD.2 i).1.2.2.2.2 r hr
  have hlen1 : (encRat r).length ≤ (encCake D).length := by
    have a1 : (encRat r).length ≤ ((D.densities i).levels.flatMap encRat).length :=
      len_mem_flatMap _ _ _ hr
    have a2 : ((D.densities i).levels.flatMap encRat).length ≤
        (encDensity (D.densities i)).length := by
      simp [encDensity, encRats]; omega
    have a3 : (encDensity (D.densities i)).length ≤
        ((List.finRange D.n).flatMap fun j => encDensity (D.densities j)).length :=
      len_mem_flatMap (fun j => encDensity (D.densities j)) _ i (List.mem_finRange i)
    have a4 : ((List.finRange D.n).flatMap fun j => encDensity (D.densities j)).length ≤
        (encCake D).length := by simp [encCake]
    omega
  have hlen2 : (encBin r.num.natAbs).length ≤ (encRat r).length := by
    simp only [encRat, encInt, List.length_append]; omega
  have hnum : r.num.natAbs < 2 ^ (encCake D).length :=
    lt_of_lt_of_le (lt_encBin _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr h0
  have hden : (1 : ℚ) ≤ r.den := by exact_mod_cast r.den_pos
  have hr' : r ≤ r.num := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℚ) ≤ r.num := by exact_mod_cast hnum0
    nlinarith
  have hcast : ((r.num : ℤ) : ℚ) = ((r.num.natAbs : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs]; simp [abs_of_nonneg hnum0]
  rw [hcast] at hr'
  have : ((r.num.natAbs : ℕ) : ℚ) ≤ (2 : ℚ) ^ (encCake D).length := by exact_mod_cast hnum.le
  linarith

theorem foldr_max_le (l : List ℚ) (B : ℚ) (hB : 0 ≤ B) (h : ∀ r ∈ l, r ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun r hr => h r (by simp [hr]))

theorem foldr_max_nonneg (l : List ℚ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

end ContiguousCake597.Approximate.MXInj

namespace ContiguousCake597.Approximate.MEM
open ContiguousCake597.Approximate.MXInj QAlgorithms.LocalHamiltonian

theorem encCircuit_append_inj (C1 C2 C3 C4 : ConstrSOSP.Circuit)
    (h : ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 =
      ConstrSOSP.encCircuit C3 ++ ConstrSOSP.encCircuit C4) : C1 = C3 ∧ C2 = C4 := by
  obtain ⟨h1, h2⟩ := pf_encCircuit _ _ _ _ h
  obtain ⟨h3, -⟩ := pf_encCircuit C2 C4 [] [] (by simpa using h2)
  exact ⟨h1, h3⟩

theorem mof_ok (s : List Bool) (D : CakeData) (p q : ℕ) (h : ValidBin s D p q) :
    4 * maxLevel D ≤ ((p : ℚ) / q) * (Mof s : ℚ) := by
  obtain ⟨hD, hp, hq, rfl⟩ := h
  set L := (encInput .binary D p q).length with hL
  have hsplit : encInput .binary D p q = encCake D ++ encBin p ++ encBin q := by
    simp [encInput]
  have hcL : (encCake D).length ≤ L := by rw [hL, hsplit]; simp
  have hqL : (encBin q).length ≤ L := by rw [hL, hsplit]; simp; omega
  have hB : maxLevel D ≤ (2 : ℚ) ^ L := by
    unfold maxLevel
    apply foldr_max_le _ _ (by positivity)
    intro r hr
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hr
    calc r ≤ (2 : ℚ) ^ (encCake D).length := level_le D hD i r hi
      _ ≤ (2 : ℚ) ^ L := pow_le_pow_right₀ (by norm_num) hcL
  have hm0 : 0 ≤ maxLevel D := foldr_max_nonneg _
  have hqN : q < 2 ^ L := lt_of_lt_of_le (lt_encBin q) (Nat.pow_le_pow_right (by norm_num) hqL)
  have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast hqN.le
  have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hM : ((Mof (encInput .binary D p q) : ℕ) : ℚ) = 8 * ((2 : ℚ) ^ L) ^ 2 := by
    unfold Mof; rw [← hL]; push_cast; ring
  rw [hM, div_mul_eq_mul_div, le_div_iff₀ hq0]
  have hX : (0 : ℚ) ≤ (2 : ℚ) ^ L := by positivity
  have e1 : maxLevel D * q ≤ (2 : ℚ) ^ L * (2 : ℚ) ^ L :=
    mul_le_mul hB hqQ hq0.le hX
  nlinarith [mul_nonneg hX hX]

end ContiguousCake597.Approximate.MEM

open ContiguousCake597.Approximate ContiguousCake597.Approximate.MEM in
theorem solution (C1 C2 C3 C4 : ConstrSOSP.Circuit)
    (h : ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 =
      ConstrSOSP.encCircuit C3 ++ ConstrSOSP.encCircuit C4) : C1 = C3 ∧ C2 = C4 :=
  encCircuit_append_inj C1 C2 C3 C4 h
