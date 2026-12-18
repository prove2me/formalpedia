-- Prove2me | solution 1 for LinTimeQEC.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:19:31.006072+00:00
-- url     : https://prove2.me/submissions/67d4082c-5ba4-4c00-a91a-2d679bf457b2

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

open LinTimeQEC

namespace L53

variable {n m : ℕ} (G : ZGraph n m)

/-- number of neighbours of `ℓ ∈ L2` in `S1 ∪ S2`. -/
def cnt (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) : ℕ :=
  (S1.filter (fun j => G.b j ℓ = true)).card + (S2.filter (fun r => G.d ℓ r = true)).card

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sum_cnt (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    ∑ ℓ, cnt G S1 S2 ℓ = Δ1 * S1.card + Δ2 * S2.card := by
  obtain ⟨-, -, h1, -, -, h6⟩ := hdeg
  unfold cnt
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j ∈ S1, ∑ ℓ, (if G.b j ℓ = true then 1 else 0) = Δ1 := by
      intro j _
      rw [← Finset.card_filter]; exact h1 j
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ r ∈ S2, ∑ ℓ, (if G.d ℓ r = true then 1 else 0) = Δ2 := by
      intro r _
      rw [← Finset.card_filter]; exact h6 r
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma mem_nbr (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) :
    ℓ ∈ G.nbrL2 S1 S2 ↔ 0 < cnt G S1 S2 ℓ := by
  unfold ZGraph.nbrL2 cnt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨r, hr, hd⟩)
    · have : 0 < (S1.filter (fun j => G.b j ℓ = true)).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hb⟩⟩
      omega
    · have : 0 < (S2.filter (fun r => G.d ℓ r = true)).card :=
        Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hd⟩⟩
      omega
  · intro h
    by_cases h1 : 0 < (S1.filter (fun j => G.b j ℓ = true)).card
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 h1
      rw [Finset.mem_filter] at hj
      exact Or.inl ⟨j, hj.1, hj.2⟩
    · have h2 : 0 < (S2.filter (fun r => G.d ℓ r = true)).card := by omega
      obtain ⟨r, hr⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hr
      exact Or.inr ⟨r, hr.1, hr.2⟩

/-- `|N(S)| + #{ℓ : cnt ≥ 2} ≤ Σ cnt`. -/
lemma nbr_two_le (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    (G.nbrL2 S1 S2).card + (Finset.univ.filter (fun ℓ => 2 ≤ cnt G S1 S2 ℓ)).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega

/-- `2|N(S)| ≤ Σ cnt + #{ℓ : cnt = 1}`. -/
lemma nbr_unique (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    2 * (G.nbrL2 S1 S2).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ + (Finset.univ.filter (fun ℓ => cnt G S1 S2 ℓ = 1)).card := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega


lemma ind_mul (b : Bool) (x : ZMod 2) :
    bitOf b * x = if (b = true ∧ x ≠ 0) then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> cases b <;> simp [bitOf, h]

lemma ind_self (x : ZMod 2) : x = if x ≠ 0 then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> simp [h]

lemma sigma_eq (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m) :
    G.sigmaZ Xx Xq Xz ℓ =
      ((cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ +
        (if Xz ℓ ≠ 0 then 1 else 0) : ℕ) : ZMod 2) := by
  unfold ZGraph.sigmaZ cnt
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ZGraph.D, ZGraph.B, ind_mul]
  rw [Finset.filter_filter, Finset.filter_filter]
  push_cast
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  have e1 : ∀ r, (if G.d ℓ r = true ∧ Xx r ≠ 0 then (1 : ZMod 2) else 0) =
      if Xx r ≠ 0 ∧ G.d ℓ r = true then 1 else 0 := by
    intro r; simp only [and_comm]
  have e2 : ∀ j, (if G.b j ℓ = true ∧ Xq j ≠ 0 then (1 : ZMod 2) else 0) =
      if Xq j ≠ 0 ∧ G.b j ℓ = true then 1 else 0 := by
    intro j; simp only [and_comm]
  simp only [e1, e2]
  conv_lhs => rw [ind_self (Xz ℓ)]
  split_ifs <;> simp <;> ring

lemma sig_one (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 1) :
    Xz ℓ ≠ 0 ∨ 0 < cnt G (Finset.univ.filter fun j => Xq j ≠ 0)
      (Finset.univ.filter fun r => Xx r ≠ 0) ℓ := by
  by_contra hc
  push_neg at hc
  rw [sigma_eq] at h
  rw [if_neg (by simpa using hc.1), Nat.le_zero.1 hc.2] at h
  simp at h

lemma sig_zero_even (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 0) (hT : Xz ℓ = 0) :
    Even (cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ) := by
  rw [sigma_eq, if_neg (by simpa using hT), add_zero] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

lemma split_card {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (w : α → ZMod 2) :
    (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1).card = (Finset.univ.filter P).card := by
  have e0 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0) =
      (Finset.univ.filter P).filter (fun ℓ => w ℓ = 0) := by
    ext ℓ; simp
  have e1 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1) =
      (Finset.univ.filter P).filter (fun ℓ => ¬ (w ℓ = 0)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; decide⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (zmod2_cases (w ℓ)).resolve_left h2⟩
  rw [e0, e1, Finset.card_filter_add_card_filter_not]

lemma tot1 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (j : Fin n) :
    (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 1).card = Δ1 := by
  obtain ⟨-, -, h1, -, -, -⟩ := hdeg
  rw [split_card (fun ℓ => G.b j ℓ = true) w, h1 j]

lemma tot2 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (r : Fin m) :
    (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 1).card = Δ2 := by
  obtain ⟨-, -, -, -, -, h6⟩ := hdeg
  rw [split_card (fun ℓ => G.d ℓ r = true) w, h6 r]


lemma dc {α β : Type} [Fintype α] [Fintype β] (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (B.filter (fun b => R a b)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

instance decQ1 (w : Fin m → ZMod 2) (j : Fin n) : Decidable (G.qualR1 w j) := by
  unfold ZGraph.qualR1; infer_instance

instance decQ2 (w : Fin m → ZMod 2) (r : Fin m) : Decidable (G.qualR2 w r) := by
  unfold ZGraph.qualR2; infer_instance

set_option maxHeartbeats 4000000 in
/-- Generalised key inequality: side `i` is evaluated iff `eᵢ`. -/
lemma key53g (Δ1 Δ2 : ℕ) (η1 η2 ε1 ε2 : ℝ) (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2)
    (e1 e2 : Prop) [Decidable e1] [Decidable e2]
    (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hS1 : (((Finset.univ.filter fun j => Xq j ≠ 0) ∪
      (Finset.univ.filter fun j => Xq j = 0 ∧ e1 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j)).card : ℝ) ≤ η1 * n)
    (hS2 : (((Finset.univ.filter fun r => Xx r ≠ 0) ∪
      (Finset.univ.filter fun r => Xx r = 0 ∧ e2 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r)).card : ℝ) ≤ η2 * m) :
    let σ := G.sigmaZ Xx Xq Xz
    let v1 : ℝ := (Finset.univ.filter fun j => Xq j ≠ 0).card
    let v2 : ℝ := (Finset.univ.filter fun r => Xx r ≠ 0).card
    let t : ℝ := (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card
    let c1 : ℝ := (Finset.univ.filter fun j => Xq j = 0 ∧ e1 ∧ G.qualR1 σ j).card
    let c2 : ℝ := (Finset.univ.filter fun r => Xx r = 0 ∧ e2 ∧ G.qualR2 σ r).card
    let f1 : ℝ := (Finset.univ.filter fun j => Xq j ≠ 0 ∧ e1 ∧ ¬ G.qualR1 σ j).card
    let f2 : ℝ := (Finset.univ.filter fun r => Xx r ≠ 0 ∧ e2 ∧ ¬ G.qualR2 σ r).card
    Δ1 * c1 + Δ2 * c2 + Δ1 * f1 + Δ2 * f2 - 2 * (ε1 * Δ1 * c1) - 2 * (ε2 * Δ2 * c2)
      - 4 * (ε1 * Δ1 * f1) - 4 * (ε2 * Δ2 * f2) ≤
      2 * (ε1 * Δ1 * v1) + 2 * (ε2 * Δ2 * v2) + 4 * t := by
  intro σ v1 v2 t c1 c2 f1 f2
  set V1 := Finset.univ.filter fun j => Xq j ≠ 0 with hV1
  set V2 := Finset.univ.filter fun r => Xx r ≠ 0 with hV2
  set T := Finset.univ.filter fun ℓ => Xz ℓ ≠ 0 with hT
  set C1 := Finset.univ.filter fun j => Xq j = 0 ∧ e1 ∧ G.qualR1 σ j with hC1
  set C2 := Finset.univ.filter fun r => Xx r = 0 ∧ e2 ∧ G.qualR2 σ r with hC2
  set F1 := Finset.univ.filter fun j => Xq j ≠ 0 ∧ e1 ∧ ¬ G.qualR1 σ j with hF1
  set F2 := Finset.univ.filter fun r => Xx r ≠ 0 ∧ e2 ∧ ¬ G.qualR2 σ r with hF2
  have hdeg := G.degrees
  have hexp := G.expands.2
  -- notation for the neighbour counts
  set z1 : Fin n → ℕ := fun c => (Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0).card
    with hz1
  set o1 : Fin n → ℕ := fun c => (Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 1).card
    with ho1
  set z2 : Fin m → ℕ := fun c => (Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0).card
    with hz2
  set o2 : Fin m → ℕ := fun c => (Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 1).card
    with ho2
  have hzo1 : ∀ c, z1 c + o1 c = Δ1 := fun c => tot1 G.toZGraph Δ1 Δ2 hdeg σ c
  have hzo2 : ∀ c, z2 c + o2 c = Δ2 := fun c => tot2 G.toZGraph Δ1 Δ2 hdeg σ c
  -- disjointness / cardinalities
  have hdisj1 : Disjoint V1 C1 := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have hdisj2 : Disjoint V2 C2 := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h1 h2.1
  have hcardS1 : (V1 ∪ C1).card = V1.card + C1.card := Finset.card_union_of_disjoint hdisj1
  have hcardS2 : (V2 ∪ C2).card = V2.card + C2.card := Finset.card_union_of_disjoint hdisj2
  have hF1V : F1 ⊆ V1 := by
    intro j hj; simp only [hF1, hV1, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hF2V : F2 ⊆ V2 := by
    intro j hj; simp only [hF2, hV2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  -- (A) expansion on S = (V1 ∪ C1, V2 ∪ C2)
  have hA := hexp (V1 ∪ C1) (V2 ∪ C2) hS1 hS2
  rw [hcardS1, hcardS2] at hA
  push_cast at hA
  -- (I) expansion on F
  have hF1s : (F1.card : ℝ) ≤ η1 * n := by
    have : F1.card ≤ (V1 ∪ C1).card :=
      Finset.card_le_card (hF1V.trans Finset.subset_union_left)
    have : (F1.card : ℝ) ≤ (V1 ∪ C1).card := by exact_mod_cast this
    linarith
  have hF2s : (F2.card : ℝ) ≤ η2 * m := by
    have : F2.card ≤ (V2 ∪ C2).card :=
      Finset.card_le_card (hF2V.trans Finset.subset_union_left)
    have : (F2.card : ℝ) ≤ (V2 ∪ C2).card := by exact_mod_cast this
    linarith
  have hI := hexp F1 F2 hF1s hF2s
  -- (B) neighbourhood of S
  have hB : (G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card ≤ (G.nbrL2 V1 V2).card + T.card +
      ∑ c ∈ C1, z1 c + ∑ c ∈ C2, z2 c := by
    have hsub : G.nbrL2 (V1 ∪ C1) (V2 ∪ C2) ⊆ G.nbrL2 V1 V2 ∪ T ∪
        (C1.biUnion fun c => Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0) ∪
        (C2.biUnion fun c => Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0) := by
      intro ℓ hℓ
      have hσ1 : σ ℓ = 1 → ℓ ∈ G.nbrL2 V1 V2 ∨ ℓ ∈ T := by
        intro h1
        rcases sig_one G.toZGraph Xq Xx Xz ℓ h1 with h | h
        · right; simp [hT, h]
        · left; rw [mem_nbr]; exact h
      simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hℓ
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hℓ with ⟨j, hj, hb⟩ | ⟨r, hr, hd⟩
      · rcases hj with hj | hj
        · left; left; left
          simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨j, hj, hb⟩
        · rcases zmod2_cases (σ ℓ) with h0 | h1
          · left; right; exact ⟨j, hj, hb, h0⟩
          · rcases hσ1 h1 with h | h
            · left; left; left; exact h
            · left; left; right; exact h
      · rcases hr with hr | hr
        · left; left; left
          simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨r, hr, hd⟩
        · rcases zmod2_cases (σ ℓ) with h0 | h1
          · right; exact ⟨r, hr, hd, h0⟩
          · rcases hσ1 h1 with h | h
            · left; left; left; exact h
            · left; left; right; exact h
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _).trans ?_
    have e1 : (C1.biUnion fun c => Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 0).card
        ≤ ∑ c ∈ C1, z1 c := Finset.card_biUnion_le
    have e2 : (C2.biUnion fun c => Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 0).card
        ≤ ∑ c ∈ C2, z2 c := Finset.card_biUnion_le
    omega
  have hB1 : 2 * ∑ c ∈ C1, z1 c ≤ Δ1 * C1.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2.2
    unfold ZGraph.qualR1 at hq
    have := hzo1 c
    simp only [hz1, ho1] at this ⊢
    omega
  have hB2 : 2 * ∑ c ∈ C2, z2 c ≤ Δ2 * C2.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2.2
    unfold ZGraph.qualR2 at hq
    have := hzo2 c
    simp only [hz2, ho2] at this ⊢
    omega
  -- (C)
  have hC := nbr_two_le G.toZGraph V1 V2
  rw [sum_cnt G.toZGraph Δ1 Δ2 hdeg] at hC
  -- (D)
  have hD : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card ≤
      (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card := by
    apply Finset.card_le_card
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    have hle : cnt G.toZGraph F1 F2 ℓ ≤ cnt G.toZGraph V1 V2 ℓ := by
      unfold cnt
      have a1 := Finset.card_le_card (Finset.filter_subset_filter (fun j => G.b j ℓ = true) hF1V)
      have a2 := Finset.card_le_card (Finset.filter_subset_filter (fun r => G.d ℓ r = true) hF2V)
      omega
    have hev : Even (cnt G.toZGraph V1 V2 ℓ) := sig_zero_even G.toZGraph Xq Xx Xz ℓ hℓ.2.1 hℓ.2.2
    obtain ⟨k, hk⟩ := hev
    have h1 : cnt G.toZGraph F1 F2 ℓ = 1 := hℓ.1
    omega
  -- (E)
  have hE : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card +
        T.card := by
    have hsub : (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0) ⊆
        (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0) ∪ T := by
      intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hT] at hℓ ⊢
      by_cases h : Xz ℓ = 0
      · left; exact ⟨hℓ.1, hℓ.2, h⟩
      · right; exact h
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- (F)
  have hF : ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card +
        ∑ ℓ, cnt G.toZGraph F1 F2 ℓ := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ℓ _
    split_ifs <;> simp_all <;> omega
  -- (G)
  have hG : Δ1 * F1.card + Δ2 * F2.card ≤
      2 * ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) := by
    have hsplit : ∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) =
        ∑ c ∈ F1, z1 c + ∑ c ∈ F2, z2 c := by
      have h1 := dc F1 (Finset.univ.filter fun ℓ => σ ℓ = 0) (fun j ℓ => G.b j ℓ = true)
      have h2 := dc F2 (Finset.univ.filter fun ℓ => σ ℓ = 0) (fun r ℓ => G.d ℓ r = true)
      have e1 : ∀ c, ((Finset.univ.filter fun ℓ => σ ℓ = 0).filter fun ℓ => G.b c ℓ = true).card
          = z1 c := by
        intro c; simp only [hz1, Finset.filter_filter]; congr 1; ext ℓ; simp [and_comm]
      have e2 : ∀ c, ((Finset.univ.filter fun ℓ => σ ℓ = 0).filter fun ℓ => G.d ℓ c = true).card
          = z2 c := by
        intro c; simp only [hz2, Finset.filter_filter]; congr 1; ext ℓ; simp [and_comm]
      simp only [e1, e2] at h1 h2
      rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ℓ _
      unfold cnt
      split_ifs <;> rfl
    rw [hsplit, mul_add, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro c hc
      simp only [hF1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hq := hc.2.2
      unfold ZGraph.qualR1 at hq
      have := hzo1 c
      simp only [hz1, ho1] at this ⊢
      omega
    · apply Finset.sum_le_sum
      intro c hc
      simp only [hF2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hq := hc.2.2
      unfold ZGraph.qualR2 at hq
      have := hzo2 c
      simp only [hz2, ho2] at this ⊢
      omega
  -- (H)
  have hH := nbr_unique G.toZGraph F1 F2
  rw [sum_cnt G.toZGraph Δ1 Δ2 hdeg] at hH hF
  -- cast everything to ℝ and combine
  have rB : ((G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card : ℝ) ≤ (G.nbrL2 V1 V2).card + T.card +
      (∑ c ∈ C1, z1 c : ℕ) + (∑ c ∈ C2, z2 c : ℕ) := by exact_mod_cast hB
  have rB1 : 2 * ((∑ c ∈ C1, z1 c : ℕ) : ℝ) ≤ Δ1 * C1.card := by exact_mod_cast hB1
  have rB2 : 2 * ((∑ c ∈ C2, z2 c : ℕ) : ℝ) ≤ Δ2 * C2.card := by exact_mod_cast hB2
  have rC : ((G.nbrL2 V1 V2).card : ℝ) +
      (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card ≤
      Δ1 * V1.card + Δ2 * V2.card := by exact_mod_cast hC
  have rD : ((Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card
      : ℝ) ≤ (Finset.univ.filter fun ℓ => 2 ≤ cnt G.toZGraph V1 V2 ℓ).card := by
    exact_mod_cast hD
  have rE : ((Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card : ℝ) ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0 ∧ Xz ℓ = 0).card +
        T.card := by exact_mod_cast hE
  have rF : ((∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) : ℕ) : ℝ) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card ≤
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1 ∧ σ ℓ = 0).card +
        (Δ1 * F1.card + Δ2 * F2.card) := by exact_mod_cast hF
  have rG : (Δ1 : ℝ) * F1.card + Δ2 * F2.card ≤
      2 * ((∑ ℓ, (if σ ℓ = 0 then cnt G.toZGraph F1 F2 ℓ else 0) : ℕ) : ℝ) := by
    exact_mod_cast hG
  have rH : 2 * ((G.nbrL2 F1 F2).card : ℝ) ≤ (Δ1 * F1.card + Δ2 * F2.card) +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph F1 F2 ℓ = 1).card := by exact_mod_cast hH
  have hv1 : v1 = V1.card := rfl
  have hv2 : v2 = V2.card := rfl
  have ht : t = T.card := rfl
  have hc1 : c1 = C1.card := rfl
  have hc2 : c2 = C2.card := rfl
  have hf1 : f1 = F1.card := rfl
  have hf2 : f2 = F2.card := rfl
  rw [hv1, hv2, ht, hc1, hc2, hf1, hf2]
  have hAe : ((G.nbrL2 (V1 ∪ C1) (V2 ∪ C2)).card : ℝ) ≥
      Δ1 * V1.card + Δ1 * C1.card - ε1 * Δ1 * V1.card - ε1 * Δ1 * C1.card +
      (Δ2 * V2.card + Δ2 * C2.card - ε2 * Δ2 * V2.card - ε2 * Δ2 * C2.card) := by
    have := hA; ring_nf at this ⊢; linarith
  have hIe : ((G.nbrL2 F1 F2).card : ℝ) ≥
      Δ1 * F1.card - ε1 * Δ1 * F1.card + (Δ2 * F2.card - ε2 * Δ2 * F2.card) := by
    have := hI; ring_nf at this ⊢; linarith
  linarith [hAe, hIe, rB, rB1, rB2, rC, rD, rE, rF, rG, rH]


lemma U_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card ≤
      Δ1 * (Finset.univ.filter fun j => Xq j ≠ 0).card +
        Δ2 * (Finset.univ.filter fun r => Xx r ≠ 0).card +
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card := by
  have hsub : (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1) ⊆
      G.nbrL2 (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ∪
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    rcases sig_one G Xq Xx Xz ℓ hℓ with h | h
    · simp [h]
    · rw [Finset.mem_union, mem_nbr]; left; exact h
  have h2 := nbr_two_le G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0)
  rw [sum_cnt G Δ1 Δ2 hdeg] at h2
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma C1_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    (Δ1 : ℝ) * (Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 (G.sigmaZ Xx Xq Xz) j).card ≤
      2 * ((Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card * ((n : ℝ) / m * Δ1)) := by
  set σ := G.sigmaZ Xx Xq Xz with hσ
  set U := Finset.univ.filter fun ℓ => σ ℓ = 1 with hU
  set C1 := Finset.univ.filter fun j => Xq j = 0 ∧ G.qualR1 σ j with hC1
  have hdeg4 := hdeg.2.2.2.1
  -- each c ∈ C1 has more than Δ1/2 neighbours in U
  have h1 : Δ1 * C1.card ≤ 2 * ∑ c ∈ C1, (U.filter fun ℓ => G.b c ℓ = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR1 at hq
    have ht := tot1 G Δ1 Δ2 hdeg σ c
    have e : (U.filter fun ℓ => G.b c ℓ = true) =
        Finset.univ.filter fun ℓ => G.b c ℓ = true ∧ σ ℓ = 1 := by
      ext ℓ; simp [hU, and_comm]
    rw [e]
    omega
  have h2 : ∑ c ∈ C1, (U.filter fun ℓ => G.b c ℓ = true).card ≤
      ∑ c : Fin n, (U.filter fun ℓ => G.b c ℓ = true).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ c : Fin n, (U.filter fun ℓ => G.b c ℓ = true).card =
      ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.b c ℓ = true).card :=
    dc Finset.univ U (fun c ℓ => G.b c ℓ = true)
  have h4 : ∑ ℓ ∈ U, ((Finset.univ.filter fun c => G.b c ℓ = true).card : ℝ) =
      U.card * ((n : ℝ) / m * Δ1) := by
    rw [Finset.sum_congr rfl (fun ℓ _ => hdeg4 ℓ), Finset.sum_const, nsmul_eq_mul]
  have h5 : ((Δ1 * C1.card : ℕ) : ℝ) ≤ 2 * ((∑ ℓ ∈ U, (Finset.univ.filter fun c => G.b c ℓ = true).card : ℕ) : ℝ) := by
    exact_mod_cast (h1.trans (Nat.mul_le_mul_left 2 (h2.trans h3.le)))
  push_cast at h5
  rw [h4] at h5
  exact h5

lemma C2_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    Δ2 * (Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 (G.sigmaZ Xx Xq Xz) r).card ≤
      2 * ((Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card * Δ2) := by
  set σ := G.sigmaZ Xx Xq Xz with hσ
  set U := Finset.univ.filter fun ℓ => σ ℓ = 1 with hU
  set C2 := Finset.univ.filter fun r => Xx r = 0 ∧ G.qualR2 σ r with hC2
  have hdeg5 := hdeg.2.2.2.2.1
  have h1 : Δ2 * C2.card ≤ 2 * ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    simp only [hC2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hq := hc.2
    unfold ZGraph.qualR2 at hq
    have ht := tot2 G Δ1 Δ2 hdeg σ c
    have e : (U.filter fun ℓ => G.d ℓ c = true) =
        Finset.univ.filter fun ℓ => G.d ℓ c = true ∧ σ ℓ = 1 := by
      ext ℓ; simp [hU, and_comm]
    rw [e]
    omega
  have h2 : ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card ≤
      ∑ c : Fin m, (U.filter fun ℓ => G.d ℓ c = true).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∑ c : Fin m, (U.filter fun ℓ => G.d ℓ c = true).card =
      ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.d ℓ c = true).card :=
    dc Finset.univ U (fun c ℓ => G.d ℓ c = true)
  have h4 : ∑ ℓ ∈ U, (Finset.univ.filter fun c => G.d ℓ c = true).card = U.card * Δ2 := by
    rw [Finset.sum_congr rfl (fun ℓ _ => hdeg5 ℓ), Finset.sum_const, smul_eq_mul]
  calc Δ2 * C2.card ≤ 2 * ∑ c ∈ C2, (U.filter fun ℓ => G.d ℓ c = true).card := h1
    _ ≤ 2 * (U.card * Δ2) := by rw [← h4, ← h3]; exact Nat.mul_le_mul_left 2 h2


lemma wt_add_le {k : ℕ} (u v : Fin k → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hc
  push_neg at hc
  apply hi
  rw [hc.1, hc.2, add_zero]

lemma wt_resid {k : ℕ} (x : Fin k → ZMod 2) (P : Fin k → Prop) [DecidablePred P]
    (y : Fin k → ZMod 2) (hy : ∀ j, y j = if P j then 1 else 0) :
    wt (x + y) = (Finset.univ.filter fun j => x j = 0 ∧ P j).card +
      (Finset.univ.filter fun j => x j ≠ 0 ∧ ¬ P j).card := by
  unfold wt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply, hy]
    rcases zmod2_cases (x j) with h | h <;> by_cases hp : P j <;> simp [h, hp] <;> decide
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h2.1 h1.1

lemma wt_mulVec (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) :
    (wt (G.A.transpose.mulVec w) : ℝ) ≤ ((n : ℝ) / m * Δ1) * wt w := by
  have hdeg2 := hdeg.2.1
  unfold wt
  have hsub : (Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0) ⊆
      (Finset.univ.filter fun r => w r ≠ 0).biUnion
        (fun r => Finset.univ.filter fun i => G.a i r = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi ⊢
    by_contra hc
    push_neg at hc
    apply hi
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ZGraph.A]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hw : w r = 0
    · rw [hw, mul_zero]
    · have := hc r hw
      simp [bitOf, this]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
      (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) =
      (Finset.univ.filter fun r => w r ≠ 0).card * ((n : ℝ) / m * Δ1) := by
    push_cast
    rw [Finset.sum_congr rfl (fun r _ => hdeg2 r), Finset.sum_const, nsmul_eq_mul]
  have h3 : ((Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0).card : ℝ) ≤
      ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
        (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) := by exact_mod_cast h1
  rw [h2] at h3
  linarith

lemma wt_pos {k : ℕ} (x : Fin k → ZMod 2) (hx : x ≠ 0) : 1 ≤ wt x := by
  unfold wt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

end L53



namespace L54

open L53

variable {n m : ℕ}

/-- The transposed Z-graph: swaps the roles of the left and right vertex sets. -/
def trG (G : ZGraph n m) : ZGraph n m where
  a := fun i r => G.b i r
  b := fun j ℓ => G.a j ℓ
  d := fun ℓ r => G.d r ℓ

lemma trG_deg (G : ZGraph n m) (Δ1 Δ2 : ℕ) (h : G.HasDegrees Δ1 Δ2) : (trG G).HasDegrees Δ1 Δ2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h3, h4, h1, h2, h6, h5⟩

lemma trG_exp (G : ZGraph n m) (Δ1 Δ2 : ℕ) (η1 η2 ε1 ε2 : ℝ) (h : G.Expands Δ1 Δ2 η1 η2 ε1 ε2) :
    (trG G).Expands Δ1 Δ2 η1 η2 ε1 ε2 := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, h1⟩

def trL {Δ1 Δ2 : ℕ} {η1 η2 ε1 ε2 : ℝ} (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2) :
    LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2 where
  toZGraph := trG G.toZGraph
  degrees := trG_deg G.toZGraph Δ1 Δ2 G.degrees
  expands := trG_exp G.toZGraph Δ1 Δ2 η1 η2 ε1 ε2 G.expands

lemma trG_D (G : ZGraph n m) : (trG G).D = G.D.transpose := by
  ext ℓ r; rfl

lemma trG_B (G : ZGraph n m) : (trG G).B = G.A := by
  ext ℓ j; rfl

lemma trG_A (G : ZGraph n m) : (trG G).A = G.B := by
  ext ℓ j; rfl

lemma sigmaX_eq (G : ZGraph n m) (Zx : Fin m → ZMod 2) (Zq : Fin n → ZMod 2) (Zz : Fin m → ZMod 2) :
    G.sigmaX Zx Zq Zz = (trG G).sigmaZ Zz (G.zRes Zq Zz) Zx := by
  unfold ZGraph.sigmaX ZGraph.sigmaZ ZGraph.zRes ZGraph.C
  rw [trG_D, trG_B, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

lemma sigmahat_eq (G : ZGraph n m) (Zx : Fin m → ZMod 2) (Zq : Fin n → ZMod 2) (Zz zz : Fin m → ZMod 2) :
    G.sigmaX Zx Zq Zz + G.C.mulVec zz = (trG G).sigmaZ (Zz + zz) (G.zRes Zq (Zz + zz)) Zx := by
  unfold ZGraph.sigmaX ZGraph.sigmaZ ZGraph.zRes ZGraph.C
  rw [trG_D, trG_B]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel


/-- One round flipping only `R2`-bits (side 2), in the X-error picture. -/
lemma roundR {Δ1 Δ2 : ℕ} {η1 η2 ε1 ε2 : ℝ} (hΔ2 : 0 < Δ2) (hε2 : ε2 ≤ 1 / 8)
    (L : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2)
    (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hS1 : (wt Xq : ℝ) ≤ η1 * n)
    (hS2 : ((Finset.univ.filter fun r => Xx r ≠ 0).card : ℝ) +
      ((Finset.univ.filter fun r => Xx r = 0 ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r).card : ℝ) ≤ η2 * m)
    (y : Fin m → ZMod 2) (hy : ∀ r, y r = if L.qualR2 (L.sigmaZ Xx Xq Xz) r then 1 else 0) :
    (Δ2 : ℝ) * wt (Xx + y) ≤ 4 * (ε1 * Δ1) * wt Xq + 4 * (ε2 * Δ2) * wt Xx + 8 * wt Xz := by
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  have hS1' : (((Finset.univ.filter fun j => Xq j ≠ 0) ∪
      (Finset.univ.filter fun j => Xq j = 0 ∧ False ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j)).card : ℝ) ≤
      η1 * n := by
    have e : (Finset.univ.filter fun j => Xq j = 0 ∧ False ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) = ∅ := by
      ext j; simp
    rw [e, Finset.union_empty]; exact hS1
  have hS2' : (((Finset.univ.filter fun r => Xx r ≠ 0) ∪
      (Finset.univ.filter fun r => Xx r = 0 ∧ True ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r)).card : ℝ) ≤
      η2 * m := by
    rw [Finset.card_union_of_disjoint]
    · push_cast
      have e : (Finset.univ.filter fun r => Xx r = 0 ∧ True ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) =
          (Finset.univ.filter fun r => Xx r = 0 ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) := by
        ext r; simp
      rw [e]; exact hS2
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have K := key53g Δ1 Δ2 η1 η2 ε1 ε2 L False True Xq Xx Xz hS1' hS2'
  simp only at K
  have e0 : ∀ (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter fun j => P j ∧ False ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) = ∅ := by
    intro P _; ext j; simp
  have e0' : ∀ (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter fun j => P j ∧ False ∧ ¬ L.qualR1 (L.sigmaZ Xx Xq Xz) j) = ∅ := by
    intro P _; ext j; simp
  rw [e0, e0'] at K
  have ec : (Finset.univ.filter fun r => Xx r = 0 ∧ True ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) =
      (Finset.univ.filter fun r => Xx r = 0 ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) := by ext r; simp
  have ef : (Finset.univ.filter fun r => Xx r ≠ 0 ∧ True ∧ ¬ L.qualR2 (L.sigmaZ Xx Xq Xz) r) =
      (Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ L.qualR2 (L.sigmaZ Xx Xq Xz) r) := by ext r; simp
  rw [ec, ef] at K
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add] at K
  have hw : (wt (Xx + y) : ℝ) =
      ((Finset.univ.filter fun r => Xx r = 0 ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r).card : ℝ) +
      ((Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ L.qualR2 (L.sigmaZ Xx Xq Xz) r).card : ℝ) := by
    rw [wt_resid Xx (fun r => L.qualR2 (L.sigmaZ Xx Xq Xz) r) y hy]; push_cast; rfl
  set c2 := ((Finset.univ.filter fun r => Xx r = 0 ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r).card : ℝ)
  set f2 := ((Finset.univ.filter fun r => Xx r ≠ 0 ∧ ¬ L.qualR2 (L.sigmaZ Xx Xq Xz) r).card : ℝ)
  have hc0 : 0 ≤ c2 := Nat.cast_nonneg _
  have hf0 : 0 ≤ f2 := Nat.cast_nonneg _
  have d1 : 0 ≤ (Δ2 : ℝ) * c2 := mul_nonneg hD2.le hc0
  have d2 : 0 ≤ (Δ2 : ℝ) * f2 := mul_nonneg hD2.le hf0
  have p1 : ε2 * Δ2 * c2 ≤ 1 / 4 * (Δ2 * c2) := by
    have := mul_le_mul_of_nonneg_right (show ε2 ≤ 1 / 4 by linarith) d1
    calc ε2 * Δ2 * c2 = ε2 * (Δ2 * c2) := by ring
      _ ≤ _ := this
  have p2 : ε2 * Δ2 * f2 ≤ 1 / 8 * (Δ2 * f2) := by
    have := mul_le_mul_of_nonneg_right hε2 d2
    calc ε2 * Δ2 * f2 = ε2 * (Δ2 * f2) := by ring
      _ ≤ _ := this
  rw [hw]
  have e1 : (Δ2 : ℝ) * (c2 + f2) = Δ2 * c2 + Δ2 * f2 := by ring
  have e2 : (4 : ℝ) * (ε1 * Δ1) * (wt Xq : ℝ) = 2 * (2 * (ε1 * Δ1 * ((Finset.univ.filter fun j => Xq j ≠ 0).card : ℝ))) := by
    unfold wt; ring
  have e3 : (4 : ℝ) * (ε2 * Δ2) * (wt Xx : ℝ) = 2 * (2 * (ε2 * Δ2 * ((Finset.univ.filter fun r => Xx r ≠ 0).card : ℝ))) := by
    unfold wt; ring
  have e4 : (8 : ℝ) * (wt Xz : ℝ) = 2 * (4 * ((Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card : ℝ)) := by
    unfold wt; ring
  rw [e1, e2, e3, e4]
  linarith

/-- One round flipping only `R1`-bits (side 1), in the X-error picture. -/
lemma roundL {Δ1 Δ2 : ℕ} {η1 η2 ε1 ε2 : ℝ} (hΔ1 : 0 < Δ1) (hε1 : ε1 ≤ 1 / 8)
    (L : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2)
    (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hS1 : ((Finset.univ.filter fun j => Xq j ≠ 0).card : ℝ) +
      ((Finset.univ.filter fun j => Xq j = 0 ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j).card : ℝ) ≤ η1 * n)
    (hS2 : (wt Xx : ℝ) ≤ η2 * m)
    (y : Fin n → ZMod 2) (hy : ∀ j, y j = if L.qualR1 (L.sigmaZ Xx Xq Xz) j then 1 else 0) :
    (Δ1 : ℝ) * wt (Xq + y) ≤ 4 * (ε1 * Δ1) * wt Xq + 4 * (ε2 * Δ2) * wt Xx + 8 * wt Xz := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hS2' : (((Finset.univ.filter fun r => Xx r ≠ 0) ∪
      (Finset.univ.filter fun r => Xx r = 0 ∧ False ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r)).card : ℝ) ≤
      η2 * m := by
    have e : (Finset.univ.filter fun r => Xx r = 0 ∧ False ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) = ∅ := by
      ext r; simp
    rw [e, Finset.union_empty]; exact hS2
  have hS1' : (((Finset.univ.filter fun j => Xq j ≠ 0) ∪
      (Finset.univ.filter fun j => Xq j = 0 ∧ True ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j)).card : ℝ) ≤
      η1 * n := by
    rw [Finset.card_union_of_disjoint]
    · push_cast
      have e : (Finset.univ.filter fun j => Xq j = 0 ∧ True ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) =
          (Finset.univ.filter fun j => Xq j = 0 ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) := by
        ext j; simp
      rw [e]; exact hS1
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2.1
  have K := key53g Δ1 Δ2 η1 η2 ε1 ε2 L True False Xq Xx Xz hS1' hS2'
  simp only at K
  have e0 : ∀ (P : Fin m → Prop) [DecidablePred P],
      (Finset.univ.filter fun r => P r ∧ False ∧ L.qualR2 (L.sigmaZ Xx Xq Xz) r) = ∅ := by
    intro P _; ext r; simp
  have e0' : ∀ (P : Fin m → Prop) [DecidablePred P],
      (Finset.univ.filter fun r => P r ∧ False ∧ ¬ L.qualR2 (L.sigmaZ Xx Xq Xz) r) = ∅ := by
    intro P _; ext r; simp
  rw [e0, e0'] at K
  have ec : (Finset.univ.filter fun j => Xq j = 0 ∧ True ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) =
      (Finset.univ.filter fun j => Xq j = 0 ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j) := by ext j; simp
  have ef : (Finset.univ.filter fun j => Xq j ≠ 0 ∧ True ∧ ¬ L.qualR1 (L.sigmaZ Xx Xq Xz) j) =
      (Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ L.qualR1 (L.sigmaZ Xx Xq Xz) j) := by ext j; simp
  rw [ec, ef] at K
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add] at K
  have hw : (wt (Xq + y) : ℝ) =
      ((Finset.univ.filter fun j => Xq j = 0 ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j).card : ℝ) +
      ((Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ L.qualR1 (L.sigmaZ Xx Xq Xz) j).card : ℝ) := by
    rw [wt_resid Xq (fun j => L.qualR1 (L.sigmaZ Xx Xq Xz) j) y hy]; push_cast; rfl
  set c1 := ((Finset.univ.filter fun j => Xq j = 0 ∧ L.qualR1 (L.sigmaZ Xx Xq Xz) j).card : ℝ)
  set f1 := ((Finset.univ.filter fun j => Xq j ≠ 0 ∧ ¬ L.qualR1 (L.sigmaZ Xx Xq Xz) j).card : ℝ)
  have hc0 : 0 ≤ c1 := Nat.cast_nonneg _
  have hf0 : 0 ≤ f1 := Nat.cast_nonneg _
  have d1 : 0 ≤ (Δ1 : ℝ) * c1 := mul_nonneg hD1.le hc0
  have d2 : 0 ≤ (Δ1 : ℝ) * f1 := mul_nonneg hD1.le hf0
  have p1 : ε1 * Δ1 * c1 ≤ 1 / 4 * (Δ1 * c1) := by
    have := mul_le_mul_of_nonneg_right (show ε1 ≤ 1 / 4 by linarith) d1
    calc ε1 * Δ1 * c1 = ε1 * (Δ1 * c1) := by ring
      _ ≤ _ := this
  have p2 : ε1 * Δ1 * f1 ≤ 1 / 8 * (Δ1 * f1) := by
    have := mul_le_mul_of_nonneg_right hε1 d2
    calc ε1 * Δ1 * f1 = ε1 * (Δ1 * f1) := by ring
      _ ≤ _ := this
  rw [hw]
  have e1 : (Δ1 : ℝ) * (c1 + f1) = Δ1 * c1 + Δ1 * f1 := by ring
  have e2 : (4 : ℝ) * (ε1 * Δ1) * (wt Xq : ℝ) = 2 * (2 * (ε1 * Δ1 * ((Finset.univ.filter fun j => Xq j ≠ 0).card : ℝ))) := by
    unfold wt; ring
  have e3 : (4 : ℝ) * (ε2 * Δ2) * (wt Xx : ℝ) = 2 * (2 * (ε2 * Δ2 * ((Finset.univ.filter fun r => Xx r ≠ 0).card : ℝ))) := by
    unfold wt; ring
  have e4 : (8 : ℝ) * (wt Xz : ℝ) = 2 * (4 * ((Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card : ℝ)) := by
    unfold wt; ring
  rw [e1, e2, e3, e4]
  linarith

end L54

lemma final54 (A0 B0 T0 R0w R1w Zh F x a1 a2 D1 D2 M : ℝ) (hM : 0 < M) (hA : A0 ≤ M)
    (hBT : B0 + T0 ≤ M) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hT0 : 0 ≤ T0) (hx : 0 ≤ x)
    (hD2 : 1 ≤ D2) (h128 : 128 * x ^ 2 ≤ D2) (ha1 : a1 ≤ 2) (ha2 : a2 ≤ D2 / 8) (ha2' : a2 ≤ 2)
    (hR0 : R0w ≤ A0 + x * B0) (hR0n : 0 ≤ R0w) (hR1 : R1w ≤ A0 + x * Zh) (hR1n : 0 ≤ R1w)
    (hZh : 0 ≤ Zh) (h1 : D2 * Zh ≤ 4 * a1 * R0w + 4 * a2 * B0 + 8 * T0)
    (h2 : D1 * F ≤ 4 * a1 * R1w + 4 * a2 * Zh + 8 * T0) : D1 * F < 128 * M := by
  set a := max a2 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have haa : a2 ≤ a := le_max_left _ _
  have haD : a ≤ D2 / 8 := max_le ha2 (by linarith)
  have ha2'' : a ≤ 2 := max_le ha2' (by norm_num)
  have hxD : x < D2 / 8 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have k1 : 4 * a1 * R0w ≤ 8 * R0w := by nlinarith
  have k2 : 4 * a2 * B0 ≤ 4 * a * B0 := by nlinarith
  have k3 : 4 * a1 * R1w ≤ 8 * R1w := by nlinarith
  have k4 : 4 * a2 * Zh ≤ 4 * a * Zh := by nlinarith
  have hxB : x * B0 ≤ x * M := by nlinarith
  set y := 8 * x + 4 * a with hy
  have hy0 : 0 ≤ y := by positivity
  -- round 1 bound
  have r1 : D2 * Zh ≤ 8 * A0 + y * B0 + 8 * T0 := by nlinarith
  -- round 2 bound
  have r2 : D1 * F ≤ 16 * M + y * Zh := by nlinarith
  by_cases hy8 : y ≤ 8
  · have r1' : D2 * Zh ≤ 16 * M := by nlinarith
    have hy7 : y < 7 * D2 := by nlinarith
    have : D2 * (y * Zh) < D2 * (112 * M) := by nlinarith
    have : y * Zh < 112 * M := lt_of_mul_lt_mul_left this (by linarith)
    linarith
  · push_neg at hy8
    have r1' : D2 * Zh ≤ (8 + y) * M := by nlinarith
    have hD2big : 16 / 3 < D2 := by nlinarith
    have hyb : y ≤ 8 * x + 8 := by linarith
    have hpoly : y * (8 + y) < 112 * D2 := by
      have e1 : y * y ≤ (8 * x + 8) * (8 * x + 8) := mul_self_le_mul_self hy0 hyb
      have e3 : 64 * x ^ 2 ≤ D2 / 2 := by linarith [h128]
      have e4 : (8 * x + 8) * (8 * x + 8) = 64 * x ^ 2 + 128 * x + 64 := by ring
      calc y * (8 + y) = 8 * y + y * y := by ring
        _ ≤ 8 * (8 * x + 8) + (64 * x ^ 2 + 128 * x + 64) := by linarith
        _ < 112 * D2 := by linarith
    have s1 : y * (D2 * Zh) ≤ y * ((8 + y) * M) := mul_le_mul_of_nonneg_left r1' hy0
    have s2 : y * (8 + y) * M < 112 * D2 * M := mul_lt_mul_of_pos_right hpoly hM
    have : D2 * (y * Zh) < D2 * (112 * M) := by
      calc D2 * (y * Zh) = y * (D2 * Zh) := by ring
        _ ≤ y * ((8 + y) * M) := s1
        _ = y * (8 + y) * M := by ring
        _ < 112 * D2 * M := s2
        _ = D2 * (112 * M) := by ring
    have : y * Zh < 112 * M := lt_of_mul_lt_mul_left this (by linarith)
    linarith


open L53 L54 Classical in
set_option maxHeartbeats 8000000 in
theorem solution54 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) (h128 : 128 * (ρ * Δ1) ^ 2 / Δ2 ≤ 1) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Zq : Fin n → ZMod 2) (Zx Zz : Fin m → ZMod 2),
        ¬ (Zq = 0 ∧ Zz = 0 ∧ Zx = 0) →
        (wt Zq : ℝ) ≤ α * n → (wt Zz : ℝ) ≤ β * m → (wt Zx : ℝ) ≤ γ * m →
        (wt (G.toZGraph.zRes Zq Zz + G.toZGraph.alg4 (G.toZGraph.sigmaX Zx Zq Zz)) : ℝ) <
          128 / Δ1 * max (wt Zq : ℝ) (wt Zx + wt Zz) := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  have hD1' : (1 : ℝ) ≤ Δ1 := by exact_mod_cast hΔ1
  have hD2' : (1 : ℝ) ≤ Δ2 := by exact_mod_cast hΔ2
  set r := |ρ| with hr
  have hr0 : 0 ≤ r := abs_nonneg ρ
  set P1 : ℝ := 1 + Δ1 with hP1
  set P2 : ℝ := 3 + 2 * Δ2 + 2 * Δ1 * (1 + Δ1) * r with hP2
  set P3 : ℝ := 8 * ((1 + Δ1) * r + 2) with hP3
  set P4 : ℝ := 1 + 8 * Δ1 * ((1 + Δ1) * r + 2) +
    2 * (Δ1 * r * (1 + 8 * Δ1 * ((1 + Δ1) * r + 2)) + 8 * ((1 + Δ1) * r + 2) + 1) with hP4
  have hP1p : 0 < P1 := by positivity
  have hP2p : 0 < P2 := by positivity
  have hP3p : 0 < P3 := by positivity
  have hP4p : 0 < P4 := by positivity
  set δ := min (min (η1 / P1) (η2 / P2)) (min (η2 / P3) (η1 / P4)) with hδ
  have hδ0 : 0 < δ := by
    apply lt_min <;> apply lt_min <;> positivity
  have hδ1 : δ * P1 ≤ η1 := by
    have : δ ≤ η1 / P1 := le_trans (min_le_left _ _) (min_le_left _ _)
    rwa [le_div_iff₀ hP1p] at this
  have hδ2 : δ * P2 ≤ η2 := by
    have : δ ≤ η2 / P2 := le_trans (min_le_left _ _) (min_le_right _ _)
    rwa [le_div_iff₀ hP2p] at this
  have hδ3 : δ * P3 ≤ η2 := by
    have : δ ≤ η2 / P3 := le_trans (min_le_right _ _) (min_le_left _ _)
    rwa [le_div_iff₀ hP3p] at this
  have hδ4 : δ * P4 ≤ η1 := by
    have : δ ≤ η1 / P4 := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ hP4p] at this
  refine ⟨δ, δ, δ, hδ0, hδ0, hδ0, ?_⟩
  intro n m hnm G Zq Zx Zz hne hq hz hx
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hn : n = 0 := by
      have : (n : ℝ) = 0 := by simpa using hnm
      exact_mod_cast this
    subst hn
    exfalso; apply hne
    exact ⟨funext (fun i => i.elim0), funext (fun i => i.elim0), funext (fun i => i.elim0)⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ : (n : ℝ) / m = ρ := by rw [hnm]; field_simp
  have hρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  have hrρ : r = ρ := abs_of_nonneg hρ0
  have hnρ : (n : ℝ) = ρ * m := hnm
  set L := trL G with hL
  set σx := G.toZGraph.sigmaX Zx Zq Zz with hσx
  set R0 := G.toZGraph.zRes Zq Zz with hR0
  have hσ : L.toZGraph.sigmaZ Zz R0 Zx = σx := (sigmaX_eq G.toZGraph Zx Zq Zz).symm
  set zz : Fin m → ZMod 2 := fun ℓ => if G.toZGraph.qualL2 σx ℓ then 1 else 0 with hzz
  set Zh := Zz + zz with hZh
  set R1 := G.toZGraph.zRes Zq Zh with hR1
  set σh := σx + G.toZGraph.C.mulVec zz with hσh
  have hσ2 : L.toZGraph.sigmaZ Zh R1 Zx = σh := (sigmahat_eq G.toZGraph Zx Zq Zz zz).symm
  set fl : Fin n → ZMod 2 := fun i => if G.toZGraph.qualL1 σh i then 1 else 0 with hfl
  have hres : G.toZGraph.zRes Zq Zz + G.toZGraph.alg4 σx = R1 + fl := by
    have : G.toZGraph.alg4 σx = G.toZGraph.B.transpose.mulVec zz + fl := by
      funext i; rfl
    rw [this, hR1, hZh]
    simp only [ZGraph.zRes, Matrix.mulVec_add]
    abel
  rw [hres]
  -- weights
  have hA : L.toZGraph.A.transpose = G.toZGraph.B.transpose := by rw [hL]; exact congrArg _ (trG_A _)
  have wR0 : (wt R0 : ℝ) ≤ wt Zq + ((n : ℝ) / m * Δ1) * wt Zz := by
    have h1 := wt_add_le Zq (G.toZGraph.B.transpose.mulVec Zz)
    have h2 := wt_mulVec L.toZGraph Δ1 Δ2 L.degrees Zz
    rw [hA] at h2
    have h1' : (wt R0 : ℝ) ≤ wt Zq + wt (G.toZGraph.B.transpose.mulVec Zz) := by exact_mod_cast h1
    linarith
  have wR1 : (wt R1 : ℝ) ≤ wt Zq + ((n : ℝ) / m * Δ1) * wt Zh := by
    have h1 := wt_add_le Zq (G.toZGraph.B.transpose.mulVec Zh)
    have h2 := wt_mulVec L.toZGraph Δ1 Δ2 L.degrees Zh
    rw [hA] at h2
    have h1' : (wt R1 : ℝ) ≤ wt Zq + wt (G.toZGraph.B.transpose.mulVec Zh) := by exact_mod_cast h1
    linarith
  rw [hρ] at wR0 wR1
  set x := ρ * Δ1 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hεD1 : ε1 * Δ1 < 2 := by have := (lt_div_iff₀ hD1).1 hε1'; linarith
  have hεD2 : ε2 * Δ2 < 2 := by have := (lt_div_iff₀ hD2).1 hε2'; linarith
  have hεD2' : ε2 * Δ2 ≤ Δ2 / 8 := by
    have := mul_le_mul_of_nonneg_right hε2 hD2.le
    linarith
  have hwq0 : (0 : ℝ) ≤ wt Zq := Nat.cast_nonneg _
  have hwz0 : (0 : ℝ) ≤ wt Zz := Nat.cast_nonneg _
  have hwx0 : (0 : ℝ) ≤ wt Zx := Nat.cast_nonneg _
  have hwR00 : (0 : ℝ) ≤ wt R0 := Nat.cast_nonneg _
  have hwR10 : (0 : ℝ) ≤ wt R1 := Nat.cast_nonneg _
  have hwZh0 : (0 : ℝ) ≤ wt Zh := Nat.cast_nonneg _
  -- smallness for round 1
  have hR0s : (wt R0 : ℝ) ≤ δ * (1 + Δ1) * n := by
    have : x * wt Zz ≤ x * (δ * m) := mul_le_mul_of_nonneg_left hz hx0
    have e : x * (δ * m) = δ * Δ1 * n := by rw [hxdef, hnρ]; ring
    have e' : δ * (1 + Δ1) * n = δ * n + δ * Δ1 * n := by ring
    rw [e']
    linarith
  have hS1r : (wt R0 : ℝ) ≤ η1 * n := by
    have hd1 : δ * (1 + Δ1) ≤ η1 := by rw [hP1] at hδ1; exact hδ1
    have : δ * (1 + Δ1) * n ≤ η1 * n := mul_le_mul_of_nonneg_right hd1 (by positivity)
    linarith
  have hU1 := U_bound L.toZGraph Δ1 Δ2 L.degrees R0 Zz Zx
  have hC2 := C2_bound L.toZGraph Δ1 Δ2 L.degrees R0 Zz Zx
  have hU1r : ((Finset.univ.filter fun ℓ => L.toZGraph.sigmaZ Zz R0 Zx ℓ = 1).card : ℝ) ≤
      Δ1 * wt R0 + Δ2 * wt Zz + wt Zx := by exact_mod_cast hU1
  have hC2r : (Δ2 : ℝ) * ((Finset.univ.filter fun r =>
      Zz r = 0 ∧ L.toZGraph.qualR2 (L.toZGraph.sigmaZ Zz R0 Zx) r).card : ℝ) ≤
      2 * (((Finset.univ.filter fun ℓ => L.toZGraph.sigmaZ Zz R0 Zx ℓ = 1).card : ℝ) * Δ2) := by
    exact_mod_cast hC2
  set u1 := ((Finset.univ.filter fun ℓ => L.toZGraph.sigmaZ Zz R0 Zx ℓ = 1).card : ℝ) with hu1
  set c2 := ((Finset.univ.filter fun r =>
      Zz r = 0 ∧ L.toZGraph.qualR2 (L.toZGraph.sigmaZ Zz R0 Zx) r).card : ℝ) with hc2
  have hc2u : c2 ≤ 2 * u1 := by
    have : (Δ2 : ℝ) * c2 ≤ Δ2 * (2 * u1) := by linarith
    exact le_of_mul_le_mul_left this hD2
  have hS2r : ((Finset.univ.filter fun r => Zz r ≠ 0).card : ℝ) + c2 ≤ η2 * m := by
    have e : ((Finset.univ.filter fun r => Zz r ≠ 0).card : ℝ) = wt Zz := rfl
    rw [e]
    have h1 : Δ1 * (wt R0 : ℝ) ≤ Δ1 * (δ * (1 + Δ1) * n) := mul_le_mul_of_nonneg_left hR0s hD1.le
    have h2 : Δ2 * (wt Zz : ℝ) ≤ Δ2 * (δ * m) := mul_le_mul_of_nonneg_left hz hD2.le
    have e2 : Δ1 * (δ * (1 + Δ1) * n) = δ * (Δ1 * (1 + Δ1) * r) * m := by rw [hrρ, hnρ]; ring
    have h3 : δ * P2 * m ≤ η2 * m := mul_le_mul_of_nonneg_right hδ2 hmR.le
    rw [hP2] at h3
    linarith
  have hy1 : ∀ r, zz r = if L.toZGraph.qualR2 (L.toZGraph.sigmaZ Zz R0 Zx) r then 1 else 0 := by
    intro r
    rw [hσ]
    by_cases h : G.toZGraph.qualL2 σx r
    · have h' : L.toZGraph.qualR2 σx r := h
      simp [hzz, h, h']
    · have h' : ¬ L.toZGraph.qualR2 σx r := h
      simp [hzz, h, h']
  have round1 := roundR hΔ2 hε2 L R0 Zz Zx hS1r hS2r zz hy1
  -- smallness for round 2
  have hZhs : (wt Zh : ℝ) ≤ δ * ((1 + Δ1) * ρ + 2) * 8 * m := by
    have k1 : 4 * (ε1 * Δ1) * (wt R0 : ℝ) ≤ 8 * wt R0 := by
      have := mul_le_mul_of_nonneg_right hεD1.le hwR00
      linarith
    have k2 : 4 * (ε2 * Δ2) * (wt Zz : ℝ) ≤ 8 * wt Zz := by
      have := mul_le_mul_of_nonneg_right hεD2.le hwz0
      linarith
    have h1 : (Δ2 : ℝ) * wt Zh ≤ 8 * (wt R0 + wt Zz + wt Zx) := by
      have : (wt Zh : ℝ) = wt (Zz + zz) := rfl
      linarith
    have h2 : (wt Zh : ℝ) ≤ Δ2 * wt Zh := by
      have := mul_le_mul_of_nonneg_right hD2' hwZh0
      linarith
    have e : δ * (1 + Δ1) * n = δ * ((1 + Δ1) * ρ) * m := by rw [hnρ]; ring
    linarith
  have hS2r' : (wt Zh : ℝ) ≤ η2 * m := by
    have h3 : δ * P3 * m ≤ η2 * m := mul_le_mul_of_nonneg_right hδ3 hmR.le
    rw [hP3, hrρ] at h3
    linarith
  have hU2 := U_bound L.toZGraph Δ1 Δ2 L.degrees R1 Zh Zx
  have hC1 := C1_bound L.toZGraph Δ1 Δ2 L.degrees R1 Zh Zx
  have hU2r : ((Finset.univ.filter fun ℓ => L.toZGraph.sigmaZ Zh R1 Zx ℓ = 1).card : ℝ) ≤
      Δ1 * wt R1 + Δ2 * wt Zh + wt Zx := by exact_mod_cast hU2
  set u2 := ((Finset.univ.filter fun ℓ => L.toZGraph.sigmaZ Zh R1 Zx ℓ = 1).card : ℝ) with hu2
  set c1 := ((Finset.univ.filter fun j =>
      R1 j = 0 ∧ L.toZGraph.qualR1 (L.toZGraph.sigmaZ Zh R1 Zx) j).card : ℝ) with hc1
  rw [hρ] at hC1
  have hc1u : c1 ≤ 2 * u2 * ρ := by
    have : (Δ1 : ℝ) * c1 ≤ Δ1 * (2 * u2 * ρ) := by
      calc (Δ1 : ℝ) * c1 ≤ 2 * (u2 * (ρ * Δ1)) := hC1
        _ = Δ1 * (2 * u2 * ρ) := by ring
    exact le_of_mul_le_mul_left this hD1
  have hR1s : (wt R1 : ℝ) ≤ δ * n * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2)) := by
    have : x * wt Zh ≤ x * (δ * ((1 + Δ1) * ρ + 2) * 8 * m) := mul_le_mul_of_nonneg_left hZhs hx0
    have e : x * (δ * ((1 + Δ1) * ρ + 2) * 8 * m) = δ * n * (8 * Δ1 * ((1 + Δ1) * ρ + 2)) := by
      rw [hxdef, hnρ]; ring
    linarith
  have hS1r' : ((Finset.univ.filter fun j => R1 j ≠ 0).card : ℝ) + c1 ≤ η1 * n := by
    have e : ((Finset.univ.filter fun j => R1 j ≠ 0).card : ℝ) = wt R1 := rfl
    rw [e]
    have hu2b : u2 ≤ δ * m * (Δ1 * ρ * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2)) + 8 * ((1 + Δ1) * ρ + 2) + 1) := by
      have h1 : Δ1 * (wt R1 : ℝ) ≤ Δ1 * (δ * n * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2))) :=
        mul_le_mul_of_nonneg_left hR1s hD1.le
      have h2 : (Δ2 : ℝ) * wt Zh ≤ 8 * (wt R0 + wt Zz + wt Zx) := by
        have k1 : 4 * (ε1 * Δ1) * (wt R0 : ℝ) ≤ 8 * wt R0 := by
          have := mul_le_mul_of_nonneg_right hεD1.le hwR00
          linarith
        have k2 : 4 * (ε2 * Δ2) * (wt Zz : ℝ) ≤ 8 * wt Zz := by
          have := mul_le_mul_of_nonneg_right hεD2.le hwz0
          linarith
        have : (wt Zh : ℝ) = wt (Zz + zz) := rfl
        linarith
      have e1 : Δ1 * (δ * n * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2))) =
          δ * m * (Δ1 * ρ * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2))) := by rw [hnρ]; ring
      have e2 : δ * (1 + Δ1) * n = δ * ((1 + Δ1) * ρ) * m := by rw [hnρ]; ring
      linarith
    have h4 : δ * P4 * n ≤ η1 * n := mul_le_mul_of_nonneg_right hδ4 (by positivity)
    rw [hP4, hrρ] at h4
    have h5 : c1 ≤ 2 * ρ * (δ * m * (Δ1 * ρ * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2)) +
        8 * ((1 + Δ1) * ρ + 2) + 1)) := by
      have := mul_le_mul_of_nonneg_right hu2b hρ0
      linarith
    have e3 : 2 * ρ * (δ * m * (Δ1 * ρ * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2)) +
        8 * ((1 + Δ1) * ρ + 2) + 1)) = δ * n * (2 * (Δ1 * ρ * (1 + 8 * Δ1 * ((1 + Δ1) * ρ + 2)) +
        8 * ((1 + Δ1) * ρ + 2) + 1)) := by rw [hnρ]; ring
    linarith
  have hy2 : ∀ j, fl j = if L.toZGraph.qualR1 (L.toZGraph.sigmaZ Zh R1 Zx) j then 1 else 0 := by
    intro j
    rw [hσ2]
    by_cases h : G.toZGraph.qualL1 σh j
    · have h' : L.toZGraph.qualR1 σh j := h
      simp [hfl, h, h']
    · have h' : ¬ L.toZGraph.qualR1 σh j := h
      simp [hfl, h, h']
  have round2 := roundL hΔ1 hε1 L R1 Zh Zx hS1r' hS2r' fl hy2
  -- final arithmetic
  set M := max (wt Zq : ℝ) (wt Zx + wt Zz) with hM
  have hMpos : 0 < M := by
    by_cases h : Zq = 0
    · have : ¬ (Zz = 0 ∧ Zx = 0) := fun h' => hne ⟨h, h'⟩
      have : 1 ≤ (wt Zx : ℝ) + wt Zz := by
        by_cases hz0 : Zz = 0
        · have hx0' : Zx ≠ 0 := fun hx0' => this ⟨hz0, hx0'⟩
          have h1 := wt_pos Zx hx0'
          have h2 : (1 : ℝ) ≤ (wt Zx : ℝ) := by exact_mod_cast h1
          linarith
        · have h1 := wt_pos Zz hz0
          have h2 : (1 : ℝ) ≤ (wt Zz : ℝ) := by exact_mod_cast h1
          linarith
      exact lt_of_lt_of_le (by norm_num) (le_trans this (le_max_right _ _))
    · have h1 := wt_pos Zq h
      have h2 : (1 : ℝ) ≤ (wt Zq : ℝ) := by exact_mod_cast h1
      exact lt_of_lt_of_le (by norm_num) (le_trans h2 (le_max_left _ _))
  have h128' : 128 * x ^ 2 ≤ Δ2 := by
    have := h128
    rw [div_le_iff₀ hD2, one_mul] at this
    exact this
  have hfin := final54 (wt Zq) (wt Zz) (wt Zx) (wt R0) (wt R1) (wt Zh) (wt (R1 + fl)) x
    (ε1 * Δ1) (ε2 * Δ2) Δ1 Δ2 M hMpos (le_max_left _ _) (by rw [add_comm]; exact le_max_right _ _)
    hwq0 hwz0 hwx0 hx0 hD2' h128' hεD1.le hεD2' hεD2.le wR0 hwR00 wR1 hwR10 hwZh0 round1 round2
  rw [div_mul_eq_mul_div, lt_div_iff₀ hD1]
  linarith

/-- **Lemma 5.4** (arXiv:2603.04543v2, p. 31; corrected: nonzero error). Consider the quantum
error-reduction code built from an `(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph with
`ε1, ε2 ≤ 1/8`, `ε1 < 2/Δ1`, `ε2 < 2/Δ2` and `128 Δ1′²/Δ2 ≤ 1` (128), `Δ1′ = (n/m)Δ1`. There
are constants `α, β, γ > 0` (depending only on `ρ = n/m`, the degrees, the `η`'s and the `ε`'s)
such that for every nonzero Z error with `|Zq| ≤ αn` (129), `|Zz| ≤ βm` (130), `|Zx| ≤ γm`
(131), at the end of the parallel error-reduction algorithm for Z errors (Algorithm 4)
`|ZRes + Z̃Res| < (128/Δ1) max(|Zq|, |Zx| + |Zz|)` (132). -/
theorem solution (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) (h128 : 128 * (ρ * Δ1) ^ 2 / Δ2 ≤ 1) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Zq : Fin n → ZMod 2) (Zx Zz : Fin m → ZMod 2),
        ¬ (Zq = 0 ∧ Zz = 0 ∧ Zx = 0) →
        (wt Zq : ℝ) ≤ α * n → (wt Zz : ℝ) ≤ β * m → (wt Zx : ℝ) ≤ γ * m →
        (wt (G.toZGraph.zRes Zq Zz + G.toZGraph.alg4 (G.toZGraph.sigmaX Zx Zq Zz)) : ℝ) <
          128 / Δ1 * max (wt Zq : ℝ) (wt Zx + wt Zz) :=
  solution54 Δ1 Δ2 hΔ1 hΔ2 η1 η2 ε1 ε2 ρ hη1 hη2 hε1 hε2 hε1' hε2' h128
