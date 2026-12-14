-- Prove2me | solution 1 for PathCount2k.lemma_2_17
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:41:02.493836+00:00
-- url     : https://prove2.me/submissions/4efe96db-2c52-494e-a68a-462a74a417fa

import Mathlib
import Definitions.hex_b3.hex_31.Def_CapacitatedAssort_General_Work
import Definitions.hex_cc.hex_11.Def_PathCount2k_DP

open MeasureTheory ProbabilityTheory

open PathCount2k

namespace P2M_42ed685e

open CapacitatedAssort.General

def CostLE {α : Type} (x : Work α) (c : ℕ) : Prop := ∀ s, (x.run s).2 ≤ s + c

lemma costLE_mono {α : Type} {x : Work α} {c c' : ℕ} (h : CostLE x c) (hc : c ≤ c') :
    CostLE x c' :=
  fun s => (h s).trans (by omega)

lemma costLE_pure {α : Type} (a : α) (c : ℕ) : CostLE (pure a : Work α) c := by
  intro s; show s ≤ s + c; omega

lemma costLE_charge (c : ℕ) : CostLE (charge c) c := by
  intro s; show s + c ≤ s + c; exact le_rfl

lemma costLE_bind {α β : Type} {x : Work α} {f : α → Work β} {c1 c2 : ℕ}
    (hx : CostLE x c1) (hf : ∀ a, CostLE (f a) c2) : CostLE (x >>= f) (c1 + c2) := by
  intro s
  show ((f (x.run s).1).run (x.run s).2).2 ≤ s + (c1 + c2)
  have h1 := hx s
  have h2 := hf (x.run s).1 (x.run s).2
  omega

lemma costLE_forIn {α β : Type} (l : List α) (b : β) (f : α → β → Work (ForInStep β)) (c : ℕ)
    (hf : ∀ a b, CostLE (f a b) c) : CostLE (forIn l b f) (l.length * c) := by
  induction l generalizing b with
  | nil => simpa using costLE_pure b 0
  | cons a l ih =>
    rw [List.forIn_cons]
    have : (l.length + 1) * c = c + l.length * c := by ring
    simp only [List.length_cons, this]
    refine costLE_bind (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact costLE_pure _ _
    | yield b' => exact ih b'

lemma costLE_forIn' {α β : Type} (l : List α) (b : β) (f : α → β → Work (ForInStep β)) (c L : ℕ)
    (hf : ∀ a b, CostLE (f a b) c) (hl : l.length ≤ L) : CostLE (forIn l b f) (L * c) :=
  costLE_mono (costLE_forIn l b f c hf) (Nat.mul_le_mul_right _ hl)

lemma costLE_ite {α : Type} {p : Prop} [Decidable p] {x y : Work α} {c : ℕ}
    (hx : CostLE x c) (hy : CostLE y c) : CostLE (if p then x else y) c := by
  split_ifs
  · exact hx
  · exact hy

lemma scaleRow_cost {D : ℕ} (c : ℤ) (r : Row D) : CostLE (scaleRow c r) D :=
  costLE_bind (costLE_charge D) (fun _ => costLE_pure _ 0)

lemma addRow_cost {D : ℕ} (r s : Row D) : CostLE (addRow r s) D :=
  costLE_bind (costLE_charge D) (fun _ => costLE_pure _ 0)

lemma axpyRow_cost {D : ℕ} (c : ℤ) (s r : Row D) : CostLE (axpyRow c s r) (2 * D) :=
  costLE_bind (costLE_charge _) (fun _ => costLE_pure _ 0)

lemma rowMul_cost {D : ℕ} (r : Row D) (M : Fin D → Fin D → ℤ) : CostLE (rowMul r M) (2 * D * D) :=
  costLE_bind (costLE_charge _) (fun _ => costLE_pure _ 0)

lemma initLayer_cost (n k D : ℕ) (g : Fin n → Fin k → ℤ)
    (H : Fin k → Fin n → Fin D → Fin D → ℤ) :
    CostLE (initLayer n k D g H) (n * (k * (1 + D))) := by
  unfold initLayer
  refine costLE_mono (costLE_bind (costLE_forIn' _ _ _ (k * (1 + D)) n (fun v X => ?_) (by simp))
    (fun _ => costLE_pure _ 0)) (by omega)
  refine costLE_mono (costLE_bind (costLE_forIn' _ _ _ (1 + D) k (fun j Y => ?_) (by simp))
    (fun _ => costLE_pure _ 0)) (by omega)
  refine costLE_mono (costLE_bind (costLE_charge 1) (fun _ => costLE_bind (scaleRow_cost _ _)
    (fun _ => costLE_pure _ 0))) (by omega)

lemma length_masksOfCard (k p : ℕ) : (masksOfCard k p).length ≤ 2 ^ k := by
  unfold masksOfCard
  exact (List.length_filter_le _ _).trans (by simp)

def stepCost (n k D m : ℕ) : ℕ :=
  (k + 1) * 2 ^ k + ((k + 1) * 2 ^ k + (m * (2 ^ k * D) +
    n * (2 ^ k * (k * (1 + (k + 2 + 2 * D)) + 2 * D * D))))

lemma stepLayer_cost (n k D : ℕ) (A : List (Fin n × Fin n)) (g : Fin n → Fin k → ℤ)
    (H : Fin k → Fin n → Fin D → Fin D → ℤ) (p : ℕ) (X : Table n D) :
    CostLE (stepLayer n k D A g H p X) (stepCost n k D A.length) := by
  unfold stepLayer enumMasks
  simp only [bind_assoc, pure_bind]
  refine costLE_bind (costLE_charge _) (fun _ => ?_)
  refine costLE_bind (costLE_charge _) (fun _ => ?_)
  refine costLE_mono (costLE_bind (costLE_forIn' _ _ _ (2 ^ k * D) A.length (fun e Y => ?_) le_rfl)
    (fun _ => costLE_bind (costLE_forIn' _ _ _ (2 ^ k * (k * (1 + (k + 2 + 2 * D)) + 2 * D * D)) n
      (fun v Z => ?_) (by simp)) (fun _ => costLE_pure _ 0))) (by omega)
  · refine costLE_mono (costLE_bind (costLE_forIn' _ _ _ D (2 ^ k) (fun S W => ?_)
      (length_masksOfCard _ _)) (fun _ => costLE_pure _ 0)) (by omega)
    exact costLE_mono (costLE_bind (addRow_cost _ _) (fun _ => costLE_pure _ 0)) (by omega)
  · refine costLE_mono (costLE_bind (costLE_forIn' _ _ _ (k * (1 + (k + 2 + 2 * D)) + 2 * D * D)
      (2 ^ k) (fun T W => ?_) (length_masksOfCard _ _)) (fun _ => costLE_pure _ 0)) (by omega)
    refine costLE_bind (costLE_forIn' _ _ _ (1 + (k + 2 + 2 * D)) k (fun j V => ?_) (by simp))
      (fun _ => costLE_bind (rowMul_cost _ _) (fun _ => costLE_pure _ 0))
    refine costLE_bind (costLE_charge 1) (fun _ => ?_)
    refine costLE_ite ?_ (costLE_pure _ _)
    exact costLE_mono (costLE_bind (costLE_charge _) (fun _ => costLE_bind (axpyRow_cost _ _ _)
      (fun _ => costLE_pure _ 0))) (by omega)


lemma layer_cost (n k D : ℕ) (A : List (Fin n × Fin n)) (g : Fin n → Fin k → ℤ)
    (H : Fin k → Fin n → Fin D → Fin D → ℤ) :
    ∀ p, CostLE (layer n k D A g H p) (n * (k * (1 + D)) + p * stepCost n k D A.length)
  | 0 => by
    rw [layer]
    exact costLE_pure _ _
  | 1 => by
    rw [layer]
    exact costLE_mono (initLayer_cost n k D g H) (by omega)
  | p + 2 => by
    rw [layer]
    have ih := layer_cost n k D A g H (p + 1)
    refine costLE_mono (costLE_bind ih (fun X => stepLayer_cost n k D A g H (p + 2) X)) ?_
    rw [add_mul (p + 1) 1, one_mul]
    omega

lemma dp_cost (n k D : ℕ) (A : List (Fin n × Fin n)) (g : Fin n → Fin k → ℤ)
    (H : Fin k → Fin n → Fin D → Fin D → ℤ) :
    CostLE (dp n k D A g H) (n * (k * (1 + D)) + k * stepCost n k D A.length + n * D) := by
  unfold dp
  refine costLE_mono (costLE_bind (layer_cost n k D A g H k) (fun X => costLE_bind
    (costLE_forIn' _ _ _ D n (fun v z => ?_) (by simp)) (fun _ => costLE_pure _ 0))) (by omega)
  exact costLE_mono (costLE_bind (addRow_cost _ _) (fun _ => costLE_pure _ 0)) (by omega)

lemma dpOutput_cost (n k D : ℕ) (A : List (Fin n × Fin n)) (g : Fin n → Fin k → ℤ)
    (H : Fin k → Fin n → Fin D → Fin D → ℤ) :
    CostLE (dpOutput n k D A g H)
      (n * (k * (1 + D)) + k * stepCost n k D A.length + n * D + (2 * k + 3)) := by
  unfold dpOutput
  exact costLE_mono (costLE_bind (dp_cost n k D A g H) (fun z => costLE_bind (costLE_charge _)
    (fun _ => costLE_pure _ 0))) (by omega)

end P2M_42ed685e

open P2M_42ed685e in
theorem solution :
    ∃ C c : ℕ, ∀ (n : ℕ) (A : List (Fin n × Fin n)) (k : ℕ), 1 ≤ k →
      ∀ (g : Fin n → Fin k → ℤ) (H : Fin k → Fin n → Fin k → Fin k → ℤ),
        ((dpOutput n k k A g H).run 0).2 ≤ C * 2 ^ k * k ^ c * (n + A.length + 1) := by
  refine ⟨11, 3, fun n A k hk g H => ?_⟩
  refine (dpOutput_cost n k k A g H 0).trans ?_
  simp only [stepCost, zero_add]
  have hT : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = T at hT ⊢
  generalize A.length = m
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  ring_nf
  linarith [Nat.zero_le (n * k), Nat.zero_le (n * k * T), Nat.zero_le (n * k ^ 2),
    Nat.zero_le (n * k ^ 2 * T), Nat.zero_le (n * k ^ 3), Nat.zero_le (n * k ^ 3 * T),
    Nat.zero_le (n * T), Nat.zero_le k, Nat.zero_le (k * T), Nat.zero_le (k * T * m),
    Nat.zero_le (k * m), Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 2 * T), Nat.zero_le (k ^ 2 * T * m),
    Nat.zero_le (k ^ 2 * m), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 3 * T),
    Nat.zero_le (k ^ 3 * T * m), Nat.zero_le (k ^ 3 * m), Nat.zero_le T, Nat.zero_le (T * m),
    Nat.zero_le m, Nat.zero_le n]

