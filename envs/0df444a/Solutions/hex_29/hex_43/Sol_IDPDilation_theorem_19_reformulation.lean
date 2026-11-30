-- Prove2me | solution 1 for IDPDilation.theorem_19_reformulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:54.839548+00:00
-- url     : https://prove2.me/submissions/49c7fb9f-fec2-46f3-844c-b2fbb9db7628

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open Matrix

namespace IDPDilation.T19RAux

theorem td_map {ρ ρ' τ : Type} [DecidableEq ρ] [DecidableEq ρ'] (A : Matrix ρ' τ ℤ)
    (e : ρ ↪ ρ') {d : ℕ} {S : Finset ρ}
    (h : DualTDLe (A.submatrix e id) d S) : DualTDLe A d (S.map e) := by
  induction h with
  | empty d => simpa using DualTDLe.empty (A := A) d
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    rw [Finset.map_union]
    refine DualTDLe.split _ _ _ ?_ (hS.map) (hT.map) ?_ ih1 ih2
    · exact Finset.disjoint_map e |>.2 hd
    · intro i hi i' hi' j
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hi'
      simpa using hsep a ha a' ha' j
  | remove d S i hi _ ih =>
    rw [Finset.map_insert]
    exact DualTDLe.remove _ _ _ (by simpa using hi) ih

theorem td_mono {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d d' : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) (hd : d ≤ d') : DualTDLe A d' S := by
  induction h generalizing d' with
  | empty d => exact DualTDLe.empty _
  | split d S T hdis hS hT hsep _ _ ih1 ih2 =>
    exact DualTDLe.split _ S T hdis hS hT hsep (ih1 hd) (ih2 hd)
  | remove d S i hi _ ih =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    exact DualTDLe.remove _ S i hi (ih (by omega))

theorem td_insert_all {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) (T : Finset ρ) (hT : Disjoint T S) :
    DualTDLe A (T.card + d) (T ∪ S) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert a T ha ih =>
    have hd : Disjoint T S := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hT
    have haS : a ∉ S := Finset.disjoint_left.1 hT (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem ha, Finset.insert_union]
    have := DualTDLe.remove _ (T ∪ S) a (by simp [ha, haS]) (ih hd)
    simpa [Nat.add_right_comm] using this

end IDPDilation.T19RAux

open IDPDilation IDPDilation.T19RAux in
theorem solution {r m n ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (B : Matrix (Fin r) (Fin n) ℤ) (hB : ∀ i j, ∃ q, B i j = k q)
    (D : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) (hD : DualTDLe D d Finset.univ) :
    (∀ (x : Fin n → ℤ) (i : Fin r),
      (B *ᵥ x) i = ∑ q, k q * ∑ j, (if B i j = k q then x j else 0)) ∧
    DualTDLe (Matrix.fromRows (fun (qi : Fin ℓ × Fin r) (j : Fin n) =>
        if B qi.2 j = k qi.1 then (1 : ℤ) else 0) D) (ℓ * r + d) Finset.univ := by
  classical
  refine ⟨fun x i => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    obtain ⟨q0, hq0⟩ := hB i j
    rw [Finset.sum_eq_single q0]
    · simp [hq0]
    · intro q _ hq
      have : B i j ≠ k q := by rw [hq0]; exact fun h => hq (hk h).symm
      simp [this]
    · simp
  · set Z : Matrix (Fin ℓ × Fin r) (Fin n) ℤ := fun qi j => if B qi.2 j = k qi.1 then 1 else 0
    let e : Fin m ↪ (Fin ℓ × Fin r) ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩
    have h1 : DualTDLe (Matrix.fromRows Z D) d (Finset.univ.map e) := by
      apply td_map
      have : (Matrix.fromRows Z D).submatrix e id = D := by ext i j; rfl
      rw [this]; exact hD
    let f : Fin ℓ × Fin r ↪ (Fin ℓ × Fin r) ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
    have h2 := td_insert_all _ h1 (Finset.univ.map f) (by
      rw [Finset.disjoint_left]; intro a ha hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨y, _, hy⟩ := Finset.mem_map.1 hb
      cases hy)
    have hu : Finset.univ.map f ∪ Finset.univ.map e = Finset.univ := by
      ext a; rcases a with a | a <;> simp [e, f]
    rw [hu, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact h2
