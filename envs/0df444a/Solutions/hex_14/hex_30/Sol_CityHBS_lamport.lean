-- Prove2me | solution 1 for CityHBS.lamport
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T02:16:11.883255+00:00
-- url     : https://prove2.me/submissions/954cf5f3-138b-4412-b93d-7618616b3cf6

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

open Finset

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, (if E w then (1:ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext; simp

section Lamport

variable {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq Y] {ℓ : ℕ} [NeZero ℓ]
  (f : X → Y) (A : LForger X Y ℓ)

/-- replace entry `(i, b)` of `sk` by `x`. -/
def upd (sk : LSK X ℓ) (i : Fin ℓ) (b : Bool) (x : X) : LSK X ℓ :=
  fun j c => if j = i ∧ c = b then x else sk j c

/-- good event: forger wins and position `(i, b)` separates the forgery from the query. -/
def Good (ω : A.Ω) (sk : LSK X ℓ) (i : Fin ℓ) (b : Bool) : Prop :=
  lwins f A (ω, sk) ∧ (A.forge ω (lpk f sk) (lsign sk (A.query ω (lpk f sk)))).1 i = b ∧
    A.query ω (lpk f sk) i ≠ b

lemma win_good (ω : A.Ω) (sk : LSK X ℓ) (h : lwins f A (ω, sk)) :
    ∃ i b, Good f A ω sk i b := by
  have hne := h.1
  simp only at hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, _, h, rfl, fun e => hi e.symm⟩

lemma good_inv (ω : A.Ω) (sk : LSK X ℓ) (i : Fin ℓ) (b : Bool) (x : X)
    (h : Good f A ω (upd sk i b x) i b) :
    f ((lamportRed f A).inv (ω, i, b, sk) (f x)) = f x := by
  have hpk : plant f sk i b (f x) = lpk f (upd sk i b x) := by
    funext j c; simp only [plant, lpk, upd]; split_ifs <;> rfl
  obtain ⟨hw, hm', hm⟩ := h
  have hsig : lsign sk (A.query ω (lpk f (upd sk i b x))) =
      lsign (upd sk i b x) (A.query ω (lpk f (upd sk i b x))) := by
    funext j; simp only [lsign, upd]
    split_ifs with hj
    · exact absurd (hj.1 ▸ hj.2) hm
    · rfl
  simp only [lamportRed, hpk]
  rw [if_neg hm, hsig]
  have hv := hw.2 i
  simp only at hv
  rw [hv, hm']
  simp [lpk, upd]

def upd_equiv (i : Fin ℓ) (b : Bool) : (LSK X ℓ × X) ≃ (LSK X ℓ × X) where
  toFun p := (upd p.1 i b p.2, p.1 i b)
  invFun p := (upd p.1 i b p.2, p.1 i b)
  left_inv p := by
    ext j c <;> simp [upd]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · rfl
  right_inv p := by
    ext j c <;> simp [upd]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · rfl

theorem lamport' : advLamport f A ≤ 2 * ℓ * advInv f (lamportRed f A) := by
  classical
  let I : Prop → ℝ := fun p => by classical exact if p then 1 else 0
  have hI : ∀ p, 0 ≤ I p := by intro p; simp only [I]; split_ifs <;> norm_num
  -- per (ω, i, b): count of inverter wins ≥ |X| * count of good keys
  have step : ∀ (ω : A.Ω) (i : Fin ℓ) (b : Bool),
      (Fintype.card X : ℝ) * ∑ sk : LSK X ℓ, I (Good f A ω sk i b) ≤
      ∑ p : LSK X ℓ × X, I (f ((lamportRed f A).inv (ω, i, b, p.1) (f p.2)) = f p.2) := by
    intro ω i b
    calc (Fintype.card X : ℝ) * ∑ sk : LSK X ℓ, I (Good f A ω sk i b)
        = ∑ p : LSK X ℓ × X, I (Good f A ω p.1 i b) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp [Finset.mul_sum]
      _ = ∑ p : LSK X ℓ × X, I (Good f A ω (upd p.1 i b p.2) i b) := by
          exact (Equiv.sum_comp (upd_equiv i b) (fun q => I (Good f A ω q.1 i b))).symm
      _ ≤ _ := by
          apply sum_le_sum; intro p _
          by_cases hg : Good f A ω (upd p.1 i b p.2) i b
          · simp only [I, if_pos hg]; rw [if_pos (good_inv f A ω p.1 i b p.2 hg)]
          · simp only [I, if_neg hg]; split_ifs <;> norm_num
  -- per (ω, sk): win ≤ Σ_{i,b} good
  have step2 : ∀ (ω : A.Ω) (sk : LSK X ℓ),
      I (lwins f A (ω, sk)) ≤ ∑ q : Fin ℓ × Bool, I (Good f A ω sk q.1 q.2) := by
    intro ω sk
    by_cases hw : lwins f A (ω, sk)
    · obtain ⟨i, b, hg⟩ := win_good f A ω sk hw
      calc I (lwins f A (ω, sk)) = I (Good f A ω sk (i, b).1 (i, b).2) := by
            simp only [I, if_pos hw, if_pos hg]
        _ ≤ _ := single_le_sum (f := fun q : Fin ℓ × Bool => I (Good f A ω sk q.1 q.2))
              (fun q _ => hI _) (mem_univ (i, b))
    · simp only [I, if_neg hw]
      exact sum_nonneg (fun q _ => by split_ifs <;> norm_num)
  have total : (Fintype.card X : ℝ) * ∑ w : A.Ω × LSK X ℓ, I (lwins f A w) ≤
      ∑ w : (lamportRed f A).Ω × X, I (f ((lamportRed f A).inv w.1 (f w.2)) = f w.2) := by
    calc (Fintype.card X : ℝ) * ∑ w : A.Ω × LSK X ℓ, I (lwins f A w)
        ≤ (Fintype.card X : ℝ) * ∑ w : A.Ω × LSK X ℓ,
            ∑ q : Fin ℓ × Bool, I (Good f A w.1 w.2 q.1 q.2) := by
          gcongr with w; exact step2 w.1 w.2
      _ = ∑ ω : A.Ω, ∑ q : Fin ℓ × Bool,
            (Fintype.card X : ℝ) * ∑ sk : LSK X ℓ, I (Good f A ω sk q.1 q.2) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          apply sum_congr rfl; intro ω _
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ ω : A.Ω, ∑ q : Fin ℓ × Bool, ∑ p : LSK X ℓ × X,
            I (f ((lamportRed f A).inv (ω, q.1, q.2, p.1) (f p.2)) = f p.2) := by
          gcongr with ω _ q _; exact step ω q.1 q.2
      _ = _ := by
          symm
          rw [Fintype.sum_prod_type]
          show ∑ x : A.Ω × Fin ℓ × Bool × LSK X ℓ, _ = _
          simp only [Fintype.sum_prod_type]
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hΩ : (0:ℝ) < Fintype.card A.Ω := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card (LSK X ℓ) := by exact_mod_cast Fintype.card_pos
  have hℓ : (0:ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  unfold advLamport advInv
  rw [prob_eq_sum, prob_eq_sum]
  have c1 : (Fintype.card (A.Ω × LSK X ℓ) : ℝ) = Fintype.card A.Ω * Fintype.card (LSK X ℓ) := by
    rw [Fintype.card_prod]; push_cast; ring
  have c2 : (Fintype.card ((lamportRed f A).Ω × X) : ℝ) =
      Fintype.card A.Ω * (ℓ * (2 * (Fintype.card (LSK X ℓ) * Fintype.card X))) := by
    show (Fintype.card ((A.Ω × Fin ℓ × Bool × LSK X ℓ) × X) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  rw [c1, c2]
  have total' : (Fintype.card X : ℝ) * ∑ w : A.Ω × LSK X ℓ, (if lwins f A w then (1:ℝ) else 0) ≤
      ∑ w : (lamportRed f A).Ω × X,
        (if f ((lamportRed f A).inv w.1 (f w.2)) = f w.2 then (1:ℝ) else 0) := by
    convert total
  rw [div_le_iff₀ (by positivity)]
  have e : 2 * ↑ℓ * ((∑ w : (lamportRed f A).Ω × X,
        (if f ((lamportRed f A).inv w.1 (f w.2)) = f w.2 then (1:ℝ) else 0)) /
      (↑(Fintype.card A.Ω) * (↑ℓ * (2 * (↑(Fintype.card (LSK X ℓ)) * ↑(Fintype.card X)))))) *
      (↑(Fintype.card A.Ω) * ↑(Fintype.card (LSK X ℓ))) =
      (∑ w : (lamportRed f A).Ω × X,
        (if f ((lamportRed f A).inv w.1 (f w.2)) = f w.2 then (1:ℝ) else 0)) /
        Fintype.card X := by
    field_simp
  rw [e, le_div_iff₀ hX]
  linarith

end Lamport

end CityHBS

theorem solution {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq Y] {ℓ : ℕ} [NeZero ℓ]
    (f : X → Y) (A : CityHBS.LForger X Y ℓ) :
    CityHBS.advLamport f A ≤ 2 * ℓ * CityHBS.advInv f (CityHBS.lamportRed f A) :=
  CityHBS.lamport' f A
