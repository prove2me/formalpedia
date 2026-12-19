-- Prove2me | solution 1 for AutobidInapprox.thm45_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:34:16.18177+00:00
-- url     : https://prove2.me/submissions/0172d8d7-d6b0-43d1-9b7f-c8a4d21fbf64

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace T45C

set_option linter.unusedSectionVars false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ) (z : Fin d → L)

abbrev NN := (Fin d × L) ⊕ ι
abbrev SS := (Fin d × Option L) ⊕ ι

def m0 : NN d L ι → ℝ := Sum.elim (fun p => if p.2 = z p.1 then M else 1) (fun _ => 1)

def xl (p : Fin d × L) (q : Fin d × Option L) : ℝ :=
  if q.1 = p.1 ∧ (q.2 = some p.2 ∨ (q.2 = none ∧ p.2 = z p.1)) then 1 else 0

def x0 : NN d L ι → SS d L ι → ℝ :=
  Sum.elim (fun p => Sum.elim (xl d L z p) (fun _ => 0))
    (fun c => Sum.elim (fun _ => 0) (fun c' => if c' = c then 1 else 0))

theorem x0_cases (i : NN d L ι) (j : SS d L ι) : x0 d L ι z i j = 0 ∨ x0 d L ι z i j = 1 := by
  rcases i with p | c <;> rcases j with q | c'
  · simp only [x0, Sum.elim_inl, xl]; split_ifs <;> simp
  · simp [x0]
  · simp [x0]
  · simp only [x0, Sum.elim_inr]; split_ifs <;> simp

theorem m0_bounds (hM : 1 ≤ M) (i : NN d L ι) : 1 ≤ m0 d L ι M z i ∧ m0 d L ι M z i ≤ M := by
  rcases i with p | c
  · simp only [m0, Sum.elim_inl]; split_ifs <;> constructor <;> linarith
  · simp only [m0, Sum.elim_inr]; constructor <;> linarith

theorem val_nonneg (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (i : NN d L ι) (j : SS d L ι) : 0 ≤ (cspInstance d L ι cl η M K ε).val i j := by
  rcases i with ⟨a, σ⟩ | c <;> rcases j with ⟨a', j⟩ | c'
  · simp only [cspInstance, labelGadgets, labelGadget]
    split_ifs
    · cases j with
      | none => simp; positivity
      | some τ => simp only [Option.elim]; split_ifs <;> nlinarith
    · exact le_rfl
  · simp only [cspInstance]; split_ifs
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_rfl
  · simp [cspInstance]
  · simp only [cspInstance]; split_ifs <;> linarith

/-- Every winner's value for an item is at least the highest competing bid on it. -/
theorem ho_le_val (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (i : NN d L ι) (j : SS d L ι) (hx : x0 d L ι z i j ≠ 0) :
    (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) i j ≤
      (cspInstance d L ι cl η M K ε).val i j := by
  have hM0 : 0 < M := by linarith
  apply ho_le _ _ _ _ (val_nonneg d L ι cl η M K ε hη hK hM hε i j)
  intro i' hi'
  rcases i with ⟨a, σ⟩ | c <;> rcases j with ⟨a', j⟩ | c'
  · -- label bidder, gadget item
    simp only [x0, Sum.elim_inl, xl] at hx
    split_ifs at hx with hc
    swap; · exact absurd rfl hx
    obtain ⟨rfl, hj⟩ := hc
    rcases i' with ⟨b, τ⟩ | c''
    · by_cases hb : b = a'
      · subst hb
        have hτ : τ ≠ σ := fun h => hi' (by rw [h])
        rcases hj with hj | ⟨hj, hσ⟩
        · subst hj
          simp only [Instance.bid, cspInstance, m0, Sum.elim_inl, labelGadgets, labelGadget,
            if_true, Option.elim, if_neg hτ]
          split_ifs <;> nlinarith
        · subst hj
          have hτz : ¬ τ = z b := fun h => hτ (h.trans hσ.symm)
          simp only [Instance.bid, cspInstance, m0, Sum.elim_inl, labelGadgets, labelGadget,
            if_true, Option.elim, if_neg hτz]
          linarith
      · have hv := val_nonneg d L ι cl η M K ε hη hK hM hε (Sum.inl (a', σ)) (Sum.inl (a', j))
        have h0 : (cspInstance d L ι cl η M K ε).bid (m0 d L ι M z) (Sum.inl (b, τ))
            (Sum.inl (a', j)) = 0 := by
          simp [Instance.bid, cspInstance, labelGadgets, hb]
        rw [h0]; exact hv
    · have hv := val_nonneg d L ι cl η M K ε hη hK hM hε (Sum.inl (a', σ)) (Sum.inl (a', j))
      have h0 : (cspInstance d L ι cl η M K ε).bid (m0 d L ι M z) (Sum.inr c'')
          (Sum.inl (a', j)) = 0 := by
        simp [Instance.bid, cspInstance]
      rw [h0]; exact hv
  · simp [x0] at hx
  · simp [x0] at hx
  · -- clause bidder, clause item
    simp only [x0, Sum.elim_inr] at hx
    split_ifs at hx with hc
    swap; · exact absurd rfl hx
    subst hc
    rcases i' with p | c''
    · simp only [Instance.bid, cspInstance]
      have hb := (m0_bounds d L ι M z hM (Sum.inl p))
      split_ifs
      · calc m0 d L ι M z (Sum.inl p) * (1 / M) ≤ M * (1 / M) :=
              mul_le_mul_of_nonneg_right hb.2 (by positivity)
          _ = 1 := by field_simp
          _ ≤ 1 + ε := by linarith
      · simp; linarith
    · have hne : c'' ≠ c' := fun h => hi' (by rw [h])
      simp only [Instance.bid, cspInstance, if_neg hne, mul_zero]
      split_ifs <;> linarith

theorem top_bid (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (i : NN d L ι) (j : SS d L ι) (hx : 0 < x0 d L ι z i j) :
    (cspInstance d L ι cl η M K ε).IsTopBid (m0 d L ι M z) i j := by
  intro i'
  by_cases h : i' = i
  · rw [h]
  · have h1 := bid_le_ho (cspInstance d L ι cl η M K ε) (m0 d L ι M z) h j
    have h2 := ho_le_val d L ι cl η M K ε z hη hK hM hε i j hx.ne'
    have h3 := m0_bounds d L ι M z hM i
    have h4 := val_nonneg d L ι cl η M K ε hη hK hM hε i j
    have : (cspInstance d L ι cl η M K ε).val i j ≤
        (cspInstance d L ι cl η M K ε).bid (m0 d L ι M z) i j := by
      unfold Instance.bid; nlinarith
    linarith

theorem col_sum (j : SS d L ι) : ∑ i, x0 d L ι z i j = 1 := by
  rw [Fintype.sum_sum_type]
  rcases j with ⟨a, j⟩ | c
  · simp only [x0, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · cases j with
      | none =>
        simp only [xl]
        simp
      | some σ =>
        simp only [xl]
        simp [eq_comm]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro τ _
      simp only [xl]
      rw [if_neg]
      rintro ⟨h, _⟩
      exact hb h.symm
    · simp
  · simp only [x0, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
    simp

theorem row_ros (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε) (i : NN d L ι) :
    ∑ j, x0 d L ι z i j * (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) i j ≤
      ∑ j, x0 d L ι z i j * (cspInstance d L ι cl η M K ε).val i j := by
  apply Finset.sum_le_sum
  intro j _
  rcases x0_cases d L ι z i j with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [h, one_mul, one_mul]
    exact ho_le_val d L ι cl η M K ε z hη hK hM hε i j (by rw [h]; norm_num)

theorem revenue_ge (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
      ∑ i, ∑ j, x0 d L ι z i j *
        (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) i j := by
  have hM0 : 0 < M := by linarith
  have hnn : ∀ i j, 0 ≤ x0 d L ι z i j *
      (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) i j := fun i j => by
    rcases x0_cases d L ι z i j with h | h <;> rw [h]
    · simp
    · rw [one_mul]; exact ho_nonneg _ _ _ _
  rw [Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ p, ∑ j, x0 d L ι z (Sum.inl p) j *
      (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) (Sum.inl p) j :=
    Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun j _ => hnn _ _))
  have h2 : ∀ c, (if ∃ p ∈ cl c, z p.1 = p.2 then (1 : ℝ) else 0) ≤
      ∑ j, x0 d L ι z (Sum.inr c) j *
        (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) (Sum.inr c) j := by
    intro c
    have hs := Finset.single_le_sum (fun j _ => hnn (Sum.inr c) j) (Finset.mem_univ (Sum.inr c))
    have hx1 : x0 d L ι z (Sum.inr c) (Sum.inr c) = 1 := by simp [x0]
    rw [hx1, one_mul] at hs
    split_ifs with hsat
    · obtain ⟨p, hp, hz⟩ := hsat
      have hb := bid_le_ho (cspInstance d L ι cl η M K ε) (m0 d L ι M z)
        (show (Sum.inl p : NN d L ι) ≠ Sum.inr c from Sum.inl_ne_inr) (Sum.inr c)
      have hbid : (cspInstance d L ι cl η M K ε).bid (m0 d L ι M z) (Sum.inl p) (Sum.inr c) = 1 := by
        simp only [Instance.bid, cspInstance, m0, Sum.elim_inl, if_pos hp, if_pos hz.symm]
        field_simp
      linarith
    · exact Finset.sum_nonneg (fun j _ => hnn _ _)
  calc ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ)
      = ∑ c, (if ∃ p ∈ cl c, z p.1 = p.2 then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
    _ ≤ ∑ c, ∑ j, x0 d L ι z (Sum.inr c) j *
        (cspInstance d L ι cl η M K ε).highestOther (m0 d L ι M z) (Sum.inr c) j :=
        Finset.sum_le_sum (fun c _ => h2 c)
    _ ≤ _ := by linarith

theorem avg_const (T : ℕ) (hT : 1 ≤ T) (c : ℝ) :
    (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [this]
  have hT' : (T : ℝ) ≠ 0 := by positivity
  field_simp

end T45C

open T45C in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (z : Fin d → L) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → (Fin d × L) ⊕ ι → ℝ) (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
      (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x ∧
      (∀ t i σ, m t (Sum.inl (i, σ)) = if σ = z i then M else 1) ∧
      (∀ t c, m t (Sum.inr c) = 1) ∧
      (((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
        (cspInstance d L ι cl η M K ε).seqRevenue T m x) := by
  refine ⟨fun _ => m0 d L ι M z, fun _ => x0 d L ι z, ⟨hT, fun t _ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    fun t i σ => rfl, fun t c => rfl, ?_⟩
  · exact m0_bounds d L ι M z hM
  · intro i j
    show 0 ≤ x0 d L ι z i j ∧ x0 d L ι z i j ≤ 1
    rcases x0_cases d L ι z i j with h | h <;> rw [h] <;> norm_num
  · exact top_bid d L ι cl η M K ε z hη hK hM hε
  · exact col_sum d L ι z
  · intro i
    rw [avg_const T hT, avg_const T hT]
    have := row_ros d L ι cl η M K ε z hη hK hM hε i
    linarith
  · unfold Instance.seqRevenue
    rw [avg_const T hT]
    exact revenue_ge d L ι cl η M K ε z hη hK hM hε
