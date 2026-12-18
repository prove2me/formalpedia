-- Prove2me | solution 1 for NSWUGHard.Red.small_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:29.447061+00:00
-- url     : https://prove2.me/submissions/020475cd-870f-4487-9ecc-66db63964264

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard.Red.SB_pf
open NSWUGHard NSWUGHard.UGInstance

theorem eta_sum : ∑ w : Fin 4 → Fin 3, eta w = 1 := by
  unfold eta
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter (fun w : Fin 4 → Fin 3 =>
      w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1)).card = 9 := by decide
  rw [this]; norm_num

theorem etaPrime_sum (ε : ℝ) : ∑ w : Fin 4 → Fin 3, etaPrime ε w = 1 := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, eta_sum]
  simp

theorem eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by
  unfold eta; split_ifs <;> norm_num

theorem etaPrime_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (w : Fin 4 → Fin 3) :
    0 ≤ etaPrime ε w := by
  unfold etaPrime mu4
  have := eta_nonneg w
  have : 0 ≤ 1 - ε := by linarith
  positivity

theorem pEps_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (R : ℕ) (x : Fin 4 → Fin R → Fin 3) :
    0 ≤ pEps R ε x :=
  Finset.prod_nonneg fun _ _ => etaPrime_nonneg h0 h1 _

theorem pEps_sum (ε : ℝ) (R : ℕ) : ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x = 1 := by
  unfold pEps
  rw [← (Equiv.piComm (fun (_ : Fin R) (_ : Fin 4) => Fin 3)).sum_comp]
  show ∑ W : Fin R → Fin 4 → Fin 3, ∏ i : Fin R, etaPrime ε (W i) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin R) (w : Fin 4 → Fin 3) => etaPrime ε w)]
  simp [etaPrime_sum]


variable (L : UGInstance)

/-- right-composition with a fixed permutation, coordinatewise on 4-tuples -/
def permEquiv (σ : Fin 4 → Equiv.Perm (Fin L.R)) :
    (Fin 4 → Fin L.R → Fin 3) ≃ (Fin 4 → Fin L.R → Fin 3) where
  toFun ys := fun j => ys j ∘ ⇑(σ j)
  invFun xs := fun j => xs j ∘ ⇑(σ j)⁻¹
  left_inv ys := by funext j i; simp [Equiv.Perm.inv_def]
  right_inv xs := by funext j i; simp [Equiv.Perm.inv_def]

theorem sum_smallGood (φ : Fin L.nB × (Fin 4 → L.RAgent) → ℝ) :
    ∑ s : L.SmallGood, φ s.1 = ∑ b : Fin L.nB, ∑ as : Fin 4 → Fin L.nA,
      ∑ xs : Fin 4 → Fin L.R → Fin 3,
        if (∀ j, (as j, b) ∈ L.E) then φ (b, fun j => (as j, xs j)) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter
      (fun s : Fin L.nB × (Fin 4 → L.RAgent) => ∀ j, ((s.2 j).1, s.1) ∈ L.E)) (by simp) (fun s => φ s),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Fin L.nA) (fun _ => Fin L.R → Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem per_as (ε : ℝ) (F : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (b : Fin L.nB)
    (as : Fin 4 → Fin L.nA) :
    (∑ xs : Fin 4 → Fin L.R → Fin 3,
      if (∀ j, (as j, b) ∈ L.E) then
        pEps L.R ε (fun j => xs j ∘ ⇑(L.perm (as j, b))⁻¹) / ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) *
          ∏ j, F (as j) (xs j) else 0) =
    ∑ ys : Fin 4 → Fin L.R → Fin 3, pEps L.R ε ys / ((L.nB : ℝ) * (L.degB b : ℝ) ^ 4) *
      ∏ j, (if (as j, b) ∈ L.E then F (as j) (ys j ∘ ⇑(L.perm (as j, b))) else 0) := by
  by_cases hc : ∀ j, (as j, b) ∈ L.E
  · simp only [hc, if_true, implies_true]
    rw [← (permEquiv L (fun j => L.perm (as j, b))).sum_comp]
    refine Finset.sum_congr rfl fun ys _ => ?_
    have : (fun j => (permEquiv L (fun j => L.perm (as j, b)) ys) j ∘ ⇑(L.perm (as j, b))⁻¹) = ys := by
      funext j i; simp [permEquiv, Equiv.Perm.inv_def]
    rw [this]; rfl
  · simp only [if_neg hc, Finset.sum_const_zero]
    push Not at hc
    obtain ⟨j0, hj0⟩ := hc
    symm
    refine Finset.sum_eq_zero fun ys _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [if_neg hj0]), mul_zero]

theorem main_identity (ε : ℝ) (F : Fin L.nA → (Fin L.R → Fin 3) → ℝ) :
    ∑ s : L.SmallGood, L.smallValue ε s * ∏ j, F (s.1.2 j).1 (s.1.2 j).2 =
      (∑ b : Fin L.nB, ∑ y : Fin 4 → Fin L.R → Fin 3,
        pEps L.R ε y * ∏ j : Fin 4, L.fB F b (y j)) / (L.nB : ℝ) := by
  have h := sum_smallGood L (fun x => pEps L.R ε (fun j => (x.2 j).2 ∘ ⇑(L.perm ((x.2 j).1, x.1))⁻¹) /
      ((L.nB : ℝ) * (L.degB x.1 : ℝ) ^ 4) * ∏ j, F (x.2 j).1 (x.2 j).2)
  refine h.trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only
  rw [Finset.sum_congr rfl fun as _ => per_as L ε F b as, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ys _ => ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j a =>
    if (a, b) ∈ L.E then F a (ys j ∘ ⇑(L.perm (a, b))) else 0)]
  unfold UGInstance.fB
  simp only [Finset.sum_filter]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end NSWUGHard.Red.SB_pf

namespace NSWUGHard.Red.SB_pf
open NSWUGHard NSWUGHard.UGInstance

variable (L : UGInstance)

theorem card_nbr (b : Fin L.nB) :
    (Finset.univ.filter (fun a : Fin L.nA => (a, b) ∈ L.E)).card = L.degB b := by
  unfold UGInstance.degB
  refine Finset.card_nbij' (fun a => (a, b)) (fun e => e.1) ?_ ?_ ?_ ?_
  · intro a ha; simp at ha ⊢; exact ha
  · intro e he; simp at he ⊢; rw [← he.2]; exact he.1
  · intro a _; rfl
  · intro e he; simp at he; ext <;> simp [he.2]

theorem degB_pos (hreg : L.IsBiregular) (hE : L.E.Nonempty) (b : Fin L.nB) : 1 ≤ L.degB b := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨dB, hdB⟩ := hreg.2
  have h1 : 1 ≤ L.degB e.2 := by
    unfold UGInstance.degB
    exact Finset.card_pos.mpr ⟨e, by simp [he]⟩
  rw [hdB] at h1 ⊢; exact h1

theorem smallValue_sum (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε : ℝ) :
    ∑ s : L.SmallGood, L.smallValue ε s = 1 := by
  have h := main_identity L ε (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  have hfb : ∀ b y, L.fB (fun _ _ => (1 : ℝ)) b y = 1 := by
    intro b y
    unfold UGInstance.fB
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_nbr]
    have := degB_pos L hreg hE b
    field_simp
  simp only [hfb, Finset.prod_const_one, mul_one, pEps_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨e, _⟩ := hE
  have : (0 : ℝ) < L.nB := by have := e.2.pos; exact_mod_cast this
  field_simp

theorem smallValue_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : L.SmallGood) :
    0 ≤ L.smallValue ε s := by
  unfold UGInstance.smallValue
  have := pEps_nonneg h0 h1 L.R (fun j => (s.1.2 j).2 ∘ ⇑(L.perm ((s.1.2 j).1, s.1.1))⁻¹)
  positivity

end NSWUGHard.Red.SB_pf

open NSWUGHard NSWUGHard.UGInstance NSWUGHard.Red.SB_pf in
theorem solution (L : UGInstance) (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (X : Allocation L.RAgent (L.RGood δ)) :
    ∑ u ∈ Finset.univ.filter (fun u : L.RAgent => ¬ L.OwnLargeRecipient X u),
        ∑ s : L.SmallGood, (if X (Sum.inl s) = some u then L.redVal ε δ 0 u (Sum.inl s) else 0) ≤
      1 - (∑ b : Fin L.nB, ∑ x : Fin 4 → Fin L.R → Fin 3,
            pEps L.R ε x * ∏ j : Fin 4, L.fB (L.fA X) b (x j)) / (L.nB : ℝ) := by
  have hfA01 : ∀ a x, 0 ≤ L.fA X a x ∧ L.fA X a x ≤ 1 := by
    intro a x; unfold UGInstance.fA; split_ifs <;> norm_num
  have hP : ∀ s : L.SmallGood, 0 ≤ 1 - ∏ j, L.fA X (s.1.2 j).1 (s.1.2 j).2 := by
    intro s
    have : ∏ j, L.fA X (s.1.2 j).1 (s.1.2 j).2 ≤ 1 :=
      Finset.prod_le_one (fun j _ => (hfA01 _ _).1) (fun j _ => (hfA01 _ _).2)
    linarith
  rw [Finset.sum_comm]
  calc _ ≤ ∑ s : L.SmallGood, L.smallValue ε s * (1 - ∏ j, L.fA X (s.1.2 j).1 (s.1.2 j).2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hsv := smallValue_nonneg L hε0.le hε1.le s
        cases hx : X (Sum.inl s) with
        | none => simp; exact mul_nonneg hsv (hP s)
        | some u0 =>
          simp only [Option.some.injEq]
          rw [Finset.sum_ite_eq]
          split_ifs with hu
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            show (if ∃ j, s.1.2 j = u0 then L.smallValue ε s else 0) ≤ _
            split_ifs with hj
            · obtain ⟨j, hj⟩ := hj
              have : ∏ j, L.fA X (s.1.2 j).1 (s.1.2 j).2 = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                unfold UGInstance.fA
                rw [if_neg]; rw [hj]; exact hu
              rw [this]; simp
            · exact mul_nonneg hsv (hP s)
          · exact mul_nonneg hsv (hP s)
    _ = 1 - (∑ b : Fin L.nB, ∑ x : Fin 4 → Fin L.R → Fin 3,
            pEps L.R ε x * ∏ j : Fin 4, L.fB (L.fA X) b (x j)) / (L.nB : ℝ) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [smallValue_sum L hreg hE, main_identity]
