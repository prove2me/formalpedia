-- Prove2me | solution 1 for GongMSD.construction_4_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:39.902748+00:00
-- url     : https://prove2.me/submissions/8beef006-9205-4cd8-b741-3e2581432a0c

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C423

theorem two_eq_zero : (2 : BinField 3) = 0 := by
  have h11 : (1 : BinField 3) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F8 : Fintype.card (BinField 3) = 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num

theorem rs_inj (α : BinField 3) (hα : α ^ 3 = α + 1) : Function.Injective (rsPoints8 α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [rsPoints8] at h ⊢ <;> grind

theorem rs_bij (α : BinField 3) (hα : α ^ 3 = α + 1) : Function.Bijective (rsPoints8 α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨rs_inj α hα, by simp [card_F8]⟩

theorem trace_formula (x : BinField 3) :
    algebraMap (ZMod 2) (BinField 3) (tr x) = x + x ^ 2 + x ^ 4 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (3:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr_eq_of (x : BinField 3) (b : ZMod 2)
    (h : x + x ^ 2 + x ^ 4 = algebraMap (ZMod 2) (BinField 3) b) : tr x = b := by
  apply (algebraMap (ZMod 2) (BinField 3)).injective
  rw [trace_formula, h]

theorem tr_zero_of (x : BinField 3) (h : x + x ^ 2 + x ^ 4 = 0) : tr x = 0 :=
  tr_eq_of x 0 (by rw [h, map_zero])

theorem tr_one_of (x : BinField 3) (h : x + x ^ 2 + x ^ 4 = 1) : tr x = 1 :=
  tr_eq_of x 1 (by rw [h, map_one])

theorem zf0 (α γ : BinField 3) (h : tr (γ * basis46 α 0) = 0) :
    tr (γ * basis46 α 0) * tr (γ * basis46 α 1) * tr (γ * basis46 α 2) = 0 := by rw [h]; ring
theorem zf1 (α γ : BinField 3) (h : tr (γ * basis46 α 1) = 0) :
    tr (γ * basis46 α 0) * tr (γ * basis46 α 1) * tr (γ * basis46 α 2) = 0 := by rw [h]; ring
theorem zf2 (α γ : BinField 3) (h : tr (γ * basis46 α 2) = 0) :
    tr (γ * basis46 α 0) * tr (γ * basis46 α 1) * tr (γ * basis46 α 2) = 0 := by rw [h]; ring

/-- the product of the three self-dual coordinates is the indicator of `γ = 1` -/
theorem coord_prod (α : BinField 3) (hα : α ^ 3 = α + 1) (γ : BinField 3) :
    tr (γ * basis46 α 0) * tr (γ * basis46 α 1) * tr (γ * basis46 α 2) =
      if γ = 1 then 1 else 0 := by
  obtain ⟨i, rfl⟩ := (rs_bij α hα).2 γ
  by_cases hi : i = 7
  · subst hi
    have e : rsPoints8 α 7 = 1 := rfl
    rw [e, if_pos rfl, one_mul, one_mul, one_mul]
    rw [tr_one_of _ (by simp [basis46]; grind), tr_one_of _ (by simp [basis46]; grind),
      tr_one_of _ (by simp [basis46]; grind)]
    norm_num
  · have hne : rsPoints8 α i ≠ 1 := fun h => hi (rs_inj α hα (h.trans rfl))
    rw [if_neg hne]
    fin_cases i
    · exact zf0 α _ (tr_zero_of _ (by simp [rsPoints8]))
    · exact zf1 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact zf2 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact zf0 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact zf0 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact zf2 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact zf0 α _ (tr_zero_of _ (by simp [rsPoints8, basis46]; grind))
    · exact absurd rfl hi


theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

theorem bits_zero_iff (α : BinField 3) (hα : α ^ 3 = α + 1) (b : Fin 3 → ZMod 2) :
    bitsVal (basis46 α) b = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hb : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
    simp only [bitsVal, Fin.sum_univ_three] at h
    rw [hb]
    rcases zmod2_cases (b 0) with h0 | h0 <;> rcases zmod2_cases (b 1) with h1 | h1 <;>
      rcases zmod2_cases (b 2) with h2 | h2 <;> rw [h0, h1, h2] at h ⊢ <;>
      simp [basis46] at h ⊢ <;> grind
  · rintro rfl; simp [bitsVal]

theorem binExp_eq (α : BinField 3) (hα : α ^ 3 = α + 1) (w : Fin 2 × Fin 3 → ZMod 2) :
    binExponent 4 (basis46 α) (fun b => liftBit 4 (b 0 * b 1 * b 2)) (mat423 α) w =
      if bitsVal (basis46 α) (fun j => w (0, j)) = 0 then 0 else 1 := by
  set z0 := bitsVal (basis46 α) (fun j => w (0, j)) with hz0
  set z1 := bitsVal (basis46 α) (fun j => w (1, j)) with hz1
  have hcw : ∀ i, codeword (mat423 α) (fun a => bitsVal (basis46 α) fun j => w (a, j)) i =
      z0 * rsPoints8 α i + z1 := by
    intro i; simp [codeword, Fin.sum_univ_two, mat423, hz0, hz1]
  unfold binExponent
  simp only [hcw, sdCoords, coord_prod α hα]
  have hl : ∀ c : Prop, [Decidable c] → liftBit 4 (if c then (1 : ZMod 2) else 0) =
      if c then (1 : ZMod 4) else 0 := by
    intro c _; split_ifs <;> rfl
  simp only [hl]
  by_cases h0 : z0 = 0
  · rw [if_pos h0]
    simp only [h0, zero_mul, zero_add]
    by_cases h1 : z1 = 1
    · simp only [h1, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      decide
    · simp [h1]
  · rw [if_neg h0]
    obtain ⟨i₀, hi₀⟩ := (rs_bij α hα).2 ((1 - z1) / z0)
    have hc : ∀ i, (z0 * rsPoints8 α i + z1 = 1) ↔ i = i₀ := by
      intro i
      rw [← (rs_inj α hα).eq_iff, hi₀, eq_div_iff h0]
      constructor <;> intro h <;> linear_combination h
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem L_eq : ∀ x : Fin 3 → ZMod 2,
    (liftBit 4 (x 0 * x 1 * x 2) - liftBit 4 (x 0 * x 1) - liftBit 4 (x 0 * x 2) -
        liftBit 4 (x 1 * x 2) + liftBit 4 (x 0) + liftBit 4 (x 1) + liftBit 4 (x 2) : ZMod 4) =
      if x = 0 then 0 else 1 := by
  unfold liftBit
  decide

theorem rootPhase4 (v : ZMod 4) : rootPhase 4 v = Complex.I ^ v.val := by
  unfold rootPhase
  have : (2 * ↑Real.pi * Complex.I * (v.val : ℂ) / ((4:ℕ) : ℂ)) =
      (v.val : ℂ) * (↑Real.pi / 2 * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

theorem rootPhase_three_add (v : ZMod 4) : rootPhase 4 (3 + v) = -Complex.I * rootPhase 4 v := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by revert v; decide
  have e0 : (0 : ZMod 4).val = 0 := rfl
  have e1 : (1 : ZMod 4).val = 1 := rfl
  have e2 : (2 : ZMod 4).val = 2 := rfl
  have e3 : (3 : ZMod 4).val = 3 := rfl
  have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rcases hv with rfl | rfl | rfl | rfl
  · rw [add_zero, rootPhase4, rootPhase4, e3, e0, hI]; ring
  · rw [show (3 + 1 : ZMod 4) = 0 from rfl, rootPhase4, rootPhase4, e0, e1]
    rw [pow_zero, pow_one, neg_mul, Complex.I_mul_I]; ring
  · rw [show (3 + 2 : ZMod 4) = 1 from rfl, rootPhase4, rootPhase4, e1, e2]
    rw [pow_one, Complex.I_sq]; ring
  · rw [show (3 + 3 : ZMod 4) = 2 from rfl, rootPhase4, rootPhase4, e2, e3, hI, Complex.I_sq]
    rw [neg_mul_neg, ← sq, Complex.I_sq]

theorem X_D_X (p : (Fin 3 → ZMod 2) → ZMod 4) :
    pauliX (fun _ => 1) * phaseGate 4 p * pauliX (fun _ => 1) =
      Matrix.diagonal (fun x => rootPhase 4 (p (x + fun _ => 1))) := by
  have h11 : ∀ u : Fin 3 → ZMod 2, u + (fun _ => 1) + (fun _ => 1) = u := by
    intro u; funext i; simp only [Pi.add_apply]
    have : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    exact this (u i)
  ext x y
  rw [Matrix.mul_apply]
  simp only [phaseGate, diagGate, Matrix.mul_diagonal, pauliX, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (x + fun _ => 1)]
  · rw [if_pos (by rw [h11]), one_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy, if_neg]
      · simp
      · intro h; apply hxy
        have := congrArg (· + fun _ => (1 : ZMod 2)) h
        simpa [h11] using this
  · intro k _ hk
    rw [if_neg]
    · simp
    · intro h; apply hk; rw [h, h11]
  · simp


theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem xgen (α : BinField 3) : IsXGenerator (mat423 α) 1 := by
  refine ⟨le_refl _, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e7 := congrFun hg 7
  simp [Fin.sum_univ_two, mat423, rsPoints8] at e0 e7
  rw [e0, add_zero] at e7
  intro i
  fin_cases i
  · exact e7
  · exact e0

theorem alpha_ne_zero (α : BinField 3) (hα : α ^ 3 = α + 1) : α ≠ 0 := by
  intro h; rw [h] at hα; simp at hα

theorem zdist (α : BinField 3) (hα : α ^ 3 = α + 1) : zDistance (mat423 α) 1 = 2 := by
  unfold zDistance
  have hstab : ∀ v : Fin 8 → BinField 3,
      IsOrthTo v (stabSpace (mat423 α) 1) ↔ ∑ x, v x = 0 := by
    intro v
    unfold stabSpace
    rw [orth_span]
    constructor
    · intro h
      have := h (mat423 α 1) ⟨1, by simp, rfl⟩
      simpa [mat423, dotProduct] using this
    · rintro h _ ⟨a, ha, rfl⟩
      fin_cases a
      · simp at ha
      · simpa [mat423, dotProduct] using h
  apply zdist_eq _ _ 2
  · intro v h1 h2'
    rw [hstab] at h1
    by_contra hlt
    apply h2'
    have hv : v = 0 := by
      by_contra hv
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra hh; push Not at hh; exact hv (funext hh)
      have hothers : ∀ y, y ≠ x → v y = 0 := by
        intro y hy
        by_contra hvy
        apply hlt
        unfold hammingNorm
        have : 1 < (Finset.univ.filter fun i => v i ≠ 0).card := by
          rw [Finset.one_lt_card]
          exact ⟨y, by simp [hvy], x, by simp [hx], hy⟩
        exact this
      rw [Finset.sum_eq_single x (fun y _ hy => hothers y hy) (by simp)] at h1
      exact hx h1
    rw [hv]
    intro w _; simp
  · show IsOrthTo (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → BinField 3) _
    rw [hstab]
    simp [Fin.sum_univ_eight, CharTwo.add_self_eq_zero]
  · intro h
    have := h (mat423 α 0) (Submodule.subset_span ⟨0, rfl⟩)
    simp [mat423, dotProduct, rsPoints8, Fin.sum_univ_eight] at this
    exact alpha_ne_zero α hα this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun i => (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → BinField 3) i ≠ 0)
        ⊆ {0, 1} := by
      intro x hx
      fin_cases x <;> simp at hx ⊢
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem phase_arg : ∀ x : Fin 3 → ZMod 2,
    -liftBit 4 ((x + (fun _ => 1 : Fin 3 → ZMod 2)) 0 * (x + (fun _ => 1 : Fin 3 → ZMod 2)) 1 *
      (x + (fun _ => 1 : Fin 3 → ZMod 2)) 2) =
      3 + (liftBit 4 (x 0 * x 1 * x 2) - liftBit 4 (x 0 * x 1) - liftBit 4 (x 0 * x 2) -
        liftBit 4 (x 1 * x 2) + liftBit 4 (x 0) + liftBit 4 (x 1) + liftBit 4 (x 2)) := by
  unfold liftBit
  decide

end A19C423


open A19C423 in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    let L : (Fin 3 → ZMod 2) → ZMod 4 := fun x =>
      liftBit 4 (x 0 * x 1 * x 2) - liftBit 4 (x 0 * x 1) - liftBit 4 (x 0 * x 2) -
        liftBit 4 (x 1 * x 2) + liftBit 4 (x 0) + liftBit 4 (x 1) + liftBit 4 (x 2)
    IsXGenerator (mat423 α) 1 ∧ zDistance (mat423 α) 1 = 2 ∧
      (∀ w : Fin 2 × Fin 3 → ZMod 2,
        binExponent 4 (basis46 α) (fun b => liftBit 4 (b 0 * b 1 * b 2)) (mat423 α) w =
          L fun j => w (0, j)) ∧
      pauliX (fun _ => 1) * phaseGate 4 (fun x : Fin 3 → ZMod 2 => -liftBit 4 (x 0 * x 1 * x 2)) *
          pauliX (fun _ => 1) = (-Complex.I) • phaseGate 4 L := by
  intro L
  refine ⟨xgen α, zdist α hα, ?_, ?_⟩
  · intro w
    rw [binExp_eq α hα w]
    have hL : L (fun j => w (0, j)) = if (fun j => w (0, j)) = 0 then 0 else 1 :=
      L_eq (fun j => w (0, j))
    rw [hL]
    simp only [bits_zero_iff α hα]
  · rw [X_D_X]
    ext x y
    simp only [phaseGate, diagGate, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [phase_arg x, rootPhase_three_add, smul_eq_mul]
    · simp
