-- Prove2me | solution 1 for CPDNetworks.Known.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:01:26.412203+00:00
-- url     : https://prove2.me/submissions/a2ca4cad-5a81-4365-83da-35e5c6108ca6

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_e0.hex_3f.Def_CPDNetworks_Known_Setting
import Theorems.hex_e8.hex_44.Thm_CPDNetworks_Known_eq_7

open scoped Matrix
open HighDimProb.RandomMatrices

namespace AuxL4

open CPDNetworks.Lower

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma sum_bern (p : ℝ) : ∑ b : Bool, bern p b = 1 := by
  simp [bern]

lemma sum_weight {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    ∑ y : Obs n T, weight B y = 1 := by
  unfold weight
  have h1 : ∀ t : Fin T, ∑ z : Pair n → Bool, ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p) = 1 := by
    intro t
    rw [← Fintype.prod_sum (fun (p : Pair n) (b : Bool) => bern (B t p.1.1 p.1.2) b)]
    simp [bern]
  rw [← Fintype.prod_sum (fun (t : Fin T) (z : Pair n → Bool) => ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p))]
  simp [h1]

lemma weight_nonneg {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (y : Obs n T) : 0 ≤ weight B y := by
  unfold weight
  exact Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun p _ =>
    bern_nonneg (hB t _ _).1 (hB t _ _).2 _

lemma prob_mono {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E F : Obs n T → Prop) (h : ∀ y, E y → F y) :
    prob B E ≤ prob B F := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro y _
  by_cases hE : E y
  · rw [if_pos hE, if_pos (h y hE)]
  · rw [if_neg hE]
    split_ifs
    · exact weight_nonneg B hB y
    · exact le_rfl

lemma prob_add_compl {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (E : Obs n T → Prop) :
    prob B E + prob B (fun y => ¬ E y) = 1 := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← sum_weight B]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hE : E y <;> simp [hE]


lemma cardI (T a b : ℕ) (hb : b ≤ T) (P : Fin T → Prop) [DecidablePred P]
    (hP : ∀ s : Fin T, P s ↔ a ≤ (s : ℕ) ∧ (s : ℕ) < b) :
    (Finset.univ.filter P).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter P).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hP s).1 hs
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, by omega⟩, (hP _).2 ⟨h1, h2⟩, rfl⟩
  rw [this, Nat.card_Ico]

lemma card_lt (T τ : ℕ) (h : τ ≤ T) :
    (Finset.univ.filter (fun s : Fin T => (s : ℕ) < τ)).card = τ := by
  rw [cardI T 0 τ h _ (fun s => by omega)]; simp

lemma card_ge (T τ : ℕ) (_h : τ ≤ T) :
    (Finset.univ.filter (fun s : Fin T => τ ≤ (s : ℕ))).card = T - τ := by
  rw [cardI T τ T le_rfl _ (fun s => by omega)]

/-- Under a law constant in time the CUSUM equals the noise process. -/
lemma cusum_eq_noise_const {n T : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Obs n T) (τ : ℕ)
    (hτ1 : 1 ≤ τ) (hτT : τ < T) :
    cusum y τ = CPDNetworks.Known.noise (fun _ => M) y τ := by
  unfold cusum CPDNetworks.Known.noise
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    card_lt T τ hτT.le, card_ge T τ hτT.le]
  have h1 : (τ : ℝ) ≠ 0 := by exact_mod_cast (by omega : τ ≠ 0)
  have h2 : ((T : ℝ) - τ) ≠ 0 := by
    have : (τ : ℝ) < T := by exact_mod_cast hτT
    linarith
  rw [smul_sub, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    smul_smul, Nat.cast_sub hτT.le, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  abel


lemma opNorm_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm A = ‖(LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (m := Fin n) (n := Fin n) (𝕜 := ℝ)).toLinearMap) A‖ := rfl

lemma opNorm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  simp only [opNorm_eq, map_add]
  exact norm_add_le _ _

lemma opNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (c • A) = |c| * matrixOpNorm A := by
  simp only [opNorm_eq, map_smul, norm_smul, Real.norm_eq_abs]

lemma opNorm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpNorm (-A) = matrixOpNorm A := by
  simp only [opNorm_eq, map_neg, norm_neg]

lemma prob_le_one {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E : Obs n T → Prop) : prob B E ≤ 1 := by
  have h1 := prob_add_compl B E
  have h2 : 0 ≤ prob B (fun y => ¬ E y) := by
    classical
    unfold prob
    exact Finset.sum_nonneg fun y _ => by split_ifs; exact weight_nonneg B hB y; exact le_rfl
  linarith

lemma inS_props {n : ℕ} {ω : ℝ} {Θ Pm : Matrix (Fin n) (Fin n) ℝ} (h : InS ω Θ Pm) :
    IsConnProb0 (Pm ⊙ Θ) ∧ norm1inf (Pm ⊙ Θ) ≤ ω := by
  obtain ⟨⟨⟨hΘs, hΘ01⟩, hΘd⟩, ⟨⟨hPs, hP01⟩, _, _⟩, hw⟩ := h
  refine ⟨⟨⟨?_, fun i j => ?_⟩, fun i => ?_⟩, hw⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.hadamard_apply]
    rw [← Matrix.IsSymm.apply hPs, ← Matrix.IsSymm.apply hΘs]
  · simp only [Matrix.hadamard_apply]
    exact ⟨mul_nonneg (hP01 i j).1 (hΘ01 i j).1,
      mul_le_one₀ (hP01 i j).2 (hΘ01 i j).1 (hΘ01 i j).2⟩
  · simp only [Matrix.hadamard_apply]
    rw [hΘd i, mul_zero]

end AuxL4

open AuxL4 in
open CPDNetworks.Lower in
open CPDNetworks.Known in
theorem solution (ε Cε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hC : 0 < Cε)
    (hnoise : IsNoiseConst ε Cε)
    (n T τ : ℕ) (ω α β R : ℝ) (hn : 1 ≤ n) (hτ1 : 1 ≤ τ) (hτT : τ < T) (hω : 0 ≤ ω)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hR : 4 * Real.sqrt 2 * (1 + ε) * Real.sqrt (ω / T) +
        Cε / Real.sqrt T * (Real.log (2 * n / α) + Real.log (2 * n / β)) ≤ R) :
    CPDNetworks.Lower.typeII (n := n) (T := T) {τ} ω R (testKnown τ (thrKnown ε Cε ω α n)) ≤ β := by
  unfold typeII
  apply Real.sSup_le _ hβ0.le
  rintro x ⟨τ', hτ', Θa, Θb, Pm, hW, rfl⟩
  rw [Finset.mem_singleton] at hτ'
  subst hτ'
  obtain ⟨hSa, hSb, hRle⟩ := hW
  obtain ⟨hA0, hwa⟩ := inS_props hSa
  obtain ⟨hB0', hwb⟩ := inS_props hSb
  set B := altParam (T := T) τ' Θa Θb Pm with hBdef
  have hB0 : ∀ s : Fin T, IsConnProb0 (B s) := by
    intro s
    simp only [hBdef, altParam]
    split_ifs
    · exact hB0'
    · exact hA0
  have hB01 : ∀ (t : Fin T) i j, 0 ≤ B t i j ∧ B t i j ≤ 1 := fun t i j => (hB0 t).1.2 i j
  have hτr : (1 : ℝ) ≤ τ' := by exact_mod_cast hτ1
  have hτTr : (τ' : ℝ) < T := by exact_mod_cast hτT
  have hT : (0 : ℝ) < T := by linarith
  have hs1 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < τ'), norm1inf (B s) =
      τ' * norm1inf (Pm ⊙ Θb) := by
    rw [Finset.sum_congr rfl (g := fun _ => norm1inf (Pm ⊙ Θb)) (fun s hs => by
      rw [Finset.mem_filter] at hs
      simp only [hBdef, altParam, if_pos hs.2]), Finset.sum_const, card_lt T τ' hτT.le,
      nsmul_eq_mul]
  have hs2 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => τ' ≤ (s : ℕ)), norm1inf (B s) =
      ((T : ℝ) - τ') * norm1inf (Pm ⊙ Θa) := by
    rw [Finset.sum_congr rfl (g := fun _ => norm1inf (Pm ⊙ Θa)) (fun s hs => by
      rw [Finset.mem_filter] at hs
      simp only [hBdef, altParam, if_neg (not_lt.mpr hs.2)]), Finset.sum_const,
      card_ge T τ' hτT.le, nsmul_eq_mul, Nat.cast_sub hτT.le]
  have hbr : Real.sqrt (τ' * ((T : ℝ) - τ') / T) *
      Real.sqrt (((τ' : ℝ)⁻¹) ^ 2 * (τ' * norm1inf (Pm ⊙ Θb)) +
        (((T : ℝ) - τ')⁻¹) ^ 2 * (((T : ℝ) - τ') * norm1inf (Pm ⊙ Θa))) ≤ Real.sqrt ω := by
    rw [← Real.sqrt_mul (by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
    apply Real.sqrt_le_sqrt
    have h1 : (τ' : ℝ) ≠ 0 := by linarith
    have h2 : ((T : ℝ) - τ') ≠ 0 := by linarith
    have e : τ' * ((T : ℝ) - τ') / T * (((τ' : ℝ)⁻¹) ^ 2 * (τ' * norm1inf (Pm ⊙ Θb)) +
        (((T : ℝ) - τ')⁻¹) ^ 2 * (((T : ℝ) - τ') * norm1inf (Pm ⊙ Θa))) =
        (((T : ℝ) - τ') * norm1inf (Pm ⊙ Θb) + τ' * norm1inf (Pm ⊙ Θa)) / T := by
      field_simp
    rw [e, div_le_iff₀ hT]
    nlinarith
  -- the energy condition multiplied by `√T`
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hRT : 4 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω +
      Cε * (Real.log (2 * n / α) + Real.log (2 * n / β)) ≤ Real.sqrt T * R := by
    have := mul_le_mul_of_nonneg_left hR hsT.le
    rw [Real.sqrt_div' ω hT.le] at this
    have e : Real.sqrt T * (4 * Real.sqrt 2 * (1 + ε) * (Real.sqrt ω / Real.sqrt T) +
        Cε / Real.sqrt T * (Real.log (2 * n / α) + Real.log (2 * n / β))) =
        4 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω +
          Cε * (Real.log (2 * n / α) + Real.log (2 * n / β)) := by
      field_simp
    linarith
  obtain ⟨h7a, -, h7c⟩ := eq_7 (n := n) (T := T) τ' hτ1 hτT Θa Θb Pm
  have hq : 0 ≤ q ((τ' : ℝ) / T) := Real.sqrt_nonneg _
  have hmu : Real.sqrt T * R ≤ mu T τ' τ' * matrixOpNorm (Pm ⊙ (Θa - Θb)) := by
    rw [h7c, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRle hsT.le
  have hmu0 : 0 ≤ mu T τ' τ' := by rw [h7c]; positivity
  apply le_of_forall_gt_imp_ge_of_dense
  intro δ hδ
  by_cases hδ1 : 1 ≤ δ
  · exact (prob_le_one B hB01 _).trans hδ1
  push Not at hδ1
  have key := hnoise n T τ' B δ hB0 hτ1 hτT (by linarith) hδ1
  rw [hs1, hs2] at key
  have hn0 : (0 : ℝ) < 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog : Real.log (2 * n / δ) < Real.log (2 * n / β) :=
    Real.log_lt_log (div_pos hn0 (by linarith)) (div_lt_div_of_pos_left hn0 hβ0 hδ)
  have hsub : ∀ y : Obs n T, matrixOpNorm (noise B y τ') ≤
      2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (τ' * ((T : ℝ) - τ') / T) *
      Real.sqrt (((τ' : ℝ)⁻¹) ^ 2 * (τ' * norm1inf (Pm ⊙ Θb)) +
        (((T : ℝ) - τ')⁻¹) ^ 2 * (((T : ℝ) - τ') * norm1inf (Pm ⊙ Θa))) +
        Cε * Real.log (2 * n / δ) →
      ¬ (testKnown τ' (thrKnown ε Cε ω α n) y = false) := by
    intro y hy
    unfold testKnown
    rw [Bool.not_eq_false, decide_eq_true_iff]
    have hc : 0 ≤ 2 * Real.sqrt 2 * (1 + ε) := by positivity
    have hξ : matrixOpNorm (noise B y τ') < 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt ω +
        Cε * Real.log (2 * n / β) := by
      rw [mul_assoc (2 * Real.sqrt 2 * (1 + ε))] at hy
      have := mul_le_mul_of_nonneg_left hbr hc
      nlinarith
    rw [h7a y τ' hτ1 hτT]
    have htri := opNorm_add (-(mu T τ' τ') • (Pm ⊙ (Θa - Θb)) + noise B y τ') (-noise B y τ')
    rw [add_neg_cancel_right, opNorm_neg] at htri
    have hsm : matrixOpNorm (-(mu T τ' τ') • (Pm ⊙ (Θa - Θb))) =
        mu T τ' τ' * matrixOpNorm (Pm ⊙ (Θa - Θb)) := by
      rw [opNorm_smul, abs_neg, abs_of_nonneg hmu0]
    unfold thrKnown
    nlinarith
  have h1 := prob_mono B hB01 _ _ hsub
  have h2 := prob_add_compl B (fun y => testKnown τ' (thrKnown ε Cε ω α n) y = false)
  linarith
