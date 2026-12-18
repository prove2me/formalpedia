-- Prove2me | solution 1 for HackingInterval.ATE.theorem_4_min
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:03:03.581567+00:00
-- url     : https://prove2.me/submissions/fb5005a7-c3f5-4689-8485-41d35b61d9a9

import Mathlib
import Definitions.hex_00.hex_da.Def_HackingInterval_ATE_Design

open Matrix HackingInterval.ATE

namespace HackSolB

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma loss_eq_dot (D : Design ι κ) (β : κ → ℝ) :
    D.loss β = (D.Y - D.X *ᵥ β) ⬝ᵥ (D.Y - D.X *ᵥ β) := by
  unfold Design.loss dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [pow_two]

lemma cs (u w : ι → ℝ) : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
  unfold dotProduct
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  simpa [pow_two] using h

variable (D : Design ι κ) (hrank : IsUnit (D.Xᵀ * D.X).det)
include hrank

lemma X_inj (z : κ → ℝ) (hz : D.X *ᵥ z = 0) : z = 0 := by
  have h1 : (D.Xᵀ * D.X) *ᵥ z = 0 := by rw [← mulVec_mulVec, hz, mulVec_zero]
  have h2 : z = (D.Xᵀ * D.X)⁻¹ *ᵥ ((D.Xᵀ * D.X) *ᵥ z) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hrank, one_mulVec]
  rw [h2, h1, mulVec_zero]

lemma normal_eq : D.Xᵀ *ᵥ (D.Y - D.X *ᵥ D.betaLS) = 0 := by
  unfold Design.betaLS
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hrank, one_mulVec, sub_self]

lemma loss_split (β : κ → ℝ) :
    D.loss β = D.SSE + (D.X *ᵥ (β - D.betaLS)) ⬝ᵥ (D.X *ᵥ (β - D.betaLS)) := by
  unfold Design.SSE
  rw [loss_eq_dot, loss_eq_dot]
  set e := D.Y - D.X *ᵥ D.betaLS
  set w := D.X *ᵥ (β - D.betaLS)
  have hY : D.Y - D.X *ᵥ β = e - w := by
    simp only [e, w, mulVec_sub]; abel
  have hew : e ⬝ᵥ w = 0 := by
    simp only [w]
    rw [dotProduct_mulVec, ← mulVec_transpose, normal_eq D hrank, zero_dotProduct]
  rw [hY]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w e, hew]
  ring

lemma x_dot (xnew δ : κ → ℝ) :
    xnew ⬝ᵥ δ = (D.X *ᵥ D.Upsilon xnew) ⬝ᵥ (D.X *ᵥ δ) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
  unfold Design.Upsilon
  rw [mulVec_mulVec, mul_nonsing_inv _ hrank, one_mulVec]

theorem max_iff (θ : ℝ) (xnew : κ → ℝ) (hθ : D.SSE ≤ θ) (hx : xnew ≠ 0) :
    ∀ β, D.IsMaxSol θ xnew β ↔ β = D.betaPlus θ xnew := by
  set u := D.X *ᵥ D.Upsilon xnew with hu
  set nu := u ⬝ᵥ u with hnu
  set r := Real.sqrt (θ - D.SSE) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = θ - D.SSE := Real.sq_sqrt (by linarith)
  have hUps : D.Upsilon xnew ≠ 0 := by
    intro h
    apply hx
    have : xnew = (D.Xᵀ * D.X) *ᵥ D.Upsilon xnew := by
      unfold Design.Upsilon
      rw [mulVec_mulVec, mul_nonsing_inv _ hrank, one_mulVec]
    rw [this, h, mulVec_zero]
  have hu0 : u ≠ 0 := fun h => hUps (X_inj D hrank _ h)
  have hnu0 : 0 < nu := by
    rcases lt_or_eq_of_le (dot_self_nonneg u) with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hu0
  set s := Real.sqrt nu with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hnu0
  have hs2 : s ^ 2 = nu := Real.sq_sqrt hnu0.le
  have hmu : D.muTilde θ xnew = r / s := by
    unfold Design.muTilde
    rw [hr, hs, hnu, hu]
    congr 2
    unfold dotProduct
    simp [pow_two]
  set μ := r / s with hμ
  have hμ0 : 0 ≤ μ := div_nonneg hr0 hs0.le
  have hμnu : μ * nu = r * s := by
    rw [hμ, ← hs2]; field_simp
  have hμ2nu : μ ^ 2 * nu = r ^ 2 := by
    rw [hμ, ← hs2]; field_simp
  -- data of betaPlus
  have hδp : D.betaPlus θ xnew - D.betaLS = μ • D.Upsilon xnew := by
    unfold Design.betaPlus; rw [hmu]; abel
  have hwp : D.X *ᵥ (D.betaPlus θ xnew - D.betaLS) = μ • u := by
    rw [hδp, mulVec_smul]
  have hfeas : D.loss (D.betaPlus θ xnew) ≤ θ := by
    rw [loss_split D hrank, hwp]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hnu]
    nlinarith [hμ2nu]
  -- the value bound for feasible points
  have hbound : ∀ β', D.loss β' ≤ θ →
      u ⬝ᵥ (D.X *ᵥ (β' - D.betaLS)) ≤ r * s := by
    intro β' hβ'
    set w := D.X *ᵥ (β' - D.betaLS)
    have hw : w ⬝ᵥ w ≤ r ^ 2 := by
      have := loss_split D hrank β'; rw [hr2]; linarith
    have h1 := cs u w
    have h2 : (u ⬝ᵥ w) ^ 2 ≤ (r * s) ^ 2 := by
      rw [mul_pow, hs2]
      calc (u ⬝ᵥ w) ^ 2 ≤ nu * (w ⬝ᵥ w) := h1
        _ ≤ nu * r ^ 2 := by gcongr
        _ = r ^ 2 * nu := by ring
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hr0 hs0.le)).2
  have hval : ∀ β', xnew ⬝ᵥ β' = xnew ⬝ᵥ D.betaLS + u ⬝ᵥ (D.X *ᵥ (β' - D.betaLS)) := by
    intro β'
    rw [← x_dot D hrank, dotProduct_sub]; ring
  have hvalp : xnew ⬝ᵥ D.betaPlus θ xnew = xnew ⬝ᵥ D.betaLS + r * s := by
    rw [hval, hwp, dotProduct_smul, smul_eq_mul, ← hnu, hμnu]
  intro β
  constructor
  · rintro ⟨hfβ, hopt⟩
    have hge := hopt _ hfeas
    rw [hvalp, hval β] at hge
    set w := D.X *ᵥ (β - D.betaLS) with hwdef
    have huw : r * s ≤ u ⬝ᵥ w := by linarith
    have hw : w ⬝ᵥ w ≤ r ^ 2 := by
      have := loss_split D hrank β; rw [hr2]; linarith
    have hzero : (w - μ • u) ⬝ᵥ (w - μ • u) ≤ 0 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm w u]
      rw [← hnu]
      nlinarith [mul_le_mul_of_nonneg_left huw hμ0]
    have hz : w - μ • u = 0 :=
      dotProduct_self_eq_zero.1 (le_antisymm hzero (dot_self_nonneg _))
    have : D.X *ᵥ (β - D.betaLS - μ • D.Upsilon xnew) = 0 := by
      rw [mulVec_sub, mulVec_smul, ← hu]; exact hz
    have h3 := X_inj D hrank _ this
    unfold Design.betaPlus
    rw [hmu]
    rw [sub_sub, sub_eq_zero] at h3
    rw [h3]
  · rintro rfl
    refine ⟨hfeas, fun β' hβ' => ?_⟩
    rw [hvalp, hval β']
    linarith [hbound β' hβ']

end HackSolB

open HackSolB in
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Design ι κ) (θ : ℝ) (xnew : κ → ℝ)
    (hrank : IsUnit (D.Xᵀ * D.X).det) (hθ : D.SSE ≤ θ) (hx : xnew ≠ 0) :
    ∀ β, D.IsMinSol θ xnew β ↔ β = D.betaMinus θ xnew := by
  intro β
  have hx' : -xnew ≠ 0 := neg_ne_zero.2 hx
  have hU : D.Upsilon (-xnew) = -D.Upsilon xnew := by
    unfold Design.Upsilon; rw [mulVec_neg]
  have hM : D.muTilde θ (-xnew) = D.muTilde θ xnew := by
    unfold Design.muTilde; rw [hU, mulVec_neg]; simp
  have hB : D.betaPlus θ (-xnew) = D.betaMinus θ xnew := by
    unfold Design.betaPlus Design.betaMinus; rw [hM, hU, smul_neg, sub_eq_add_neg]
  have hI : D.IsMinSol θ xnew β ↔ D.IsMaxSol θ (-xnew) β := by
    unfold Design.IsMinSol Design.IsMaxSol
    simp only [neg_dotProduct, neg_le_neg_iff]
  rw [hI, max_iff D hrank θ (-xnew) hθ hx' β, hB]
