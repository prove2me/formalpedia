-- Prove2me | solution 1 for PositivityTheory.Xgp.per_diag.PerDiag.stepPot_mul_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:40.646828+00:00
-- url     : https://prove2.me/submissions/dc718690-7fc1-40aa-82ac-fb78f51e6d1b

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Theorems.hex_15.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramLog_inv
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgp.per_diag
namespace PerDiag
variable {e N : ℕ}
private theorem submatrix_mulVec_eq_mulVec_extend (G : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (v : {a : Fin N // (a : ℕ) < k} → ℂ) (a : {a : Fin N // (a : ℕ) < k}) :
    (G.submatrix Subtype.val Subtype.val *ᵥ v) a =
      (G *ᵥ fun b => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b : Fin N => (b : ℕ) < k)]
  have h1 : ∀ b : {b : Fin N // ¬ (b : ℕ) < k},
      (if h : ((b : Fin N) : ℕ) < k then v ⟨b, h⟩ else 0) = 0 := fun b => dif_neg b.2
  have h2 : ∀ b : {b : Fin N // (b : ℕ) < k},
      (if h : ((b : Fin N) : ℕ) < k then v ⟨b, h⟩ else 0) = v b := fun b => dif_pos b.2
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
private theorem submatrix_quadForm_eq_quadForm_extend (G : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (v : {a : Fin N // (a : ℕ) < k} → ℂ) :
    star v ⬝ᵥ (G.submatrix Subtype.val Subtype.val *ᵥ v) =
      star (fun b : Fin N => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0) ⬝ᵥ
        (G *ᵥ fun b => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0) := by
  simp only [dotProduct, submatrix_mulVec_eq_mulVec_extend]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b : Fin N => (b : ℕ) < k)]
  have h1 : ∀ b : {b : Fin N // ¬ (b : ℕ) < k},
      (star fun b : Fin N => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0) b = 0 := fun b => by
    simp [dif_neg b.2]
  have h2 : ∀ b : {b : Fin N // (b : ℕ) < k},
      (star fun b : Fin N => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0) b = star v b := fun b => by
    simp [dif_pos b.2]
  simp only [h1, h2, zero_mul, Finset.sum_const_zero, add_zero]
private theorem dotProduct_eq_zero_of_disjoint_support (f g : Fin N → ℂ) (h : ∀ a, f a = 0 ∨ g a = 0) : f ⬝ᵥ g = 0 := by
  unfold dotProduct
  exact Finset.sum_eq_zero fun a _ => by rcases h a with h | h <;> simp [h]
private theorem quadForm_conjTranspose_mul_mul (c D : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    star x ⬝ᵥ ((cᴴ * D * c) *ᵥ x) = star (c *ᵥ x) ⬝ᵥ (D *ᵥ (c *ᵥ x)) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
private theorem quadForm_add_smul_eq_of_orthogonal_support (G : Matrix (Fin N) (Fin N) ℂ) (hG : Gᴴ = G) (y v : Fin N → ℂ)
    (t : ℂ) (ha : ∀ a, y a = 0 ∨ (G *ᵥ v) a = 0) (hb : ∀ a, v a = 0 ∨ (G *ᵥ v) a = 0) :
    star (y + t • v) ⬝ᵥ (G *ᵥ (y + t • v)) = star y ⬝ᵥ (G *ᵥ y) := by
  have e1 : star y ⬝ᵥ (G *ᵥ v) = 0 := dotProduct_eq_zero_of_disjoint_support _ _ fun a => by
    rcases ha a with h | h <;> simp [h]
  have e2 : star v ⬝ᵥ (G *ᵥ v) = 0 := dotProduct_eq_zero_of_disjoint_support _ _ fun a => by
    rcases hb a with h | h <;> simp [h]
  have e3 : star v ⬝ᵥ (G *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← hG, ← Matrix.conjTranspose_conjTranspose G, hG,
      ← Matrix.star_mulVec, hG]
    rw [dotProduct_comm]
    exact dotProduct_eq_zero_of_disjoint_support _ _ fun a => by rcases ha a with h | h <;> simp [h]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, e1, e2, e3, smul_zero, add_zero]
private theorem quadForm_diagonal_eq_of_support (m : ℕ) (d : Fin N → ℂ) (hd : ∀ a : Fin N, ¬ (a : ℕ) < m → d a = 1)
    (u : Fin N → ℂ) (hu : ∀ a : Fin N, (a : ℕ) < m → u a = 0) :
    star u ⬝ᵥ (Matrix.diagonal d *ᵥ u) = star u ⬝ᵥ u := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_diagonal]
  by_cases h : (a : ℕ) < m
  · simp [hu a h]
  · simp [hd a h]
private theorem gramHead_det_ne_zero_of_inFlagDomain {j : ℕ} {c : Matrix (Fin N) (Fin N) ℂ} (hc : InFlagDomain N j c)
    (k : ℕ) : (gramHead (sigForm N j) k c).det ≠ 0 := by
  obtain ⟨hcu, hneg⟩ := hc
  have hmN : N - j ≤ N := Nat.sub_le N j
  have hGH : (gramOf (sigForm N j) c)ᴴ = gramOf (sigForm N j) c := by
    have hs : (star fun i : Fin N => ((sigForm N j i : ℝ) : ℂ)) = fun i => ((sigForm N j i : ℝ) : ℂ) := by
      funext i
      simp
    simp only [gramOf, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hs, Matrix.mul_assoc]
  have hnq : ∀ y : Fin N → ℂ, (∀ a : Fin N, ¬ (a : ℕ) < N - j → y a = 0) → y ≠ 0 →
      star y ⬝ᵥ (gramOf (sigForm N j) c *ᵥ y) < 0 := by
    intro y hy hy0
    have hext : (fun b : Fin N => if h : (b : ℕ) < N - j then y b else 0) = y := by
      funext b
      by_cases h : (b : ℕ) < N - j
      · simp [h]
      · simp [h, hy b h]
    have hy''0 : (fun b : {a : Fin N // (a : ℕ) < N - j} => y b) ≠ 0 := by
      intro h0
      apply hy0
      rw [← hext]
      funext b
      split_ifs with h
      · exact congrFun h0 ⟨b, h⟩
      · rfl
    have h1 := hneg.dotProduct_mulVec_pos hy''0
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos] at h1
    have h2 := submatrix_quadForm_eq_quadForm_extend (gramOf (sigForm N j) c) (N - j)
      (fun b : {a : Fin N // (a : ℕ) < N - j} => y b)
    simp only [gramHead] at h1
    rw [h2] at h1
    simpa only [hext] using h1
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set v' : Fin N → ℂ := fun b => if h : (b : ℕ) < k then v ⟨b, h⟩ else 0 with hvEq
  have hGv : ∀ a : Fin N, (a : ℕ) < k → (gramOf (sigForm N j) c *ᵥ v') a = 0 := fun a ha => by
    have h1 := congrFun hv ⟨a, ha⟩
    simp only [gramHead] at h1
    rw [submatrix_mulVec_eq_mulVec_extend] at h1
    exact h1
  have hvs : ∀ a : Fin N, ¬ (a : ℕ) < k → v' a = 0 := fun a ha => by simp [hvEq, ha]
  have hv'0 : v' ≠ 0 := by
    intro h0
    apply hv0
    funext b
    have h1 := congrFun h0 b
    simpa [hvEq, b.2] using h1
  have hQv : star v' ⬝ᵥ (gramOf (sigForm N j) c *ᵥ v') = 0 := dotProduct_eq_zero_of_disjoint_support _ _ fun a => by
    by_cases h : (a : ℕ) < k
    · exact Or.inr (hGv a h)
    · exact Or.inl (by simp [hvs a h])
  by_cases hkm : k ≤ N - j
  · exact hv'0 (by_contra fun h => (hnq v' (fun a ha => hvs a (by omega)) h).ne hQv)
  push_neg at hkm
  let Bm : Matrix (Fin N) (Option (Fin (N - j))) ℂ := fun a s =>
    match s with
    | none => v' a
    | some s => if (a : ℕ) = s then 1 else 0
  let Mx : Matrix (Option (Fin (N - j))) (Option (Fin (N - j))) ℂ := fun r s =>
    match r with
    | none => 0
    | some r => (c * Bm) (Fin.castLE hmN r) s
  have hdet0 : Mx.det = 0 := Matrix.det_eq_zero_of_row_eq_zero none fun s => rfl
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hu : ∀ a : Fin N, (a : ℕ) < N - j → (c *ᵥ (Bm *ᵥ z)) a = 0 := fun a ha => by
    have h1 : ((c * Bm) *ᵥ z) (Fin.castLE hmN ⟨a, ha⟩) = 0 := congrFun hz (some ⟨a, ha⟩)
    rw [← Matrix.mulVec_mulVec] at h1
    have h2 : Fin.castLE hmN ⟨a, ha⟩ = a := Fin.ext rfl
    rwa [h2] at h1
  let y' : Fin N → ℂ := fun a => ∑ s : Fin (N - j), (if (a : ℕ) = s then 1 else 0) * z (some s)
  have hx : Bm *ᵥ z = y' + z none • v' := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Bm, y', Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hys : ∀ a : Fin N, ¬ (a : ℕ) < N - j → y' a = 0 := fun a ha =>
    Finset.sum_eq_zero fun s _ => by
      have h1 : (a : ℕ) ≠ s := fun h => ha (h ▸ s.2)
      simp [h1]
  have hcross : star (Bm *ᵥ z) ⬝ᵥ (gramOf (sigForm N j) c *ᵥ (Bm *ᵥ z)) =
      star y' ⬝ᵥ (gramOf (sigForm N j) c *ᵥ y') := by
    rw [hx]
    refine quadForm_add_smul_eq_of_orthogonal_support _ hGH _ _ _ (fun a => ?_) (fun a => ?_)
    · by_cases h : (a : ℕ) < N - j
      · exact Or.inr (hGv a (by omega))
      · exact Or.inl (hys a h)
    · by_cases h : (a : ℕ) < k
      · exact Or.inr (hGv a h)
      · exact Or.inl (hvs a h)
  have hQD : star (Bm *ᵥ z) ⬝ᵥ (gramOf (sigForm N j) c *ᵥ (Bm *ᵥ z)) =
      star (c *ᵥ (Bm *ᵥ z)) ⬝ᵥ (c *ᵥ (Bm *ᵥ z)) := by
    rw [gramOf, quadForm_conjTranspose_mul_mul]
    exact quadForm_diagonal_eq_of_support (N - j) _ (fun a ha => by simp [sigForm, ha]) _ hu
  have hnonneg : 0 ≤ star (c *ᵥ (Bm *ᵥ z)) ⬝ᵥ (c *ᵥ (Bm *ᵥ z)) := by
    first
      | exact dotProduct_star_self_nonneg _
      | exact Matrix.dotProduct_star_self_nonneg _
  have hy0 : y' = 0 := by
    by_contra h
    have h1 := hnq y' hys h
    rw [← hcross, hQD] at h1
    exact absurd (h1.trans_le hnonneg) (lt_irrefl _)
  have hu0 : c *ᵥ (Bm *ᵥ z) = 0 := by
    have h1 : star (c *ᵥ (Bm *ᵥ z)) ⬝ᵥ (c *ᵥ (Bm *ᵥ z)) = 0 := by
      rw [← hQD, hcross, hy0]
      simp
    first
      | exact dotProduct_star_self_eq_zero.1 h1
      | exact Matrix.dotProduct_star_self_eq_zero.1 h1
  have hx0 : Bm *ᵥ z = 0 := by
    have h1 : c⁻¹ *ᵥ (c *ᵥ (Bm *ᵥ z)) = Bm *ᵥ z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul c hcu, Matrix.one_mulVec]
    rw [← h1, hu0, Matrix.mulVec_zero]
  have hzn : z none = 0 := by
    rw [hx, hy0, zero_add] at hx0
    exact (smul_eq_zero.1 hx0).resolve_right hv'0
  have hzs : ∀ s : Fin (N - j), z (some s) = 0 := fun s => by
    have h1 := congrFun hy0 (Fin.castLE hmN s)
    simp only [y', Pi.zero_apply] at h1
    rw [Finset.sum_eq_single s] at h1
    · simpa using h1
    · intro b _ hb
      have h2 : (s : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
      simp [Fin.coe_castLE, h2]
    · simp
  apply hz0
  funext o
  cases o with
  | none => exact hzn
  | some s => exact hzs s
end PerDiag
end PositivityTheory.Xgp.per_diag
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_diag
open PositivityTheory.Xgp.per_diag.PerDiag
variable {e N : ℕ}
namespace PositivityTheory.Xgp.per_diag.PerDiag
theorem _root_.solution {j : ℕ} (hj : j ≤ N) {c b : Matrix (Fin N) (Fin N) ℂ}
    (hc : InFlagDomain N j c) (hb : b.BlockTriangular id) (hu : IsUnit b.det) (i : Fin N) :
    stepPot N j i (c * b) = stepPot N j i c + stepCorr N j i b := by
  have key : ∀ k, gramLog (sigForm N j) k (c * b) = gramLog (sigForm N j) k c + diagLog b k :=
    fun k => (gramLog_inv N (sigForm N j) k c 1 b).2 hb hu (gramHead_det_ne_zero_of_inFlagDomain hc k)
  have hi := i.isLt
  unfold stepPot stepCorr
  split_ifs with h
  · rw [key (N - j + (↑i + 1)), key (N - j)]
    ring
  · rw [key N, key (N - j), key (↑i + 1 - j)]
    ring
end PositivityTheory.Xgp.per_diag.PerDiag
