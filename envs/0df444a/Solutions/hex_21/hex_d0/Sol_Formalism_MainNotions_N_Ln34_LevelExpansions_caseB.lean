-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.caseB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:43:05.287397+00:00
-- url     : https://prove2.me/submissions/72e3f099-e40d-479e-b65f-212812dad0c6

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit
import Theorems.hex_8a.hex_17.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_peel
import Theorems.hex_41.hex_36.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_strip
import Theorems.hex_36.hex_db.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Fv_anti
import Theorems.hex_44.hex_4f.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_Fv
import Theorems.hex_84.hex_7e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Fv_zero
import Theorems.hex_2d.hex_86.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_poly_expand
import Theorems.hex_cd.hex_87.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Dv_expand
import Theorems.hex_76.hex_7c.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_unit_add_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
section Good
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
private theorem sum_coeff_mul_smul_eq_antidiagonal (U : PowerSeries LL) (F' : ι → PowerSeries LL) (w' : ι → V) (i : ℕ) :
    ∑ j, coeff i (U * F' j) • w' j = ∑ pq ∈ antidiagonal i, coeff pq.1 U • ∑ j, coeff pq.2 (F' j) • w' j := by
  simp only [coeff_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
private theorem sum_coeff_smul_eq_sum_coeff_y_pow_mul_smul {y : PowerSeries LL} {N : ℕ} {A' : ι → PowerSeries LL}
    {p : ι → ℕ → LL} (hA : ∀ j, A j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A' j)
    (h0 : ∀ k < N, ∑ j, p j k • v j = 0) (i : ℕ) :
    ∑ j, coeff i (A j) • v j = ∑ j, coeff i (y ^ N * A' j) • v j := by
  have e : ∀ j, coeff i (A j) = ∑ k ∈ range N, p j k * coeff i (y ^ k) + coeff i (y ^ N * A' j) := by
    intro j
    rw [hA j, map_add, map_sum]
    simp only [coeff_C_mul]
  have hk0 : ∀ k ∈ range N, ∑ j, (p j k * coeff i (y ^ k)) • v j = 0 := by
    intro k hk
    calc ∑ j, (p j k * coeff i (y ^ k)) • v j = coeff i (y ^ k) • ∑ j, p j k • v j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
      _ = 0 := by rw [h0 k (Finset.mem_range.mp hk), smul_zero]
  simp only [e, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_eq_zero hk0, zero_add]
private theorem algebraMap_powerSeries_eq_C (c : LL) : algebraMap LL (PowerSeries LL) c = C c := by
  first
  | rfl
  | simp
  | exact PowerSeries.algebraMap_apply' c
private theorem sum_coeff_smul_eq_of_isUnit_mul_eq {u : PowerSeries LL} (hu : IsUnit u) {G : PowerSeries LL} {w : V} {n : ℕ}
    (H : ∀ i < n, ∑ j, coeff i (u * A j) • v j = coeff i (u * G) • w) :
    ∀ i < n, ∑ j, coeff i (A j) • v j = coeff i G • w := by
  intro i hi
  have e1 := sum_coeff_mul_smul_eq_antidiagonal (↑hu.unit⁻¹ : PowerSeries LL) (fun j => u * A j) v i
  simp only [← mul_assoc, hu.val_inv_mul, one_mul] at e1
  rw [e1]
  have e2 : coeff i G = ∑ pq ∈ antidiagonal i, coeff pq.1 (↑hu.unit⁻¹ : PowerSeries LL) * coeff pq.2 (u * G) := by
    rw [← coeff_mul, ← mul_assoc, hu.val_inv_mul, one_mul]
  rw [e2, Finset.sum_smul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hpq' : pq.1 + pq.2 = i := by
    first
    | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    | simpa using hpq
  rw [H pq.2 (by omega), mul_smul]
private theorem sum_smul_eq_smul_of_coeff_expansion {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u) {N : ℕ}
    {A₀ A₀' : ι → PowerSeries LL} {p : ι → ℕ → LL} {v₀ : ι → V} {G G' : PowerSeries LL} {c : ℕ → LL} {w : V}
    (hA : ∀ j, A₀ j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A₀' j)
    (hG : G = ∑ k ∈ range N, C (c k) * y ^ k + y ^ N * G')
    (H : ∀ i < N, ∑ j, coeff i (A₀ j) • v₀ j = coeff i G • w) :
    ∀ k < N, ∑ j, p j k • v₀ j = c k • w := by
  intro k hk
  have hFC : Gd (Fv LL V) (N : ℤ) (fun x : Option ι => Option.elim x G A₀)
      (fun x => Option.elim x (-w) v₀) := by
    apply Gd_Fv
    intro i hi
    rw [Fintype.sum_option]
    simp only [Option.elim]
    first
    | rw [H i hi, smul_neg, neg_add_cancel]
    | simp [H i hi]
  have hm := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel (F := Fv LL V) (v := fun x : Option ι => Option.elim x (-w) v₀)
    Fv_anti hy hu N (N : ℤ) (fun x => Option.elim x G A₀) (fun x => Option.elim x G' A₀')
    (fun x k => Option.elim x (c k) (fun j => p j k))
    (fun x => by cases x with | none => exact hG | some j => exact hA j) hFC k hk
  have h0 := Fv_zero hk hm
  rw [Fintype.sum_option] at h0
  simp only [Option.elim, smul_neg] at h0
  exact (neg_add_eq_zero.mp h0).symm
end Good
section Div
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
end Div
section Num
end Num
end Formalism.MainNotions.N.Ln34.LevelExpansions
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {V₁ V₂ : Type*} [AddCommGroup V₁] [Module LL V₁] [AddCommGroup V₂] [Module LL V₂]
    {ι : Type*} [Fintype ι] {yU yD : Z → PowerSeries LL} (HU : Dv ev O yU) (HD : Dv ev O yD)
    {zU zD : Z} {u u' : PowerSeries LL} (hyU : yU zU = X * u) (hu : IsUnit u) (hyD : yD zD = X * u')
    (hu' : IsUnit u') {δ : LL} (hδ : δ ≠ 0) (hDU : yD zU = yU zU + C δ)
    (a : ι → A) (v₁ : ι → V₁) (v₂ : ι → V₂) (w : V₂) {FU FD : ℤ → Submodule LL V₁}
    (hFU : Antitone FU) (hFD : Antitone FD) (h b B η : ℕ) (hb : b ≤ h) (hBb : B + 2 * η < b) (κ : LL)
    (hZ : ∀ o : ι → O, ∑ j, algebraMap O LL (o j) • v₁ j ∈ FD (η + 1) →
      ∑ j, algebraMap O LL (o j) • v₁ j = 0 ∧ ∑ j, algebraMap O LL (o j) • v₂ j = 0)
    (hD : Gd FD h (fun j => ev zD (a j)) v₁) (hU : Gd FU h (fun j => ev zU (a j)) v₁)
    (h2 : ∀ i ≤ h, ∑ j, coeff i (ev zU (a j)) • v₂ j =
      coeff i (C κ * yU zU ^ (h - b) * yD zU ^ (h + B)) • w) :
    ∃ o : ι → O, ∑ j, algebraMap O LL (o j) • v₁ j ∈ FU (η + 1) ∧
      ∑ j, algebraMap O LL (o j) • v₂ j = κ • w := by
  choose p a₁ hp using fun j => HD.expand (h - η) (a j)
  have hnull : ∀ k < h - η, ∑ j, algebraMap O LL (p j k) • v₁ j = 0 ∧ ∑ j, algebraMap O LL (p j k) • v₂ j = 0 := by
    intro k hk
    apply hZ (fun j => p j k)
    have hm := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel hFD hyD hu' (h - η) (h : ℤ) (fun j => ev zD (a j)) (fun j => ev zD (a₁ j))
      (fun j k => algebraMap O LL (p j k)) (fun j => hp j zD) hD k hk
    exact hFD (by omega) hm
  have hsU : IsUnit (yD zU) := by rw [hDU]; exact unit_add_C hyU hδ
  have hFC1 : Gd FU h (fun j => ev zU (a₁ j)) v₁ := by
    have hs : Gd FU h (fun j => yD zU ^ (h - η) * ev zU (a₁ j)) v₁ :=
      Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.strip (F := FU) (h := (h : ℤ)) (A := fun j => ev zU (a j)) (v := v₁) (y := yD zU)
        (N := h - η) (A' := fun j => ev zU (a₁ j)) (p := fun j k => algebraMap O LL (p j k))
        (fun j => hp j zU) (fun k hk => (hnull k hk).1) hU
    exact Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.unit hFU (hsU.pow (h - η)) hs
  have hv2 : ∀ i < h + 1, ∑ j, coeff i (yD zU ^ (h - η) * ev zU (a₁ j)) • v₂ j
      = coeff i (yD zU ^ (h - η) * (C κ * yU zU ^ (h - b) * yD zU ^ (B + η))) • w := by
    intro i hi
    have e : ∑ j, coeff i (ev zU (a j)) • v₂ j = ∑ j, coeff i (yD zU ^ (h - η) * ev zU (a₁ j)) • v₂ j :=
      sum_coeff_smul_eq_sum_coeff_y_pow_mul_smul (v := v₂) (A := fun j => ev zU (a j)) (A' := fun j => ev zU (a₁ j))
        (p := fun j k => algebraMap O LL (p j k)) (y := yD zU) (N := h - η)
        (fun j => hp j zU) (fun k hk => (hnull k hk).2) i
    have hpow : yD zU ^ (h - η) * (C κ * yU zU ^ (h - b) * yD zU ^ (B + η))
        = C κ * yU zU ^ (h - b) * yD zU ^ (h + B) := by
      rw [show h + B = (h - η) + (B + η) by omega]
      ring
    rw [← e, hpow, h2 i (by omega)]
  have hv2' : ∀ i < h + 1, ∑ j, coeff i (ev zU (a₁ j)) • v₂ j = coeff i (C κ * yU zU ^ (h - b) * yD zU ^ (B + η)) • w :=
    sum_coeff_smul_eq_of_isUnit_mul_eq (A := fun j => ev zU (a₁ j)) (v := v₂) (hsU.pow (h - η)) hv2
  choose q a₂ hq using fun j => HU.expand (B + η + (h - b) + 1) (a₁ j)
  obtain ⟨P, hP⟩ : ∃ P : Polynomial LL,
      P = Polynomial.C κ * (Polynomial.X + Polynomial.C δ) ^ (B + η) * Polynomial.X ^ (h - b) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ := poly_expand (yU zU) (B + η + (h - b) + 1) P
  have hPt : Polynomial.aeval (yU zU) P = C κ * yU zU ^ (h - b) * yD zU ^ (B + η) := by
    rw [hP, hDU]
    simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_powerSeries_eq_C]
    ring
  rw [hPt] at hG'
  have huniq : ∑ j, algebraMap O LL (q j (B + η + (h - b))) • v₂ j = P.coeff (B + η + (h - b)) • w :=
    sum_smul_eq_smul_of_coeff_expansion (v₀ := v₂) (w := w) (A₀ := fun j => ev zU (a₁ j)) (A₀' := fun j => ev zU (a₂ j))
      (p := fun j k => algebraMap O LL (q j k)) (c := fun k => P.coeff k) hyU hu (fun j => hq j zU) hG'
      (fun i hi => hv2' i (by omega)) (B + η + (h - b)) (by omega)
  have hm1 := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel hFU hyU hu (B + η + (h - b) + 1) (h : ℤ) (fun j => ev zU (a₁ j))
    (fun j => ev zU (a₂ j)) (fun j k => algebraMap O LL (q j k)) (fun j => hq j zU) hFC1 (B + η + (h - b)) (by omega)
  refine ⟨fun j => q j (B + η + (h - b)), hFU (by omega) hm1, ?_⟩
  show ∑ j, algebraMap O LL (q j (B + η + (h - b))) • v₂ j = κ • w
  rw [huniq, hP, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp
end Formalism.MainNotions.N.Ln34.LevelExpansions
