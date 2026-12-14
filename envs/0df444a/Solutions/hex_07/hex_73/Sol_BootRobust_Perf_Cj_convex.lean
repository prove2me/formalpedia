-- Prove2me | solution 1 for BootRobust.Perf.Cj_convex
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:53.847385+00:00
-- url     : https://prove2.me/submissions/b668e71a-2dc3-4a2c-8a4e-e91d5cf2343b

import Mathlib
import Definitions.hex_28.hex_36.Def_BootRobust_Perf_Setting

open BootRobust.Perf

section

variable {ι : Type*}

private noncomputable def weightedForm (S : Finset ι) (v : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ i ∈ S, v i * D i
  map_add' D F := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a D := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (v i) a (D i)

variable [Fintype ι] {n k j : ℕ} {N : ℕ → Finset ι} {D : ι → ℝ}

private lemma domain_convex (n k : ℕ) (N : ℕ → Finset ι) (j : ℕ) :
    Convex ℝ (Dj n k N j) := by
  intro x hx y hy a b ha hb hab
  have mix (S : Finset ι) :
      mass (a • x + b • y) S = a * mass x S + b * mass y S := by
    simp only [mass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have fix (u : ℝ) : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
  refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · rw [mix]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.1 hb)).trans_eq (fix _)
  · rw [mix]
    exact (fix _).symm.trans_le (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2 hb))

private lemma estimator_ratio (w ℓ : ι → ℝ) (hD : D ∈ Dj n k N j)
    (hW : 0 < weightedForm (N j) w D) :
    partialEst n k N w ℓ j D =
      ((weightedForm (N j) (fun i => w i * ℓ i) D / weightedForm (N j) w D : ℝ) : EReal) := by
  let W := weightedForm (N j) w
  let L := weightedForm (N j) (fun i => w i * ℓ i)
  have value (s : ℝ) (P : ι → ℝ) (hp : lpFeasible n k N w j D s P) :
      L P = L D / W D := by
    have hP : P = s • D := funext fun i => (hp.2.2.1 i).symm
    have norm : W P = 1 := hp.2.2.2.2.1
    rw [hP, map_smul, smul_eq_mul] at norm ⊢
    rw [eq_div_iff hW.ne', mul_right_comm, norm, one_mul]
  let s := (W D)⁻¹
  have hs : 0 < s := inv_pos.mpr hW
  have hf : lpFeasible n k N w j D s (s • D) := by
    refine ⟨hs, fun i => mul_nonneg hs.le (hD.1.1 i), fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hD.1.2, mul_one]
    · change W (s • D) = 1
      rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hW.ne'
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [mul_comm _ s]
      exact mul_le_mul_of_nonneg_left hD.2.2 hs.le
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [mul_comm _ s]
      exact mul_le_mul_of_nonneg_left hD.2.1 hs.le
  unfold partialEst
  apply le_antisymm
  · refine iSup₂_le fun p hp => ?_
    exact EReal.coe_le_coe (value p.1 p.2 hp).le
  · refine le_iSup₂_of_le (s, s • D) hf ?_
    exact EReal.coe_le_coe (value s (s • D) hf).ge

end

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (N : ℕ → Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (ℓ : ι → ℝ)
    (cbar : EReal) (j : ℕ) :
    Convex ℝ (Cj n k N w ℓ cbar j) := by
  let W := weightedForm (N j) w
  let L := weightedForm (N j) (fun i => w i * ℓ i)
  have pos (D : ι → ℝ) (hD : D ∈ Dj n k N j) : 0 < W D := by
    have hmass : 0 < mass D (N j) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hk) (by exact_mod_cast hn)) hD.2.2
    obtain ⟨i, hi, hDi⟩ :=
      (Finset.sum_pos_iff_of_nonneg (s := N j) (fun i _ => hD.1.1 i)).mp hmass
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hD.1.1 i))
      ⟨i, hi, mul_pos (hw i) hDi⟩
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
  have hz := domain_convex n k N j hx hy ha hb hab
  refine ⟨hz, ?_⟩
  rw [estimator_ratio w ℓ hx (pos x hx)] at ex
  rw [estimator_ratio w ℓ hy (pos y hy)] at ey
  rw [estimator_ratio w ℓ hz (pos _ hz)]
  let t := min (L x / W x) (L y / W y)
  have ht : cbar < (t : EReal) := by
    unfold t
    rw [EReal.coe_strictMono.monotone.map_min]
    exact lt_min ex ey
  have tx : t * W x ≤ L x := (le_div_iff₀ (pos x hx)).mp (min_le_left _ _)
  have ty : t * W y ≤ L y := (le_div_iff₀ (pos y hy)).mp (min_le_right _ _)
  refine ht.trans_le (EReal.coe_le_coe ((le_div_iff₀ (pos _ hz)).mpr ?_))
  simp only [map_add, map_smul, smul_eq_mul, mul_add, mul_left_comm t a, mul_left_comm t b]
  exact add_le_add (mul_le_mul_of_nonneg_left tx ha) (mul_le_mul_of_nonneg_left ty hb)
