-- Prove2me | solution 1 for PiNormality.PaperAnalysis.simplex_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:55.835386+00:00
-- url     : https://prove2.me/submissions/705c8d16-97d9-400c-8bec-60678508cd99

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Theorems.hex_74.hex_cd.Thm_OAI_PiExponent_MatrixArithmetic_meanRowWeight_le_theta
import Theorems.hex_81.hex_56.Thm_OAI_PiExponent_MatrixCounting_tendsto_rowCount_normalized
import Theorems.hex_3c.hex_de.Thm_OAI_PiExponent_mem_natWeightedSimplex
import Theorems.hex_9c.hex_dc.Thm_OAI_PiExponent_tendsto_card_natWeightedSimplex
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic





































theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)

















theorem meanRowWeight_nonneg {m : ℕ} (K : ℕ) (v0 θ : ℝ) (q : Fin m → ℕ)
    {H : ℝ} (hH : 0 ≤ H) : 0 ≤ meanRowWeight K v0 θ q H := by
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro ρ hρ
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact mul_nonneg (Nat.cast_nonneg _) hH











end MatrixArithmetic

end PiExponent

end OAI

namespace OAI

open Filter Topology

namespace PiExponent

theorem tendsto_natFloor_affine_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => ⌊a * x + b⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_atTop_add_const_right atTop b (Tendsto.const_mul_atTop ha tendsto_id))

theorem tendsto_natFloor_affine_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => (⌊a * x + b⌋₊ : ℝ) / x) atTop (𝓝 a) := by
  have hy : Tendsto (fun x : ℝ => a * x + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (Tendsto.const_mul_atTop ha tendsto_id)
  have hratio : Tendsto (fun x : ℝ => (a * x + b) / x) atTop (𝓝 a) := by
    have h : Tendsto (fun x : ℝ => a + b * x⁻¹) atTop (𝓝 (a + b * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)))
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have h := (tendsto_nat_floor_div_atTop.comp hy).mul hratio
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  change (⌊a * x + b⌋₊ : ℝ) / (a * x + b) * ((a * x + b) / x) = _
  field_simp

theorem tendsto_normalized_natFloor_affine {f : ℕ → ℝ} {d : ℕ} {L a : ℝ}
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ d) atTop (𝓝 L))
    (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => f ⌊a * x + b⌋₊ / x ^ d) atTop (𝓝 (L * a ^ d)) := by
  have hfloor := tendsto_natFloor_affine_atTop ha b
  have h := (hf.comp hfloor).mul ((tendsto_natFloor_affine_div ha b).pow d)
  apply h.congr'
  filter_upwards [hfloor.eventually (eventually_ge_atTop 1)] with x hx
  have hn : (⌊a * x + b⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : ⌊a * x + b⌋₊ ≠ 0)
  simp only [Function.comp_apply]
  rw [div_pow]
  field_simp



end PiExponent

end OAI

namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent.MatrixCounting









theorem rationalLogWeights_pos {m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (i : Fin m) : 0 < rationalLogWeights q i := by
  have h := MatrixArithmetic.ceil_log_weight_pos (hq i)
  unfold rationalLogWeights
  exact_mod_cast h









end PiExponent.MatrixCounting

end OAI

namespace OAI

open scoped BigOperators

namespace PiExponent

















open Filter Topology











theorem realWeightedSimplex_scaled {d : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) {c H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) :
    realWeightedSimplex (fun i => (w i : ℝ) / c) H =
      natWeightedSimplex w ⌊c * H⌋₊ := by
  ext a
  rw [mem_realWeightedSimplex (fun i => div_pos (by exact_mod_cast hw i) hc),
    mem_natWeightedSimplex hw, Nat.le_floor_iff (mul_nonneg hc.le hH)]
  have hs : (∑ i, (w i : ℝ) / c * (a i : ℝ)) =
      ((∑ i, w i * a i : ℕ) : ℝ) / c := by
    simp [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, div_mul_eq_mul_div]
  rw [hs, div_le_iff₀ hc, mul_comm H c]



theorem tendsto_card_realWeightedSimplex_scaled {d : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun H : ℝ => ((realWeightedSimplex (fun i => (w i : ℝ) / c) H).card : ℝ) / H ^ d)
      atTop (𝓝 ((1 / ((d.factorial : ℝ) * ∏ i, (w i : ℝ))) * c ^ d)) := by
  have h := tendsto_normalized_natFloor_affine
    (tendsto_card_natWeightedSimplex w hw) hc 0
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp only [add_zero, realWeightedSimplex_scaled w hw hc hH]







end PiExponent

end OAI

namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent

theorem common_denominator_simplex_constant {d D : ℕ} {ρ : Fin d → ℚ}
    {w : Fin d → ℕ} (hD : 0 < D) (hw : ∀ i, 0 < w i)
    (hweights : ∀ i, (ρ i : ℝ) = (w i : ℝ) / (D : ℝ)) :
    (1 / ((d.factorial : ℝ) * ∏ i, (w i : ℝ))) * (D : ℝ) ^ d =
      1 / ((d.factorial : ℝ) * ∏ i, (ρ i : ℝ)) := by
  have hprod : (∏ i, (ρ i : ℝ)) = (∏ i, (w i : ℝ)) / (D : ℝ) ^ d := by
    simp_rw [hweights]
    rw [Finset.prod_div_distrib]
    simp
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hPne : (∏ i, (w i : ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => by exact_mod_cast hw i)).ne'
  have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [hprod]
  field_simp

theorem tendsto_card_realWeightedSimplex_rational {d : ℕ}
    (ρ : Fin d → ℚ) (hρ : ∀ i, 0 < ρ i) :
    Tendsto (fun H : ℝ =>
      ((realWeightedSimplex (fun i => (ρ i : ℝ)) H).card : ℝ) / H ^ d)
      atTop (𝓝 (1 / ((d.factorial : ℝ) * ∏ i, (ρ i : ℝ)))) := by
  obtain ⟨D, hD, w, hw, hweights⟩ := positive_rational_weights_common_denominator ρ hρ
  have h := tendsto_card_realWeightedSimplex_scaled w hw
    (show (0 : ℝ) < D by exact_mod_cast hD)
  rw [common_denominator_simplex_constant hD hw hweights] at h
  simpa only [← hweights] using h







end PiExponent

end OAI
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
theorem solution {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A : ℝ} (hK : 0 < K) (hv : 0 < v0) (hθ : 0 < theta)
    (hq : ∀ i, 2 ≤ q i) (hA : 0 < A) :
    Tendsto (fun H : ℝ => MatrixCounting.rowCount K v0 theta q H / H^(m+1)) atTop
      (𝓝 ((K:ℝ)*(theta:ℝ)^m / (((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    Tendsto (fun H : ℝ =>
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) / H^m) atTop
      (𝓝 (A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    ∀ H : ℝ, 0<H → 0 ≤ MatrixArithmetic.meanRowWeight K v0 theta q H ∧
      MatrixArithmetic.meanRowWeight K v0 theta q H ≤ (theta:ℝ) := by
  refine ⟨MatrixCounting.tendsto_rowCount_normalized K v0 theta q hv hθ hq, ?_, ?_⟩
  · have ht : Tendsto (fun H : ℝ => A*H) atTop atTop :=
      Tendsto.const_mul_atTop hA tendsto_id
    have h := ((tendsto_card_realWeightedSimplex_rational (MatrixCounting.rationalLogWeights q)
      (MatrixCounting.rationalLogWeights_pos q hq)).comp ht).mul_const (A^m)
    simp only [MatrixCounting.rationalLogWeights_cast] at h
    have he : 1 / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i) * A^m =
        A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i) := by ring
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall (fun H => by
      simp only [Function.comp_apply,mul_pow]
      field_simp)
  · intro H hH
    exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
      MatrixArithmetic.meanRowWeight_le_theta q hq hK
        (by exact_mod_cast hv) (by exact_mod_cast hθ) hH⟩
