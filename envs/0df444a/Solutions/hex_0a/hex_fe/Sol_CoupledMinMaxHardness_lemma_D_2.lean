-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:19.124814+00:00
-- url     : https://prove2.me/submissions/5bf21d8a-2f8c-4f08-8490-f7c66b7bdfe5

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_54.hex_30.Def_CoupledMinMaxHardness_Hausdorff
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.EXD2

theorem dist_toLp_eq {d : ℕ} (x y : Fin d → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) = nrm (x - y) := by
  rw [EuclideanSpace.dist_eq]
  unfold nrm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.dist_eq, sq_abs]

theorem Q_mono {d n : ℕ} (P : QVIFun d n) (z : Fin d → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    P.Q γ z ⊆ P.Q γ' z := fun w hw => ⟨hw.1, fun i => (hw.2 i).trans (by linarith)⟩

/-- The key approximation: every point of `Q^{γ'}(z)` is close to a point of `Q^γ(z)`. -/
theorem approx {d n : ℕ} (P : QVIFun d n) (z : Fin d → ℝ) (w0 : Fin d → ℝ)
    (hw0 : w0 ∈ P.Q 0 z) (βbar γ γ' : ℝ) (hβ : 0 < βbar) (hγ : βbar ≤ γ) (hle : γ ≤ γ') :
    ∀ w ∈ P.Q γ' z, ∃ v ∈ P.Q γ z,
      nrm (w - v) ≤ Real.sqrt d / βbar * (γ' - γ) := by
  intro w hw
  have hγ'pos : 0 < γ' := by linarith
  set t := γ / γ' with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hγ'pos.le
  have t1 : t ≤ 1 := (div_le_one hγ'pos).mpr hle
  have htγ : t * γ' = γ := by rw [ht]; field_simp
  refine ⟨t • w + (1 - t) • w0, ⟨?_, fun i => ?_⟩, ?_⟩
  · have hc : Convex ℝ (cube d) := convex_Icc 0 1
    exact hc hw.1 hw0.1 t0 (by linarith) (by ring)
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have a1 := hw.2 i
    have a2 := hw0.2 i
    have : t * (P.A z *ᵥ w) i ≤ t * (P.b z i + γ') := mul_le_mul_of_nonneg_left a1 t0
    have : (1 - t) * (P.A z *ᵥ w0) i ≤ (1 - t) * (P.b z i + 0) :=
      mul_le_mul_of_nonneg_left a2 (by linarith)
    nlinarith
  · have hdiff : w - (t • w + (1 - t) • w0) = (1 - t) • (w - w0) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff]
    have hbound : nrm ((1 - t) • (w - w0)) ≤ (1 - t) * Real.sqrt d := by
      unfold nrm
      have hs : ∑ i, ((1 - t) • (w - w0)) i ^ 2 ≤ d * (1 - t) ^ 2 := by
        have : ∀ i, ((1 - t) • (w - w0)) i ^ 2 ≤ (1 - t) ^ 2 := by
          intro i
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have b1 := hw.1.1 i; have b2 := hw.1.2 i; have b3 := hw0.1.1 i; have b4 := hw0.1.2 i
          simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
          rw [mul_pow]
          have : (w i - w0 i) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (1 - t)]
        calc ∑ i, ((1 - t) • (w - w0)) i ^ 2 ≤ ∑ _i : Fin d, (1 - t) ^ 2 :=
              Finset.sum_le_sum fun i _ => this i
          _ = d * (1 - t) ^ 2 := by simp
      calc Real.sqrt (∑ i, ((1 - t) • (w - w0)) i ^ 2) ≤ Real.sqrt (d * (1 - t) ^ 2) :=
            Real.sqrt_le_sqrt hs
        _ = (1 - t) * Real.sqrt d := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith), mul_comm]
    refine hbound.trans ?_
    have h1t : 1 - t = (γ' - γ) / γ' := by rw [ht]; field_simp
    rw [h1t]
    have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hgg : 0 ≤ γ' - γ := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (Real.sqrt d)]
    exact div_le_div_of_nonneg_left (mul_nonneg hgg hsd) hβ (by linarith)

theorem oneSide {d n : ℕ} (P : QVIFun d n) (z : Fin d → ℝ) (w0 : Fin d → ℝ)
    (hw0 : w0 ∈ P.Q 0 z) (βbar γ γ' : ℝ) (hβ : 0 < βbar) (hγ : βbar ≤ γ) (hle : γ ≤ γ') :
    hausdorffDist2 (P.Q γ z) (P.Q γ' z) ≤ ENNReal.ofReal (Real.sqrt d / βbar * |γ - γ'|) := by
  have habs : |γ - γ'| = γ' - γ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [habs]
  unfold hausdorffDist2
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨x, Q_mono P z hle hx, rfl⟩, ?_⟩
    rw [edist_self]; exact bot_le
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hd⟩ := approx P z w0 hw0 βbar γ γ' hβ hγ hle x hx
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [edist_dist, dist_toLp_eq]
    exact ENNReal.ofReal_le_ofReal hd

end CoupledMinMaxHardness.EXD2

open CoupledMinMaxHardness CoupledMinMaxHardness.EXD2 in
theorem solution {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L)
    (z : Fin d → ℝ) (hz : z ∈ cube d) (βbar : ℝ) (hβ : 0 < βbar) :
    ∀ γ γ' : ℝ, βbar ≤ γ → βbar ≤ γ' →
      hausdorffDist2 (P.Q γ z) (P.Q γ' z) ≤ ENNReal.ofReal (Real.sqrt d / βbar * |γ - γ'|) := by
  intro γ γ' hγ hγ'
  obtain ⟨w0, hw0⟩ := hP.2.2.2 z hz
  rcases le_total γ γ' with hle | hle
  · exact oneSide P z w0 hw0 βbar γ γ' hβ hγ hle
  · rw [hausdorffDist2, Metric.hausdorffEDist_comm, ← hausdorffDist2, abs_sub_comm]
    exact oneSide P z w0 hw0 βbar γ' γ hβ hγ' hle
