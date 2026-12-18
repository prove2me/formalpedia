-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_D_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:57:43.002326+00:00
-- url     : https://prove2.me/submissions/95782c17-857d-426e-a6f2-564bf5368270

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSH

theorem nrm_eq {d : ℕ} (u : Fin d → ℝ) :
    nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [sq_abs]

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm_add_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_sub_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem nrm_neg {d : ℕ} (u : Fin d → ℝ) : nrm (-u) = nrm u := by
  unfold nrm; simp

theorem nrm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) = nrm (v - u) := by
  rw [← neg_sub, nrm_neg]

theorem nrm_smul {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : nrm (a • u) = |a| * nrm u := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_nrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm u := by
  unfold nrm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem nrm_eq_zero {d : ℕ} (u : Fin d → ℝ) (h : nrm u = 0) : u = 0 := by
  rw [nrm_eq, norm_eq_zero] at h
  have := congrArg (WithLp.ofLp) h
  simpa using this

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nrm_cube_sub_le {d : ℕ} (u v : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (u - v) ≤ Real.sqrt d := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  have : ∀ i, (u - v) i ^ 2 ≤ 1 := by
    intro i
    have b1 := hu.1 i; have b2 := hu.2 i; have b3 := hv.1 i; have b4 := hv.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
    simp only [Pi.sub_apply]; nlinarith
  calc ∑ i, (u - v) i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

end CoupledMinMaxHardness.MSH


open scoped Matrix

namespace CoupledMinMaxHardness.MSD6
open CoupledMinMaxHardness.MSH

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

end CoupledMinMaxHardness.MSD6

open CoupledMinMaxHardness CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSD6 in
theorem solution {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L)
    (z : Fin d → ℝ) (hz : z ∈ cube d) (hF : nrm (P.F z) ≤ Real.sqrt d)
    (ν β : ℝ) (hν : 0 < ν) (hβ : 0 < β) :
    sInf ((fun w => dot (P.F z) w) '' P.Q ν z) ≤
      sInf ((fun w => dot (P.F z) w) '' P.Q (ν + β) z) + d * β / ν := by
  obtain ⟨w0, hw0⟩ := hP.2.2.2 z hz
  have hw0' : w0 ∈ P.Q (ν + β) z := ⟨hw0.1, fun i => (hw0.2 i).trans (by linarith)⟩
  -- lower bound for the image of Q^ν
  have hbdd : BddBelow ((fun w => dot (P.F z) w) '' P.Q ν z) := by
    refine ⟨-(nrm (P.F z) * Real.sqrt d), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := abs_dot_le (P.F z) v
    have h2 : nrm v ≤ Real.sqrt d := by
      have := nrm_cube_sub_le v 0 hv.1 ⟨le_refl _, zero_le_one⟩
      simpa using this
    have h3 := mul_le_mul_of_nonneg_left h2 (nrm_nonneg (P.F z))
    simp only
    linarith [neg_abs_le (dot (P.F z) v)]
  have key : ∀ w ∈ P.Q (ν + β) z,
      sInf ((fun w => dot (P.F z) w) '' P.Q ν z) - d * β / ν ≤ dot (P.F z) w := by
    intro w hw
    obtain ⟨v, hv, hd⟩ := approx P z w0 hw0 ν ν (ν + β) hν le_rfl (by linarith) w hw
    have hinf : sInf ((fun w => dot (P.F z) w) '' P.Q ν z) ≤ dot (P.F z) v :=
      csInf_le hbdd ⟨v, hv, rfl⟩
    have hsplit : dot (P.F z) v = dot (P.F z) w - dot (P.F z) (w - v) := by
      unfold dot; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.sub_apply]; ring
    have hcs := abs_dot_le (P.F z) (w - v)
    have hprod : nrm (P.F z) * nrm (w - v) ≤ Real.sqrt d * (Real.sqrt d / ν * (ν + β - ν)) :=
      mul_le_mul hF hd (nrm_nonneg _) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt d * (Real.sqrt d / ν * (ν + β - ν)) = d * β / ν := by
      rw [← mul_assoc, mul_div_assoc', Real.mul_self_sqrt (Nat.cast_nonneg d)]; ring
    linarith [neg_abs_le (dot (P.F z) (w - v))]
  have hne : ((fun w => dot (P.F z) w) '' P.Q (ν + β) z).Nonempty := ⟨_, w0, hw0', rfl⟩
  have := le_csInf hne (by rintro _ ⟨w, hw, rfl⟩; exact key w hw)
  linarith
