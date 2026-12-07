-- Prove2me | solution 1 for SLQSolv.OpenNotClosed.u_eps_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:25:09.974567+00:00
-- url     : https://prove2.me/submissions/fc6ded37-4064-4b84-a258-0bd27e7e6321

import Mathlib
import Definitions.hex_23.hex_fc.Def_SLQSolv_OpenNotClosed_Examples

open MeasureTheory Set Filter Topology
open scoped NNReal Matrix

namespace SLQSolv.OpenNotClosed

lemma thetaOf_addR_ex71 {Ω : Type*} (ε : ℝ) (hε : 0 < ε)
    (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0) (hp : 0 ≤ P s 0 0) :
    thetaOf ((ex71 (Ω := Ω)).addR ε) P s
      = -(P s 0 0 / ε) • (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) := by
  set p := P s 0 0
  have hK : gainK ((ex71 (Ω := Ω)).addR ε) P s = !![p; p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gainK, Data.addR, ex71, Matrix.mul_apply, p]
  have hS : sigmaR ((ex71 (Ω := Ω)).addR ε) P s = !![ε + p, -p; -p, ε + p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaR, Data.addR, ex71, Matrix.mul_apply, p]
  have hdet : IsUnit (!![ε + p, -p; -p, ε + p] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    nlinarith
  have hmul : (!![ε + p, -p; -p, ε + p] : Matrix (Fin 2) (Fin 2) ℝ) * ((p / ε) • (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ))
      = !![p; p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring
  unfold thetaOf
  rw [hK, hS, ← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hdet, neg_smul]

end SLQSolv.OpenNotClosed

open SLQSolv.OpenNotClosed in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (Bs : Basis Ω) (t : ℝ≥0) (ht : t < 1)
    (x : Fin 1 → ℝ) :
    let Pε : ℝ → ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun ε s => !![ε / (ε + 2 - 2 * (s : ℝ))]
    let Xε : ℝ → ℝ≥0 → Ω → Fin 1 → ℝ := fun ε s _ =>
      ![((ε + 2 - 2 * ((max s t : ℝ≥0) : ℝ)) / (ε + 2 - 2 * (t : ℝ))) * x 0]
    let uε : ℝ → ℝ≥0 → Ω → Fin 2 → ℝ := fun ε s ω =>
      thetaOf ((ex71 (Ω := Ω)).addR ε) (Pε ε) s *ᵥ Xε ε s ω
    let ustar : ℝ≥0 → Ω → Fin 2 → ℝ := fun _ _ =>
      ![-(x 0) / (2 - 2 * (t : ℝ)), -(x 0) / (2 - 2 * (t : ℝ))]
    Tendsto (fun ε : ℝ => sqNorm Bs (ex71 (Ω := Ω)) t (fun s ω => uε ε s ω - ustar s ω))
      (𝓝[>] 0) (𝓝 0) := by
  intro Pε Xε uε ustar
  have := Bs.prob
  have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := t.2
  set c : ℝ → ℝ := fun ε => -(x 0) / (ε + 2 - 2 * (t : ℝ)) + x 0 / (2 - 2 * (t : ℝ)) with hc
  have key : ∀ ε : ℝ, 0 < ε →
      sqNorm Bs (ex71 (Ω := Ω)) t (fun s ω => uε ε s ω - ustar s ω)
        = (1 - (t : ℝ)) * (2 * c ε ^ 2) := by
    intro ε hε
    have hpt : ∀ s : ℝ, s ∈ Icc (t : ℝ) 1 → ∀ ω,
        (uε ε s.toNNReal ω - ustar s.toNNReal ω) ⬝ᵥ (uε ε s.toNNReal ω - ustar s.toNNReal ω)
          = 2 * c ε ^ 2 := by
      intro s hs ω
      have hs0 : 0 ≤ s := ht0.trans hs.1
      have hsn : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs0
      have hmax : ((max s.toNNReal t : ℝ≥0) : ℝ) = s := by
        rw [NNReal.coe_max, hsn]; exact max_eq_left hs.1
      have hden : 0 < ε + 2 - 2 * s := by linarith [hs.2]
      have hdt : 0 < ε + 2 - 2 * (t : ℝ) := by linarith
      have hp : 0 ≤ Pε ε s.toNNReal 0 0 := by
        simp only [Pε, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, hsn]
        exact div_nonneg hε.le hden.le
      have hu : uε ε s.toNNReal ω = ![-(x 0) / (ε + 2 - 2 * (t : ℝ)),
          -(x 0) / (ε + 2 - 2 * (t : ℝ))] := by
        simp only [uε]
        rw [thetaOf_addR_ex71 ε hε _ _ hp]
        simp only [Xε, Pε, hmax, hsn]
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct] <;> field_simp
      rw [hu]
      simp only [ustar, hc, dotProduct, Fin.sum_univ_two]
      simp
      ring
    unfold sqNorm
    have hT : (ex71 (Ω := Ω)).T = 1 := rfl
    rw [hT]
    have hin : ∀ ω, ∫ s in Icc (t : ℝ) ((1 : ℝ≥0) : ℝ),
        (uε ε s.toNNReal ω - ustar s.toNNReal ω) ⬝ᵥ (uε ε s.toNNReal ω - ustar s.toNNReal ω)
          = (1 - (t : ℝ)) * (2 * c ε ^ 2) := by
      intro ω
      rw [NNReal.coe_one, setIntegral_congr_fun measurableSet_Icc (fun s hs => hpt s hs ω)]
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    simp_rw [hin]
    rw [integral_const, probReal_univ, one_smul]
  have hlim : Tendsto (fun ε : ℝ => (1 - (t : ℝ)) * (2 * c ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ => (1 - (t : ℝ)) * (2 * c ε ^ 2)) 0 := by
      have : (0 : ℝ) + 2 - 2 * (t : ℝ) ≠ 0 := by linarith
      simp only [hc]
      fun_prop (disch := assumption)
    have h0 : (1 - (t : ℝ)) * (2 * c 0 ^ 2) = 0 := by simp only [hc]; ring
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (key ε hε).symm
