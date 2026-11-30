-- Prove2me | solution 1 for minmax_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:03.573045+00:00
-- url     : https://prove2.me/submissions/0b7bb305-07bc-4510-850b-efd1eec0582f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_48.hex_56.Thm_key_lower
public import Theorems.hex_15.hex_17.Thm_exists_orth_test

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {n m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (hpos : ∀ i < m, 0 < μ i)
    (hmax : ∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) →
      ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2)
    (hstop : m < n → ∀ x, (∀ l < m, ⟪e l, x⟫_ℝ = 0) → ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hfin : minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j < ⊤) :
    j ≤ m ∧ ENNReal.ofReal (1 / μ (j - 1)) ≤
      minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j := by
  -- if `m < j`, no `j`-dimensional space of test functions exists
  have hjm : j ≤ m := by
    by_contra hlt
    push_neg at hlt
    apply (lt_top_iff_ne_top.1 hfin)
    unfold minmax
    refine iInf_eq_top.2 fun V => iInf_eq_top.2 fun hV => iInf_eq_top.2 fun hVj => ?_
    exfalso
    obtain ⟨ψ, hψV, hψ0, horth⟩ := exists_orth_test hw hV hVj hlt e
    obtain ⟨-, -, hkey, hpos'⟩ := key_lower hw (hV hψV)
    have h0 := hstop (lt_of_lt_of_le hlt hjn) _ horth
    have hE : 0 ≤ ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
    have := hpos' hψ0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hE, pow_pos this 4]
  refine ⟨hjm, ?_⟩
  have hμ := hpos (j - 1) (by omega)
  unfold minmax
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hVj => ?_
  obtain ⟨ψ, hψV, hψ0, horth⟩ := exists_orth_test hw hV hVj (show j - 1 < j by omega) e
  obtain ⟨hM, hE, hkey, hpos'⟩ := key_lower hw (hV hψV)
  refine le_trans ?_ (le_iSup_of_le ψ (le_iSup_of_le hψV
    (le_iSup (fun _ : ψ ≠ 0 => wRayleigh (fun η => a η ^ 2) ψ) hψ0)))
  have hT := hmax (j - 1) (by omega) _ horth
  set N := ‖weightLp hw (hV hψV)‖
  set E := ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2
  have hN := hpos' hψ0
  have hE0 : 0 ≤ E := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hNE : N ^ 2 ≤ μ (j - 1) * E := by
    have h1 : N ^ 4 ≤ μ (j - 1) * N ^ 2 * E :=
      hkey.trans (mul_le_mul_of_nonneg_right hT hE0)
    have h2 : 0 < N ^ 2 := by positivity
    nlinarith
  unfold wRayleigh
  rw [hM, hE, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hμ (by positivity)]
  linarith
