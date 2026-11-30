-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.eventually_trial_form_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:07.685293+00:00
-- url     : https://prove2.me/submissions/ffdb0a44-b974-47d4-97ce-cff31dd09675

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_97.hex_c8.Thm_PolyaBridge_CoreMinmax_synthesis_injective
public import Theorems.hex_25.hex_aa.Thm_PolyaBridge_CoreMinmax_form_diagonal_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J) {n : ℕ}
    (u : Fin n → V) (hu : LinearIndependent ℝ u) {A C : ℝ} (hAC : A < C)
    (hA : ∀ c : Fin n → ℝ,
      B (synthesis u c) (synthesis u c) ≤ A * ‖J (synthesis u c)‖ ^ 2) :
    ∀ᶠ v : Fin n → V in 𝓝 u, ∀ c : Fin n → ℝ,
      B (synthesis v c) (synthesis v c) ≤ C * ‖J (synthesis v c)‖ ^ 2 := by
  classical
  have hSphere : ∀ᶠ v : Fin n → V in 𝓝 u,
      ∀ c ∈ Metric.sphere (0 : Fin n → ℝ) 1,
        B (synthesis v c) (synthesis v c) < C * ‖J (synthesis v c)‖ ^ 2 := by
    apply (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    intro c hc
    have hcNorm : ‖c‖ = 1 := by simpa using hc
    have hc0 : c ≠ 0 := by
      intro hc0
      simp [hc0] at hcNorm
    have huc0 : synthesis u c ≠ 0 := by
      intro hz
      exact hc0 ((synthesis_injective hu) (by simpa using hz))
    have hJuc0 : J (synthesis u c) ≠ 0 := by
      intro hz
      exact huc0 (hJ (by simpa using hz))
    have hMassPos : 0 < ‖J (synthesis u c)‖ ^ 2 := by positivity
    have hStrict : B (synthesis u c) (synthesis u c) <
        C * ‖J (synthesis u c)‖ ^ 2 :=
      (hA c).trans_lt (mul_lt_mul_of_pos_right hAC hMassPos)
    have hEnergyCont : Continuous (fun p : (Fin n → V) × (Fin n → ℝ) =>
        B (synthesis p.1 p.2) (synthesis p.1 p.2)) := by
      simp only [synthesis_apply]
      fun_prop
    have hMassCont : Continuous (fun p : (Fin n → V) × (Fin n → ℝ) =>
        C * ‖J (synthesis p.1 p.2)‖ ^ 2) := by
      simp only [synthesis_apply]
      fun_prop
    exact (isOpen_lt hEnergyCont hMassCont).mem_nhds hStrict
  filter_upwards [hSphere] with v hv c
  by_cases hc0 : c = 0
  · simp [hc0]
  have hcPos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let d : Fin n → ℝ := ‖c‖⁻¹ • c
  have hdSphere : d ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [d, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hcPos.ne']
  have hd := hv d hdSphere
  have hSynth : synthesis v d = ‖c‖⁻¹ • synthesis v c := by
    exact (synthesis v).map_smul ‖c‖⁻¹ c
  rw [hSynth, form_diagonal_smul, J.map_smul] at hd
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow] at hd
  have hd' : (‖c‖⁻¹) ^ 2 * B (synthesis v c) (synthesis v c) <
      (‖c‖⁻¹) ^ 2 * (C * ‖J (synthesis v c)‖ ^ 2) := by
    simpa only [mul_assoc, mul_left_comm] using hd
  exact ((mul_lt_mul_iff_right₀ (by positivity : 0 < (‖c‖⁻¹) ^ 2)).mp hd').le
end PolyaBridge.CoreMinmax
