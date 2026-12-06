-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.SmoothIntegrals.mem_Sm_conv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:26:03.150351+00:00
-- url     : https://prove2.me/submissions/161c8bd6-cfe2-4eb4-acaa-092c587ae2cf

import Definitions.hex_f1.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothA
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Theorems.hex_59.hex_27.Thm_P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_infGL__ebf050c12ee7
import Theorems.hex_09.hex_4c.Thm_P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_val_mem_GLs__b9bf7a960cd2
import Theorems.hex_87.hex_af.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_chart_eq
import Theorems.hex_bc.hex_f1.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_contDiffOn_integral
import Theorems.hex_67.hex_f6.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_contDiffOn_kerQ
import Theorems.hex_30.hex_25.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuousOn_uOf
import Theorems.hex_98.hex_31.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_gI
import Theorems.hex_a3.hex_86.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_isOpen_Wset
import Theorems.hex_1c.hex_47.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_xv_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
end GlobalTheory.CuspRep
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Metric Set
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
variable {T : Type} [TopologicalSpace T] [Group T] [IsTopologicalGroup T] [T2Space T] [MeasurableSpace T]
  [BorelSpace T]
theorem solution (μ : Measure T) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (ι : GA E n →* T) (hι : Continuous ι) (ρ : T → GA E n) (hρ : Continuous ρ)
    (hρι : ∀ h w, ρ (ι h * w) = h * ρ w)
    (κ : InfinitePlace E → Mat n → ℂ) (hκ : ∀ v, ContDiffOn ℝ ∞ (κ v) (GLs n))
    (C : T → ℂ) (hC : Continuous C) (hCι : ∀ u w, C (ι (infGL E n u) * w) = C w)
    (F : T → ℂ) (hF : Continuous F) (Φ : T → ℂ) (hΦ : ∀ w, Φ w = (∏ v, κ v (gI v (ρ w)).val) * C w)
    (hΦc : HasCompactSupport Φ) (t₀ : T) :
    (fun x' => ∫ y, Φ y * F (t₀ * ι x' * y) ∂μ) ∈ Sm E n := by
  refine fun g => ?_
  let p : T → (InfinitePlace E → Mat n) × ℂ := fun y =>
    (fun v => (gI v (ρ ((t₀ * ι g)⁻¹ * y))).val, C ((t₀ * ι g)⁻¹ * y) * F y)
  have hp : Continuous p := by
    have hl : Continuous fun y : T => (t₀ * ι g)⁻¹ * y := continuous_const.mul continuous_id
    exact (continuous_pi fun v => Units.continuous_val.comp ((continuous_gI v).comp (hρ.comp hl))).prodMk
      ((hC.comp hl).mul hF)
  have hpW : ∀ y, p y ∈ Wset E n := fun y => ⟨fun v _ => val_mem_GLs₀ _, trivial⟩
  have key : ∀ x ∈ invSet E n, ∀ y,
      kerQ κ (x, p y) = Φ ((ι (infGL E n (uOf x)))⁻¹ * ((t₀ * ι g)⁻¹ * y)) * F y := by
    intro x hx y
    rw [hΦ, ← map_inv ι, ← map_inv (infGL E n), hρι, hCι, mul_assoc]
    show (∏ v, κ v ((xv v x)⁻¹ * (gI v (ρ ((t₀ * ι g)⁻¹ * y))).val)) * (C ((t₀ * ι g)⁻¹ * y) * F y) = _
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul, map_inv, map_inv, Units.val_mul, Matrix.coe_units_inv, xv_eq hx v]
  have hsupp : ∀ x ∈ invSet E n, ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ y ∉ K, kerQ κ (x', p y) = 0 := by
    intro x₀ hx₀
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_invSet x₀ hx₀
    have hS : closedBall x₀ (r / 2) ⊆ invSet E n := (closedBall_subset_ball (half_lt_self hr)).trans hrU
    let L : Lie E n × T → T := fun q => t₀ * ι g * ι (infGL E n (uOf q.1)) * q.2
    refine ⟨L '' (closedBall x₀ (r / 2) ×ˢ tsupport Φ),
      ((isCompact_closedBall x₀ (r / 2)).prod hΦc).image_of_continuousOn ?_, ?_⟩
    · have hu : ContinuousOn (fun q : Lie E n × T => ι (infGL E n (uOf q.1))) (closedBall x₀ (r / 2) ×ˢ tsupport Φ) :=
        (hι.comp continuous_infGL₀).comp_continuousOn
          (continuousOn_uOf.comp continuous_fst.continuousOn fun q hq => hS hq.1)
      exact (continuousOn_const.mul hu).mul continuous_snd.continuousOn
    · filter_upwards [closedBall_mem_nhds x₀ (half_pos hr)] with x' hx' y hy
      rw [key x' (hS hx') y]
      have hw : (ι (infGL E n (uOf x')))⁻¹ * ((t₀ * ι g)⁻¹ * y) ∉ tsupport Φ := by
        intro hw
        apply hy
        refine ⟨(x', _), ⟨hx', hw⟩, ?_⟩
        simp only [L, mul_assoc, mul_inv_rev, mul_inv_cancel_left]
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  refine (contDiffOn_integral (μ := μ) isOpen_invSet isOpen_Wset hp hpW (contDiffOn_kerQ hκ) hsupp).congr ?_
  intro x hx
  rw [chart_eq hx]
  have h2 := integral_mul_left_eq_self (μ := μ)
    (fun y => Φ ((t₀ * ι (g * infGL E n (uOf x)))⁻¹ * y) * F y) (t₀ * ι (g * infGL E n (uOf x)))
  simp only [inv_mul_cancel_left] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [key x hx y]
  simp only [map_mul, mul_inv_rev, mul_assoc]
