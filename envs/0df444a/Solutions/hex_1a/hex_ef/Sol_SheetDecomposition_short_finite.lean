-- Prove2me | solution 1 for SheetDecomposition.short_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:03.458469+00:00
-- url     : https://prove2.me/submissions/758c9769-1f05-4055-a893-120c2214d231

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_87.hex_6f.Thm_SheetDecomposition_periods_li
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_40.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_left__fdf0f926b8ae
import Theorems.hex_cb.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_smul_right__968ecee047ea
import Theorems.hex_e7.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_real_smul_eq__9392ecb468bc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution {X : Type} [TopologicalSpace X] (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (hH : Continuous fun x => (R x).Hm) (x₀ : X) (C : ℝ) :
    ∃ S : Set Λ, S.Finite ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, reForm (R x) v v ≤ C → v ∈ S := by
  have := (R x₀).free
  have := (R x₀).fin
  let b := Module.finBasisOfFinrankEq ℤ Λ (R x₀).rank
  let T : X → (Fin (2 * g) → ℝ) → Fin g → ℂ := fun x a => ∑ i, a i • (R x).P (b i)
  let Q : X × (Fin (2 * g) → ℝ) → ℝ := fun p => ((R p.1).ip (T p.1 p.2) (T p.1 p.2)).re
  have hT : Continuous fun p : X × (Fin (2 * g) → ℝ) => T p.1 p.2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).smul ((hP _).comp continuous_fst)
  have hQ : Continuous Q :=
    Complex.continuous_re.comp (hT.dotProduct ((hH.comp continuous_fst).matrix_mulVec hT.star))
  have hom : ∀ x (r : ℝ) a, Q (x, r • a) = r ^ 2 * Q (x, a) := fun x r a => by
    have : T x (r • a) = (r : ℂ) • T x a := by
      rw [← PeriodIso.real_smul_eq']
      simp only [T, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Q, this, PeriodIso.ip_smul_left', PeriodIso.ip_smul_right', Complex.star_def, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    ring
  have hK : IsCompact (Metric.sphere (0 : Fin (2 * g) → ℝ) 1) := isCompact_sphere _ _
  obtain ⟨c, hc, hc'⟩ := hK.exists_forall_le' (f := fun a => Q (x₀, a)) (a := 0)
    (hQ.comp (continuous_const.prodMk continuous_id)).continuousOn (fun a ha => (R x₀).pos _ fun h => by
      have h0 : a = 0 := funext (Fintype.linearIndependent_iff.1 (periods_li (R x₀) b) a h)
      simp [h0] at ha)
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ a ∈ Metric.sphere (0 : Fin (2 * g) → ℝ) 1, c / 2 < Q (x, a) := by
    apply hK.eventually_forall_of_forall_eventually
    intro a ha
    exact (isOpen_lt continuous_const hQ).mem_nhds (lt_of_lt_of_le (by linarith) (hc' a ha))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / c + 1)
  refine ⟨b.equivFun ⁻¹' {f | ∀ i, f i ∈ Set.Icc (-(N : ℤ)) N},
    (Set.Finite.pi' fun _ => Set.finite_Icc _ _).preimage b.equivFun.injective.injOn, ?_⟩
  filter_upwards [hev] with x hx v hv i
  let a : Fin (2 * g) → ℝ := fun i => (b.equivFun v i : ℝ)
  have hTa : T x a = (R x).P v := by
    conv_rhs => rw [← b.sum_equivFun v]
    simp only [T, a, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hQa : Q (x, a) ≤ C := by
    simp only [Q, hTa]
    exact hv
  have hn : ‖a‖ ≤ N := by
    by_contra hlt
    push Not at hlt
    have hn : 0 < ‖a‖ := lt_of_le_of_lt (Nat.cast_nonneg N) hlt
    have h1 := hx (‖a‖⁻¹ • a) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have h2 : Q (x, a) = ‖a‖ ^ 2 * Q (x, ‖a‖⁻¹ • a) := by
      rw [← hom, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h3 : ‖a‖ ^ 2 * (c / 2) ≤ C := by
      refine le_trans ?_ hQa
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1.le (sq_nonneg _)
    have h4 : ‖a‖ ^ 2 ≤ 2 * C / c := by
      rw [le_div_iff₀ hc]
      linarith
    nlinarith
  have h5 : |a i| ≤ N := (norm_le_pi_norm a i).trans hn
  have h6 : |b.equivFun v i| ≤ (N : ℤ) := by
    simp only [a] at h5
    exact_mod_cast h5
  exact abs_le.1 h6
end SheetDecomposition
