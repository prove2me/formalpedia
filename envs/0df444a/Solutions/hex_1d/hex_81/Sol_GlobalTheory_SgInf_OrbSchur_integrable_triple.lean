-- Prove2me | solution 1 for GlobalTheory.SgInf.OrbSchur.integrable_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:11:04.876174+00:00
-- url     : https://prove2.me/submissions/cee9403f-6832-464e-8b8a-29812bab5df0

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_99.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegularStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmul
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_SgInf_OrbSchur_isUnit_det
import Theorems.hex_c9.hex_76.Thm_GlobalTheory_SgInf_OrbSchur_continuous_of
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_SgInf_OrbSchur_haar_ae
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_SgInf_OrbSchur_aesm_of_continuousOn
import Theorems.hex_25.hex_92.Thm_GlobalTheory_SgInf_OrbSchur_continuous_rankOneOperator
import Theorems.hex_72.hex_f2.Thm_GlobalTheory_SgInf_OrbSchur_integrable_majorant
import Theorems.hex_5a.hex_67.Thm_GlobalTheory_SgInf_OrbSchur_continuousOn_coef
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_SgInf_OrbSchur_rpow_bound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_SgInf_BeForm_continuous_of
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_SgInf_mem_DD
import Theorems.hex_a5.hex_0c.Thm_GlobalTheory_SgInf_norm_rankOneInnerOperator
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_b6.hex_4c.Thm_GlobalTheory_T_besselOrbitOpNormIntegral_finite_on_compact_regular
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_T_bessel_constant_bounds_of_ge_two_n_pow_five
import Theorems.hex_81.hex_12.Thm_GlobalTheory_T_bessel_subgroups_closed_unitaryW_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbSchur
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace GlobalTheory.SgInf.OrbSchur
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {w : H} {a : ℝ} {μG : Measure (Mt k r)} {d : ℝ}
    (hstd : Std σ w a μG d) {z z' : Fin (2 * r + k + 1) → ℂ} {μS μS' : Measure (Mt k r)}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    (hS : IsHaarOn (Sset k r z) μS) (hS' : IsHaarOn (Sset k r z') μS')
    {f : Mat k r → Wp} {f' : Mat k r → Wq} (hf : ContinuousOn f (Sset k r z))
    (hf' : ContinuousOn f' (Sset k r z')) {M M' : ℝ} (hM : ∀ s ∈ Sset k r z, ‖f s‖ ≤ M)
    (hM' : ∀ s ∈ Sset k r z', ‖f' s‖ ≤ M') {w₀ w₀' : H} (hw₀ : w₀ ∈ DD σ w) (hw₀' : w₀' ∈ DD σ w)
    {γ : Mat k r} (hγ : γ ∈ Greg k r z z') :
    Integrable (fun q : (Mt k r × Mt k r) × Mt k r =>
      (coef σ w w₀ (Matrix.of q.1.1 * Matrix.of q.2) *
        star (coef σ w w₀' (Matrix.of q.1.2 * γ⁻¹ * Matrix.of q.2))) •
        rk1 (f (Matrix.of q.1.1)) (f' (Matrix.of q.1.2))) ((μS.prod μS').prod μG) := by
  obtain ⟨hk, hσ, -, hw, hμ, -, ha, hdec, -⟩ := hstd
  have := hμ.1
  have := hS.1
  have := hS'.1
  obtain ⟨hG, -, -, hSc, -⟩ := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z hz hT
  obtain ⟨-, -, -, hSc', -⟩ := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z' hz' hT'
  have hnum := (GlobalTheory.T.bessel_constant_bounds_of_ge_two_n_pow_five k r a hk ha).2
  set b : ℝ := 2 * ((2 * (r ^ 2 + r + 1) : ℕ) : ℝ) * (2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2) + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  have hn0 : 0 ≤ 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  obtain ⟨-, Φ, hΦ, hΦb⟩ := GlobalTheory.T.besselOrbitOpNormIntegral_finite_on_compact_regular k r z z' μS μS' b {γ} hz hz' hT hT' hS hS' (by linarith)
    isCompact_singleton (Set.singleton_subset_iff.2 hγ)
  have hγG : γ ∈ GG k r := hγ.1
  have hγi := hG.2.2.2.2 γ hγG
  have hwD : w ∈ DD σ w := by
    have := mem_DD σ w hG.2.2.1
    rwa [hσ.1.1] at this
  obtain ⟨C, hC⟩ := hdec w hwD w₀ hw₀
  obtain ⟨C', hC'⟩ := hdec w hwD w₀' hw₀'
  have hP1 : ∀ᵐ p ∂(μS.prod μS'), (Matrix.of p.1 : Mat k r) ∈ Sset k r z :=
    Measure.quasiMeasurePreserving_fst.ae (haar_ae hS)
  have hP2 : ∀ᵐ p ∂(μS.prod μS'), (Matrix.of p.2 : Mat k r) ∈ Sset k r z' :=
    Measure.quasiMeasurePreserving_snd.ae (haar_ae hS')
  have hK : ∀ᵐ q ∂((μS.prod μS').prod μG), q ∈ {q : (Mt k r × Mt k r) × Mt k r |
      ((Matrix.of q.1.1 : Mat k r) ∈ Sset k r z ∧ (Matrix.of q.1.2 : Mat k r) ∈ Sset k r z') ∧
        (Matrix.of q.2 : Mat k r) ∈ GG k r} :=
    (Measure.quasiMeasurePreserving_fst.ae (hP1.and hP2)).and
      (Measure.quasiMeasurePreserving_snd.ae (haar_ae hμ))
  have c1 : Continuous fun q : (Mt k r × Mt k r) × Mt k r => (Matrix.of q.1.1 : Mat k r) :=
    continuous_of.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun q : (Mt k r × Mt k r) × Mt k r => (Matrix.of q.1.2 : Mat k r) :=
    continuous_of.comp (continuous_snd.comp continuous_fst)
  have c3 : Continuous fun q : (Mt k r × Mt k r) × Mt k r => (Matrix.of q.2 : Mat k r) :=
    continuous_of.comp continuous_snd
  have hmaj := (integrable_majorant hG hμ (hP1.mono fun p hp => hSc.1 hp) hΦ (A := a - b)
    (by linarith)).const_mul (|C| * |C'| * (M * M'))
  have hcl : IsClosed {q : (Mt k r × Mt k r) × Mt k r |
      ((Matrix.of q.1.1 : Mat k r) ∈ Sset k r z ∧ (Matrix.of q.1.2 : Mat k r) ∈ Sset k r z') ∧
        (Matrix.of q.2 : Mat k r) ∈ GG k r} :=
    ((hSc.2.1.preimage c1).inter (hSc'.2.1.preimage c2)).inter (hG.2.1.preimage c3)
  refine hmaj.mono' (aesm_of_continuousOn hcl hK ?_) ?_
  · exact (((continuousOn_coef hσ w w₀).comp (c1.matrix_mul c3).continuousOn
        fun q hq => hG.2.2.2.1 _ (hSc.1 hq.1.1) _ hq.2).mul ((continuousOn_coef hσ w w₀').comp
        ((c2.matrix_mul continuous_const).matrix_mul c3).continuousOn
        fun q hq => hG.2.2.2.1 _ (hG.2.2.2.1 _ (hSc'.1 hq.1.2) _ hγi) _ hq.2).star).smul
      (continuous_rankOneOperator.comp_continuousOn ((hf.comp c1.continuousOn fun q hq => hq.1.1).prodMk
        (hf'.comp c2.continuousOn fun q hq => hq.1.2)))
  · filter_upwards [hK] with q hq
    obtain ⟨⟨hs, hs'⟩, hx⟩ := hq
    have hb1 := hΦb γ rfl q.1 hs hs'
    have e : (Matrix.of (act2 γ q.1) : Mat k r) = Matrix.of q.1.1 * γ * (Matrix.of q.1.2)⁻¹ := rfl
    rw [e] at hb1
    generalize (Matrix.of q.1.1 : Mat k r) = s at *
    generalize (Matrix.of q.1.2 : Mat k r) = s' at *
    generalize (Matrix.of q.2 : Mat k r) = x at *
    have hy := hG.2.2.2.1 _ (hSc.1 hs) _ hx
    have hy' := hG.2.2.2.1 _ (hG.2.2.2.1 _ (hSc'.1 hs') _ hγi) _ hx
    have hr := rpow_bound hG hy hy' hb0 (show b ≤ a by linarith)
    have e2 : s * x * (s' * γ⁻¹ * x)⁻¹ = s * γ * s'⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det hγG),
        Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det hx), Matrix.mul_assoc]
    rw [e2] at hr
    have p1 : 0 ≤ opn (s * x) ^ (-a) := Real.rpow_nonneg (opn_nonneg _) _
    have p2 : 0 ≤ opn (s' * γ⁻¹ * x) ^ (-a) := Real.rpow_nonneg (opn_nonneg _) _
    have p3 : 0 ≤ opn (s * x) ^ (-(a - b)) := Real.rpow_nonneg (opn_nonneg _) _
    have q1 : ‖coef σ w w₀ (s * x)‖ ≤ |C| * opn (s * x) ^ (-a) :=
      (hC _ hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p1)
    have q2 : ‖coef σ w w₀' (s' * γ⁻¹ * x)‖ ≤ |C'| * opn (s' * γ⁻¹ * x) ^ (-a) :=
      (hC' _ hy').trans (mul_le_mul_of_nonneg_right (le_abs_self _) p2)
    have m1 := hM s hs
    have m2 := hM' s' hs'
    have m3 : 0 ≤ M := (norm_nonneg _).trans m1
    have m4 : 0 ≤ M' := (norm_nonneg _).trans m2
    rw [norm_smul, norm_mul, norm_star, norm_rankOneInnerOperator]
    calc _ ≤ (|C| * opn (s * x) ^ (-a)) * (|C'| * opn (s' * γ⁻¹ * x) ^ (-a)) * (M * M') :=
          mul_le_mul (mul_le_mul q1 q2 (norm_nonneg _) ((norm_nonneg _).trans q1))
            (mul_le_mul m1 m2 (norm_nonneg _) m3) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg ((norm_nonneg _).trans q1) ((norm_nonneg _).trans q2))
      _ = |C| * |C'| * (M * M') * (opn (s * x) ^ (-a) * opn (s' * γ⁻¹ * x) ^ (-a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right hb1 p3))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg m3 m4))
end GlobalTheory.SgInf.OrbSchur
