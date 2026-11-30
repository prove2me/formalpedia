-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:36.985346+00:00
-- url     : https://prove2.me/submissions/284703cf-d39f-40e2-a6bd-abf2a8818fb0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne
import Theorems.hex_52.hex_61.Thm_PositivityTheory_Tls2_Ming3_LawX_rpow_product_eq_one
import Theorems.hex_c6.hex_8e.Thm_PositivityTheory_Tls2_Ming3_LawX_integral_om
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_a7.hex_2b.Thm_GlobalTheory_SmGL_deltaHalf_two
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_a2.hex_37.Thm_GlobalTheory_SmGL_val_absPow_ofReal
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_SplitWeil_Model_om_one
import Theorems.hex_74.hex_ec.Thm_GlobalTheory_SplitWeil_om_mem_SB
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_SplitWeil_om_one
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3
open PositivityTheory.Tls2.Ming3.LawX
namespace PositivityTheory.Tls2.Ming3
theorem _root_.solution : BallSt → CovSt → LawSt := by
  intro hball hcov k _ _ _ _ _ _ ν hν r t μ V _ _ W _ _ σ π B hEq ev hG p w
  set a : GL (Fin r) k := leviProj k (two (stdSum (rfl : r + t = r + t))) p false with ha
  set d : GL (Fin t) k := leviProj k (two (stdSum (rfl : r + t = r + t))) p true with hd
  set e := GlobalTheory.GodementJacquet.eMat k r t with he
  refine ((hG _ _).1 ?_).symm
  obtain ⟨c₀, hc₀⟩ := (hG w (ev w)).2 rfl
  have hfe : ((p : GL (Fin (r + t)) k)⁻¹ : GL (Fin (r + t)) k).val * e * a.val = e := by
    rw [Matrix.mul_assoc, he, ha, ← GlobalTheory.GodementJacquet.parab_mul_eMat p, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  have hfc : Continuous fun y : Matrix (Fin (r + t)) (Fin r) k =>
      ((p : GL (Fin (r + t)) k)⁻¹ : GL (Fin (r + t)) k).val * y * a.val :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have he0 : e ∈ ballM c₀ e := fun i l => by simp
  have hU : (fun y : Matrix (Fin (r + t)) (Fin r) k =>
      ((p : GL (Fin (r + t)) k)⁻¹ : GL (Fin (r + t)) k).val * y * a.val) ⁻¹' ballM c₀ e ∈ nhds e := by
    refine hfc.continuousAt.preimage_mem_nhds ?_
    rw [hfe]
    exact ((hball k (r + t) r).1 c₀ e).1.mem_nhds he0
  obtain ⟨c, -, hc⟩ := (hball k (r + t) r).2.1 e _ hU
  refine ⟨c, fun Φ' hΦ' => ?_⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : SB (Matrix (Fin (r + t)) (Fin r) k),
      Φ.1 = om μ a⁻¹ ((p : GL (Fin (r + t)) k)⁻¹) Φ'.1 :=
    ⟨⟨_, om_mem_SB μ _ _ Φ'.2⟩, rfl⟩
  have hΦΦ' : (Φ' : Matrix (Fin (r + t)) (Fin r) k → ℂ) = om μ a (p : GL (Fin (r + t)) k) Φ.1 := by
    show Φ'.1 = _
    rw [hΦdef, ← om_mul, mul_inv_cancel, mul_inv_cancel, om_one]
  have hsupp : ∀ x, Φ.1 x ≠ 0 → x ∈ ballM c₀ e := by
    intro x hx
    rw [hΦdef] at hx
    simp only [om, inv_inv] at hx
    have hy := hΦ' _ (right_ne_zero_of_mul hx)
    have h2 := hc hy
    simp only [Set.mem_preimage] at h2
    have h3 : ((p : GL (Fin (r + t)) k)⁻¹ : GL (Fin (r + t)) k).val *
        ((p : GL (Fin (r + t)) k).val * x * (a⁻¹ : GL (Fin r) k).val) * a.val = x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one]
    rwa [h3] at h2
  have h1 := hEq a (p : GL (Fin (r + t)) k) Φ Φ' hΦΦ' w
  rw [h1, hc₀ Φ hsupp, map_smul, smul_smul]
  congr 1
  show _ = (∫ x, Φ'.1 x ∂volM ν (Fin (r + t)) (Fin r)) * _
  rw [show Φ'.1 = om μ a (p : GL (Fin (r + t)) k) Φ.1 from hΦΦ', integral_om hcov ν hν μ a _ Φ.1]
  have hl : leviProj k (two (stdSum (rfl : r + t = r + t))) p = leviTwo k (Fin r) (Fin t) (a, d) := by
    funext x
    cases x <;> rfl
  have hdet : Matrix.GeneralLinearGroup.det (p : GL (Fin (r + t)) k) =
      Matrix.GeneralLinearGroup.det a * Matrix.GeneralLinearGroup.det d := by
    rw [det_parab, Fintype.prod_bool, mul_comm]
  have e1 : (absPow k ((t : ℂ) / 2) (Matrix.GeneralLinearGroup.det a) : ℂ) =
      ((nabs k (Matrix.GeneralLinearGroup.det a) ^ ((t : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((t : ℂ) / 2) = (((t : ℝ) / 2 : ℝ) : ℂ) by simp]
    exact val_absPow_ofReal k _ _
  have e2 : (absPow k (-(r : ℂ) / 2) (Matrix.GeneralLinearGroup.det d) : ℂ) =
      ((nabs k (Matrix.GeneralLinearGroup.det d) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (-(r : ℂ) / 2) = ((-(r : ℝ) / 2 : ℝ) : ℂ) by simp]
    exact val_absPow_ofReal k _ _
  have hR := rpow_product_eq_one (nabs_pos' k (Matrix.GeneralLinearGroup.det a))
    (nabs_pos' k (Matrix.GeneralLinearGroup.det d)) (r : ℝ) (t : ℝ)
  have hR' := congrArg (fun x : ℝ => (x : ℂ)) hR
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hR'
  have hn : (μ (Matrix.GeneralLinearGroup.det a) : ℂ) ≠ 0 := Units.ne_zero _
  have hn2 : (μ (Matrix.GeneralLinearGroup.det d) : ℂ) ≠ 0 := Units.ne_zero _
  rw [hl, deltaHalf_two]
  simp only [Units.val_mul, e1, e2, hdet, map_mul, nabs_mul', Fintype.card_fin, Nat.cast_add,
    Units.val_inv_eq_inv_val, mul_inv]
  have hinv := mul_inv_cancel₀ hn
  have hinv2 := mul_inv_cancel₀ hn2
  generalize (μ (Matrix.GeneralLinearGroup.det a) : ℂ) = a' at *
  generalize (μ (Matrix.GeneralLinearGroup.det d) : ℂ) = d' at *
  generalize ∫ x, Φ.1 x ∂volM ν (Fin (r + t)) (Fin r) = I at *
  set x1 : ℂ := ((nabs k (Matrix.GeneralLinearGroup.det a) ^ (-((r : ℝ) + (t : ℝ)) / 2) : ℝ) : ℂ)
  set x2 : ℂ := (((nabs k (Matrix.GeneralLinearGroup.det a) * nabs k (Matrix.GeneralLinearGroup.det d)) ^
    ((r : ℝ) / 2) : ℝ) : ℂ)
  set x3 : ℂ := ((nabs k (Matrix.GeneralLinearGroup.det a) ^ ((t : ℝ) / 2) : ℝ) : ℂ)
  set x4 : ℂ := ((nabs k (Matrix.GeneralLinearGroup.det d) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)
  linear_combination (-I) * hR' + (-I * x1 * x2 * x3 * x4 * d' * d'⁻¹) * hinv + (-I * x1 * x2 * x3 * x4) * hinv2
end PositivityTheory.Tls2.Ming3
