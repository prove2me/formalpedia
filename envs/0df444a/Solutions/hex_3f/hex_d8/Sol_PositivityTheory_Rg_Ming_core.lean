-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:33.202149+00:00
-- url     : https://prove2.me/submissions/1e7446c0-809d-4ebc-91ea-fba188bac506

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_b5.hex_9f.Thm_PositivityTheory_Rg_Ming_CoreX_Mr_det
import Theorems.hex_d5.hex_5e.Thm_PositivityTheory_Rg_Ming_CoreX_exists_unif
import Theorems.hex_10.hex_5e.Thm_PositivityTheory_Rg_Ming_CoreX_ind_eq
import Theorems.hex_5a.hex_eb.Thm_PositivityTheory_Rg_Ming_CoreX_avg_zero
import Theorems.hex_55.hex_49.Thm_GlobalTheory_SplitWeil_Model_nabs_one
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_84.hex_db.Thm_GlobalTheory_SplitWeil_nabs_one
import Theorems.hex_74.hex_ec.Thm_GlobalTheory_SplitWeil_om_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
namespace PositivityTheory.Rg.Ming
theorem _root_.solution : BallSt → RkSt → CoreSt := by
  intro _ _ k _ _ _ _ n r μ V _ _ W _ _ σ π B j hjr hjn2 hμ hσ hE hvan c hc Φ hΦ
  classical
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  have hjn : j ≤ n := by omega
  have hjr' : j ≤ r := hjr.le
  obtain ⟨ϖ, hϖ1, hU, hnabs⟩ := PositivityTheory.Rg.Ming.CoreX.exists_unif (k := k)
  let L : 𝓀[k] → 𝒪[k] := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ z, IsLocalRing.residue 𝒪[k] (L z) = z := Function.surjInv_eq _
  have hA : 1 ≤ Fintype.card {l : Fin r // j ≤ l.val} :=
    Fintype.card_pos_iff.2 ⟨⟨⟨j, hjr⟩, le_rfl⟩⟩
  have hw : ((ϖ : k))⁻¹ ≠ 0 := by simp
  have hdet : ∀ ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k],
      (PositivityTheory.Rg.Ming.CoreX.Mr j (ϖ : k)⁻¹ (c : k) L ρ).det ≠ 0 := by
    intro ρ; rw [PositivityTheory.Rg.Ming.CoreX.Mr_det]; exact pow_ne_zero _ hw
  let g : (Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) → GL (Fin r) k := fun ρ =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet ρ)
  have hgv : ∀ ρ, ((g ρ : GL (Fin r) k) : Matrix (Fin r) (Fin r) k) = PositivityTheory.Rg.Ming.CoreX.Mr j (ϖ : k)⁻¹ (c : k) L ρ :=
    fun ρ => rfl
  let D : kˣ := ϖ⁻¹ ^ Fintype.card {l : Fin r // j ≤ l.val}
  have hgD : ∀ ρ, Matrix.GeneralLinearGroup.det (g ρ) = D := by
    intro ρ
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, PositivityTheory.Rg.Ming.CoreX.Mr_det]
    simp [D]
  let s : ℂ := (μ D : ℂ) * ((nabs k D ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  have hnD : nabs k D = (resCard k : ℝ) ^ Fintype.card {l : Fin r // j ≤ l.val} := by
    have e1 : nabs k D = (nabs k ϖ)⁻¹ ^ Fintype.card {l : Fin r // j ≤ l.val} := by simp [D, nabs]
    rw [e1, hnabs, inv_inv]
  have hqr : (resCard k : ℝ) = Fintype.card 𝓀[k] := by rw [resCard, Nat.card_eq_fintype_card]
  have hq1 : 1 < Fintype.card 𝓀[k] := Fintype.one_lt_card
  have hns : ‖s‖ = ((Fintype.card 𝓀[k] : ℝ) ^ Fintype.card {l : Fin r // j ≤ l.val}) ^ ((n : ℝ) / 2) := by
    simp only [s, norm_mul, hμ D, one_mul]
    rw [hnD, hqr, Complex.norm_of_nonneg (by positivity)]
  have hs0 : s ≠ 0 := by
    intro h
    have : ‖s‖ = 0 := by rw [h, norm_zero]
    rw [hns] at this
    have hpos : (0 : ℝ) < ((Fintype.card 𝓀[k] : ℝ) ^ Fintype.card {l : Fin r // j ≤ l.val}) ^ ((n : ℝ) / 2) := by
      positivity
    linarith
  have hcard : (Fintype.card (Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) : ℝ) < ‖s‖ := by
    rw [hns, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    push_cast
    have hQ : (1 : ℝ) < (Fintype.card 𝓀[k] : ℝ) ^ Fintype.card {l : Fin r // j ≤ l.val} :=
      one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hQ (by
      rw [lt_div_iff₀ two_pos]; exact_mod_cast (by omega : j * 2 < n))
  have hom : ∀ ρ (f : Matrix (Fin n) (Fin r) k → ℂ) x,
      om μ (g ρ) 1 f x = s * f (x * PositivityTheory.Rg.Ming.CoreX.Mr j (ϖ : k)⁻¹ (c : k) L ρ) := by
    intro ρ f x
    simp only [om, hgD, map_one, inv_one, Units.val_one, GlobalTheory.SplitWeil.Model.nabs_one, Real.one_rpow,
      Complex.ofReal_one, mul_one, Matrix.one_mul, Fintype.card_fin, hgv, s]
  let Φρ : (Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) → SB (Matrix (Fin n) (Fin r) k) := fun ρ =>
    ⟨om μ (g ρ) 1 Φ.1, GlobalTheory.SplitWeil.Model.om_mem_SB μ (g ρ) 1 Φ.2⟩
  have hΨ : B (Φ - ∑ ρ, s⁻¹ • Φρ ρ) = 0 := by
    apply hvan
    intro x hx
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Φρ, hom, inv_mul_cancel_left₀ hs0, hΦ]
    rw [PositivityTheory.Rg.Ming.CoreX.ind_eq hjn hjr' hc hϖ1 hU L hL x (by omega)]
    exact sub_self _
  have hBΦ : ∀ w, B Φ w = ∑ ρ, s⁻¹ • σ (g ρ) (B Φ w) := by
    intro w
    have h1 := congrArg (fun f => f w) hΨ
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply] at h1
    have h2 : ∀ ρ, B (Φρ ρ) w = σ (g ρ) (B Φ w) := by
      intro ρ
      have := hE (g ρ) 1 Φ (Φρ ρ) rfl w
      rw [map_one] at this
      exact this
    simp only [h2] at h1
    exact sub_eq_zero.1 h1
  apply LinearMap.ext
  intro w
  rw [LinearMap.zero_apply]
  exact PositivityTheory.Rg.Ming.CoreX.avg_zero σ hσ g s hcard (B Φ w) (hBΦ w)
end PositivityTheory.Rg.Ming
