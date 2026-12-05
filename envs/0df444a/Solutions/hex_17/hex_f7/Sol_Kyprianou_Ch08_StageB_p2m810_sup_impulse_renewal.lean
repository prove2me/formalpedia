-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_sup_impulse_renewal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:06:38.56952+00:00
-- url     : https://prove2.me/submissions/2301b1a1-ade4-4428-a8d5-435a408af26b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Theorems.hex_97.hex_b0.Thm_Kyprianou_Ch08_StageB_p2m810_strictTwoSidedTiltedDown
import Theorems.hex_ff.hex_6c.Thm_Kyprianou_Ch08_StageB_p2m810_supImpulseStoppedCycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : SupImpulseRenewalObligation := by
  intro Ω mΩ P iP D ψ W hψ hW q θ x a ε hq ha hx hxa hε hθ
  let r := a - x
  let b := a + ε
  let G := generalisedZ (q - ψ θ) θ (W q)
  let pU := fun z => strictUpperCycleDiscount D.X q z b
  let dD := fun z => strictDownTiltedCyclePayoff D.X q θ z b
  let p := fun z => ∫⁻ ω, ENNReal.ofReal (pU z ω) ∂P
  let d := fun z => ∫⁻ ω, ENNReal.ofReal (dD z ω) ∂P
  let E := Real.exp (-θ * a)
  let M := fun ω => supImpulsePayoff D.X q θ x a ε ω
  have hb : 0 < b := lt_trans ha (lt_add_of_pos_right _ hε)
  have haB : a ≤ b := (lt_add_of_pos_right _ hε).le
  have hr : 0 ≤ r := sub_nonneg.mpr hxa
  have hrb : r ≤ b := (sub_le_self _ hx).trans haB
  obtain ⟨hiU₀, hiU, hm, hp, hseries⟩ :=
    p2m810_supImpulseStoppedCycles Ω P D q θ x a ε hq ha hx hxa hε
  change p a < 1 ∨ d a = 0 at hp
  change AEMeasurable M P at hm
  change (∫⁻ ω, ENNReal.ofReal (M ω) ∂P) =
    ENNReal.ofReal E * (d r + p r * ((1 - p a)⁻¹ * d a)) at hseries
  obtain ⟨hiD₀, eqD₀⟩ := p2m810_strictTwoSidedTiltedDown Ω P D ψ W hψ hW
    q θ r b hq hb hr hrb hθ
  obtain ⟨hiD, eqD⟩ := p2m810_strictTwoSidedTiltedDown Ω P D ψ W hψ hW
    q θ a b hq hb ha.le haB hθ
  have hmnn : 0 ≤ᵐ[P] M := Filter.Eventually.of_forall fun ω => by
    unfold M supImpulsePayoff
    split <;> simp [Real.exp_nonneg]
  have hunn (z : ℝ) : ∀ ω, 0 ≤ pU z ω ∧ pU z ω ≤ 1 := by
    intro ω
    unfold pU strictUpperCycleDiscount
    dsimp only
    split
    · unfold discountedAt
      split
      · norm_num
      · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (NNReal.coe_nonneg _))⟩
    · norm_num
  have hdnn (z : ℝ) : 0 ≤ᵐ[P] dD z := Filter.Eventually.of_forall fun ω => by
    unfold dD strictDownTiltedCyclePayoff
    dsimp only
    split
    · split <;> simp [Real.exp_nonneg]
    · simp
  have hp1 (z : ℝ) : p z ≤ 1 := by
    calc
      p z ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_one.mpr (hunn z ω).2
      _ = 1 := by simp
  have hpfin (z : ℝ) : p z ≠ ⊤ := (lt_of_le_of_lt (hp1 z) ENNReal.one_lt_top).ne
  have hdfin (z : ℝ) (hi : Integrable (dD z) P) : d z ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (hdnn z)).mp hi.2).ne
  have hd₀fin : d r ≠ ⊤ := hdfin r hiD₀
  have hdfin' : d a ≠ ⊤ := hdfin a hiD
  have htail : (1 - p a)⁻¹ * d a ≠ ⊤ := by
    rcases hp with hp | hd
    · have hp0 : 1 - p a ≠ 0 := fun hz => not_le_of_gt hp (tsub_eq_zero_iff_le.mp hz)
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp0) hdfin'
    · simp [hd]
  have hmulfin := ENNReal.mul_ne_top (hpfin r) htail
  have htfin : (∫⁻ ω, ENNReal.ofReal (M ω) ∂P) ≠ ⊤ := by
    rw [hseries]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hd₀fin, hmulfin⟩)
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hmnn).mpr htfin.lt_top⟩, ?_⟩
  intro hdiff
  change W q b - W q a ≠ 0 at hdiff
  have toD (z : ℝ) (hi : Integrable (dD z) P) : (d z).toReal = ∫ ω, dD z ω ∂P :=
    (integral_eq_lintegral_of_nonneg_ae (hdnn z) hi.1).symm
  have toP (z : ℝ) (hz : z ≤ b) (hi : Integrable (pU z) P) :
      (p z).toReal = W q z / W q b := by
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => (hunn z ω).1) hi.1]
    exact source_result81_upper_exit_ratio Ω P D ψ hψ.1 W hW q z b hq hb hz
  have hex := integral_eq_lintegral_of_nonneg_ae hmnn hm.aestronglyMeasurable
  rw [hseries, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_add hd₀fin hmulfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (hp1 a) ENNReal.one_ne_top,
    ENNReal.toReal_one, toD r hiD₀, toD a hiD, toP r hrb hiU₀, toP a haB hiU] at hex
  change (∫ ω, dD r ω ∂P) = G r - W q r / W q b * G b at eqD₀
  change (∫ ω, dD a ω ∂P) = G a - W q a / W q b * G b at eqD
  rw [eqD₀, eqD] at hex
  change (∫ ω, M ω ∂P) = E * (G r - W q r * ((G b - G a) / (W q b - W q a)))
  rw [hex]
  congr 1
  have hbW : W q b ≠ 0 := by
    intro h
    have hle := (hW q hq).2.2.2.2.1 ha.le hb.le haB
    have hn := (hW q hq).2.2.1 a
    exact hdiff (by linarith)
  rw [show 1 - W q a / W q b = (W q b - W q a) / W q b by
    field_simp [hbW], inv_div]
  field_simp [hbW, hdiff]
  <;> ring
