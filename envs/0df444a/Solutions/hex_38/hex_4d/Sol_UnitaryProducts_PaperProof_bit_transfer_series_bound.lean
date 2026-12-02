-- Prove2me | solution 1 for UnitaryProducts.PaperProof.bit_transfer_series_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:28.903121+00:00
-- url     : https://prove2.me/submissions/0f1b7387-13eb-4f26-92d3-8075c204ea62

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_55.hex_e8.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_eq_of_hasDerivWithinAt
public import Theorems.hex_74.hex_c2.Thm_UnitaryProducts_PaperProof_thm_jumps
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_6b.hex_9d.Thm_UnitaryProducts_PaperProof_uniform_bit_sample_error_sigma
public import Theorems.hex_65.hex_e4.Thm_UnitaryProducts_PaperProof_unitProduct_sample_error
public import Theorems.hex_ea.hex_fa.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_split
public import Theorems.hex_1d.hex_68.Thm_UnitaryProducts_PaperProof_unit_rounded_clock_endpoint
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_c0.hex_31.Thm_UnitaryProducts_Paper_roundedEvolution_eqOn
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (w : ℝ)
   (hw : w < 2 * π)
   (H U : ℝ → 𝕄)
   (T k : ℕ)
   (hT1 : 0 < T)
    (hH : IsTimeDepHamiltonian H)
   (hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1))
    (h : ℝ)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ h * |t - s|)
    (hdiff : ∀ j : ℕ, ∀ hjT : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hjT)).eigenvalues p -
        (hH _ (walkCubic_sample hjT)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (P Q : 𝕄)
   (hP : IsStarProjection P)
   (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0))
   (hQc : Commute Q (H 1))
    (C : NNReal) (δ : ℝ)
   (hδ : 0 < δ)
   (hcont : ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let c₀ := cellConstant w
    let c₁ := c₀ / 4 + 1 / 64
    let Hd := derivWithin H (Icc (0 : ℝ) 1)
    let M := (C : ℝ) + T * ((1 / T) *
      (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + Nf w) * h +
        (c₁ + (2 * frameLip w)) * unitSupNorm Hd ^ 2))
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    let W := (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1
    let Z := evol (H 1) (1 / 2) * W * evol (H 0) (-(1 / 2))
    let V_T := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    2 * M / δ ≤ T → Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
      (‖(1 - Q) * W * P‖ ≤ (C : ℝ) / T + ‖Z - U T‖) ∧
      ((C : ℝ) / T + ‖Z - U T‖ ≤
        (C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖) ∧
      ((C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V_T - U T‖ ≤
        M / T + T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹)) ∧
      (M / T + T * (Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤ δ / 2 + δ / 2) ∧
      δ / 2 + δ / 2 = δ := by
  classical
  intro Nf c₀ c₁ Hd M σ W Z V_T hbudget hbits
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  let B := fun s ↦ scalarEntryMap (truncBits k) (H s)
  let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - B ((j : ℝ) / T)‖
  let e := Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹
  have he : ε ≤ T * e := by
    calc
      _ ≤ ∑ _j ∈ Finset.range T, e := by
        apply Finset.sum_le_sum
        intro j hj
        have hpoint : ‖H ((j : ℝ) / T) - B ((j : ℝ) / T)‖ ≤
            ⨆ j : Fin (T + 1), ‖H ((j : ℝ) / T) - B ((j : ℝ) / T)‖ :=
          Finite.le_ciSup (fun j : Fin (T + 1) ↦ ‖H ((j : ℝ) / T) - B ((j : ℝ) / T)‖)
            ⟨j, by have := Finset.mem_range.mp hj; omega⟩
        exact hpoint.trans (uniform_bit_sample_error_sigma hH k)
      _ = T * e := by simp
  -- Proposition 2.4 gives the first line, with the endpoint phases fixed.
  have htransfer := prop_transfer (U := U T) (W := W) hP hQ hP hQ
    (evol_mem_unitary (hH 1 (by norm_num)) (1 / 2))
    (evol_mem_unitary (hH 0 (by norm_num)) (-(1 / 2)))
    (commute_evol_right hQc (1 / 2)).symm
    (commute_evol_right hPc (-(1 / 2))).symm
  simp only [sub_self, norm_zero, add_zero, mul_zero] at htransfer
  have hleak : ‖(1 - Q) * W * P‖ ≤ (C : ℝ) / T + ‖Z - U T‖ := by
    have hh := (abs_le.mp htransfer).2
    change ‖(1 - Q) * W * P‖ - ‖(1 - Q) * U T * P‖ ≤ ‖Z - U T‖ at hh
    linarith
  -- The rounded endpoint identity and triangle inequality give the second line.
  obtain ⟨V, hV, _⟩ := exists_rounded_evolution hT hT1 H hH
  have heV := unit_rounded_clock_endpoint H hH T hT1 V (by
    simpa only [sample, clock, mul_div_cancel₀ _ hT.ne'] using hV)
  have hsplit : ‖Z - U T‖ ≤ ‖W - (unitProduct H T).1‖ + ‖V T - U T‖ := by
    simpa only [heV] using unitProduct_truncation_split (A := B) T hH (U T)
  -- Oddness, the held-path identity, Duhamel and the bit estimate bound truncation.
  have htrunc : ‖W - (unitProduct H T).1‖ ≤ T * e :=
    (unitProduct_sample_error T hH
      (fun s hs ↦ scalarEntryMap_isHermitian (truncBits k) (truncBits_neg k) (hH s hs))).trans he
  -- Equation (4.6) bounds the untruncated evolution error.
  have hclock := thm_jumps hT1 H Hd hH
    ⟨fun s hs ↦ (hc s hs).hasDerivWithinAt, hlip⟩ hw ((hasSampleWidth_iff hH).2 hdiff)
  rw [← roundedEvolution_eqOn hT1 hH hV (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩),
    ← evolution_eqOn hT hH (UnitaryProducts.Prose.regulated_of_continuousOn hc.continuousOn) hU
      (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩)] at hclock
  have hw₀ : 0 ≤ w := by simpa using hdiff 0 (Nat.zero_le T) (0 : Fin d) (0 : Fin d)
  rw [hamiltonianEnergy_eq_of_hasDerivWithinAt w h H Hd (fun s hs ↦ (hc s hs).hasDerivWithinAt),
    div_eq_mul_one_div, mul_comm _ (1 / (T : ℝ))] at hclock
  rw [cellConstant_eq_frameBound hw₀ hw, paperFrameMult_eq_series hw₀ hw,
    paperFrameMult_deriv_eq_series hw₀ hw] at hclock
  obtain ⟨hN, _⟩ := paper_series_eq hw₀ hw
  have hNhalf := (paper_series_eq (by linarith : 0 ≤ w / 2)
    (by linarith [pi_pos] : w / 2 < 2 * π)).1
  have hexact : ‖V T - U T‖ ≤ (M - (C : ℝ)) / T := by
    have hb := hclock
    rw [← hN, ← hNhalf] at hb
    have hcancel : (T : ℝ) * (1 / T) = 1 := mul_one_div_cancel hT.ne'
    exact hb.trans_eq (by
      dsimp only [M]
      rw [← mul_assoc, hcancel, one_mul]
      dsimp only [c₀, c₁]
      rw [cellConstant_eq_frameBound hw₀ hw, ← hN, ← hNhalf]
      dsimp only [Nf]
      ring)
  have hA : M / T ≤ δ / 2 := by
    have hh := (div_le_iff₀ hδ).mp hbudget
    apply (div_le_iff₀ hT).mpr
    ring_nf at hh ⊢
    linarith
  have hke : T * e ≤ δ / 2 := by
    have hh := mul_le_mul_of_nonneg_left hbits hT.le
    have ht : (T : ℝ) ≠ 0 := hT.ne'
    exact hh.trans_eq (by field_simp)
  have hsecond : (C : ℝ) / T + ‖Z - U T‖ ≤
      (C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V T - U T‖ := by
    simpa only [add_assoc] using add_le_add (le_refl ((C : ℝ) / T)) hsplit
  have hthird : (C : ℝ) / T + ‖W - (unitProduct H T).1‖ + ‖V T - U T‖ ≤
      M / T + T * e := by
    calc
      _ ≤ (C : ℝ) / T + T * e + (M - (C : ℝ)) / T :=
        add_le_add (add_le_add (le_refl ((C : ℝ) / T)) htrunc) hexact
      _ = _ := by ring
  refine ⟨hleak, ?_, ?_, add_le_add hA hke, by ring⟩
  · simpa only [heV] using hsecond
  · simpa only [heV] using hthird
end UnitaryProducts.PaperProof
