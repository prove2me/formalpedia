-- Prove2me | solution 1 for GlobalTheory.CM.exists_ideal_traceForm_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:08:44.600308+00:00
-- url     : https://prove2.me/submissions/0aec6ac2-e0f3-420d-a746-38969a71bddd

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOne
import Theorems.hex_6e.hex_54.Thm_GlobalTheory_CM_RankOne_re_pos_of_trace_pos
import Theorems.hex_a3.hex_ec.Thm_GlobalTheory_CM_RankOne_log_absNorm_of_selfDual
import Theorems.hex_ce.hex_99.Thm_GlobalTheory_CM_RankOne_coe_rt_eq
import Theorems.hex_a7.hex_7c.Thm_GlobalTheory_CM_RankOne_conj_rt
import Theorems.hex_7c.hex_f4.Thm_GlobalTheory_CM_RankOne_coe_rt_ne_zero
import Theorems.hex_31.hex_8a.Thm_GlobalTheory_CM_RankOne_log_norm_rt
import Theorems.hex_ee.hex_e0.Thm_GlobalTheory_CM_RankOne_relTrace_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d7.hex_d4.Thm_GlobalTheory_HermModel_rank_integral_selfDual
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM
open RankOne
namespace GlobalTheory.CM
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), D.p + D.q = 1 → IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → ∃ (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (e : D.La →ₗ[𝓞 E] E) (β : E), 𝔞 ≠ 0 ∧ Function.Injective e ∧ LinearMap.range e = (𝔞 : Submodule (𝓞 E) E) ∧ IsCMField.complexConj E β = β ∧ (∀ τ : E →+* ℂ, 0 < (τ β).re) ∧
  (∀ (Ω : Type) [Field Ω] [CharZero Ω], Nat.card (E →+* Ω) = Module.finrank ℚ E → ∀ (τ₀ : E →+* Ω) x y, τ₀ (((h x y : OK H) : 𝓞 E) : E) = ∑ᶠ τ : {τ : E →+* Ω // τ (H.rt : E) = τ₀ (H.rt : E)}, τ.1 (β * e x * IsCMField.complexConj E (e y))) ∧
  2 * Real.log (FractionalIdeal.absNorm 𝔞 : ℚ) + Real.log |(Algebra.norm ℚ β : ℚ)| = Module.finrank ℚ E * (Real.log H.d / 2 - Real.log (NumberField.rootDiscr E)) := by
  intro E _ _ _ H D ε h hr hh hpos
  have hε : ((ε : ℤ) : E) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hrt := coe_rt_ne_zero H
  have hε0 : ((ε : ℤ) : E) ≠ 0 := left_ne_zero_of_mul_eq_one hε
  have hξ : FD.cc (((ε : ℤ) : E) / H.rt) = -(((ε : ℤ) : E) / H.rt) := by
    rw [FD.cc, map_div₀, map_intCast, conj_rt, div_neg]
  obtain ⟨G, φ, hm⟩ := exists_herm_coord_of_datum E H D _ hξ (div_ne_zero hε0 hrt) 1 hr.symm
  obtain ⟨-, hfg, -, hdual⟩ := HermModel.rank_integral_selfDual E H D 1 _ G φ hξ hm
  obtain ⟨hinj, hspan, hG, hdet, hEF⟩ := hm
  rw [Matrix.det_fin_one] at hdet
  have hherm : ∀ x y, FD.herm G x y = G 0 0 * x 0 * IsCMField.complexConj E (y 0) := fun x y => by
    simp only [FD.herm, FD.cc, Fin.sum_univ_one]; ring
  simp only [hherm] at hdual hEF
  have hβ : IsCMField.complexConj E (G 0 0) = G 0 0 := hG 0 0
  generalize G 0 0 = β at hdet hdual hEF hβ
  let e : D.La →ₗ[𝓞 E] E := LinearMap.proj 0 ∘ₗ φ
  have he : ∀ x, φ x 0 = e x := fun _ => rfl
  simp only [he] at hdual hEF
  have heinj : Function.Injective e := fun x y hxy => hinj (funext fun i => by rw [Subsingleton.elim i 0]; exact hxy)
  have hfg' : (LinearMap.range e).FG := by
    rw [LinearMap.range_comp]; exact hfg.map _
  let 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := ⟨_, FractionalIdeal.isFractional_of_fg hfg'⟩
  have hmem : ∀ v, v ∈ 𝔞 ↔ ∃ x, e x = v := fun v => Iff.rfl
  have : Nontrivial D.La := Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [D.rank, hr]; exact one_pos)
  obtain ⟨a, ha⟩ := exists_ne (0 : D.La)
  have ha' : e a ≠ 0 := (map_ne_zero_iff _ heinj).2 ha
  have h𝔞 : 𝔞 ≠ 0 := fun h0 => ha' (FractionalIdeal.eq_zero_iff.1 h0 _ ((hmem _).2 ⟨a, rfl⟩))
  have hsm : ∀ (s : 𝓞 E) x, e (s • x) = s * e x := fun s x => by rw [map_smul]; rfl
  have hE : ∀ x y, (((ε : ℤ) * D.EF x y : ℤ) : ℚ) =
      Algebra.trace ℚ E (β * e x * IsCMField.complexConj E (e y) / H.rt) := fun x y => by
    rw [Int.cast_mul, hEF, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul, ← _root_.mul_assoc, ← mul_div_assoc, hε]
    congr 1; ring
  have hE' : ∀ x y, (((ε : ℤ) * D.EF (H.w0 • x) y : ℤ) : ℚ) =
      Algebra.trace ℚ E (H.w0 * (β * e x * IsCMField.complexConj E (e y)) / H.rt) := fun x y => by
    rw [hE, hsm]; congr 1; ring
  refine ⟨𝔞, e, β, h𝔞, heinj, rfl, hβ, re_pos_of_trace_pos hβ hdet fun v hv => ?_, fun Ω _ _ hΩ τ₀ x y => ?_, ?_⟩
  · obtain ⟨s, n, hn, hs⟩ : ∃ (s : 𝓞 E) (n : ℤ), n ≠ 0 ∧ (s : E) = n * (v / e a) := by
      obtain ⟨n, hn, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
        (Algebra.IsAlgebraic.isAlgebraic (v / e a))).exists_integral_multiple
      exact ⟨⟨_, hi⟩, n, hn, zsmul_eq_mul _ _⟩
    have hx : e (s • a) = n * v := by rw [hsm, hs]; field_simp
    have h1 : (0 : ℚ) < (((ε : ℤ) * D.EF (H.w0 • s • a) (s • a) : ℤ) : ℚ) := by
      exact_mod_cast hpos _ ((map_ne_zero_iff _ heinj).1 (hx ▸ mul_ne_zero (Int.cast_ne_zero.2 hn) hv))
    have h2 := hE (s • a) (s • a)
    rw [D.alt, mul_zero, Int.cast_zero] at h2
    rw [hE'] at h1
    have h3 : (H.w0 : E) * (β * e (s • a) * IsCMField.complexConj E (e (s • a))) / H.rt =
        (2⁻¹ : ℚ) • (β * e (s • a) * IsCMField.complexConj E (e (s • a)) / H.rt) +
          ((n : ℚ) ^ 2 / 2) • (β * v * IsCMField.complexConj E v) := by
      rw [hx, map_mul, map_intCast, Rat.smul_def, Rat.smul_def]
      push_cast
      field_simp
      rw [coe_rt_eq]
      ring
    rw [h3, map_add, map_smul (Algebra.trace ℚ E), map_smul (Algebra.trace ℚ E), ← h2, smul_zero, zero_add,
      smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  · rw [← relTrace_eq H hΩ, ← hE, ← hE', hh]
    push_cast
    simp only [map_add, map_mul, map_sub, map_intCast]
    ring
  · have h1 := log_absNorm_of_selfDual h𝔞 (mul_ne_zero (div_ne_zero hε0 hrt) hdet) fun v => by
      have h2 := hdual fun _ => v
      simp only [← _root_.mul_assoc] at h2
      constructor
      · intro hv y hy
        obtain ⟨x, rfl⟩ := (hmem _).1 hv
        obtain ⟨y, rfl⟩ := (hmem _).1 hy
        exact h2.2 ⟨x, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩ y
      · intro hv
        obtain ⟨x, hx⟩ := h2.1 fun y => hv _ ((hmem _).2 ⟨y, rfl⟩)
        exact (hmem _).2 ⟨x, congrFun hx 0⟩
    have h2 : Real.log |(Algebra.norm ℚ (((ε : ℤ) : E) / H.rt * β) : ℚ)| =
        Real.log |(Algebra.norm ℚ β : ℚ)| - Real.log |(Algebra.norm ℚ (H.rt : E) : ℚ)| := by
      have n1 : (Algebra.norm ℚ β : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 hdet
      have n2 : (Algebra.norm ℚ (H.rt : E) : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 hrt
      have n3 : |(Algebra.norm ℚ ((ε : ℤ) : E) : ℝ)| = 1 := by
        rw [← map_intCast (algebraMap ℚ E), Algebra.norm_algebraMap]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      rw [div_eq_mul_inv, map_mul, map_mul, Algebra.norm_inv]
      push_cast
      rw [abs_mul, abs_mul, n3, _root_.one_mul, Real.log_mul (by simpa using n2) (by simpa using n1), abs_inv, Real.log_inv]
      ring
    rw [h2, log_norm_rt] at h1
    linear_combination h1
end GlobalTheory.CM
