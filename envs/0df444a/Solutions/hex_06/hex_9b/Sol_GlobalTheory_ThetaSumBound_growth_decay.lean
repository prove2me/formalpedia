-- Prove2me | solution 1 for GlobalTheory.ThetaSumBound.growth_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:19:35.784241+00:00
-- url     : https://prove2.me/submissions/4d3663a8-ddd2-43c9-981d-0c68d3c71977

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_c9.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitC
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaRunParametersUniformTorusStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumSqMulIInfHeightLeCard
import Theorems.hex_78.hex_dc.Thm_GlobalTheory_ThetaSumBound_log_le_of_bounds
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_ThetaSumBound_two_le_rank
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_ThetaSumBound_firstMinimum_sq_mul_iInf_height_le_card
import Theorems.hex_ef.hex_cd.Thm_GlobalTheory_ThetaSumBound_prod_eq_sq
import Theorems.hex_71.hex_a6.Thm_GlobalTheory_ThetaSumBound_finsum_le
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_T_exists_thetaRunParameters_uniform_torus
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
import Theorems.hex_21.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_card_Psi
import Theorems.hex_b7.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_card_Psi_pos
import Theorems.hex_56.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_torusAtIs_holds
import Theorems.hex_0a.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtPf_torusAtLa1_holds
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_53.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_I2_first_minimum_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ThetaSumBound
theorem _root_.solution : TStatement → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : DataX E r), (∃ ξ : Fin r → E, X.toData.IsIso ξ) → (PT.f E : ℝ) ≤ PT.rd E → (PT.f E : ℝ) ^ 2 ≤ PT.rd E → 16 ≤ PT.rd E → (∃ m : ℕ, 1 ≤ m ∧ m ^ 4 ≤ PT.f E ∧ (X.p0 ≤ m ∨ r - X.p0 ≤ m)) → ∃ C A' : ℝ, 0 ≤ A' ∧ ∀ x ∈ X.dom, ∀ A : TorusAt X.toData x, 0 < (∑ᶠ (a : Fin A.T.r → Vsp A.T.dim) (_ : a ∈ {a : Fin A.T.r → Vsp A.T.dim | (∀ j, a j ∈ ZSpan.fundamentalDomain A.T.b) ∧ (∀ j, ((5 : ℂ) ^ 2) • a j ∈ A.T.L) ∧ ∀ x ∈ A.T.L, ∃ c : Fin A.T.r → 𝓞 E, ∃ y ∈ A.T.L, x = ∑ j, act (c j) (((5 : ℂ) ^ 2) • a j) + (5 : ℂ) • y}), ∏ b, A.T.ptN2 1 A.s (fun _ => a b) / A.T.l2 1 A.s) → Real.log (∑ᶠ (a : Fin A.T.r → Vsp A.T.dim) (_ : a ∈ {a : Fin A.T.r → Vsp A.T.dim | (∀ j, a j ∈ ZSpan.fundamentalDomain A.T.b) ∧ (∀ j, ((5 : ℂ) ^ 2) • a j ∈ A.T.L) ∧ ∀ x ∈ A.T.L, ∃ c : Fin A.T.r → 𝓞 E, ∃ y ∈ A.T.L, x = ∑ j, act (c j) (((5 : ℂ) ^ 2) • a j) + (5 : ℂ) • y}), ∏ b, A.T.ptN2 1 A.s (fun _ => a b) / A.T.l2 1 A.s) ≤ C + A' * Real.log (1 + 1 / X.la1 x) ∧ ∀ ξ : Fin r → E, X.toData.IsIso ξ → Real.log (∑ᶠ (a : Fin A.T.r → Vsp A.T.dim) (_ : a ∈ {a : Fin A.T.r → Vsp A.T.dim | (∀ j, a j ∈ ZSpan.fundamentalDomain A.T.b) ∧ (∀ j, ((5 : ℂ) ^ 2) • a j ∈ A.T.L) ∧ ∀ x ∈ A.T.L, ∃ c : Fin A.T.r → 𝓞 E, ∃ y ∈ A.T.L, x = ∑ j, act (c j) (((5 : ℂ) ^ 2) • a j) + (5 : ℂ) • y}), ∏ b, A.T.ptN2 1 A.s (fun _ => a b) / A.T.l2 1 A.s) ≤ C + A' * Real.log (1 + 1 / X.la1 x) - 8 * Real.pi * (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr E : ℝ)| ^ ((1 : ℝ) / X.Ψ.card))) * ⨅ τ, X.tt ξ x τ := by
  intro hT E _ _ _ r X ⟨ξ0, hξ0⟩ hf1 hf2 hrd ⟨m, hm1, hmf, hmp⟩
  have hr : 2 ≤ r := two_le_rank X.toData ξ0 hξ0
  have hf : 1 ≤ PT.f E := (Nat.one_le_pow _ _ hm1).trans hmf
  have hfR : (0 : ℝ) < PT.f E := by exact_mod_cast hf
  have hcard : Fintype.card X.Ψ = PT.f E := QuadraticCoefficientForms.card_Psi X.toData
  obtain ⟨τ0⟩ : Nonempty X.Ψ := Fintype.card_pos_iff.1 (QuadraticCoefficientForms.card_Psi_pos X.toData)
  obtain ⟨q, R0, hth, hP⟩ := GlobalTheory.T.exists_thetaRunParameters_uniform_torus E r m (by nlinarith) hm1 hmf hf1 hf2 hrd
  have hrd0 : 0 < PT.rd E := by linarith
  have hds : (0 : ℝ) < dstar (E := E) m := by
    unfold dstar; exact_mod_cast Nat.mul_pos (by omega) hm1
  have hRR : (0 : ℝ) < RR (E := E) := by unfold RR; positivity
  have hrd2 : |(NumberField.discr E : ℝ)| ^ ((1 : ℝ) / X.Ψ.card) = PT.rd E ^ 2 := by
    have h1 : (X.Ψ.card : ℝ) = PT.f E := by rw [← hcard]; simp
    have h2 : (Module.finrank ℚ E : ℝ) = 2 * PT.f E := by
      have h3 := NumberField.IsTotallyComplex.finrank E
      have : Module.finrank ℚ E = 2 * PT.f E := by unfold PT.f; omega
      exact_mod_cast this
    unfold PT.rd
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), h1, h2]
    congr 1
    push_cast
    field_simp
  set p1 : ℝ := 1 + (PT.f E * r : ℕ) * Real.log (1 + 6 * Real.sqrt ((PT.f E * r : ℕ) * q)) with hp1
  set p3 : ℝ := r * (p1 + Real.log (2 * (3 * (dstar (E := E) m : ℝ)) ^ dstar (E := E) m) +
    dstar (E := E) m) with hp3
  set k : ℝ := 4 * RR (E := E) * (dstar (E := E) m : ℝ) ^ 2 with hk
  set B : ℝ := (r * dstar (E := E) m : ℝ) / 4 with hB
  set c : ℝ := 2 * PT.f E / PT.rd E ^ 2 with hc
  set K : ℝ := (25 : ℝ) ^ (2 * (Module.finrank ℚ E * r) * r) with hK
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.log K + 2 * |p3| + 2 * B * |Real.log (k * c)| + 2 * |r * p1| +
      2 * Real.pi * c / (5 ^ 4 * th (E := E) q R0 ^ 2), 4 * B, by positivity, ?_⟩
  intro x hx A hS
  have hAr : A.T.r = r := by
    have h1 := A.T.dim_conj τ0.1
    rw [A.dim_pos, A.dim_neg] at h1
    have := X.p0_le
    omega
  obtain ⟨P, hq, hR, hm⟩ := hP A.T hAr (by
    rcases hmp with h | h
    · exact ⟨τ0.1, by rw [A.dim_pos]; exact h⟩
    · exact ⟨_, by rw [A.dim_neg τ0]; exact h⟩)
  have hla : A.T.la1 = X.la1 x :=
    (TorusAtPf.torusAtLa1_holds E r X.toData x hx A.T
      (TorusAtDataPf.torusAtIs_holds E r X.toData x A)).1
  have hla0 : 0 < X.la1 x := by
    rw [← hla]
    apply first_minimum_pos
    have hN : 0 < 2 * Fintype.card (Idx A.T.dim) := by
      have : Nonempty (Idx A.T.dim) := by
        rcases Nat.eq_zero_or_pos X.p0 with h | h
        · exact ⟨⟨_, ⟨0, by rw [A.dim_neg τ0]; omega⟩⟩⟩
        · exact ⟨⟨τ0.1, ⟨0, by rw [A.dim_pos τ0]; omega⟩⟩⟩
      have := Fintype.card_pos (α := Idx A.T.dim)
      omega
    exact ⟨A.T.b ⟨0, hN⟩, Submodule.subset_span ⟨_, rfl⟩, A.T.b.ne_zero _⟩
  have e1 : P.p1 = p1 := by simp only [Par.p1, PT.gA, hAr, hq, hp1]
  have e3 : P.p3 = p3 := by simp only [Par.p3, Par.p2, e1, hAr, hm, hp3]
  have ek : P.ka0 = k := by simp only [Par.ka0, hm, hk]
  have key := fun (t : ℝ) (ht : X.la1 x ^ 2 * t ≤ PT.f E) =>
    log_le_of_bounds (K := K) (k := k) (c := c) (B := B) (p3 := p3) (p1 := r * p1)
      (by positivity) hS hla0 hth (by positivity) (by positivity) hB0 hfR ht
      (fun h => by
        have eph : P.ph = c / X.la1 x ^ 2 := by
          simp only [Par.ph, PT.ph, hq, hR, hla, if_pos h, hc]
          field_simp
        have hK' : K = (25 : ℝ) ^ (2 * (Module.finrank ℚ E * A.T.r) * A.T.r) := by rw [hAr]
        rw [hK']
        refine finsum_le A.T _ (fun a ha => ⟨ha.1, ha.2.1⟩) _ _ (by positivity) fun a ha => ?_
        rw [prod_eq_sq]
        refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) ?_ 2
        have := (hT E A.T 1 P 5 (by norm_num) a (by exact_mod_cast ha.2.1)
          (by exact_mod_cast ha.2.2) A.s A.s_mem A.s_ne).1 (by rw [eph]; positivity)
        rw [e3, ek, eph, hm] at this
        have h5 : (A.T.r : ℝ) = r := by exact_mod_cast hAr
        rwa [h5, Nat.cast_ofNat] at this)
      (fun h => by
        have eph : P.ph = 0 := by
          simp only [Par.ph, PT.ph, hq, hR, hla, if_neg (not_lt.2 h)]
        have hK' : K = (25 : ℝ) ^ (2 * (Module.finrank ℚ E * A.T.r) * A.T.r) := by rw [hAr]
        rw [hK']
        refine finsum_le A.T _ (fun a ha => ⟨ha.1, ha.2.1⟩) _ _ (by positivity) fun a ha => ?_
        rw [prod_eq_sq]
        refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) ?_ 2
        have := (hT E A.T 1 P 5 (by norm_num) a (by exact_mod_cast ha.2.1)
          (by exact_mod_cast ha.2.2) A.s A.s_mem A.s_ne).2 eph
        rw [e1] at this
        have h5 : (A.T.r : ℝ) = r := by exact_mod_cast hAr
        rwa [h5] at this)
  refine ⟨by simpa using key 0 (by simpa using hfR.le), fun ξ hξ => ?_⟩
  have := key _ (by rw [← hcard]; exact firstMinimum_sq_mul_iInf_height_le_card X.toData hx hξ.1 hξ.2.2)
  have e : 8 * Real.pi * (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr E : ℝ)| ^ ((1 : ℝ) / X.Ψ.card))) =
      2 * Real.pi * c / (5 ^ 4 * PT.f E) := by
    rw [hrd2, hc]; field_simp; norm_num
  rw [e]
  exact this
end GlobalTheory.ThetaSumBound
