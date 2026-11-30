-- Prove2me | solution 1 for GlobalTheory.Reg.UnitBall.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:48.751475+00:00
-- url     : https://prove2.me/submissions/687a7c58-00d0-4b61-a348-7a8f4e7207d6

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_Reg_UnitBall_castHom_apply
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f9.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_nonneg
import Theorems.hex_f5.hex_c8.Thm_GlobalTheory_T_exists_integral_congr_weak_approximation
import Theorems.hex_e3.hex_0e.Thm_GlobalTheory_T_subalgebra_eq_integralClosure_of_values_residues
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_val_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_07.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_Lift_exists_val_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
namespace GlobalTheory.Reg.UnitBall
theorem _root_.solution {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {ϖ : O}
    (hU : IsUnif A ϖ) [∀ ζ : Pts O A, IsDVRAt ζ] [Finite (Pts O A)] [Module.Finite O ↥(As O A)]
    (C : Subalgebra O A) (hC : C ≤ As O A)
    {ι : Type} {Ω : ι → Type} [∀ Z, Field (Ω Z)] (Zc : Pts O A → ι) {U : Pts O A → Type} [∀ ζ, Field (U ζ)]
    (v : ∀ ζ, Valuation (U ζ) (WithZero (Multiplicative ℤ))) (φ : ∀ ζ, A →+* U ζ) (jz : ∀ ζ, Ω (Zc ζ) →+* U ζ)
    (hord : ∀ ζ x, (φ ζ x = 0 ∧ ord ϖ ζ x = ⊤) ∨
      ∃ n : ℤ, v ζ (φ ζ x) = WithZero.exp (-n) ∧ ord ϖ ζ x = (n : WithTop ℤ))
    (hconst : ∀ a : ∀ Z, Ω Z, (∀ ζ, v ζ (jz ζ (a (Zc ζ))) ≤ 1) → ∃ c ∈ C, ∀ ζ, φ ζ c = jz ζ (a (Zc ζ)))
    (hgen : ∀ ζ, ∃ a, v ζ (jz ζ a) = WithZero.exp 1)
    (hsep : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' →
      ∃ a : ∀ Z, Ω Z, v ζ (jz ζ (a (Zc ζ))) < 1 ∧ v ζ' (jz ζ' (a (Zc ζ'))) = 1)
    (hres : ∀ ζ, ∃ Tz : Set (U ζ), (∀ u ∈ Tz, ∃ c ∈ C, φ ζ c = u) ∧ ∀ b ∈ As O A,
      ∃ a ∈ Subring.closure ({u | u ∈ Set.range (jz ζ) ∧ v ζ u ≤ 1} ∪ Tz),
      ∃ d ∈ Subring.closure ({u | u ∈ Set.range (jz ζ) ∧ v ζ u ≤ 1} ∪ Tz),
        v ζ d = 1 ∧ v ζ (φ ζ b * d - a) < 1) :
    As O A ≤ C := by
  classical
  have hint : ∀ ζ, ∀ x ∈ As O A, v ζ (φ ζ x) ≤ 1 := fun ζ x hx => by
    have h0 := ord_nonneg ζ hU hx
    rcases hord ζ x with ⟨h1, -⟩ | ⟨n, h1, h2⟩
    · rw [h1, map_zero]; exact zero_le
    · rw [h2] at h0
      have : (0 : ℤ) ≤ n := by exact_mod_cast h0
      rw [h1, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hval : ∀ ζ x (n : ℤ), v ζ (φ ζ x) = WithZero.exp (-n) → ord ϖ ζ x = (n : WithTop ℤ) := fun ζ x n h => by
    rcases hord ζ x with ⟨h1, -⟩ | ⟨m, h1, h2⟩
    · rw [h1, map_zero] at h; exact absurd h.symm WithZero.exp_ne_zero
    · rw [h1, WithZero.exp_inj] at h
      rw [h2, show m = n by omega]
  have hpos : ∀ ζ x, v ζ (φ ζ x) < 1 → 0 < ord ϖ ζ x := fun ζ x h => by
    rcases hord ζ x with ⟨-, h2⟩ | ⟨m, h1, h2⟩
    · rw [h2]; exact WithTop.coe_lt_top 0
    · rw [h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
      rw [h2]; exact_mod_cast (show (0 : ℤ) < m by omega)
  let w : ∀ Z, {ζ // Zc ζ = Z} → Valuation (Ω Z) (WithZero (Multiplicative ℤ)) := fun Z ζ => (v ζ.1).comap (castHom ζ.2 (jz ζ.1))
  have hw : ∀ Z (ζ : {ζ // Zc ζ = Z}) (a : ∀ Z, Ω Z), w Z ζ (a Z) = v ζ.1 (jz ζ.1 (a (Zc ζ.1))) :=
    fun Z ζ a => by
      show v ζ.1 (castHom ζ.2 (jz ζ.1) (a Z)) = _
      rw [castHom_apply]
  have hwgen : ∀ Z (ζ : {ζ // Zc ζ = Z}), ∃ x, w Z ζ x =
      ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rintro Z ⟨ζ, rfl⟩
    exact hgen ζ
  have hwind : ∀ Z (ζ ζ' : {ζ // Zc ζ = Z}), ζ ≠ ζ' → ¬ (w Z ζ).IsEquiv (w Z ζ') := by
    intro Z ζ ζ' hne heq
    obtain ⟨a, h1, h2⟩ := hsep ζ.1 ζ'.1 (fun h => hne (Subtype.ext h)) (ζ.2.trans ζ'.2.symm)
    rw [← hw Z ζ a] at h1
    rw [← hw Z ζ' a] at h2
    have := (Valuation.isEquiv_iff_val_lt_one.1 heq).1 h1
    rw [h2] at this
    exact lt_irrefl _ this
  refine GlobalTheory.T.subalgebra_eq_integralClosure_of_values_residues O A ϖ hU C hC (fun n => ?_) (fun ζ b hb => ?_)
  · have hex : ∀ Z, ∃ x : Ω Z, ∀ ζ : {ζ // Zc ζ = Z}, w Z ζ x = WithZero.exp (-(n ζ.1 : ℤ)) := fun Z => by
      haveI := Fintype.ofFinite {ζ // Zc ζ = Z}
      exact ReciprocityTheory.ChartRestriction.G.Lift.exists_val_eq (w Z) (hwgen Z) (hwind Z) (fun ζ => -(n ζ.1 : ℤ))
    choose a ha using hex
    have ha' : ∀ ζ, v ζ (jz ζ (a (Zc ζ))) = WithZero.exp (-(n ζ : ℤ)) := fun ζ =>
      (hw _ ⟨ζ, rfl⟩ a).symm.trans (ha _ ⟨ζ, rfl⟩)
    obtain ⟨c, hc, hca⟩ := hconst a fun ζ => by
      rw [ha', ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    exact ⟨c, hc, fun ζ => hval ζ c _ (by rw [hca, ha'])⟩
  · obtain ⟨Tz, hT, hb'⟩ := hres ζ
    have key : ∀ u ∈ Subring.closure ({u | u ∈ Set.range (jz ζ) ∧ v ζ u ≤ 1} ∪ Tz),
        ∃ c ∈ C, v ζ (u - φ ζ c) < 1 := by
      intro u hu
      induction hu using Subring.closure_induction with
      | mem u hu =>
        rcases hu with ⟨⟨x, rfl⟩, hx⟩ | hu
        · obtain ⟨x', h1, h2⟩ := GlobalTheory.T.exists_integral_congr_weak_approximation (Ω (Zc ζ)) _ (w (Zc ζ)) (hwgen _) (hwind _) ⟨ζ, rfl⟩ x hx
          let a : ∀ Z, Ω Z := Function.update (fun _ => 0) (Zc ζ) x'
          have haζ : a (Zc ζ) = x' := Function.update_self _ _ _
          obtain ⟨c, hc, hca⟩ := hconst a fun ζ' => by
            by_cases hz : Zc ζ' = Zc ζ
            · rw [← hw (Zc ζ) ⟨ζ', hz⟩ a, haζ]; exact h1 _
            · rw [show a (Zc ζ') = 0 from Function.update_of_ne hz _ _, map_zero, map_zero]; exact zero_le
          refine ⟨c, hc, ?_⟩
          rw [hca, haζ, ← map_sub]
          exact h2
        · obtain ⟨c, hc, rfl⟩ := hT u hu
          exact ⟨c, hc, by rw [sub_self, map_zero]; exact zero_lt_one⟩
      | zero => exact ⟨0, C.zero_mem, by rw [map_zero, sub_self, map_zero]; exact zero_lt_one⟩
      | one => exact ⟨1, C.one_mem, by rw [map_one, sub_self, map_zero]; exact zero_lt_one⟩
      | add x y _ _ hx hy =>
        obtain ⟨c, hc, h1⟩ := hx
        obtain ⟨c', hc', h2⟩ := hy
        refine ⟨c + c', C.add_mem hc hc', ?_⟩
        rw [map_add, add_sub_add_comm]
        exact (v ζ).map_add_lt h1 h2
      | neg x _ hx =>
        obtain ⟨c, hc, h1⟩ := hx
        refine ⟨-c, C.neg_mem hc, ?_⟩
        rw [map_neg, ← neg_sub', Valuation.map_neg]
        exact h1
      | mul x y _ _ hx hy =>
        obtain ⟨c, hc, h1⟩ := hx
        obtain ⟨c', hc', h2⟩ := hy
        refine ⟨c * c', C.mul_mem hc hc', ?_⟩
        have e : x * y - φ ζ (c * c') = (x - φ ζ c) * (y - φ ζ c') + ((x - φ ζ c) * φ ζ c' + φ ζ c * (y - φ ζ c')) := by
          rw [map_mul]; ring
        have i1 := hint ζ c (hC hc)
        have i2 := hint ζ c' (hC hc')
        rw [e]
        refine (v ζ).map_add_lt ?_ ((v ζ).map_add_lt ?_ ?_) <;> rw [map_mul]
        · exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h1
        · exact lt_of_le_of_lt (mul_le_of_le_one_right' i2) h1
        · exact lt_of_le_of_lt (mul_le_of_le_one_left' i1) h2
    obtain ⟨a, ha, d, hd, hd1, hab⟩ := hb' b hb
    obtain ⟨c, hc, h1⟩ := key a ha
    obtain ⟨c', hc', h2⟩ := key d hd
    refine ⟨c, hc, c', hc', ?_, hpos ζ _ ?_⟩
    · have : v ζ (φ ζ c') = 1 := by
        have e : φ ζ c' = d + -(d - φ ζ c') := by ring
        rw [e, (v ζ).map_add_eq_of_lt_left (by rw [Valuation.map_neg, hd1]; exact h2), hd1]
      exact hval ζ c' 0 (by rw [this]; rfl)
    · have e : φ ζ (c' * b - c) = (φ ζ b * d - a) + ((a - φ ζ c) + -(φ ζ b * (d - φ ζ c'))) := by
        rw [map_sub, map_mul]; ring
      rw [e]
      refine (v ζ).map_add_lt hab ((v ζ).map_add_lt h1 ?_)
      rw [Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint ζ b hb)) h2
end GlobalTheory.Reg.UnitBall
