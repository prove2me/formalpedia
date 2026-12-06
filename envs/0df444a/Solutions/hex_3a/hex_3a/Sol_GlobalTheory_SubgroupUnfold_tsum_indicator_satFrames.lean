-- Prove2me | solution 1 for GlobalTheory.SubgroupUnfold.tsum_indicator_satFrames
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:27:19.234911+00:00
-- url     : https://prove2.me/submissions/9b2eb634-261e-4c8e-9cfc-e8fb27a3e8fc

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_Unfold_unique_translate
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (Y : Data E r) {x0' : Frame Y.Ψ r} {FF' : Set (V (nd Y))}
    (hF' : IsFundSet Y x0' FF') (δ : GL (Fin r) E) (Γ : Subgroup (GL (Fin r) E))
    (hsub : Y.Γ.map (MulAut.conj δ).toMonoidHom ≤ Γ)
    (hidx : (Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ ≠ 0) (x : Frame Y.Ψ r)
    (hx : ∀ g ∈ Γ, ∃ γ' ∈ Y.Γ, lact (γ'⁻¹ * (δ⁻¹ * g)) x ∈ GlobalTheory.Unfold.satFrames Y x0' FF') :
    ∑' γ : Γ, (GlobalTheory.Unfold.satFrames Y x0' FF').indicator (1 : Frame Y.Ψ r → ℝ≥0∞)
        (lact (δ⁻¹ * (γ : GL (Fin r) E)) x) =
      ((Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ : ℝ≥0∞) := by
  classical
  set S := GlobalTheory.Unfold.satFrames Y x0' FF' with hSdef
  set H := Y.Γ.map (MulAut.conj δ).toMonoidHom with hHdef
  have hmem : ∀ γ' ∈ Y.Γ, δ * γ' * δ⁻¹ ∈ Γ := fun γ' hγ' =>
    hsub ⟨γ', hγ', by simp [MulAut.conj_apply]⟩
  let A : Set Γ := {γ | lact (δ⁻¹ * (γ : GL (Fin r) E)) x ∈ S}
  let f : A → Γ ⧸ H.subgroupOf Γ := fun a => QuotientGroup.mk (a.1⁻¹)
  have inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [f] at hab
    rw [QuotientGroup.eq, inv_inv, Subgroup.mem_subgroupOf, Subgroup.mem_map] at hab
    obtain ⟨γ', hγ', he⟩ := hab
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at he
    have he' : (a : GL (Fin r) E) = δ * γ' * δ⁻¹ * b := mul_inv_eq_iff_eq_mul.mp he.symm
    have e : lact (δ⁻¹ * (a : GL (Fin r) E)) x = lact γ' (lact (δ⁻¹ * (b : GL (Fin r) E)) x) := by
      rw [← FundSetPf.lact_mul, he']
      congr 1
      group
    have h1 : lact (1 : GL (Fin r) E)⁻¹ (lact (δ⁻¹ * (a : GL (Fin r) E)) x) ∈ S := by
      rw [inv_one, FundSetPf.lact_one]; exact ha
    have h2 : lact γ'⁻¹ (lact (δ⁻¹ * (a : GL (Fin r) E)) x) ∈ S := by
      rw [e, FundSetPf.lact_inv]; exact hb
    have h3 := GlobalTheory.Unfold.unique_translate Y hF' Y.Γ.one_mem hγ' h1 h2
    subst h3
    have : a = b := Subtype.ext (by rw [he']; group)
    subst this
    rfl
  have surj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ', hγ', hm⟩ := hx ((g⁻¹ : Γ) : GL (Fin r) E) (g⁻¹).2
      let c : Γ := ⟨δ * γ'⁻¹ * δ⁻¹, hmem _ (Y.Γ.inv_mem hγ')⟩
      refine ⟨⟨c * g⁻¹, ?_⟩, ?_⟩
      · show lact (δ⁻¹ * ((c * g⁻¹ : Γ) : GL (Fin r) E)) x ∈ S
        have e : δ⁻¹ * ((c * g⁻¹ : Γ) : GL (Fin r) E) = γ'⁻¹ * (δ⁻¹ * ((g⁻¹ : Γ) : GL (Fin r) E)) := by
          simp only [c, Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [e]; exact hm
      · simp only [f]
        rw [QuotientGroup.eq, inv_inv, inv_mul_cancel_right, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        exact ⟨γ'⁻¹, Y.Γ.inv_mem hγ', by simp [c, MulAut.conj_apply]⟩
  have hA : ∀ γ : Γ, S.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (lact (δ⁻¹ * (γ : GL (Fin r) E)) x) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) γ := by
    intro γ
    by_cases h : γ ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ S from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ S from h)]
  rw [tsum_congr hA, ← tsum_subtype A (fun _ => (1 : ℝ≥0∞))]
  have e2 := (Equiv.ofBijective f ⟨inj, surj⟩).tsum_eq (fun _ => (1 : ℝ≥0∞))
  rw [e2]
  have hc : Nat.card (Γ ⧸ H.subgroupOf Γ) ≠ 0 := by
    rwa [← Subgroup.index_eq_card]
  haveI : Finite (Γ ⧸ H.subgroupOf Γ) := Nat.finite_of_card_ne_zero hc
  haveI := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card, Subgroup.relIndex, Subgroup.index_eq_card]
