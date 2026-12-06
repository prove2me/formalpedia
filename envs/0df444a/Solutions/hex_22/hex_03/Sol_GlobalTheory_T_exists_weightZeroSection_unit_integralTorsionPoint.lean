-- Prove2me | solution 1 for GlobalTheory.T.exists_weightZeroSection_unit_integralTorsionPoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:41.381507+00:00
-- url     : https://prove2.me/submissions/60282852-09f9-4f48-bd64-ac7a64de50db

import Mathlib
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPointStatement
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_GermJets_nuGe_sum
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_12.hex_90.Thm_GlobalTheory_T_primitive_expansion_thetaPullback_heisenbergTranslates
import Theorems.hex_31.hex_47.Thm_GlobalTheory_T_weightSpace_values_integralTorsion_bound_shortestVector
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_ThetaRep_finrank_secM
import Theorems.hex_8a.hex_13.Thm_GlobalTheory_ThetaSpan_eq_sum_translates
import Theorems.hex_1d.hex_bc.Thm_GlobalTheory_ThetaSpan_exists_comm
import Theorems.hex_ce.hex_08.Thm_GlobalTheory_ThetaSpan_exists_operators
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_ThetaSpan_exists_pos_le
import Theorems.hex_2f.hex_83.Thm_GlobalTheory_ThetaSpan_exists_value
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_UT_EvalZero_value_at_origin
import Theorems.hex_a2.hex_66.Thm_GlobalTheory_UT_dim_eq_rank_add_dim
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_UT_exists_prim_generator
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_f5.hex_2b.Thm_GlobalTheory_ZH_PerpTorus_exists_torus_point
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_ab.hex_7b.Thm_GlobalTheory_ZH_SecValue_act_fix
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_ZH_SecValue_exists_unit_value
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_ZH_SecValue_isComb_iff
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_ZH_SecValue_kon_surj
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_comb
import Theorems.hex_3e.hex_5d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_of_fixed
import Theorems.hex_71.hex_f5.Thm_GlobalTheory_ZH_WeightZeroUnit_eq_proj_zero
import Theorems.hex_bc.hex_1b.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_label
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_17.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_isUnit_of_dvd
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_ZH_WeightZeroUnit_level_pos
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_ZH_WeightZeroUnit_quadratic_nonneg
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_ZH_comb_smul
import Theorems.hex_50.hex_50.Thm_GlobalTheory_ZH_isActOf_smul_of_thC
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_ZH_utest_geom_nonempty
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_fb.hex_cc.Thm_GlobalTheory_laws_third_to_sixth_of_laws
import Theorems.hex_7e.hex_b9.Thm_GlobalTheory_nuGe_iff_of_isActOf_of_qkToAkU
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
namespace GlobalTheory.UT
open GlobalTheory.ThetaSpan
theorem nuGe_zero_iff_span_translates : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ (m : ℕ), Odd m → IsUnit (m : V) → 3 ≤ m → ∀ s : Fam D.toPre F (m ^ 2), NuGe D Q F v (m ^ 2) s 0 ↔ ∃ (n : ℕ) (a : Fin n → F) (x : Fin n → (TFK (R := V) F ⟶ A.A)) (t : Fin n → SecA A F (m ^ 2)) (c : Fin n → F) (r : Fin n → Fam D.toPre F (m ^ 2)), (∀ i, 0 ≤ v (a i) ∧ x i ^ (m ^ 2) = 1 ∧ ThC A ρ m th (x i) (t i) (c i) ∧ U.ExpandsF F (m ^ 2) w₀ (t i) (r i)) ∧ s = ∑ i, a i • r i := by
  intro hLL hBC hVR hTW hUU V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hth hprim m hm hmu _ s
  have hL := hLL.1
  have hP := GlobalTheory.T.primitive_expansion_thetaPullback_heisenbergTranslates hLL hBC hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hth hprim m hm hmu
  constructor
  swap
  · rintro ⟨n, a, x, t, c, r, h, rfl⟩
    refine GlobalTheory.GermJets.nuGe_sum _ _ _ fun i _ => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h i
    have := NuGe.smul Q (q := 0) h₁ ((isSmul_iff _ _ _).2 rfl) (hP _ _ _ _ h₂ h₃ h₄).1
    rwa [add_zero] at this
  intro hs
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hN1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  have hvm : v (m : F) = 0 := by
    have := hv (algebraMap V (FractionRing V) m) 0 ⟨hmu.unit, by simp⟩
    rwa [map_natCast, map_natCast] at this
  have hm0 : (m : F) ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hvm
    exact WithTop.top_ne_zero hvm
  have hN0 : ((m ^ 2 : ℕ) : F) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hm0
  obtain ⟨hB, hlin⟩ := expBijF_and_expandsF_lin hLL V _ hA D A G hG U
  have hdim : A.g = D.toPre.rank + D.toPre.P.g := dim_eq_rank_add_dim hLL V _ hA D A G hG U
  obtain ⟨f, hf₁, hf₂, -⟩ := GlobalTheory.TorsionIso.torsion_eq hLL V _ hA D A G hG U F (m ^ 2) hN1
  have hT := GlobalTheory.existsUnique_thetaConst hLL V A F ρ hN.2.1 m hm th
  obtain ⟨b, hbi, hb0, hb⟩ := hUU V ϖ hϖ D Q hQ F v hv (Or.inl inferInstance) (m ^ 2) hN1
  obtain ⟨hB₁, hB₂⟩ := hB F (m ^ 2) hN1 w₀ hN.1

  choose E hE hEu using hB₁
  let κ : F ≃+* Γ((TFK (R := V) F).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv
  have hEb : Function.Bijective E := by
    refine ⟨fun a a' h => (hB₂ (E a)).unique (hE _) (h ▸ hE a'), fun r => ?_⟩
    obtain ⟨t, ht, -⟩ := hB₂ r
    exact ⟨t, (hEu t r ht).symm⟩
  obtain ⟨hrk, T₀, hact, hcomm⟩ := exists_operators hL.globalFns A ((m ^ 2 : ℕ) : ℤ) (TFK (R := V) F) κ E hEb
    fun c t t' t'' h => (hEu _ _ (hlin F (m ^ 2) w₀ t t' t'' _ _ c (hE _) (hE _) h)).symm
  replace hrk : Module.finrank F (Fam D.toPre F (m ^ 2)) = (m ^ 2) ^ A.g :=
    hrk.trans (ThetaRep.finrank_secM hL.secBaseChange A hN1 (jFK (R := V) F))
  haveI : Module.Finite F (Fam D.toPre F (m ^ 2)) := Module.finite_of_finrank_pos (by rw [hrk]; positivity)
  let B := basisOfLinearIndependentOfCardEqFinrank' b hbi (by rw [Fintype.card_fin, hrk, hdim])
  have hBb : ∀ i, B i = b i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  have hint : ∀ r, NuGe D Q F v (m ^ 2) r 0 → ∀ i, 0 ≤ v (B.repr r i) := fun r hr i => by
    obtain ⟨c, h₁, rfl⟩ := (hb r).1 hr
    simp only [← hBb]
    rw [B.repr_sum_self]
    exact h₁ i

  have hcard : Nat.card {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1} = (m ^ 2) ^ (2 * A.g) :=
    (hL.mulN _ A (m ^ 2) hN1).2.2.2.2 F (jFK (R := V) F) hN0
  haveI : Finite {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  letI := Fintype.ofFinite {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1}
  have hθ : ∀ x : {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1},
      ∃ θ, SymLift A.A A.L ((m ^ 2 : ℕ) : ℤ) (m ^ 2) x.1 θ := fun x => by
    obtain ⟨_, ⟨_, _, θ, -, -, -, h, -⟩, -⟩ := hT x.1 x.2
    exact ⟨θ, h⟩
  choose θ hθ using hθ
  obtain ⟨e, he, hsep⟩ := exists_comm hL A (jFK (R := V) F) hN0 θ fun a => (hθ a).pt_eq
  let T := fun x => T₀ (θ x)
  choose act hact hTa using hact
  have hnu : ∀ x r q, NuGe D Q F v (m ^ 2) r q ↔ NuGe D Q F v (m ^ 2) (T x r) q := fun x r q => by
    obtain ⟨a, rfl⟩ := hEb.2 r
    obtain ⟨p, hp⟩ := hf₂ x.1 x.2
    rw [← hTa]
    exact nuGe_iff_of_isActOf_of_qkToAkU hL hTW V ϖ hϖ D A G U hB Q hQ F v hv (m ^ 2) hN1 w₀ hN.1 (θ x) p
      ((hf₁ p _).2 ((hθ x).pt_eq.trans hp.symm)) (m ^ 2) hN1 (by rw [(hθ x).pt_eq]; exact x.2) (hθ x).pow_eq
      _ _ _ _ (hE _) (hE _) (hact _ _) q

  obtain ⟨_, ⟨α, s₁, -, a₁, a₂, a₃, -⟩, -⟩ := hT 1 (one_pow _)
  choose c hcv using fun x => exists_value A hN.2.1 (k := m ^ 2) (act (θ x) s₁)
  have hC : ∀ x, ThC A ρ m th x.1 (act (θ x) s₁) (c x) := fun x =>
    ⟨α, s₁, θ x, a₁, a₂, a₃, hθ x, hact _ _, hcv x⟩
  set s₀ := E s₁ with hs₀
  have hEx : ∀ x, U.ExpandsF F (m ^ 2) w₀ (act (θ x) s₁) (T x s₀) := fun x => by
    rw [hs₀, ← hTa]; exact hE _
  obtain ⟨p₁, p₂⟩ := hP _ _ _ _ (one_pow _) (hC ⟨1, one_pow _⟩) (hEx _)
  rw [← hnu] at p₁
  simp only [← hnu] at p₂
  obtain ⟨i, hi⟩ : ∃ i, v (B.repr s₀ i) = 0 := by
    by_contra h
    push Not at h
    obtain ⟨r, hr, hr'⟩ := exists_pos_le (fun i => v (B.repr s₀ i)) fun i => lt_of_le_of_ne (hint _ p₁ i) (h i).symm
    refine p₂ r hr ?_
    rw [← B.sum_repr s₀]
    refine GlobalTheory.GermJets.nuGe_sum _ _ _ fun i _ => ?_
    have := NuGe.smul Q (hr' i) ((isSmul_iff _ _ _).2 rfl) (hb0 i)
    rwa [zero_add, ← hBb] at this
  have hi0 : B.coord i s₀ ≠ 0 := fun h => by
    rw [show B.repr s₀ i = 0 from h, AddValuation.map_zero] at hi
    exact WithTop.top_ne_zero hi
  have key := eq_sum_translates T (fun x y => κ.symm (e x y).val) (fun x y => hcomm _ _ _ (he x y))
    (fun x y h => by
      obtain ⟨z, hz⟩ := hsep x y h
      exact ⟨z, fun h' => hz (Units.ext (κ.symm.injective h'))⟩)
    (by rw [← Nat.card_eq_fintype_card, hcard, hrk, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring)
    (by rw [hrk, Nat.cast_pow]; exact pow_ne_zero _ hN0) (B.coord i) s₀ hi0 s
  let j := (Fintype.equivFin {x : TFK (R := V) F ⟶ A.A // x ^ (m ^ 2) = 1}).symm
  refine ⟨_, _, fun k => (j k).1, _, fun k => c (j k), fun k => T (j k) s₀,
    fun k => ⟨?_, (j k).2, hC _, hEx _⟩, key.trans (Equiv.sum_comp j _).symm⟩
  have h₁ := hint ((T (j k)).symm s) ((hnu (j k) _ _).2 (by rwa [LinearEquiv.apply_symm_apply])) i
  have h₂ : v ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀) = 0 := by
    rw [AddValuation.map_mul, hrk, Nat.cast_pow, Nat.cast_pow, AddValuation.map_pow, AddValuation.map_pow, hvm,
      smul_zero, smul_zero, zero_add]
    exact hi
  have h₃ : (Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀ ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at h₂
    exact WithTop.top_ne_zero h₂
  have h₄ := AddValuation.map_mul v (B.coord i ((T (j k)).symm s) /
    ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀))
    ((Module.finrank F (Fam D.toPre F (m ^ 2)) : F) * B.coord i s₀)
  rw [div_mul_cancel₀ _ h₃, h₂, add_zero] at h₄
  exact h₄ ▸ h₁
end GlobalTheory.UT
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.valuation_nonneg_iff_span_multiplicationTranslates : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ (m : ℕ), Odd m → IsUnit (m : V) → 3 ≤ m → ∀ s : Fam D.toPre F (m ^ 2), NuGe D Q F v (m ^ 2) s 0 ↔ ∃ (n : ℕ) (a : Fin n → F) (x : Fin n → (TFK (R := V) F ⟶ A.A)) (t : Fin n → SecA A F (m ^ 2)) (c : Fin n → F) (r : Fin n → Fam D.toPre F (m ^ 2)), (∀ i, 0 ≤ v (a i) ∧ x i ^ (m ^ 2) = 1 ∧ ThC A ρ m th (x i) (t i) (c i) ∧ U.ExpandsF F (m ^ 2) w₀ (t i) (r i)) ∧ s = ∑ i, a i • r i := by
  first | exact @GlobalTheory.UT.nuGe_zero_iff_span_translates | exact GlobalTheory.UT.nuGe_zero_iff_span_translates | (intros; apply GlobalTheory.UT.nuGe_zero_iff_span_translates <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ZH
theorem exists_isComb_translates_of_nuGe : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th' : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th' ϑ → Prim D Q v ϑ → ∀ (m N : ℕ), Odd m → IsUnit (m : V) → 3 ≤ m → N = m ^ 2 → ∀ (th : SecA A F 1) (c : F), IsComb (fun _ : Unit => th') (fun _ => c) th → ∀ (α : LB.Gen (LB.LinComb A.L (K := Fin 2) ![(snd (TFK (R := V) F) A.A).left, (snd (TFK (R := V) F) A.A ^ m).left] ![(N : ℤ), -((1 : ℕ) : ℤ)])) (s₀ : SecA A F N), α.IsGen → LB.Gen.Corr A.L _ _ _ _ (LB.pullGen A.L _ _ α (ptSecT A.A 1).left) (rigT A.A A.L ρ (TFK (R := V) F) ((N : ℤ) - 1)) → IsTwistPull A.A A.L (mulT A.A _ m) (snd _ A.A ^ m) (lift_snd _ _) (N : ℤ) ((1 : ℕ) : ℤ) α th s₀ → ∀ (σ σ₁ : SecA A F N) (s : Fam D.toPre F N), U.ExpandsF F N w₀ σ s → NuGe D Q F v N s 0 → IsComb (fun _ : Unit => σ) (fun _ => c) σ₁ → ∃ (n : ℕ) (a : Fin n → F) (x : Fin n → (TFK (R := V) F ⟶ A.A)) (t : Fin n → SecA A F N), (∀ i, 0 ≤ v (a i) ∧ x i ^ N = 1 ∧ ∀ θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := V) F), SymLift A.A A.L N N (x i) θ → IsActOf A.A A.L N θ s₀ (t i)) ∧ IsComb t a σ₁ := by
  intro hLL hBC hVR hTW hUU V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th' ϑ hth hprim m N hm hmu h3
    hNm th c hthc α s₀ hα hn hs₀ σ σ₁ s hσ hs hσ₁
  subst hNm
  have hLaw : Laws := hLL.1
  obtain ⟨n, a, x, t', c', r, h, rfl⟩ := (GlobalTheory.T.valuation_nonneg_iff_span_multiplicationTranslates hLL hBC hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th' ϑ
    hth hprim m hm hmu h3 s).1 hs
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hN1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  obtain ⟨hB, hlin⟩ := expBijF_and_expandsF_lin hLL V _ hA D A G hG U
  obtain ⟨hB₁, hB₂⟩ := hB F (m ^ 2) hN1 w₀ hN.1
  let T := TFK (R := V) F
  let κ : F ≃+* Γ(T.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of F)).symm.commRingCatIsoToRingEquiv

  have hsum : ∀ S : Finset (Fin n), U.ExpandsF F (m ^ 2) w₀
      (SecM.toSec A.A (∑ i ∈ S, κ (a i) • SecM.ofSec A.A (t' i))) (∑ i ∈ S, a i • r i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have := hlin F (m ^ 2) w₀ σ σ (SecM.toSec A.A (κ (-1) • SecM.ofSec A.A σ + SecM.ofSec A.A σ)) _ _ (-1) hσ hσ
        fun j => rfl
      rw [map_neg, map_one, neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_cancel] at this
      rw [Finset.sum_empty, Finset.sum_empty]
      exact this
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact hlin F (m ^ 2) w₀ _ _ _ _ _ (a i) (h i).2.2.2 ih fun j => rfl
  have eth : ∀ j, th.f j = liftFun A.A _ (κ c) * th'.f j := fun j => (hthc j).trans (Fintype.sum_unique _)
  refine ⟨n, a, x, fun i => SecM.toSec A.A (κ c • SecM.ofSec A.A (t' i)), fun i => ⟨(h i).1, (h i).2.1, fun θ hθ => ?_⟩,
    fun j => ?_⟩
  · exact isActOf_smul_of_thC hLaw A hm eth hα hn hs₀ (h i).2.1 (h i).2.2.1 hθ
  · exact comb_smul (a := fun i => κ (a i)) (c := κ c) ((hB₂ _).unique hσ (hsum Finset.univ))
      (fun j => (hσ₁ j).trans (Fintype.sum_unique _)) j
end GlobalTheory.ZH
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH.WeightZeroUnit
open GlobalTheory.ZH.SecValue
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
set_option maxHeartbeats 2000000
theorem main : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (∀ h ∈ l.yy.ker, ∃ i, ‖∑ j, y₀ (algebraMap o S.R (S.proj _ (l.wt 0) j i)) * y₀ ⟨S.ev h j, S.ev_mem h j⟩‖ = S.delta y₀) := by
  intro hL hL2 hU o Ω _ _ _ _ S ρ p _ y₀ u l hy h hh
  have hTB := GlobalTheory.twistBaseChange
  obtain ⟨h3, h4, h5, -⟩ := GlobalTheory.laws_third_to_sixth_of_laws hL hTB
  have hLL : LL := ⟨hL, hL2, h3, h4, h5⟩
  have hT := twistBCSpan_of hTB
  have hVR : TWM.VRatioGtStatement := GlobalTheory.RatioVal.main
  have hTW := (GlobalTheory.twisting_statements_of_laws hL hTB).1
  have hUU : UUStatement := GlobalTheory.UnitBallFree.main hL.globalFns hTB
  have := charZero u
  have hA : AdmBase u.V (maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible u.V
  choose Q hQ using QForm.exists_QVal hϖ u.D
  obtain ⟨v, hv, -, hvn⟩ := GlobalTheory.NormValuation.main p u.V u.norm_le ϖ hϖ
  obtain ⟨g⟩ := GlobalTheory.ZH.utest_geom_nonempty hL o Ω S ρ p y₀ u
  obtain ⟨w₀, hw₀⟩ := (GlobalTheory.UT.EvalZero.value_at_origin hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p)).2.1
    g.rig g.rig_gen
  obtain ⟨th', ϑ, hϑ, hprim, hgen⟩ := GlobalTheory.UT.exists_prim_generator hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ hw₀.1
  obtain ⟨c₀, hc⟩ := hgen g.th
  obtain ⟨c, rfl⟩ := kon_surj c₀
  have hcomb : IsComb (fun _ : Unit => th') (fun _ => c) g.th := fun j => by
    rw [Fintype.sum_unique]; exact hc j

  have hδ : S.delta y₀ ≤ ‖c‖ := by
    have : NeZero (S.r * S.N) := ⟨Nat.one_le_iff_ne_zero.1 (level_pos S)⟩
    obtain ⟨x, hx⟩ : ∃ x, ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀ := exists_eq_ciSup_of_finite
    obtain ⟨f, h1, h2, -⟩ := hU u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) (S.r * S.N) (level_pos S)
    obtain ⟨q, hq⟩ := h2 (g.pt x) (g.fr_tors x).1
    have hqx := (h1 _ _).2 hq.symm
    obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A th') (g.fr_tors x).2.1
    have h0 := value_nonneg_all hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ (PadicAlgCl p) v hv u.A u.G u.semi u.U
      w₀ g.rig hw₀ _ (level_pos S) q _ hqx _ (g.fr_tors x) th' ϑ c' hϑ hprim.1 hc'
    have e := hc'.smul c
    rw [← Fintype.sum_unique (fun _ : Unit => kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A th'),
      ← (isComb_iff _ _ _).1 hcomb] at e
    rw [← hx, ValM.unique (σ := SecM.ofSec u.A.A g.th) (g.th_val x) e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hvn c').1.1 h0)

  have hn3 : 3 ≤ ρ.n := by
    have := ρ.n_prime.two_le
    obtain ⟨a, ha⟩ := ρ.n_odd
    omega
  have hm3 : 3 ≤ ρ.n ^ ρ.k := hn3.trans (Nat.le_self_pow (by have := ρ.two_le; omega) _)
  have hN4 : 4 ≤ S.N := by rw [ρ.N_eq]; nlinarith
  have hNo : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
  obtain ⟨q, hq, hqx⟩ := exists_rep hU l g hh
  obtain ⟨s, hν, hsupp, hunit⟩ := exists_unit_value hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ _ S.N (level_pos S) hN4 q _ hq hqx _ (g.fr_tors h)
  obtain ⟨σ, hσ, -⟩ := ((GlobalTheory.UT.expBijF_and_expandsF_lin hLL u.V _ hA u.D u.A u.G u.semi u.U).1 (PadicAlgCl p) S.N
    hNo.pos w₀ hw₀.1).2 s
  obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A σ) (g.fr_tors h).2.1
  have hc1 : ‖c'‖ = 1 := (hvn c').2.1 (hunit σ c' hσ hc')

  obtain ⟨act, hact, -⟩ := GlobalTheory.thetaGrp_acts_linearly hL.globalFns _ u.A (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p))
  have hU_act : ∀ a i, act (g.U a) (SecM.ofSec u.A.A (g.s i)) =
      ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ a j i))) • SecM.ofSec u.A.A (g.s j) := fun a i =>
    (isComb_iff _ _ _).1 ((g.U_act a i (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A (g.s i))))).1
      ((hact _ _ _).2 rfl))
  obtain ⟨n, a, x, t, hx, hsum⟩ := GlobalTheory.ZH.exists_isComb_translates_of_nuGe hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ th' ϑ hϑ hprim (ρ.n ^ ρ.k) S.N ρ.n_odd.pow
    (isUnit_of_dvd u hy (by rw [ρ.N_eq]; exact Dvd.dvd.mul_left (dvd_pow_self _ two_ne_zero) _)) hm3 ρ.N_eq g.th c hcomb
    g.α (g.s ρ.i₀) g.α_gen g.α_norm g.s_zero σ (SecM.toSec u.A.A (kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ)) s hσ hν
    ((isComb_iff _ _ _).2 (by rw [Fintype.sum_unique]; rfl))
  choose lab hlab using fun i => exists_label g (x i) (hx i).2.1
  have ht : ∀ i, SecM.ofSec u.A.A (t i) = ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))) •
      SecM.ofSec u.A.A (g.s j) := fun i =>
    ((hact _ _ _).1 ((hx i).2.2 (g.U (lab i)) (hlab i ▸ g.U_sym (lab i)))).symm.trans (hU_act _ _)
  let b : S.J → PadicAlgCl p := fun j => ∑ i, a i * y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))
  have hb : ∀ j, ‖b j‖ ≤ 1 := fun j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul]
    exact mul_le_one₀ ((hvn _).1.1 (hx i).1) (norm_nonneg _) (hy _)
  have hσb : kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ =
      ∑ j, kon u.V (PadicAlgCl p) (b j) • SecM.ofSec u.A.A (g.s j) :=
    comb_comb (kon u.V (PadicAlgCl p)) ((isComb_iff _ _ _).1 hsum) ht

  have key := eq_proj_zero (y₀.comp (algebraMap o S.R)) (S.perp l.yy.ker) b (fun j => y₀ ⟨S.ev h j, S.ev_mem h j⟩)
    (c * c') fun a ha => by
      obtain ⟨q', τ, hq', hτ, hqa, hτv⟩ := GlobalTheory.ZH.PerpTorus.exists_torus_point hLL hU o Ω S ρ p y₀ u l g a ha
      have fix : act (g.U a) (SecM.ofSec u.A.A σ) = SecM.ofSec u.A.A σ := congrArg (SecM.ofSec u.A.A)
        (act_fix hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p) S.N hNo q' τ _ hq' hτ hqa (g.U a) (g.U_sym a)
          w₀ hw₀.1 σ (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A σ))) s hσ (fun β => by
            by_cases hβ : ∀ z : u.D.toPre.X, β ≠ S.N • z
            · exact .inr (hsupp β hβ)
            · obtain ⟨z, hz⟩ := not_forall.1 hβ
              obtain rfl := not_not.1 hz
              refine .inl (Units.ext ?_)
              rw [hτv, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.val_zero,
                pow_zero, map_one, map_one, Units.val_one]) ((hact _ _ _).2 rfl))
      have e := hc'.smul c
      rw [comb_of_fixed (act (g.U a)) hσb fix (hU_act a)] at e
      exact e.unique (ValM.sum hL (g.fr_tors h).2.1 _ fun i =>
        (ValM.sum hL (g.fr_tors h).2.1 _ fun j => ValM.smul (σ := SecM.ofSec u.A.A (g.s j)) (g.ev_val h j) _).smul _)
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := Finset.univ) Finset.univ_nonempty
    fun i => b i * ∑ j, (y₀.comp (algebraMap o S.R)) (S.proj (S.perp l.yy.ker) 0 j i) * y₀ ⟨S.ev h j, S.ev_mem h j⟩
  rw [← key, norm_mul, norm_mul, hc1, _root_.mul_one] at hi
  have hle := GlobalTheory.T.weightSpace_values_integralTorsion_bound_shortestVector hL hL2 hU o Ω S ρ p y₀ u l hy 0 (fun v₀ => by
    rw [map_zero]; exact quadratic_nonneg _ l.pos _) h hh i
  rw [map_zero l.q, zero_div, neg_zero, Real.exp_zero, _root_.mul_one] at hle
  refine ⟨i, le_antisymm hle ?_⟩
  rw [map_zero l.wt]
  exact hδ.trans (hi.trans (mul_le_of_le_one_left (norm_nonneg _) (hb i)))
end GlobalTheory.ZH.WeightZeroUnit
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (∀ h ∈ l.yy.ker, ∃ i, ‖∑ j, y₀ (algebraMap o S.R (S.proj _ (l.wt 0) j i)) * y₀ ⟨S.ev h j, S.ev_mem h j⟩‖ = S.delta y₀) := by
  first | exact @GlobalTheory.ZH.WeightZeroUnit.main | exact GlobalTheory.ZH.WeightZeroUnit.main | (intros; apply GlobalTheory.ZH.WeightZeroUnit.main <;> assumption)
