-- Prove2me | solution 1 for GlobalTheory.T.uniformised_table_lattice_integral_families
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:08:09.26751+00:00
-- url     : https://prove2.me/submissions/a79d8c5b-e0ff-4c35-a52e-dba375d5ef9c

import Mathlib
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamilies
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamiliesStatement
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_GermJets_nuGe_sum
import Theorems.hex_b8.hex_3c.Thm_GlobalTheory_OneBasis_UnifLoc_cmb_comp
import Theorems.hex_59.hex_95.Thm_GlobalTheory_OneBasis_UnifLoc_div_mem_iff
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_OneBasis_UnifLoc_exists_cmb
import Theorems.hex_da.hex_5e.Thm_GlobalTheory_OneBasis_UnifLoc_rel_cmb
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_OneBasis_UnifLoc_sec_ext
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_OneBasis_UnifLoc_v_prod
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_OneBasis_UnifLoc_valAt_cmb
import Theorems.hex_81.hex_1f.Thm_GlobalTheory_OneBasis_UnifLoc_valuation_eq_of
import Theorems.hex_c0.hex_68.Thm_GlobalTheory_OneBasis_UnitGrp_fromGt_of_mem_unitGrp
import Theorems.hex_29.hex_eb.Thm_GlobalTheory_OneBasis_valuation_eq_one_iff
import Theorems.hex_24.hex_b0.Thm_GlobalTheory_T_exists_torsionPoint_unit_value_primitive_integral_family
import Theorems.hex_e0.hex_f5.Thm_GlobalTheory_T_integral_family_values_torsion_torusExtension
import Theorems.hex_12.hex_90.Thm_GlobalTheory_T_primitive_expansion_thetaPullback_heisenbergTranslates
import Theorems.hex_f7.hex_9f.Thm_GlobalTheory_T_theta_constant_valuations_units_every_coset
import Theorems.hex_99.hex_db.Thm_GlobalTheory_T_torusExtension_torsion_mem_unitThetaConstantGroup
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_ThetaRep_finrank_secM
import Theorems.hex_8a.hex_13.Thm_GlobalTheory_ThetaSpan_eq_sum_translates
import Theorems.hex_1d.hex_bc.Thm_GlobalTheory_ThetaSpan_exists_comm
import Theorems.hex_ce.hex_08.Thm_GlobalTheory_ThetaSpan_exists_operators
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_ThetaSpan_exists_pos_le
import Theorems.hex_2f.hex_83.Thm_GlobalTheory_ThetaSpan_exists_value
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_a2.hex_66.Thm_GlobalTheory_UT_dim_eq_rank_add_dim
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_7e.hex_b9.Thm_GlobalTheory_nuGe_iff_of_isActOf_of_qkToAkU
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_dc.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_val_eq
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
namespace GlobalTheory.OneBasis.UnifLoc
theorem main : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ m n : ℕ, Odd m → IsUnit (m : V) → 3 ≤ m → n.Prime → Odd n → IsUnit (n : V) → ∀ O : ValuationSubring F, (∀ x, x ∈ O ↔ 0 ≤ v x) → ∀ (r : ℕ) (cls : Fin r → D.toPre.X) (b τ : Fin r → SecA A F (m ^ 2)) (s : Fin r → Fam D.toPre F (m ^ 2)) (B : Matrix (Fin r) (Fin r) F), Norms D Q v (m ^ 2) cls s → (∀ i, U.ExpandsF F (m ^ 2) w₀ (b i) (s i)) → (∀ t, ∃! a, Cmb τ a t) → (∀ i, Cmb τ (B i) (b i)) → ∀ (d : ℕ) (κ : F), v κ = (((d : ℚ) * (∑ i, (Q (cls i) : ℚ)) / (m ^ 2 : ℕ) : ℚ) : WithTop ℚ) → (tab ρ m th τ).Loc O B n d κ := by
  intro hL h₁ h₂ h₃ h₄ V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hE hP m n hm hmu hm3 hn hno hnu
    O hO r cls b τ s B hs hb hτ hB d κ hκ
  classical
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  have hQ0 : ∀ χ, 0 ≤ Q χ := fun χ => by
    by_cases h : χ = 0
    · rw [h, QForm.Q_zero hϖ D hQ]
    · have := QForm.Q_pos hϖ D hQ h; omega
  obtain ⟨hbij, hlin⟩ := expBijF_and_expandsF_lin hL V _ hA D A G hG U
  obtain ⟨b₁, b₂⟩ := hbij F (m ^ 2) hm1 w₀ hN.1
  have hcb : ∀ a t, Cmb b a t → U.ExpandsF F (m ^ 2) w₀ t (∑ i, a i • s i) := fun a t h =>
    rel_cmb (X := U.ExpandsF F (m ^ 2) w₀) (fun t => (b₁ t).exists)
      (fun t t' t'' s s' c h h' e => hlin F _ w₀ t t' t'' s s' c h h' e) b s a t hb h
  have key : ∀ a t, Cmb τ (Matrix.vecMul a B) t → U.ExpandsF F (m ^ 2) w₀ t (∑ i, a i • s i) := fun a t h => by
    obtain ⟨t', ht'⟩ := exists_cmb b a
    obtain rfl : t = t' := sec_ext _ _ fun j => (h j).trans (cmb_comp hB ht' j).symm
    exact hcb a _ ht'
  have hinj : ∀ a a' : Fin r → F, ∑ i, a i • s i = ∑ i, a' i • s i → a = a' := fun a a' h =>
    (hs.1 (∑ i, a i • s i)).unique rfl h
  have hdet : B.det ≠ 0 := fun h => by
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    obtain ⟨t, ht⟩ := exists_cmb τ (0 : Fin r → F)
    exact ha0 (hinj _ _ ((b₁ t).unique (key a t (ha ▸ ht)) (key 0 t ((Matrix.zero_vecMul B).symm ▸ ht))))
  have hBB : ∀ e : Fin r → F, Matrix.vecMul (Matrix.vecMul e B⁻¹) B = e := fun e => by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.vecMul_one]
  have hBB' : ∀ e : Fin r → F, Matrix.vecMul (Matrix.vecMul e B) B⁻¹ = e := fun e => by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.vecMul_one]
  have hHs : ∀ k, (tab ρ m th τ).Hs O k = unitGrp v ρ th k := fun k => by
    refine congrArg Subgroup.closure (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨x, c, ⟨hx, t, ht⟩, hc, rfl⟩
      exact ⟨x, t, c, hx, ht, (valuation_eq_one_iff hO c).1 hc, rfl⟩
    · rintro ⟨x, t, c, hx, ht, hc, rfl⟩
      exact ⟨x, c, ⟨hx, t, ht⟩, (valuation_eq_one_iff hO c).2 hc, rfl⟩
  have hnj : ∀ j, IsUnit ((n ^ j : ℕ) : V) := fun j => by rw [Nat.cast_pow]; exact hnu.pow j
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · rintro j x c ⟨hx, t, ht⟩
    obtain ⟨f, f₁, f₂, -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL V _ hA D A G hG U F ((n ^ j) ^ 2) (pow_pos (pow_pos hn.pos j) 2)
    obtain ⟨p, rfl⟩ := f₂ x hx
    have ua := (GlobalTheory.T.theta_constant_valuations_units_every_coset hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hE hP (n ^ j) hno.pow
      (hnj j)).1 p _ t c ((f₁ p _).2 rfl) ht
    exact (hO c).2 (ua.1 0 fun χ => div_nonneg (by exact_mod_cast hQ0 _) (Nat.cast_nonneg _))
  · rintro j h l hh ⟨e, he, hl⟩ i
    rw [hHs] at hh
    have hf := UnitGrp.fromGt_of_mem_unitGrp hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hE hP (n ^ j)
      hno.pow (hnj j) h hh
    have hi : IntGe D v (s i) 0 := by
      have := ((hs.2 (Pi.single i 1) 0).2.1).2 fun i' => by
        by_cases h' : i' = i
        · subst h'; simp
        · simp [Pi.single_eq_of_ne h']
      rwa [Finset.sum_eq_single i (fun i' _ h' => by rw [Pi.single_eq_of_ne h', zero_smul]) (by simp),
        Pi.single_eq_same, one_smul] at this
    exact (hO _).2 (GlobalTheory.T.integral_family_values_torsion_torusExtension hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN (n ^ j) (m ^ 2)
      (pow_pos hn.pos j) hm1 h e (b i) (s i) _ hf he (hb i) hi (valAt_cmb (hB i) hl))
  · rintro a ha ⟨i, hi⟩
    obtain ⟨t, ht⟩ := exists_cmb b a
    obtain ⟨j, x, hj, hx, hval⟩ := GlobalTheory.T.exists_torsionPoint_unit_value_primitive_integral_family hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN (m ^ 2) n
      (by nlinarith) hn hnu t _ (cls i) (hcb a t ht) (((hs.2 a 0).2.1).2 fun i' => (hO _).1 (ha i'))
      fun q hq hV => by
        have := (hs.2 a q).2.2 i hV
        rw [(valuation_eq_one_iff hO _).1 hi, ← WithTop.coe_zero, WithTop.coe_le_coe] at this
        exact absurd this (not_le.2 hq)
    refine ⟨j, x, ?_, ?_⟩
    · rw [hHs]
      exact GlobalTheory.T.torusExtension_torsion_mem_unitThetaConstantGroup hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hE hP n j hn hno hnu hj x hx
    · rintro l ⟨e, he, hl⟩
      rw [valuation_eq_one_iff hO, Matrix.dotProduct_mulVec]
      exact hval e _ he (valAt_cmb (cmb_comp hB ht) hl)
  · have hπ : ∀ i, ∃ π : F, π ≠ 0 ∧ v π = (((Q (cls i) : ℚ) / (m ^ 2 : ℕ) : ℚ) : WithTop ℚ) := fun i => by
      have h0 : (0 : ℚ) ≤ (Q (cls i) : ℚ) / (m ^ 2 : ℕ) := div_nonneg (by exact_mod_cast hQ0 _) (Nat.cast_nonneg _)
      rcases h0.eq_or_lt with h | h
      · exact ⟨1, one_ne_zero, by rw [← h]; simp⟩
      · exact exists_val_eq hv h
    choose π hπ0 hπ using hπ
    have u01 := GlobalTheory.T.valuation_nonneg_iff_span_multiplicationTranslates hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hE hP m hm hmu hm3
    have hnu : ∀ a : Fin r → F, (∀ i, a i / π i ∈ O) ↔ NuGe D Q F v (m ^ 2) (∑ i, a i • s i) 0 := fun a => by
      rw [(hs.2 a 0).1]
      exact forall_congr' fun i => by rw [hO, div_mem_iff v (hπ0 i) (hπ i), zero_add]
    refine ⟨π, hπ0, valuation_eq_of hO ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [v.map_pow, v_prod v _ _ _ hπ, hκ, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_div_assoc,
        Finset.sum_div]
    · obtain ⟨N, c, x, t, c', ρ', h', e⟩ := (u01 _).1 ((hnu a).1 h)
      choose ε hε using fun i => (hτ (t i)).exists
      have hρ : ∀ i, ρ' i = ∑ j, Matrix.vecMul (ε i) B⁻¹ j • s j := fun i =>
        (b₁ (t i)).unique (h' i).2.2.2 (key _ _ ((hBB (ε i)).symm ▸ hε i))
      have ea : a = ∑ i, c i • Matrix.vecMul (ε i) B⁻¹ := hinj _ _ (by
        rw [e]
        simp only [hρ, Finset.smul_sum, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact Finset.sum_comm)
      rw [ea, Matrix.sum_vecMul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.smul_vecMul, hBB]
      exact Submodule.smul_mem _ (⟨c i, (hO _).2 (h' i).1⟩ : O)
        (Submodule.subset_span ⟨x i, (h' i).2.1, t i, c' i, (h' i).2.2.1, hε i⟩)
    · suffices H : ∀ e ∈ Submodule.span O {e | ∃ x, (tab ρ m th τ).E x e},
          ∀ i, Matrix.vecMul e B⁻¹ i / π i ∈ O by
        have := H _ h
        rwa [hBB'] at this
      intro e he
      induction he using Submodule.span_induction with
      | mem e he =>
        obtain ⟨x, hx, t, c, hT, hC⟩ := he
        refine (hnu _).2 ((u01 _).2 ⟨1, fun _ => 1, fun _ => x, fun _ => t, fun _ => c, fun _ => _,
          fun _ => ⟨by simp, hx, hT, key _ t ((hBB e).symm ▸ hC)⟩, by simp⟩)
      | zero => intro i; simp [O.zero_mem]
      | add e e' _ _ ih ih' =>
        intro i
        rw [Matrix.add_vecMul, Pi.add_apply, add_div]
        exact O.add_mem _ _ (ih i) (ih' i)
      | smul c e _ ih =>
        intro i
        change Matrix.vecMul ((c : F) • e) B⁻¹ i / π i ∈ O
        rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
        exact O.mul_mem _ _ c.2 (ih i)
end GlobalTheory.OneBasis.UnifLoc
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option maxHeartbeats 1000000
theorem solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ m n : ℕ, Odd m → IsUnit (m : V) → 3 ≤ m → n.Prime → Odd n → IsUnit (n : V) → ∀ O : ValuationSubring F, (∀ x, x ∈ O ↔ 0 ≤ v x) → ∀ (r : ℕ) (cls : Fin r → D.toPre.X) (b τ : Fin r → SecA A F (m ^ 2)) (s : Fin r → Fam D.toPre F (m ^ 2)) (B : Matrix (Fin r) (Fin r) F), Norms D Q v (m ^ 2) cls s → (∀ i, U.ExpandsF F (m ^ 2) w₀ (b i) (s i)) → (∀ t, ∃! a, Cmb τ a t) → (∀ i, Cmb τ (B i) (b i)) → ∀ (d : ℕ) (κ : F), v κ = (((d : ℚ) * (∑ i, (Q (cls i) : ℚ)) / (m ^ 2 : ℕ) : ℚ) : WithTop ℚ) → (tab ρ m th τ).Loc O B n d κ := by
  first | exact @GlobalTheory.OneBasis.UnifLoc.main | exact GlobalTheory.OneBasis.UnifLoc.main | (intros; apply GlobalTheory.OneBasis.UnifLoc.main <;> assumption)
