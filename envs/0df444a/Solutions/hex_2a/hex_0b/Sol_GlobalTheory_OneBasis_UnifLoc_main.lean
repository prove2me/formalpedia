-- Prove2me | solution 1 for GlobalTheory.OneBasis.UnifLoc.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:34:33.660472+00:00
-- url     : https://prove2.me/submissions/a037fa0a-0f5c-45ce-afae-dda50d091156

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FromGtOfMemUnitGrp
import Definitions.hex_3f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralFamilyValuesTorsionTorusExtensionStatement
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroupStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointUnitValuePrimitiveIntegralFamiStatement
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_4b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslatesStatement
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamilies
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
import Theorems.hex_f7.hex_9f.Thm_GlobalTheory_T_theta_constant_valuations_units_every_coset
import Theorems.hex_99.hex_db.Thm_GlobalTheory_T_torusExtension_torsion_mem_unitThetaConstantGroup
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_af.hex_c5.Thm_GlobalTheory_T_valuation_nonneg_iff_span_multiplicationTranslates
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_dc.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_val_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnifLoc
theorem solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ m n : ℕ, Odd m → IsUnit (m : V) → 3 ≤ m → n.Prime → Odd n → IsUnit (n : V) → ∀ O : ValuationSubring F, (∀ x, x ∈ O ↔ 0 ≤ v x) → ∀ (r : ℕ) (cls : Fin r → D.toPre.X) (b τ : Fin r → SecA A F (m ^ 2)) (s : Fin r → Fam D.toPre F (m ^ 2)) (B : Matrix (Fin r) (Fin r) F), Norms D Q v (m ^ 2) cls s → (∀ i, U.ExpandsF F (m ^ 2) w₀ (b i) (s i)) → (∀ t, ∃! a, Cmb τ a t) → (∀ i, Cmb τ (B i) (b i)) → ∀ (d : ℕ) (κ : F), v κ = (((d : ℚ) * (∑ i, (Q (cls i) : ℚ)) / (m ^ 2 : ℕ) : ℚ) : WithTop ℚ) → (tab ρ m th τ).Loc O B n d κ := by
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
