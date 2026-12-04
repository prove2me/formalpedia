-- Prove2me | solution 1 for GlobalTheory.OneBasis.UnitGen.fromGt_mem_unitGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:49:31.611009+00:00
-- url     : https://prove2.me/submissions/a556ccb4-6c5f-407c-bac2-ef7e2b3cf5c8

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_3c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroup
import Theorems.hex_87.hex_a2.Thm_GlobalTheory_OneBasis_UnitGen_mem_of_step
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_f7.hex_9f.Thm_GlobalTheory_T_theta_constant_valuations_units_every_coset
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_T_uniformisation_torsion_maps_compatible_in_level
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_6e.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_Q_nsmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnitGen
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
namespace GlobalTheory.OneBasis.UnitGen
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → Prim D Q v ϑ → ∀ n j : ℕ, n.Prime → Odd n → IsUnit (n : V) → 2 ≤ j → ∀ x : TFK (R := V) F ⟶ A.A, FromGt U.toUnifPre (n ^ j) x → x ∈ unitGrp v ρ th (n ^ j) := by
  intro hL h₁ h₂ h₃ h₄ V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hE hP n j hn ho hu hj x hx
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hB := D.tau_bimult
  have hdvd : n ∣ n ^ j := dvd_pow_self n (by omega)
  have hdvd₂ : n * n ∣ n ^ j := by rw [← pow_two]; exact pow_dvd_pow n hj
  have hm : Odd (n ^ j) := ho.pow
  have hum : IsUnit ((n ^ j : ℕ) : V) := by rw [Nat.cast_pow]; exact hu.pow j
  have kill : ∀ {M : Type} [CommGroup M]
      (φ : (nsmulAddMonoidHom (n ^ j) : GtPtF D.toPre F →+ GtPtF D.toPre F).ker →+ Additive M) t,
      Additive.toMul (φ t) ^ (n ^ j) = 1 := fun φ t => by
    rw [← toMul_nsmul, ← map_nsmul, show (n ^ j) • t = 0 from Subtype.ext t.2, map_zero, toMul_zero]
  have ua := (GlobalTheory.T.theta_constant_valuations_units_every_coset hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv A G hG U w₀ ρ hN th ϑ hE hP _ hm hum).2 n hn.two_le hdvd
  have fin : ∀ {M T : Type} [CommGroup M] (S : Subgroup M) (φ : T → M), (∀ t, φ t ^ (n ^ j) = 1) →
    (∀ t, ∃ s ∈ S, ∃ t', φ t = s * φ t' ^ n) → ∀ t, φ t ∈ S := fun S φ => mem_of_step S φ n j
  generalize n ^ j = m at *
  have m1 : 1 ≤ m := hm.pos
  have div := (gt_onto_divisible_kernel hL V _ hA D F).2.1
  have lev := fun p q x => (GlobalTheory.T.uniformisation_torsion_maps_compatible_in_level hL V _ hA D A G hG U F m m (m ^ 2) m1 m1 (pow_two m) p q x).2
  obtain ⟨f, f₁, -, f₃, f₄, -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL V _ hA D A G hG U F m m1
  obtain ⟨f', f₁', -, -, f₄', -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL V _ hA D A G hG U F (m ^ 2) (pow_pos hm.pos 2)
  obtain ⟨φ, hφ⟩ := exists_hom hB f f₄
  obtain ⟨φ', hφ'⟩ := exists_hom hB f' f₄'
  have mem : ∀ {k} (p : QkPt D.toPre F k), p.y = 0 →
      p.g ∈ (nsmulAddMonoidHom k : GtPtF D.toPre F →+ GtPtF D.toPre F).ker := fun {k} p hy => by
    show k • p.g = 0
    rw [qk_nsmul hB, hy, map_zero]
  have mk : ∀ {k : ℕ} (g : GtPtF D.toPre F), k • g = 0 → ∃ p : QkPt D.toPre F k, p.y = 0 ∧ p.g = g := fun g h =>
    ⟨qkMk hB 0 g (h.trans (map_zero _).symm), rfl, rfl⟩
  have inj : ∀ t, φ t = 0 → t = 0 := fun t ht => by
    obtain ⟨p, py, pg⟩ := mk t.1 t.2
    obtain ⟨o, oy, og⟩ := mk (k := m) 0 (nsmul_zero m)
    have e : f o = f p := Additive.ofMul.injective (by rw [← hφ t p py pg, ← hφ 0 o oy og, ht, map_zero])
    obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 ((f₃ _ _).1 e)
    rw [py, oy, zero_add] at hy
    have z0 : z = 0 := by
      by_contra h0
      have b₁ := QForm.Q_pos hϖ D hQ h0
      have b₂ := Q_nsmul hϖ hQ m z
      rw [← hy, QForm.Q_zero hϖ D hQ] at b₂
      have b₃ : (0 : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast pow_pos hm.pos 2
      exact absurd b₂ (mul_pos b₃ (by omega)).ne
    rw [z0, map_zero, add_zero, pg, og] at hg
    exact Subtype.ext hg
  obtain ⟨p, py, hp⟩ := hx
  have ex : x = Additive.toMul (φ ⟨p.g, mem p py⟩) := by rw [hφ _ p py rfl, (f₁ p x).1 hp]; rfl
  rw [ex]
  refine fin _ (fun t => Additive.toMul (φ t)) (kill φ) (fun t => ?_) _
  obtain ⟨r, ry, rg⟩ := mk t.1 t.2
  obtain ⟨g', hg'⟩ := div m m1 t.1
  have e₁ : t.1 = m • g' := (isNsmul_iff_eq _ _ _).1 hg'
  obtain ⟨q, qy, qg⟩ := mk (k := m ^ 2) g' (by rw [pow_two, mul_smul, ← e₁]; exact t.2)
  have hq : QkToAkU U.toUnifPre F (m ^ 2) q (f' q) := (f₁' _ _).2 rfl
  have e₂ : f' q ^ m = Additive.toMul (φ t) := by
    rw [hφ t r ry rg]
    exact (f₁ _ _).1 (lev r q _ (ry.trans qy.symm) (by rw [qg, rg]; exact hg') hq)
  obtain ⟨p', x', t₁, c, py', hx', hn', hT, hc₀⟩ := ua q _ qy hq
  have x1 : x' ^ (m ^ 2) = 1 := by
    rw [(f₁' _ _).1 hx']
    have := congrArg Additive.toMul (hφ' ⟨_, mem p' py'⟩ p' py' rfl)
    rw [toMul_ofMul] at this
    rw [← this, ← toMul_nsmul, ← map_nsmul,
      show (m ^ 2) • (⟨_, mem p' py'⟩ : (nsmulAddMonoidHom (m ^ 2) : GtPtF D.toPre F →+ GtPtF D.toPre F).ker) = 0 from
        Subtype.ext (mem p' py'), map_zero, toMul_zero]
  obtain ⟨s, sy, sg⟩ := mk (k := m) (m • p'.g) (by rw [← mul_smul, ← pow_two]; exact mem p' py')
  have e₃ : x' ^ m = Additive.toMul (φ ⟨_, mem s sy⟩) := by
    rw [hφ _ s sy rfl]
    exact (f₁ _ _).1 (lev s p' _ (sy.trans py'.symm) ((isNsmul_iff_eq _ _ _).2 sg) hx')
  refine ⟨x' ^ m, Subgroup.subset_closure ⟨x', t₁, c, x1, hT, hc₀, rfl⟩, ?_⟩
  rw [e₂, e₃] at hn'
  rw [e₃]
  generalize (⟨_, mem s sy⟩ : (nsmulAddMonoidHom m : GtPtF D.toPre F →+ GtPtF D.toPre F).ker) = a at hn'
  have z : n • (a - t) = 0 := inj _ (by
    rw [map_nsmul, map_sub]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_sub, div_eq_mul_inv, hn', toMul_zero])
  obtain ⟨w, hw⟩ := div n hn.one_le (t - a).1
  have e₄ : (t - a).1 = n • w := (isNsmul_iff_eq _ _ _).1 hw
  have z' : n • (t - a) = 0 := by rw [← neg_sub, smul_neg, z, neg_zero]
  have wm : m • w = 0 := by
    obtain ⟨d, hd⟩ := hdvd₂
    have : n • (t - a).1 = 0 := congrArg Subtype.val z'
    rw [hd, _root_.mul_comm, mul_smul, mul_smul, ← e₄, this, smul_zero]
  refine ⟨⟨w, wm⟩, ?_⟩
  show Additive.toMul (φ t) = Additive.toMul (φ a) * Additive.toMul (φ ⟨w, wm⟩) ^ n
  rw [← toMul_nsmul, ← map_nsmul, ← toMul_add, ← map_add,
    show n • (⟨w, wm⟩ : (nsmulAddMonoidHom m : GtPtF D.toPre F →+ GtPtF D.toPre F).ker) = t - a from
      Subtype.ext e₄.symm, add_sub_cancel]
end GlobalTheory.OneBasis.UnitGen
