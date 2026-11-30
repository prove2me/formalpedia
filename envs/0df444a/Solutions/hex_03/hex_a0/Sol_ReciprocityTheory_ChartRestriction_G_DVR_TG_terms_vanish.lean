-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.terms_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:04:00.208744+00:00
-- url     : https://prove2.me/submissions/fb11c7d0-0dbb-42d0-ba76-f24080565f59

import Definitions.hex_1f.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenRank
import Definitions.hex_e3.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenVal
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_6b.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenTerms
import Theorems.hex_af.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_base_eq_of_isDominant
import Theorems.hex_94.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_prB_std
import Theorems.hex_43.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_constBF_alg
import Theorems.hex_65.hex_f8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam_B_over_b90d6b47a702
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cb.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_zero
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_73.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_fe_move
import Theorems.hex_34.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_res
import Theorems.hex_0f.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_toW
import Theorems.hex_4f.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_toW_of_mem
import Theorems.hex_5c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_flat_B
import Theorems.hex_7d.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_map_inj_of_le_ge
import Theorems.hex_b8.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_congr
import Theorems.hex_84.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_res
import Theorems.hex_56.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_valOver_vK
import Theorems.hex_0e.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_of_ne_zero
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (hI : I = maximalIdeal R)
    (F : Fam D.toPre (FractionRing R) 1) (g : ∀ α, D.toPre.SecB 1 α)
    (hgF : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε 1) (F.s α)
      (D.toPre.famφB α) (DegPre.famε 1) (g α) (DegPre.prB D.toPre (FractionRing R)).left 1) :
    ∀ mu, mu ≠ 0 → ∀ j, (pullback.fst D.toPre.P.A.hom (thick R I 0)).app _ ((g mu).f j) = 0 := by
  subst hI
  classical
  choose Q hQ using fun χ => QForm.exists_QVal hϖ D χ
  have hQ' : QForm.IsQ D.toPre ϖ Q := hQ
  have hv := valOver_vK hϖ
  obtain ⟨hstd, hqc⟩ := prB_std D
  have hs0 : VGe D (FractionRing R) (vK hϖ) 1 0 (F.s 0) 0 := by
    refine ⟨1, fun _ => 1, fun _ => g 0, fun _ => F.s 0, fun _ => hgF 0, fun _ => by simp, fun j => ?_⟩
    rw [Fin.sum_univ_one, ← map_one (algebraMap R (FractionRing R)), constBF_alg, map_one, _root_.one_mul]
  intro mu hmu
  have hm := SectionScalarValuation.fe_move hϖ hQ' hv 1 mu 0 F hs0
  have e01 : (0 : D.toPre.X) + 1 • mu = mu := by simp
  rw [e01] at hm
  have hb0 : QForm.bOf D.toPre Q mu 0 = 0 := by
    simp [QForm.bOf, QForm.Q_zero hϖ D hQ']
  have hq1 : 1 ≤ Q mu := QForm.Q_pos hϖ D hQ' hmu
  obtain ⟨N, a, σ, σF, hσF, hva, hsum⟩ := hm
  have hab : ∀ i, ∃ b : R, a i = algebraMap R (FractionRing R) (ϖ * b) := by
    intro i
    by_cases ha : a i = 0
    · exact ⟨0, by rw [ha, mul_zero, map_zero]⟩
    obtain ⟨n, hn⟩ := hasVal_of_ne_zero hϖ ha
    have h1 := hva i
    have hvn := hv _ _ hn
    rw [Algebra.algebraMap_self, RingHom.id_apply] at hvn
    rw [hvn, hb0] at h1
    have hn1 : 1 ≤ n := by
      have : ((0 : ℚ) + ((1 * Q mu + 0 : ℤ) : ℚ)) ≤ (n : ℚ) := by exact_mod_cast h1
      rw [zero_add] at this
      have : (1 : ℚ) ≤ n := le_trans (by exact_mod_cast (by omega : (1 : ℤ) ≤ 1 * Q mu + 0)) this
      exact_mod_cast this
    obtain ⟨u, hu⟩ := hn
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = d + 1 := ⟨(n - 1).toNat, by omega⟩
    refine ⟨ϖ ^ d * u, ?_⟩
    rw [hu, hd, zpow_add₀ (by exact (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hϖ.ne_zero),
      zpow_natCast, zpow_one]
    simp only [map_mul, map_pow]
    ring
  choose b hb using hab
  have := flat_B (D := D)
  have hdom : IsDominant (DegPre.prB D.toPre (FractionRing R)).left := inferInstance
  have key : ∀ j₂ : Fin 4 → D.toPre.P.L.ι,
      (∀ k k', (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k =
        (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k' → j₂ k = j₂ k') →
      (g mu).f j₂ = toW D.toPre.P.A.hom _ ϖ *
        ∑ i, toW D.toPre.P.A.hom _ (b i) * (σ i).f j₂ := by
    intro j₂ hcoh
    have hc : LB.Coh D.toPre.P.L (Sum.elim (DegPre.famφ D.toPre (FractionRing R) mu)
        (fun k => (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k)) (Sum.elim j₂ j₂) := by
      intro x y hxy
      rcases x with k | k <;> rcases y with k' | k' <;>
        simp only [Sum.elim_inl, Sum.elim_inr, GC.famφ_eq] at hxy ⊢ <;> exact hcoh k k' hxy
    have E1 := hgF mu j₂ j₂ hc
    have E2 := hsum j₂
    have E3 := fun i => hσF i j₂ j₂ hc
    have hle : (DegPre.prB D.toPre (FractionRing R)).left ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂ ≤
        LB.wchart D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) mu) j₂ ⊓
          LB.wchart D.toPre.P.L (fun k => (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k) j₂ := by
      intro x hx
      refine ⟨Set.mem_iInter.2 fun k => ?_, Set.mem_iInter.2 fun k => ?_⟩
      · rw [GC.famφ_eq]; exact Set.mem_iInter.1 hx k
      · exact Set.mem_iInter.1 hx k
    apply Scheme.Hom.app_injective (DegPre.prB D.toPre (FractionRing R)).left
    apply map_inj_of_le_ge (inf_le_right.trans (wchart_comp_le _ _ j₂)) hle
    refine E1.trans ?_
    have hw : (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.P.A.hom = (DegPre.BF D.toPre (FractionRing R)).hom :=
      Over.w _
    rw [show resTop _ (1 : Γ((DegPre.BF D.toPre (FractionRing R)).left, ⊤)) = 1 from map_one _, _root_.one_mul, E2]
    simp only [map_sum, map_mul, app_toW, toW_congr hw]
    erw [map_sum, map_mul, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have E3i := E3 i
    rw [show resTop _ (1 : Γ((DegPre.BF D.toPre (FractionRing R)).left, ⊤)) = 1 from map_one _, _root_.one_mul] at E3i
    erw [map_mul, map_mul, ← E3i, hb i, constBF_alg, toW_res, toW_res, toW_res, map_mul]
    rw [_root_.mul_assoc]
    rfl
  intro (j : Fin 4 → D.toPre.P.L.ι)
  set π := pullback.fst D.toPre.P.A.hom (thick R (maximalIdeal R) 0)
  refine TopCat.Presheaf.section_ext (pullback D.toPre.P.A.hom (thick R (maximalIdeal R) 0)).sheaf _ _ 0
    fun z hz => ?_
  choose ch hch using WeightPf.exists_chart D.toPre.P.L D.toPre.P.isLB
  let j₂ : Fin 4 → D.toPre.P.L.ι := fun k => ch ((D.toPre.famφB mu k).base (π.base z))
  have hcoh : ∀ k k', (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k =
      (DegPre.prB D.toPre (FractionRing R)).left ≫ D.toPre.famφB mu k' → j₂ k = j₂ k' := fun k k' h =>
    congrArg ch (base_eq_of_isDominant D.toPre.P.A.hom
      ((GC.famφB_over mu k).trans (GC.famφB_over mu k').symm) _ h (π.base z))
  have hK := key j₂ hcoh
  have hV : LB.wchart D.toPre.P.L (D.toPre.famφB mu) j ⊓ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂ ≤
      LB.wchart D.toPre.P.L (D.toPre.famφB mu) j := inf_le_left
  have hzV : z ∈ π ⁻¹ᵁ (LB.wchart D.toPre.P.L (D.toPre.famφB mu) j ⊓ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂) :=
    ⟨hz, Set.mem_iInter.2 fun k => hch _⟩
  have hres : (π.app _) ((D.toPre.P.A.left.presheaf.map (homOfLE hV).op).hom ((g mu).f j)) = 0 := by
    have c := (g mu).compat j j₂
    have hm : ϖ ∈ maximalIdeal R ^ (0 + 1) := by
      rw [zero_add, pow_one]; exact hϖ.not_isUnit
    have h2 : (π.app (LB.wchart D.toPre.P.L (D.toPre.famφB mu) j ⊓ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂))
        ((D.toPre.P.A.left.presheaf.map (homOfLE (inf_le_right : LB.wchart D.toPre.P.L (D.toPre.famφB mu) j ⊓
          LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂ ≤ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂)).op).hom
          ((g mu).f j₂)) = 0 := by
      rw [hK]
      erw [map_mul, toW_res, map_mul, app_toW_of_mem D.toPre.P.A.hom _ _ hm, zero_mul]
    erw [c, map_mul, h2]
    rw [mul_zero]
  have hz2 : π ⁻¹ᵁ (LB.wchart D.toPre.P.L (D.toPre.famφB mu) j ⊓ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j₂) ≤
      π ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB mu) j := π.preimage_mono hV
  show (pullback D.toPre.P.A.hom (thick R (maximalIdeal R) 0)).presheaf.germ _ z hz _ =
    (pullback D.toPre.P.A.hom (thick R (maximalIdeal R) 0)).presheaf.germ _ z hz 0
  erw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hz2) z hzV, app_res π hV, hres, map_zero, map_zero]
end ReciprocityTheory.ChartRestriction.G.DVR.TG
