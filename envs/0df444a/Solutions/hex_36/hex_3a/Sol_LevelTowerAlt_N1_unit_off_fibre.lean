-- Prove2me | solution 1 for LevelTowerAlt.N1.unit_off_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:38:07.105316+00:00
-- url     : https://prove2.me/submissions/8d8e1da9-4429-496f-973f-6125250fbb1b

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Theorems.hex_ec.hex_19.Thm_LevelTowerAlt_N1_chartMono_add
import Theorems.hex_71.hex_49.Thm_LevelTowerAlt_N1_chartMono_neg
import Theorems.hex_0e.hex_16.Thm_LevelTowerAlt_N1_chartMono_ne
import Theorems.hex_61.hex_2f.Thm_LevelTowerAlt_N1_dh_eq_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_cb.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_coe_dhP
import Theorems.hex_ac.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_dh_X_self
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace LevelTowerAlt.N1
section Lin
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
end Lin
section Loc
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
private theorem isLocalRing_regAt' {p : Cpt ξ} : IsLocalRing (regAt ξ p) :=
  IsLocalRing.of_surjective' (genMap ξ p).rangeRestrict (genMap ξ p).rangeRestrict_surjective
private theorem unitAt_of_isUnit' {p : Cpt ξ} (z : regAt ξ p) (hu : IsUnit z) : unitAt ξ p (z : Ω) := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨?_, (u : regAt ξ p).2, ?_⟩
  · intro h0
    have h00 : (u : regAt ξ p) = 0 := Subtype.ext h0
    exact u.ne_zero h00
  · have h1 : (u : regAt ξ p) * ↑u⁻¹ = 1 := u.mul_inv
    have h2 : ((u : regAt ξ p) : Ω) * (((u⁻¹ : (regAt ξ p)ˣ) : regAt ξ p) : Ω) = 1 :=
      congrArg Subtype.val h1
    rw [← eq_inv_of_mul_eq_one_right h2]
    exact ((u⁻¹ : (regAt ξ p)ˣ) : regAt ξ p).2
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
private theorem dh_eq_eval_inv_mConeMap (c : ∀ k, J k) (g' : MRing J) :
    dh y c g' = MvPolynomial.eval (fun k => (y ⟨k, c k⟩)⁻¹) (mConeMap y g') := by
  have key : ((dh y c : MRing J →ₐ[ℤ] Ω) : MRing J →+* Ω) =
      (MvPolynomial.eval (fun k => (y ⟨k, c k⟩)⁻¹)).comp
        ((mConeMap y : MRing J →ₐ[ℤ] MvPolynomial K Ω) : MRing J →+* MvPolynomial K Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [dh, mConeMap]
    · intro p
      simp [dh, mConeMap, div_eq_mul_inv]
  exact congrArg (fun φ : MRing J →+* Ω => φ g') key
private theorem mConeMap_eq_C_mul_prod_of_isMultiHomog {g : MRing J} {d : K → ℕ} (hg : IsMultiHomog g d) :
    ∃ a : Ω, mConeMap y g = MvPolynomial.C a * ∏ k, MvPolynomial.X k ^ d k := by
  classical
  refine ⟨∑ m ∈ g.support, ((g.coeff m : ℤ) : Ω) * ∏ p, y p ^ m p, ?_⟩
  rw [show mConeMap y g = MvPolynomial.aeval
      (fun p : (Σ k, J k) => MvPolynomial.C (y p) * MvPolynomial.X p.1) g from rfl,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hd := hg m hm
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, map_mul]
  rw [Fintype.prod_sigma (fun p : (Σ k, J k) => MvPolynomial.X (R := Ω) p.1 ^ m p)]
  simp only [Finset.prod_pow_eq_pow_sum, hd]
  simp [MvPolynomial.algebraMap_apply, mul_assoc]
private theorem isUnit_of_unitAt' {p : Cpt ξ} (z : regAt ξ p) (hu : unitAt ξ p (z : Ω)) : IsUnit z :=
  IsUnit.of_mul_eq_one (a := z) ⟨(z : Ω)⁻¹, hu.2.2⟩ (Subtype.ext (by simp [hu.1]))
end Loc
end LevelTowerAlt.N1
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace LevelTowerAlt.N1
theorem _root_.solution {c : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p) {l : ℕ} {b : K → ℤ} {f g : MRing J}
    (hv : IsVerticalDivisorAt (mCoordIdeal y) l b f g) (hl : ¬ InFibre ξ l p) :
    unitAt ξ p (aeval y f / aeval y g * chartMono y c (-b)) := by
  haveI := isLocalRing_regAt' (ξ := ξ) (p := p)
  have hc0 : ∀ k, y ⟨k, c k⟩ ≠ 0 := ne_of_seg h.1
  obtain ⟨bf, bg, hbf, hbg, hbeq⟩ := hv.degrees
  have hPW : mCoordIdeal y ≤ Ideal.comap (dhP h) (IsLocalRing.maximalIdeal (regAt ξ p)) := by
    intro x hx
    rw [Ideal.mem_comap]
    have h0 : dhP h x = 0 := Subtype.ext (by rw [coe_dhP]; exact dh_eq_zero hc0 hx)
    rw [h0]
    exact zero_mem _
  have hrel : IsRelevant (Ideal.comap (dhP h) (IsLocalRing.maximalIdeal (regAt ξ p))) := by
    intro k
    refine ⟨c k, ?_⟩
    rw [Ideal.mem_comap]
    have h1 : dhP h (MvPolynomial.X ⟨k, c k⟩) = 1 :=
      Subtype.ext (by rw [coe_dhP]; exact dh_X_self y c hc0 k)
    rw [h1]
    exact fun hm => (IsLocalRing.mem_maximalIdeal _).1 hm isUnit_one
  have hl' : unitAt ξ p (l : Ω) := by
    by_contra hn
    exact hl hn
  have hCl : MvPolynomial.C (l : ℤ) ∉ Ideal.comap (dhP h) (IsLocalRing.maximalIdeal (regAt ξ p)) := by
    rw [Ideal.mem_comap]
    have e : dhP h (MvPolynomial.C (l : ℤ)) = ((l : ℤ) : regAt ξ p) := eq_intCast ((dhP h).comp MvPolynomial.C) l
    rw [e]
    have hu : IsUnit (((l : ℤ) : regAt ξ p)) := isUnit_of_unitAt' _ (by simpa using hl')
    exact fun hm => (IsLocalRing.mem_maximalIdeal _).1 hm hu
  obtain ⟨u, v, hu, hv', huv⟩ := hv.unit_off_fibre _ inferInstance hPW hrel hCl
  have hunit : ∀ w, w ∉ Ideal.comap (dhP h) (IsLocalRing.maximalIdeal (regAt ξ p)) →
      unitAt ξ p (dh y c w) := by
    intro w hw
    rw [Ideal.mem_comap] at hw
    have h1 : IsUnit (dhP h w) := by
      by_contra hn
      exact hw ((IsLocalRing.mem_maximalIdeal _).2 hn)
    rw [← coe_dhP h]
    exact unitAt_of_isUnit' _ h1
  have hU := hunit u hu
  have hV := hunit v hv'
  have hrel2 : dh y c u * dh y c f = dh y c v * dh y c g := by
    have h0 := dh_eq_zero hc0 huv
    rw [map_sub, map_mul, map_mul] at h0
    exact sub_eq_zero.1 h0
  have hdg : dh y c g ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := mConeMap_eq_C_mul_prod_of_isMultiHomog (y := y) hbg
    rw [dh_eq_eval_inv_mConeMap, ha, map_mul, MvPolynomial.eval_C, map_prod] at h0
    simp only [map_pow, MvPolynomial.eval_X] at h0
    have hprod : ∏ k, ((y ⟨k, c k⟩)⁻¹) ^ bg k ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun k _ => pow_ne_zero _ (inv_ne_zero (hc0 k)))
    have ha0 : a = 0 := (mul_eq_zero.1 h0).resolve_right hprod
    apply hv.den_not_mem
    show g ∈ RingHom.ker (mConeMap y)
    rw [RingHom.mem_ker, ha, ha0, map_zero, zero_mul]
  have hPF : ∏ k, y ⟨k, c k⟩ ^ bf k = (∏ k, y ⟨k, c k⟩ ^ bg k) * chartMono y c b := by
    have e1 : ∀ d : K → ℕ, ∏ k, y ⟨k, c k⟩ ^ d k = chartMono y c (fun k => (d k : ℤ)) := by
      intro d
      unfold chartMono
      exact Finset.prod_congr rfl (fun k _ => (zpow_natCast _ _).symm)
    rw [e1, e1, ← chartMono_add hc0]
    congr 1
    rw [← hbeq]
    funext k
    simp
  have hCB := chartMono_ne hc0 b
  have hPG : ∏ k, y ⟨k, c k⟩ ^ bg k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun k _ => pow_ne_zero _ (hc0 k))
  have hdu : dh y c u ≠ 0 := hU.1
  have hQ : aeval y f / aeval y g * chartMono y c (-b) = dh y c v * (dh y c u)⁻¹ := by
    rw [aeval_eq_dh_mul y c hc0 hbf, aeval_eq_dh_mul y c hc0 hbg, chartMono_neg, hPF]
    field_simp
    linear_combination hrel2
  rw [hQ]
  refine ⟨mul_ne_zero hV.1 (inv_ne_zero hdu), Subring.mul_mem _ hV.2.1 hU.2.2, ?_⟩
  rw [mul_inv, inv_inv]
  exact Subring.mul_mem _ hV.2.2 hU.2.1
end LevelTowerAlt.N1
