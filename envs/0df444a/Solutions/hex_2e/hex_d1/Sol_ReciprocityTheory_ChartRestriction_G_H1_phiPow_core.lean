-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.phiPow_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:52:56.178038+00:00
-- url     : https://prove2.me/submissions/10d153ab-d4d9-43ab-973e-5e1b1c780cd6

import Definitions.hex_9c.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowSt
import Definitions.hex_87.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowAlg
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9b.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_FinOrdExists
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Theorems.hex_6b.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_H1_tel_formal
import Theorems.hex_f9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_H1_iter
import Theorems.hex_28.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_H1_const_at_zero
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_e9.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k)
    (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen) :
    ∃ c : F, c ≠ 0 ∧ ∀ ss : Fin (k + 1) → Fam D F k,
      (∀ i : Fin k, PhiRel D F k p w (ss i.castSucc) (ss i.succ)) → Fam.IsSmul D F c (ss 0) (ss (Fin.last k)) := by
  choose u hu hc using fun α => (gen_phi hG p w hw α).1
  choose v hv hcv using fun α => (gen_fe (D := D) (F := F) hG k p.y α).1
  have hb : DegPre.trF D F p.y = DegPre.trPt D F (p.g.b ^ k) := by rw [trF_eq, cPoint_y]
  have hV : ∀ α, ∃ a : Γ((TF (R := R) F).left, ⊤), ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) (J),
      Good D.P.L z J → ((∏ i ∈ Finset.range k,
        val (u (α + i • p.y)) (r ≫ (DegPre.trPt D F (p.g.b ^ (k - 1 - i))).left) z J) * (val (v α) r z J)⁻¹).val =
        gs (r ≫ (fst (TF (R := R) F) D.P.A).left) z ⊤ a := by
    intro α
    obtain ⟨K', _, φ', ε', t', ht', hf, hvt⟩ := exists_gen_prod D.P.L (fun _ => Fin 4 ⊕ Fin 4)
      (fun i j => (DegPre.trPt D F (p.g.b ^ (k - 1 - i))).left ≫ DegPre.phiφ D F p.y (α + i • p.y) p.g.b j)
      (fun _ => DegPre.deltaε k)
      (fun i => LB.pullGen D.P.L _ _ (u (α + i • p.y)) (DegPre.trPt D F (p.g.b ^ (k - 1 - i))).left)
      (fun i => pullGen_isGen _ _ _ _ (hu _) _) k
    obtain ⟨a, ha⟩ := exists_const D.P.L D.P.isLB (fst (TF (R := R) F) D.P.A).left (surj_appTop D F hG)
      (LB.mulGen D.P.L _ _ _ _ t' (LB.invGen D.P.L _ _ (v α)))
      (mulGen_isGen _ _ _ _ _ _ _ ht' (invGen_isGen _ _ _ _ (hv α))) (fun U _ h => by
        rw [Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hf U h]
        exact tel_formal p.g.b p.y α hb h)
    refine ⟨a, fun Z r z J hJ => ?_⟩
    rw [← ha Z r z J hJ, val_mul hJ, val_inv, hvt Z r z J hJ]
    exact congrArg Units.val (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => (val_pull hJ _ _ _).symm) rfl)
  choose a ha using hV
  have hz : (DegPre.zF D F).left ≫ (fst (TF (R := R) F) D.P.A).left = 𝟙 _ := by
    rw [← Over.comp_left, show DegPre.zF D F ≫ fst _ _ = 𝟙 _ from lift_fst _ _]; rfl
  have hconst : ∀ α, a α = a 0 := by
    intro α
    refine fn_ext fun z _ => ?_
    choose I hI using fun χ : (TF (R := R) F).left ⟶ D.P.A.left => exists_chart D.P.isLB (χ z)
    have e₁ := ha α _ (DegPre.zF D F).left z I hI
    have e₀ := ha 0 _ (DegPre.zF D F).left z I hI
    rw [hz] at e₁ e₀
    rw [← e₁, ← e₀, const_at_zero hG p w hw u hu hc v hcv α z I hI,
      const_at_zero hG p w hw u hu hc v hcv 0 z I hI]
  obtain ⟨c, hc₀⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv).2 (a 0)
  refine ⟨c, ?_, fun ss H => ?_⟩
  · rintro rfl
    obtain ⟨z⟩ : Nonempty (TF (R := R) F).left := inferInstanceAs (Nonempty (PrimeSpectrum F))
    choose I hI using fun χ : (TF (R := R) F).left ⟶ D.P.A.left => exists_chart D.P.isLB (χ z)
    have e := ha 0 _ (DegPre.zF D F).left z I hI
    rw [hz, ← hc₀, map_zero] at e
    have g0 : gs (𝟙 (TF (R := R) F).left) z ⊤ 0 = 0 := by
      have := gs_add (𝟙 (TF (R := R) F).left) z ⊤ trivial (0 : Γ((TF (R := R) F).left, ⊤)) 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    rw [g0] at e
    exact Units.ne_zero _ e
  · rw [DVR.isSmul_iff]
    refine DVR.fam_ext fun β j => sec_ext_val D.P.isLB (fun y J hJ => ?_) j
    obtain ⟨α, rfl⟩ : ∃ α, α + k • p.y = β := ⟨β - k • p.y, sub_add_cancel _ _⟩
    have e₁ := iter p w u hu hc ss H k (Nat.lt_succ_self k) α _ (𝟙 _) y J hJ
    have e₂ := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ (v α)).1 ((ss 0).fe p.y α (v α) (hv α) (hcv α)) _ (𝟙 _) y J hJ
    have e₃ := ha α _ (𝟙 _) y J hJ
    rw [hconst α, ← hc₀] at e₃
    rw [sval_smul c (ss 0) _ (𝟙 _) y hJ, ← e₃, e₂, hb]
    refine e₁.trans ?_
    rw [Units.val_mul]
    have hi := Units.inv_mul (val (v α) (𝟙 _) y J)
    linear_combination (-(sval ((ss 0).s α) (𝟙 _ ≫ (DegPre.trPt D F (p.g.b ^ k)).left) y J *
      (∏ i ∈ Finset.range k, val (u (α + i • p.y)) (𝟙 _ ≫ (DegPre.trPt D F (p.g.b ^ (k - 1 - i))).left) y J).val)) * hi
end ReciprocityTheory.ChartRestriction.G.H1
