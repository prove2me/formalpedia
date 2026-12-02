-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.levelFrame_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:50.424989+00:00
-- url     : https://prove2.me/submissions/822bcec0-204b-4e45-9eda-3923d2502bed

import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Theorems.hex_29.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_H1_sval_scal
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap
import Theorems.hex_52.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_sum
import Theorems.hex_de.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dvd_of_comb
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QuadraticAlgebraValuation_qAl_of
import Theorems.hex_97.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_gs_sum
import Theorems.hex_f4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_nsmul
import Theorems.hex_63.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_one
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div_sec
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (hL : Laws) : DvrLevelFrame := by
  intro V _ _ _ ϖ hϖ D Q hQ F _ _ v hv O _ _ _ oa w0 hw a N hN haa k hk s s' hP χ σ σF c hσ hs hprim r hν
  have haa' : star a * a = (N : O) := (mul_comm _ _).trans haa
  by_contra hlt
  rw [not_le] at hlt
  apply hprim
  have hc : c ≠ 0 := fun h => by rw [h, AddValuation.map_zero] at hlt; exact not_top_lt hlt
  obtain ⟨u, hu, hcu, hrel⟩ := hP.1 χ
  obtain ⟨m, ψ, δ, e, he, hF, ve⟩ := pullGen_one hL.globalFns D F oa w0 hw a N hN haa' k χ u hu hcu
  obtain ⟨σ₁, hσ₁⟩ := exists_sec D.toPre.P.isLB hF (pullMulSec σ (oa.onB.act a).left e he)
  obtain ⟨n, a₀, τ, τF, hτ, hva, hsum⟩ := hν (star a • χ)
  have hQa : (Q (star a • χ) : ℚ) / ((k * N : ℕ) : ℚ) = (Q χ : ℚ) / k := by
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
    rw [ReciprocityTheory.ChartRestriction.G.DVR.QuadraticAlgebraValuation.qAl_of hL V ϖ hϖ D Q hQ O oa a N haa haa' χ]
    push_cast
    field_simp
  rw [hQa] at hva
  have hb : ∀ i, 0 < v (c⁻¹ * a₀ i) := fun i => by
    by_contra hn
    have e₀ : v (a₀ i) = v c + v (c⁻¹ * a₀ i) := by rw [← AddValuation.map_mul, mul_inv_cancel_left₀ hc]
    exact absurd ((hlt.trans_le (hva i)).trans_le (e₀.le.trans (add_le_of_nonpos_right (not_lt.1 hn)))) (lt_irrefl _)
  have vc : ∀ {k : ℕ} {α} (t : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))) (x : F)
      {Z : Scheme.{0}} (q : Z ⟶ (DegPre.BF D.toPre F).left) (z : Z) (j), q z ∈ LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j →
      gs q z (LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j) (DegPre.constBF D.toPre F x _ * t.f j) =
        cst (q ≫ (fst (TF (R := V) F) D.toPre.P.A).left) z x *
          gs q z (LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j) (t.f j) := fun t x Z q z j hz =>
    (gs_mul q z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_res q z le_top hz _).trans
      (gs_pull q (fst (TF (R := V) F) D.toPre.P.A).left z ⊤ trivial _)) rfl)
  have a₁ : (aF D F oa a).left ≫ (fst (TF (R := V) F) D.toPre.P.A).left = (fst (TF (R := V) F) D.toPre.P.A).left :=
    congrArg (fun q => q.left) (lift_fst (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
  have a₂ : (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left = (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left :=
    congrArg (fun q => q.left) (lift_snd (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
  have div₁ := dvd_of_comb hϖ D.toPre F v hv σ₁ τ (fun i => c⁻¹ * a₀ i) hb (fun Z q z J hJ => by
    have e₁ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ u).1 hrel Z q z J hJ
    have e₂ : sval (s.s χ) (q ≫ (aF D F oa a).left) z J = _ :=
      (congrArg (gs _ z _) (hs _)).trans (vc σF c (q ≫ (aF D F oa a).left) z _ (hJ.mem _ _))
    have e₃ := sval_scal hσ (q ≫ (aF D F oa a).left) z hJ
    rw [Category.assoc, a₂, ← Category.assoc] at e₃
    rw [Category.assoc, a₁] at e₂
    have e₄ : sval (s'.s (star a • χ)) q z J = ∑ i, cst (q ≫ (fst (TF (R := V) F) D.toPre.P.A).left) z (a₀ i) *
        sval (τ i) (q ≫ (DegPre.prB D.toPre F).left) z J :=
      (congrArg (gs _ z _) (hsum _)).trans ((gs_sum q z _ (hJ.mem _ q) _).trans (Finset.sum_congr rfl fun i _ =>
        (vc (τF i) (a₀ i) q z _ (hJ.mem _ q)).trans (congrArg₂ (· * ·) rfl (sval_scal (hτ i) q z hJ))))
    have e₅ : sval (s'.s (star a • χ)) q z J = cst (q ≫ (fst (TF (R := V) F) D.toPre.P.A).left) z c *
        sval σ₁ (q ≫ (DegPre.prB D.toPre F).left) z J := by
      rw [hσ₁ _ _ z J hJ, sval_pullMulSec _ _ _ _ _ z hJ, ← ve Z q z J hJ, ← e₃, ← _root_.mul_assoc]
      exact e₁.trans (congrArg₂ (· * ·) e₂ rfl)
    simp only [cst_mul, _root_.mul_assoc]
    rw [← Finset.mul_sum, ← e₄, e₅, ← _root_.mul_assoc, ← cst_mul, inv_mul_cancel₀ hc, cst_one, _root_.one_mul])
  have := D.toPre.P.isAb.smooth
  obtain ⟨-, hflat, hsurj, -⟩ := hL.mulN _ D.toPre.P N hN
  have hm : oa.onB.act (star a) ≫ oa.onB.act a = mulA D.toPre.P.A N := by
    rw [← oa.onB.map_mul, haa, ← _root_.mul_one (N : O), act_nsmul, oa.onB.map_one]
  refine exists_div_sec D.toPre.P.A.hom hϖ.ne_zero σ fun j y hy => ?_
  obtain ⟨x, rfl⟩ := (mulA D.toPre.P.A N).left.surjective y
  apply dvd_descend (mulA D.toPre.P.A N).left x
  choose J hJ using fun ψ : D.toPre.P.A.left ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (ψ x)
  have m₁ := Good.mem hJ (D.toPre.famφB (star a • χ)) (oa.onB.act (star a)).left
  have d₁ := map_dvd ((oa.onB.act (star a)).left.stalkMap x).hom (div₁ _ _ m₁)
  rw [cst_stalkMap, Over.w] at d₁
  have d₂ : cst D.toPre.P.A.hom x ϖ ∣ sval σ₁ (oa.onB.act (star a)).left x J :=
    (congrArg (cst D.toPre.P.A.hom x ϖ ∣ ·) (gs_stalkMap _ x _ m₁ _)).mpr d₁
  rw [hσ₁ _ _ x J hJ, sval_pullMulSec _ _ _ _ _ x hJ, Units.dvd_mul_right, ← Over.comp_left, hm] at d₂
  rw [cst_stalkMap, Over.w]
  exact (congrArg (cst D.toPre.P.A.hom x ϖ ∣ ·) ((gs_stalkMap _ x _ hy _).symm.trans
    (sec_trans σ (mulA D.toPre.P.A N).left x hy (Good.mem hJ _ _)))).mpr (d₂.mul_left _)
end ReciprocityTheory.ChartRestriction.G.H1
