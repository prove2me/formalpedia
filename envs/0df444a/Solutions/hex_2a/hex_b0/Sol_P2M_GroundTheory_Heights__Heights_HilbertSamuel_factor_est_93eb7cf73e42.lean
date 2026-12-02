-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:25:15.546728+00:00
-- url     : https://prove2.me/submissions/24c71a17-b940-4a77-8a06-4d3072c83e64

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
import Theorems.hex_31.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_horizontal_of_mem_692c5ef57ad0
import Theorems.hex_a3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_cut_X_3079ac79a826
import Theorems.hex_ce.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_symm_ec023f74ff7a
import Theorems.hex_43.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_dim_nat_70efe23e4c1c
import Theorems.hex_dd.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d
import Theorems.hex_dc.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_abs_geoNum_le_528978646415
import Theorems.hex_b5.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_tdeg_add_97e2956228eb
import Theorems.hex_66.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_db.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_appr_shift
import Theorems.hex_8e.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_irrel
import Theorems.hex_98.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_coefB_nonneg
import Theorems.hex_29.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_hasymp_all
import Theorems.hex_5c.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_hasymp_base
import Theorems.hex_81.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_natCast_mem_of_charOf
import Theorems.hex_c0.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_nrm_natCast
import Theorems.hex_a8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tdeg_sub_le
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_charOf_prime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution [DecidableEq K] {J₂ q : Ideal (MRing ι)} {N d : ℕ} (hN : 0 < N) (hq : q.IsPrime)
    (hqm : IsMultiHomogIdeal q) (hNq : (N : MRing ι) ∈ q) (hJq : J₂ ≤ q)
    (hdim : ∀ W : Ideal (MRing ι), W.IsPrime → J₂ ≤ W → IsRelevant W →
      ringKrullDim (MRing ι ⧸ W) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (s c : K → ℕ) :
    ∃ (a₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : K → ℕ, (∀ k, a₀ ≤ a k) →
      |lg q (a + s - c) - (if q ∈ topComps J₂ d then appr (Real.log (charOf q)) d q a else 0)| ≤
        C * d * ((tdeg a : ℝ) + 1) ^ (d - 1) := by
  have hcle : ∀ (a : K → ℕ) (a₀ : ℕ), (∀ k, a₀ + tdeg c ≤ a k) → ∀ k, c k ≤ a k ∧ a₀ ≤ (a + s - c) k :=
    fun a a₀ ha k => by
      have h2 : c k ≤ tdeg c :=
        Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h3 := ha k
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
  have htb : ∀ a : K → ℕ, tdeg (a + s - c) ≤ tdeg a + tdeg s := fun a =>
    (tdeg_sub_le _ _).trans (tdeg_add a s).le
  by_cases hrel : IsRelevant q
  swap
  · have hnot : q ∉ topComps J₂ d := fun h => hrel h.2.1
    simp only [IsRelevant, not_forall, not_exists, not_not] at hrel
    obtain ⟨k, hk⟩ := hrel
    refine ⟨1 + tdeg c, 0, le_rfl, fun a ha => ?_⟩
    have hpos : 0 < (a + s - c) k := by
      have := (hcle a 1 (fun k' => by have := ha k'; omega) k).2
      omega
    rw [if_neg hnot, lg, card_mPiece_irrel hk hpos]
    simp
  have hv : ¬ IsHorizontal q := not_horizontal_of_mem hN.ne' hNq
  have hp : (charOf q).Prime := charOf_prime hq hv
  have hpq : ((charOf q : ℕ) : MRing ι) ∈ q := natCast_mem_of_charOf q
  have hMP : IsMultiProjPrime q := ⟨hq, hqm, hrel⟩
  have hL : 0 < Real.log (charOf q) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hall := hasymp_all (ι := ι) (L := Real.log (charOf q)) hp geoNum_cut_X geoNum_symm
    (fun W hW hpW hd => hasymp_base hp rfl hW hpW hd)
  by_cases htop : q ∈ topComps J₂ d
  · obtain ⟨⟨a₀', C', hC', hH⟩, hS⟩ := hall d q hMP hpq htop.2.2
    obtain ⟨K1, hK1, hs1⟩ := appr_shift (Real.log (charOf q)) d q hS c
    obtain ⟨K2, hK2, hs2⟩ := appr_shift (Real.log (charOf q)) d q hS s
    refine ⟨a₀' + tdeg c, (C' + K1 + K2) * ((tdeg s : ℝ) + 1) ^ (d - 1), by positivity,
      fun a ha => ?_⟩
    rw [if_pos htop]
    have hx := hcle a a₀' ha
    have h1 := hH (a + s - c) fun k => (hx k).2
    have h2 := hs1 (a + s) fun k => by have := (hx k).1; simp only [Pi.add_apply]; omega
    have h3 := hs2 (a + s) fun k => by simp only [Pi.add_apply]; omega
    rw [add_tsub_cancel_right] at h3
    have m1 := pow_shift_le (htb a) (d - 1)
    have m2 := pow_shift_le (a := a) (s := s) (b := a + s) (tdeg_add a s).le (d - 1)
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have e1 := le_abs_self (lg q (a + s - c) - appr (Real.log (charOf q)) d q (a + s - c))
    have e1' := neg_abs_le (lg q (a + s - c) - appr (Real.log (charOf q)) d q (a + s - c))
    have e2 := le_abs_self (appr (Real.log (charOf q)) d q (a + s) -
      appr (Real.log (charOf q)) d q (a + s - c))
    have e2' := neg_abs_le (appr (Real.log (charOf q)) d q (a + s) -
      appr (Real.log (charOf q)) d q (a + s - c))
    have e3 := le_abs_self (appr (Real.log (charOf q)) d q (a + s) - appr (Real.log (charOf q)) d q a)
    have e3' := neg_abs_le (appr (Real.log (charOf q)) d q (a + s) - appr (Real.log (charOf q)) d q a)
    set P := ((tdeg a : ℝ) + 1) ^ (d - 1)
    set Q := ((tdeg s : ℝ) + 1) ^ (d - 1)
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    have b1 : C' * d * ((tdeg (a + s - c) : ℝ) + 1) ^ (d - 1) ≤ C' * d * (Q * P) := by gcongr
    have b2 : K1 * d * ((tdeg (a + s) : ℝ) + 1) ^ (d - 1) ≤ K1 * d * (Q * P) := by gcongr
    have b3 : K2 * d * ((tdeg (a + s) : ℝ) + 1) ^ (d - 1) ≤ K2 * d * (Q * P) := by gcongr
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨d', hd'd, hqd⟩ := exists_dim_nat hq hqm hrel (hdim q hq hJq hrel)
    have hlt : d' < d := by
      rcases lt_or_eq_of_le hd'd with h | h
      · exact h
      · exfalso
        subst h
        exact htop ⟨mem_minimalPrimes_of_dim hq hrel hJq hdim hqd, hrel, hqd⟩
    obtain ⟨⟨a₀', C', hC', hH⟩, hS⟩ := hall d' q hMP hpq hqd
    have hB := coefB_nonneg d' q
    refine ⟨a₀' + tdeg c, (C' * d' + Real.log (charOf q) * coefB d' q) * ((tdeg s : ℝ) + 1) ^ (d - 1),
      by positivity, fun a ha => ?_⟩
    rw [if_neg htop, sub_zero]
    have hx := hcle a a₀' ha
    set b := a + s - c with hbdef
    have h1 := hH b fun k => (hx k).2
    have hg := abs_geoNum_le d' q hS (fun k => (b k : ℤ))
    rw [nrm_natCast] at hg
    have hf : (1 : ℝ) ≤ d'.factorial := by exact_mod_cast d'.factorial_pos
    have hT : (0 : ℝ) ≤ tdeg b := by positivity
    have hT1 : (1 : ℝ) ≤ (tdeg b : ℝ) + 1 := by linarith
    have happr : |appr (Real.log (charOf q)) d' q b| ≤
        Real.log (charOf q) * coefB d' q * ((tdeg b : ℝ) + 1) ^ (d - 1) := by
      rw [appr, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by linarith : (0 : ℝ) < d'.factorial)]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < d'.factorial)]
      have p1 : (tdeg b : ℝ) ^ d' ≤ ((tdeg b : ℝ) + 1) ^ (d - 1) :=
        (pow_le_pow_left₀ hT (by linarith) d').trans (pow_le_pow_right₀ hT1 (by omega))
      have p2 : |(geoNum d' q (fun _ k => (b k : ℤ)) : ℝ)| ≤ coefB d' q * ((tdeg b : ℝ) + 1) ^ (d - 1) :=
        hg.trans (mul_le_mul_of_nonneg_left p1 hB)
      have p3 : 0 ≤ coefB d' q * ((tdeg b : ℝ) + 1) ^ (d - 1) := by positivity
      calc Real.log (charOf q) * |(geoNum d' q (fun _ k => (b k : ℤ)) : ℝ)|
          ≤ Real.log (charOf q) * (coefB d' q * ((tdeg b : ℝ) + 1) ^ (d - 1)) := by gcongr
        _ ≤ Real.log (charOf q) * coefB d' q * ((tdeg b : ℝ) + 1) ^ (d - 1) * d'.factorial := by
          nlinarith [mul_nonneg hL.le p3]
    have hpow : ((tdeg b : ℝ) + 1) ^ (d' - 1) ≤ ((tdeg b : ℝ) + 1) ^ (d - 1) :=
      pow_le_pow_right₀ hT1 (by omega)
    have m1 := pow_shift_le (htb a) (d - 1)
    set P := ((tdeg a : ℝ) + 1) ^ (d - 1)
    set Q := ((tdeg s : ℝ) + 1) ^ (d - 1)
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hlg : |lg q b| ≤ (C' * d' + Real.log (charOf q) * coefB d' q) * ((tdeg b : ℝ) + 1) ^ (d - 1) := by
      have e := abs_sub_abs_le_abs_sub (lg q b) (appr (Real.log (charOf q)) d' q b)
      have hC'd : 0 ≤ C' * d' := by positivity
      have : C' * d' * ((tdeg b : ℝ) + 1) ^ (d' - 1) ≤ C' * d' * ((tdeg b : ℝ) + 1) ^ (d - 1) := by
        gcongr
      nlinarith
    have hM : 0 ≤ C' * d' + Real.log (charOf q) * coefB d' q := by positivity
    calc |lg q b| ≤ (C' * d' + Real.log (charOf q) * coefB d' q) * ((tdeg b : ℝ) + 1) ^ (d - 1) := hlg
      _ ≤ (C' * d' + Real.log (charOf q) * coefB d' q) * (Q * P) := by gcongr
      _ = (C' * d' + Real.log (charOf q) * coefB d' q) * Q * 1 * P := by ring
      _ ≤ (C' * d' + Real.log (charOf q) * coefB d' q) * Q * d * P := by
        gcongr
end GroundTheory.Heights₂.Heights.HilbertSamuel
