-- Prove2me | solution 1 for GlobalTheory.TorsionForm.mem_vanishingIdeal_of_vanish_on_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:58:01.492812+00:00
-- url     : https://prove2.me/submissions/39afec90-92f9-4875-89b5-37b32c0a8a1a

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_3e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsion
import Theorems.hex_42.hex_b2.Thm_GlobalTheory_TorsionForm_exists_sec_of_form
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_EndOnTorsion_eq_of_dim_zero
import Theorems.hex_4a.hex_61.Thm_GlobalTheory_PowSec_exists_basis_sections
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_card_zeros_on_torsion_coset_le
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_exists_mulPull_sec
import Theorems.hex_02.hex_90.Thm_GlobalTheory_graded_bezout_bound
import Theorems.hex_c3.hex_86.Thm_GlobalTheory_isIntegral_adjoin_of_mul_pow_mem
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_veryAmple_lbPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution :
    Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N d k : ℕ) (J : Type) (s : J → (lbPow P.L N).Sec) (F : MvPolynomial J K), 4 ≤ N → (k : K) ≠ 0 → N ^ P.g * P.g.factorial * d < k ^ 2 → F.IsHomogeneous d → (∀ x : (Out.baseOver (Sp K)) ⟶ P.A, x ^ k = 1 → ∃ v : J → K, Crd (lbPow P.L N) s (x.left : Sp K ⟶ P.A.left) v ∧ MvPolynomial.eval v F = 0) → F ∈ MvPolynomial.vanishingIdeal K (cone P.A.hom (lbPow P.L N) s) := by
  intro h K _ _ P N d k J s F hN hk hd hF hx
  have := polAV_isIntegral_of_isAlgClosed K P
  obtain ⟨u, hu⟩ := exists_sec_of_form P.A.hom P.isLB s hF
  have h₅ : ∀ x : Out.baseOver (Sp K) ⟶ P.A, x ^ k = 1 → ¬ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus u := fun x e hx' => by
    obtain ⟨v, hv, h0⟩ := hx x e
    exact (hu x.left v (Over.w x) hv).1 hx' h0
  rintro v ⟨z, hz, hv⟩
  by_contra hne
  have hzu := (hu z v hz hv).2 hne
  rcases Nat.eq_zero_or_pos P.g with hg | hg
  · let x : Out.baseOver (Sp K) ⟶ P.A := Over.homMk z hz
    have e : 𝟙 P.A = 1 := EndOnTorsion.eq_of_dim_zero P P hg _ _ (by rw [Category.comp_id, MonObj.comp_one])
    have e' : x = 1 := by rw [← Category.comp_id x, e, MonObj.comp_one]
    exact h₅ x (by rw [e', one_pow]) hzu
  · obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 ((TorsionZero.top_le_iff z _).1 hzu)
    have hM1 : 1 ≤ k := Nat.pos_of_ne_zero fun e => hk (by rw [e, Nat.cast_zero])
    have hcard := (h.mulN (Sp K) P _ hM1).2.2.2.2 K (𝟙 _) hk
    have h₄ := card_zeros_on_torsion_coset_le h.mulN SectionRing.exists_sectionRing
      (PowSec.exists_basis_sections h.globalSectionsRank) (veryAmple_lbPow h.ample) (exists_mulPull_sec h.mulPull)
      SmoothDim.ringKrullDim_affineOpen polAV_isIntegral_of_isAlgClosed isIntegral_adjoin_of_mul_pow_mem
      graded_bezout_bound K P N d k 1 hg hN hk u
      ⟨j, fun e => by rw [e, Scheme.basicOpen_zero] at hj; exact hj⟩
    have e : k ^ (2 * P.g) = k ^ 2 * k ^ (2 * P.g - 2) := by rw [← pow_add]; congr 1; omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => and_iff_left_of_imp (h₅ x)), hcard, e] at h₄
    exact absurd (Nat.le_of_mul_le_mul_right h₄ (pow_pos hM1 _)) (not_le.2 hd)
end GlobalTheory.TorsionForm
