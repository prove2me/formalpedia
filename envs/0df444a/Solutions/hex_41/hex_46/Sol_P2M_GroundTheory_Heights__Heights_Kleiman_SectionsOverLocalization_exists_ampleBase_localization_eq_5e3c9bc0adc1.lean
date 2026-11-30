-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ampleBase_localization_eq_5e3c9bc0adc1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:07:26.578154+00:00
-- url     : https://prove2.me/submissions/b2bc04f0-4a80-4e57-b847-16c82e65332f

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_e6.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6
import Theorems.hex_33.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_inv_mem_7e3e0f080ae6
import Theorems.hex_28.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
import Theorems.hex_14.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
import Theorems.hex_80.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
import Theorems.hex_fd.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
import Theorems.hex_7a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_closed_52aa7c2563e1
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_fd.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_chartRatio_mem_da6fc1cf715f
import Theorems.hex_ca.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_chartRatio_mul_chartRatio_21e198efb704
import Theorems.hex_d0.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_exists_pow_mul_mem_866e61ad51fa
import Theorems.hex_0f.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_subset_unionChart_right_b54617500f30
import Theorems.hex_01.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GraphClosedAlt_exists_pow_mul_mem_ampleRing_b9b40574ef39
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {i : Fin (N + 1)} (hi : x i ≠ 0) (A : Subalgebra S Ω)
    (hA : A = Kleiman.chartRing S x (Kleiman.singleChart hi)) (p : Ideal A) [hp : p.IsPrime] :
    ∃ l, h l ≠ 0 ∧ ∃ q : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l)), q.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ q = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by
  obtain ⟨w, hw', hsum⟩ := exists_inv_of_span_eq Q h hi (hva.generates _)
  have hw : ∀ a b, h a * w b ∈ A := fun a b => by rw [hA]; exact hw' a b
  obtain ⟨l, hl⟩ := exists_not_mem_of_sum_eq_one p (fun _ => (1 : Ω)) (fun k => h k * w k)
    (fun _ => A.one_mem) (fun k => hw k k) (by simpa using hsum)
  have hl0 : h l * w l ≠ 0 := coe_ne_zero_of_not_mem_ideal hl
  have hhl : h l ≠ 0 := left_ne_zero_of_mul hl0
  have hwl : w l ≠ 0 := right_ne_zero_of_mul hl0
  set B := chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l) with hBdef
  have hBeq : B = Kleiman.ampleBase (S := S) h l := chartRingOver_oneBlock_eq_adjoin h _
  have hBA : B ≤ locAlg A p := by
    intro y hy
    rw [hBeq] at hy
    refine (Algebra.adjoin_le ?_) hy
    rintro _ ⟨c, rfl⟩
    have e : h c / h l = (h c * w l) / (h l * w l) := by field_simp
    show h c / h l ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p
    rw [e]
    exact Subring.subset_closure ⟨⟨_, hw c l⟩, ⟨_, hw l l⟩, hl, rfl⟩
  refine ⟨l, hhl, _, Ideal.comap_isPrime _ _, locIn_comap_eq A B p hBA ?_⟩
  intro z hz
  obtain ⟨K, a, b, J, ha, hb, hab, hbJ⟩ := hva.affine l hhl
  have hAmB : ∀ y ∈ Kleiman.ampleRing Q.toSubSystem 1 (h l), y ∈ B := fun y hy => by
    rw [hBeq]; exact hva.closed l hhl hy
  obtain ⟨k, hk⟩ := exists_not_mem_of_sum_eq_one ((locMax A p).comap (Subalgebra.inclusion hBA)) a b
    (fun k => hAmB _ (ha k)) (fun k => hAmB _ (hb k)) hab
  obtain ⟨hb0, hbinv⟩ := inv_mem_of_not_mem_locMax (z := Subalgebra.inclusion hBA ⟨b k, hAmB _ (hb k)⟩) hk
  have hb0' : b k ≠ 0 := hb0
  have hbinv' : (b k)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := hbinv
  rw [hA] at hz
  have hzU : z ∈ Kleiman.chartRing S x (AmpleAffineGen.unionChart (J k) (Kleiman.singleChart hi)) :=
    Kleiman.chartRing_mono (AmpleAffineGen.subset_unionChart_right _ _) hz
  obtain ⟨D, hD⟩ := AmpleAffineGen.exists_pow_mul_mem (J k) (Kleiman.singleChart hi) hzU
  have hu : AmpleAffineGen.chartRatio (J k) (Kleiman.singleChart hi) ∈ Kleiman.chartRing S x (J k) :=
    AmpleAffineGen.chartRatio_mem _ _
  have huv := AmpleAffineGen.chartRatio_mul_chartRatio (Kleiman.singleChart hi) (J k)
  have huinv : (AmpleAffineGen.chartRatio (J k) (Kleiman.singleChart hi))⁻¹ =
      AmpleAffineGen.chartRatio (Kleiman.singleChart hi) (J k) := (eq_inv_of_mul_eq_one_right huv).symm
  have hu0 : AmpleAffineGen.chartRatio (J k) (Kleiman.singleChart hi) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huv
    exact zero_ne_one huv
  obtain ⟨e₁, he₁⟩ := GraphClosedAlt.exists_pow_mul_mem_ampleRing Q.toSubSystem (h l) (b k) (J k) (hb k)
    (hbJ k) hD
  obtain ⟨e₂, he₂⟩ := GraphClosedAlt.exists_pow_mul_mem_ampleRing Q.toSubSystem (h l) (b k) (J k) (hb k)
    (hbJ k) (pow_mem hu D)
  set u := AmpleAffineGen.chartRatio (J k) (Kleiman.singleChart hi) with hudef
  have hγB : b k ^ (e₁ + e₂) * u ^ D ∈ B := by
    have e : b k ^ (e₁ + e₂) * u ^ D = b k ^ e₁ * (b k ^ e₂ * u ^ D) := by rw [pow_add]; ring
    rw [e]
    exact B.mul_mem (B.pow_mem (hAmB _ (hb k)) _) (hAmB _ he₂)
  have hβB : b k ^ (e₁ + e₂) * u ^ D * z ∈ B := by
    have e : b k ^ (e₁ + e₂) * u ^ D * z = b k ^ e₂ * (b k ^ e₁ * (u ^ D * z)) := by rw [pow_add]; ring
    rw [e]
    exact B.mul_mem (B.pow_mem (hAmB _ (hb k)) _) (hAmB _ he₁)
  have hγ0 : b k ^ (e₁ + e₂) * u ^ D ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0') (pow_ne_zero _ hu0)
  have hγq : (⟨_, hγB⟩ : B) ∉ (locMax A p).comap (Subalgebra.inclusion hBA) := by
    rw [Ideal.mem_comap]
    refine not_mem_locMax_of_inv_mem hγ0 ?_
    have e : (b k ^ (e₁ + e₂) * u ^ D)⁻¹ = ((b k)⁻¹) ^ (e₁ + e₂) * (u⁻¹) ^ D := by
      rw [mul_inv, inv_pow, inv_pow]
    show (b k ^ (e₁ + e₂) * u ^ D)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p
    rw [e, huinv]
    refine Subring.mul_mem _ (Subring.pow_mem _ hbinv' _) (Subring.pow_mem _ ?_ _)
    exact le_locInV A p (by rw [hA]; exact AmpleAffineGen.chartRatio_mem _ _)
  have := Ideal.comap_isPrime (Subalgebra.inclusion hBA) (locMax A p)
  rw [mem_locIn_iff]
  refine ⟨⟨_, hβB⟩, ⟨_, hγB⟩, hγq, ?_⟩
  show z = b k ^ (e₁ + e₂) * u ^ D * z / (b k ^ (e₁ + e₂) * u ^ D)
  rw [mul_div_cancel_left₀ z hγ0]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
