-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_chart_localization_eq_865537f07b2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:07:29.137132+00:00
-- url     : https://prove2.me/submissions/a856929c-a625-45c7-902b-f62083941db0

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_28.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
import Theorems.hex_80.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
import Theorems.hex_fd.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
import Theorems.hex_7a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_closed_52aa7c2563e1
import Theorems.hex_01.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GraphClosedAlt_exists_pow_mul_mem_ampleRing_b9b40574ef39
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {l : Fin (r + 1)} (hl : h l ≠ 0) (B : Subalgebra S Ω)
    (hBeq : B = Kleiman.ampleBase (S := S) h l) (q : Ideal B) [hq : q.IsPrime] :
    ∃ i, x i ≠ 0 ∧ ∃ p : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)), p.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ p = IndefiniteRowSideFullHecke.Kleiman2.locIn B q := by
  have hAmB : ∀ y ∈ Kleiman.ampleRing Q.toSubSystem 1 (h l), y ∈ B := fun y hy => by
    rw [hBeq]; exact hva.closed l hl hy
  obtain ⟨K, a, b, J, ha, hb, hab, hbJ⟩ := hva.affine l hl
  obtain ⟨k, hk⟩ := exists_not_mem_of_sum_eq_one q a b (fun k => hAmB _ (ha k)) (fun k => hAmB _ (hb k)) hab
  obtain ⟨i, hiJ⟩ := (J k).2.1
  have hi : x i ≠ 0 := (Kleiman.mem_support x).mp ((J k).2.2 hiJ)
  set A := chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) with hAdef
  have hA : A = Kleiman.chartRing S x (Kleiman.singleChart hi) := chartRingOver_oneBlock x (fun _ => i) hi
  have hb0 : b k ≠ 0 := coe_ne_zero_of_not_mem_ideal hk
  have hAB : A ≤ locAlg B q := by
    intro z hz
    rw [hA] at hz
    have hzJ : z ∈ Kleiman.chartRing S x (J k) :=
      Kleiman.chartRing_mono (Finset.singleton_subset_iff.mpr hiJ) hz
    obtain ⟨e, he⟩ := GraphClosedAlt.exists_pow_mul_mem_ampleRing Q.toSubSystem (h l) (b k) (J k) (hb k)
      (hbJ k) hzJ
    have hbe : (⟨b k, hAmB _ (hb k)⟩ : B) ^ e ∉ q := fun h' => hk (hq.mem_of_pow_mem _ h')
    show z ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B q
    rw [mem_locIn_iff]
    refine ⟨⟨_, hAmB _ he⟩, _, hbe, ?_⟩
    show z = b k ^ e * z / (b k ^ e)
    rw [mul_div_cancel_left₀ z (pow_ne_zero _ hb0)]
  refine ⟨i, hi, _, Ideal.comap_isPrime _ _, locIn_comap_eq B A q hAB ?_⟩
  obtain ⟨w, hw', hsum⟩ := exists_inv_of_span_eq Q h hi (hva.generates _)
  have hw : ∀ a b, h a * w b ∈ A := fun a b => by rw [hA]; exact hw' a b
  obtain ⟨m, hm⟩ := exists_not_mem_of_sum_eq_one (locMax B q) (fun m => h m / h l) (fun m => h l * w m)
    (fun m => le_locInV B q (by rw [hBeq]; exact Algebra.subset_adjoin ⟨m, rfl⟩)) (fun m => hAB (hw l m)) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp)
  have hm' : (⟨h l * w m, hw l m⟩ : A) ∉ (locMax B q).comap (Subalgebra.inclusion hAB) := hm
  have hwm : h l * w m ≠ 0 := coe_ne_zero_of_not_mem_ideal hm'
  have hw0 : w m ≠ 0 := right_ne_zero_of_mul hwm
  have hBle : B ≤ locAlg A ((locMax B q).comap (Subalgebra.inclusion hAB)) := by
    intro y hy
    rw [hBeq] at hy
    refine (Algebra.adjoin_le ?_) hy
    rintro _ ⟨c, rfl⟩
    show h c / h l ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A _
    rw [show h c / h l = (h c * w m) / (h l * w m) by field_simp]
    exact Subring.subset_closure ⟨⟨_, hw c m⟩, ⟨_, hw l m⟩, hm', rfl⟩
  intro z hz
  exact hBle hz
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
