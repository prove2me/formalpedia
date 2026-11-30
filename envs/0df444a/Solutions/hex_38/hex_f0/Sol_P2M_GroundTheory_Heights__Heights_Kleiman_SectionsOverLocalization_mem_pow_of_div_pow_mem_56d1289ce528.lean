-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_of_div_pow_mem_56d1289ce528
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:16:05.096384+00:00
-- url     : https://prove2.me/submissions/4c377e5b-ff00-40cc-a812-bdcba5e81d53

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_7f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem_16b4ae54268b
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (Q' : Submodule A Ω) {m : ℕ} (g : Fin m → Ω)
    (hQQ : Submodule.span A (Set.range g) * Q' = 1) (k : ℕ) (t : Ω)
    (ht : ∀ j, g j ≠ 0 → t / g j ^ k ∈ Algebra.adjoin S ((A : Set Ω) ∪ Set.range fun b => g b / g j)) :
    t ∈ Submodule.span A (Set.range g) ^ k := by
  classical
  set Q := Submodule.span A (Set.range g) with hQdef
  have hone : (1 : Ω) ∈ Q * Q' := by
    rw [hQQ]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  obtain ⟨w, hwQ, hsum⟩ : ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = 1 := by
    refine Submodule.mul_induction_on
      (C := fun z => ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = z) hone ?_ ?_
    · intro q hq q' hq'
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hq
      refine ⟨fun b => (a b : Ω) * q', fun b => Q'.smul_mem (a b) hq', ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul]
      ring
    · rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
      refine ⟨w + w', fun b => Q'.add_mem (hw b) (hw' b), ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [mul_add]
  have hmulA : ∀ p ∈ Q, ∀ q ∈ Q', p * q ∈ A := by
    intro p hp q hq
    have h := Submodule.mul_mem_mul hp hq
    rw [hQQ, Submodule.mem_one] at h
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    exact y.2
  have hg : ∀ a, g a ∈ Q := fun a => Submodule.subset_span ⟨a, rfl⟩
  have he : ∀ j, g j * w j ∈ A := fun j => hmulA _ (hg j) _ (hwQ j)
  have hprod : ∀ q : Fin k → Ω, (∀ l, q l ∈ Q') → t * ∏ l, q l ∈ A := by
    intro q hq
    refine mem_of_pow_mul_mem A (fun j => g j * w j) he hsum _ fun j => ?_
    by_cases hj : g j = 0
    · exact ⟨1, by simp [hj]⟩
    · have h1 : t / g j ^ k ∈ powMulMem A (g j * w j) (he j) := by
        refine (Algebra.adjoin_le ?_) (ht j hj)
        rintro _ (ha | ⟨c, rfl⟩)
        · exact ⟨0, by simpa using ha⟩
        · refine ⟨1, ?_⟩
          have : (g j * w j) ^ 1 * (g c / g j) = g c * w j := by
            field_simp
          rw [this]
          exact hmulA _ (hg c) _ (hwQ j)
      obtain ⟨M, hM⟩ := h1
      refine ⟨M, ?_⟩
      have : (g j * w j) ^ M * (t * ∏ l, q l) = (g j * w j) ^ M * (t / g j ^ k) * ∏ l, (g j * q l) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        field_simp
      rw [this]
      exact A.mul_mem hM (Subalgebra.prod_mem _ fun l _ => hmulA _ (hg j) _ (hq l))
  have hQ'k : ∀ q ∈ Q' ^ k, t * q ∈ A := by
    intro q hq
    rw [Submodule.pow_eq_span_pow_set] at hq
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f, rfl⟩ := Set.mem_pow.mp hz
      rw [List.prod_ofFn]
      exact hprod (fun l => f l) fun l => (f l).2
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact A.add_mem ha hb
    | smul a z _ hz =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
      exact A.mul_mem a.2 hz
  have h1 : (1 : Ω) ∈ Q ^ k * Q' ^ k := by
    rw [← mul_pow, hQQ, one_pow]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have key : ∀ z ∈ Q ^ k * Q' ^ k, t * z ∈ Q ^ k := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro p hp q hq
      have : t * (p * q) = (⟨t * q, hQ'k q hq⟩ : A) • p := by
        rw [Subalgebra.smul_def]; ring
      rw [this]
      exact Submodule.smul_mem _ _ hp
    · intro a b ha hb
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
  simpa using key 1 h1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
