-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_proof_6fed0fb0724c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:16.223064+00:00
-- url     : https://prove2.me/submissions/fa0287da-8dc6-49de-9b2e-9c277a53002b

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
import Theorems.hex_37.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_mem_chartRing_67ab45d8e1f5
import Theorems.hex_23.hex_78.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32
import Theorems.hex_c6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_exists_value_of_mem_chartRing_b156b3eda6c3
import Theorems.hex_15.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_inv_35d403b074ab
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_70.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_pow_2ba9d424e05d
import Theorems.hex_e0.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_sum_326adc06fab6
import Theorems.hex_54.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_one_841979791225
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open HodgeFrameTransition
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace HodgeFrameTransition
theorem _root_.solution : HodgeFrameTransition.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D τ c f bfr z hz hfr hdom
  classical
  obtain ⟨hyc, -, -, hli, hiff⟩ := hfr
  obtain ⟨hzc, hfu⟩ := hdom
  obtain ⟨m, fl, al, hfl, hal, hsum, hframe⟩ := D.hodge τ c hyc
  choose vf hvf using fun l => exists_value_of_mem_chartRing hyc hzc (hfl l)
  choose va hva using fun l => exists_value_of_mem_chartRing hyc hzc (hal l)
  have h1 : ∑ l, va l * vf l = 1 := by
    have := LineFlag.isValueAt_sum _ _ fun l => LineFlag.isValueAt_mul (hva l) (hvf l)
    rw [hsum] at this
    exact isValueAt_one hz this
  obtain ⟨l, hl⟩ : ∃ l, vf l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    simp [h] at h1
  have hfl0 : fl l ≠ 0 := by
    intro h0
    have := hvf l
    rw [h0] at this
    exact hl (isValueAt_zero hz this)
  obtain ⟨b', ⟨-, -, -, hli', hiff'⟩, hspan⟩ := hframe l hfl0
  have hflu : IsUnitAt D.y (fl l) z := ⟨vf l, hvf l, hl⟩
  obtain ⟨uf, huf, huf0⟩ := hfu

  have hsec : ∀ {g : Ω} (b : Fin D.N → E τ),
      (∀ e, (∃ n : ℕ, g ^ n • e ∈ (D.W τ).lat c) ↔ ∃ a : Fin D.N → Ω,
        (∀ q, ∃ n : ℕ, g ^ n * a q ∈ chartRing ℤ (segreCoord D.y) c) ∧ e = ∑ q, a q • b q) →
      ∀ i, ∃ n : ℕ, g ^ n • b i ∈ (D.W τ).lat c := by
    intro g b h i
    refine (h (b i)).2 ⟨Pi.single i 1, fun q => ⟨0, ?_⟩, ?_⟩
    · rcases eq_or_ne q i with rfl | hq
      · simp
      · simp [hq]
    · simp [Pi.single_apply, ite_smul]
  choose n hn using hsec b' hiff'
  choose a ha hrep using fun i => (hiff (fl l ^ n i • b' i)).1 ⟨0, by simpa using hn i⟩
  choose n' hn' using hsec bfr hiff
  choose a' ha' hrep' using fun q => (hiff' (f ^ n' q • bfr q)).1 ⟨0, by simpa using hn' q⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact huf0 (isValueAt_zero hz huf)
  set R : Matrix (Fin D.N) (Fin D.N) Ω := fun q i => (fl l ^ n i)⁻¹ * a i q with hRdef
  set R' : Matrix (Fin D.N) (Fin D.N) Ω := fun i q => (f ^ n' q)⁻¹ * a' q i with hR'def
  have hR : ∀ i, b' i = ∑ q, R q i • bfr q := by
    intro i
    have e := congrArg ((fl l ^ n i)⁻¹ • ·) (hrep i)
    simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hfl0), one_smul, Finset.smul_sum] at e
    exact e
  have hR' : ∀ q, bfr q = ∑ i, R' i q • b' i := by
    intro q
    have e := congrArg ((f ^ n' q)⁻¹ • ·) (hrep' q)
    simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hf0), one_smul, Finset.smul_sum] at e
    exact e
  have hvR : ∀ p q, ∃ v, IsValueAt D.y (R p q) z v := by
    intro q i
    obtain ⟨w, hw⟩ := exists_value_of_pow_mul_mem hz hyc hzc ⟨uf, huf, huf0⟩ (ha i q).choose_spec
    exact ⟨_, LineFlag.isValueAt_mul (LineFlag.isValueAt_inv hz (LineFlag.isValueAt_pow (hvf l) (n i))
      (pow_ne_zero _ hl)) hw⟩
  have hvR' : ∀ p q, ∃ v, IsValueAt D.y (R' p q) z v := by
    intro i q
    obtain ⟨w, hw⟩ := exists_value_of_pow_mul_mem hz hyc hzc hflu (ha' q i).choose_spec
    exact ⟨_, LineFlag.isValueAt_mul (LineFlag.isValueAt_inv hz (LineFlag.isValueAt_pow huf (n' q))
      (pow_ne_zero _ huf0)) hw⟩
  obtain ⟨Rz, hRz⟩ : ∃ Rz : Matrix (Fin D.N) (Fin D.N) ℂ, ∀ p q, IsValueAt D.y (R p q) z (Rz p q) :=
    ⟨fun p q => (hvR p q).choose, fun p q => (hvR p q).choose_spec⟩
  obtain ⟨R'z, hR'z⟩ : ∃ R'z : Matrix (Fin D.N) (Fin D.N) ℂ, ∀ p q, IsValueAt D.y (R' p q) z (R'z p q) :=
    ⟨fun p q => (hvR' p q).choose, fun p q => (hvR' p q).choose_spec⟩
  have hRR' : R * R' = 1 := by
    ext p q
    have hcomb : ∑ p, ((R * R') p q - (1 : Matrix (Fin D.N) (Fin D.N) Ω) p q) • bfr p = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, Finset.sum_smul]
      have e1 : ∑ p, ∑ i, (R p i * R' i q) • bfr p = bfr q := by
        rw [Finset.sum_comm, hR' q]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hR i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, mul_comm]
      simp [e1, Matrix.one_apply, ite_smul]
    have := Fintype.linearIndependent_iff.1 hli _ hcomb p
    exact sub_eq_zero.1 this
  refine ⟨b', R, R', Rz, R'z, hli', hspan, hR, hR', hRz, hR'z, ?_⟩
  ext p r
  have hv := LineFlag.isValueAt_sum _ _ fun q => LineFlag.isValueAt_mul (hRz p q) (hR'z q r)
  have e : ∑ q, R p q * R' q r = (1 : Matrix (Fin D.N) (Fin D.N) Ω) p r := by
    rw [← Matrix.mul_apply, hRR']
  rw [e, Matrix.one_apply] at hv
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs at hv ⊢
  · exact isValueAt_one hz hv
  · exact isValueAt_zero hz hv
end HodgeFrameTransition
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
